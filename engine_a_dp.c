/*
 * Engine A: Exact Smooth-Core / Big-Prime Ratio-Packing DP Solver for Erdos #425 (F_2(N)).
 *
 * Computes exact F(N) and explicit optimal witnesses for every N = 1..N_MAX (default 110).
 * Method:
 *   1. Exact Smooth-Core / Big-Prime iff decomposition:
 *        {1..N} = U(N) |_| bigsqcup_{p prime, p^2 > N} {u*p : 1 <= u <= floor(N/p)}.
 *   2. Exact incremental forced-N step:
 *        - Prime N >= 2: F(N) = F(N-1) + 1 immediately (N is a free prime).
 *        - Composite N: F(N) = F(N-1) + 1 iff there exists a valid set of size F(N-1) + 1
 *          containing N (either N in S, or N = m*p forces m in N_p with |N_p| >= 2).
 *   3. Exact L2-cache bitmask DP table P2_TAIL[2^N_DP_RATIOS] for all tail big primes (m <= 7).
 *   4. Ascending U(N) branch-and-bound with exact 64-bit ALIVE forward checking and dynamic
 *      edge-disjoint matching bound.
 *   5. Independent raw-definition witness verification on every output witness.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static int gcd(int a, int b) { while (b) { int t = a % b; a = b; b = t; } return a; }
static int is_prime(int n) {
    if (n < 2) return 0;
    for (int d = 2; d * d <= n; d++) if (n % d == 0) return 0;
    return 1;
}

typedef struct {
    uint64_t rmask;
    int extra;
    uint16_t umask;
} Choice;

static int N_VAL, M_MAX, N_RATIOS, N_DP_RATIOS;
static uint64_t DP_MASK;
static int RATIO_ID[20][20];
static int N_BP, BP_LIST[64], BP_M[64], FREE_PRIMES_CNT;
static Choice CHOICES[20][4096];
static int N_CHOICES[20];

static int FORCED_BP_IDX, FORCED_BP_M_BIT;
static int HEAD_IDX[4], N_HEAD;
static Choice HEAD_CH[4][4096];
static int N_HEAD_CH[4];

static int8_t P2_TAIL[1 << 17];
static int TAIL_BP_LIST[64], TAIL_BP_M[64], N_TAIL_BP;

static void build_p2_tail_dp(void) {
    int sz = 1 << N_DP_RATIOS;
    static int8_t dp_cur[1 << 17];
    static int8_t dp_nxt[1 << 17];
    memset(dp_cur, 0, (size_t)sz);

    for (int ti = 0; ti < N_TAIL_BP; ti++) {
        int m = TAIL_BP_M[ti];
        int nc = N_CHOICES[m];
        memcpy(dp_nxt, dp_cur, (size_t)sz);
        for (int ci = 0; ci < nc; ci++) {
            int ex = CHOICES[m][ci].extra;
            if (ex == 0) continue;
            uint32_t rm = (uint32_t)CHOICES[m][ci].rmask;
            uint32_t comp = ((uint32_t)sz - 1U) ^ rm;
            for (uint32_t s = comp; ; s = (s - 1U) & comp) {
                uint32_t avail = s | rm;
                int8_t cand = (int8_t)(dp_cur[s] + ex);
                if (cand > dp_nxt[avail]) dp_nxt[avail] = cand;
                if (s == 0) break;
            }
        }
        memcpy(dp_cur, dp_nxt, (size_t)sz);
    }
    for (int u = 0; u < sz; u++) {
        P2_TAIL[u] = dp_cur[(sz - 1) ^ u];
    }
}

static int RECON_TAIL_CH[64];
static int recon_tail_rec(int ti, uint32_t used_m, int target_extra) {
    if (ti == N_TAIL_BP) return target_extra == 0;
    int m = TAIL_BP_M[ti];
    for (int ci = 0; ci < N_CHOICES[m]; ci++) {
        uint32_t rm = (uint32_t)CHOICES[m][ci].rmask;
        int ex = CHOICES[m][ci].extra;
        if (rm & used_m) continue;
        if (ex > target_extra) continue;
        RECON_TAIL_CH[ti] = ci;
        if (recon_tail_rec(ti + 1, used_m | rm, target_extra - ex)) return 1;
    }
    return 0;
}

static int LAST_HEAD_CH[4];
static inline int get_exact_p2_fast(uint64_t used_r) {
    if (N_HEAD == 0) return (int)P2_TAIL[used_r & DP_MASK];
    if (N_HEAD == 1) {
        int best = -100;
        int nc0 = N_HEAD_CH[0];
        const Choice *c0 = HEAD_CH[0];
        for (int i = 0; i < nc0; i++) {
            if (c0[i].rmask & used_r) continue;
            int val = c0[i].extra + (int)P2_TAIL[(used_r | c0[i].rmask) & DP_MASK];
            if (val > best) { best = val; LAST_HEAD_CH[0] = i; }
        }
        return best;
    }
    if (N_HEAD == 2) {
        int best = -100;
        int nc0 = N_HEAD_CH[0], nc1 = N_HEAD_CH[1];
        const Choice *c0 = HEAD_CH[0], *c1 = HEAD_CH[1];
        int max_tail = (int)P2_TAIL[used_r & DP_MASK];
        int max_c1 = (nc1 > 0) ? c1[0].extra : 0;
        for (int i = 0; i < nc0; i++) {
            if (c0[i].rmask & used_r) continue;
            if (c0[i].extra + max_c1 + max_tail <= best) break;
            uint64_t u1 = used_r | c0[i].rmask;
            int mt1 = (int)P2_TAIL[u1 & DP_MASK];
            for (int j = 0; j < nc1; j++) {
                if (c1[j].rmask & u1) continue;
                if (c0[i].extra + c1[j].extra + mt1 <= best) break;
                int val = c0[i].extra + c1[j].extra + (int)P2_TAIL[(u1 | c1[j].rmask) & DP_MASK];
                if (val > best) { best = val; LAST_HEAD_CH[0] = i; LAST_HEAD_CH[1] = j; }
            }
        }
        return best;
    }
    int best = -100;
    int nc0 = N_HEAD_CH[0], nc1 = N_HEAD_CH[1], nc2 = N_HEAD_CH[2];
    const Choice *c0 = HEAD_CH[0], *c1 = HEAD_CH[1], *c2 = HEAD_CH[2];
    int max_tail = (int)P2_TAIL[used_r & DP_MASK];
    int max_c1 = c1[0].extra, max_c2 = c2[0].extra;
    for (int i = 0; i < nc0; i++) {
        if (c0[i].rmask & used_r) continue;
        if (c0[i].extra + max_c1 + max_c2 + max_tail <= best) break;
        uint64_t u1 = used_r | c0[i].rmask;
        int mt1 = (int)P2_TAIL[u1 & DP_MASK];
        for (int j = 0; j < nc1; j++) {
            if (c1[j].rmask & u1) continue;
            if (c0[i].extra + c1[j].extra + max_c2 + mt1 <= best) break;
            uint64_t u2 = u1 | c1[j].rmask;
            int mt2 = (int)P2_TAIL[u2 & DP_MASK];
            for (int k = 0; k < nc2; k++) {
                if (c2[k].rmask & u2) continue;
                if (c0[i].extra + c1[j].extra + c2[k].extra + mt2 <= best) break;
                int val = c0[i].extra + c1[j].extra + c2[k].extra + (int)P2_TAIL[(u2 | c2[k].rmask) & DP_MASK];
                if (val > best) { best = val; LAST_HEAD_CH[0] = i; LAST_HEAD_CH[1] = j; LAST_HEAD_CH[2] = k; }
            }
        }
    }
    return best;
}

#define HC_BITS 20
#define HC_SIZE (1 << HC_BITS)
#define HC_MASK (HC_SIZE - 1)
static uint64_t HC_KEY[HC_SIZE];
static int8_t HC_VAL[HC_SIZE];
static uint32_t HC_GEN[HC_SIZE];
static uint32_t CUR_GEN = 0;

static inline int get_exact_p2(uint64_t used_r) {
    if (N_HEAD == 0) return (int)P2_TAIL[used_r & DP_MASK];
    uint64_t x = used_r;
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL; x ^= x >> 27;
    uint32_t h = (uint32_t)x & HC_MASK;
    if (HC_GEN[h] == CUR_GEN && HC_KEY[h] == used_r) return (int)HC_VAL[h];
    int v = get_exact_p2_fast(used_r);
    HC_GEN[h] = CUR_GEN;
    HC_KEY[h] = used_r;
    HC_VAL[h] = (int8_t)v;
    return v;
}

static int N_U, U_VAL[64];
static uint64_t U_PAIR_RMASK[64][64];
static int PROD_ID[64][64], N_UPRODS;
typedef struct { int cnt; uint8_t a[32]; uint8_t b[32]; } ProdPairs;
static ProdPairs PPAIRS[4096];
static uint64_t P_MEMBERS[4096];

static int TARGET_TOTAL, FOUND_TARGET, EXTRA_FIXED_BASE;
static uint64_t FORBIDDEN_U_RMASK;
static uint64_t NODE_COUNT;
static uint8_t PROD_USED[4096];
static int ACTIVE_PIDS[512], N_ACTIVE_PIDS;
static int CUR_S[64], FOUND_S[64], FOUND_S_LEN;
static uint64_t FOUND_USED_R;
static int U_SUFFIX_MAX[65];

static int sub_best;
static void solve_u_suffix(int idx, int cur_len, uint64_t alive) {
    if (cur_len > sub_best) sub_best = cur_len;
    if (idx == N_U) return;
    int rem = __builtin_popcountll(alive);
    if (cur_len + rem <= sub_best) return;
    uint64_t tail = alive >> idx;
    if (!tail) return;
    int nxt = idx + __builtin_ctzll(tail);
    uint64_t alive_next = alive & ~(1ULL << nxt);

    int added[64] = {0}, n_add = 0, ok = 1;
    for (int k = 0; k < cur_len; k++) {
        int pid = PROD_ID[nxt][CUR_S[k]];
        if (pid >= 0) {
            if (PROD_USED[pid]) { ok = 0; break; }
            PROD_USED[pid] = 1;
            added[n_add++] = pid;
        }
    }
    if (ok) {
        uint64_t s_mask_new = (1ULL << nxt);
        for (int k = 0; k < cur_len; k++) s_mask_new |= (1ULL << CUR_S[k]);
        uint64_t new_alive = alive_next;
        for (int a = 0; a < n_add; a++) {
            int pid = added[a];
            if (P_MEMBERS[pid] & new_alive) {
                const ProdPairs *pp = &PPAIRS[pid];
                for (int t = 0; t < pp->cnt; t++) {
                    uint8_t x = pp->a[t], y = pp->b[t];
                    if (s_mask_new & (1ULL << x)) new_alive &= ~(1ULL << y);
                    if (s_mask_new & (1ULL << y)) new_alive &= ~(1ULL << x);
                }
            }
        }
        uint64_t scan = new_alive;
        while (scan) {
            int w = __builtin_ctzll(scan);
            scan &= scan - 1;
            int pid = PROD_ID[nxt][w];
            if (pid >= 0 && PROD_USED[pid]) new_alive &= ~(1ULL << w);
        }
        CUR_S[cur_len] = nxt;
        solve_u_suffix(nxt + 1, cur_len + 1, new_alive);
    }
    for (int a = 0; a < n_add; a++) PROD_USED[added[a]] = 0;
    solve_u_suffix(nxt + 1, cur_len, alive_next);
}

static void dfs_u(int idx, int cur_len, uint64_t s_mask, uint64_t alive, uint64_t used_r, int cur_p2) {
    if (FOUND_TARGET) return;
    NODE_COUNT++;
    int base = cur_len + FREE_PRIMES_CNT + N_BP + EXTRA_FIXED_BASE;
    int alive_cnt = __builtin_popcountll(alive);
    int u_ub = (alive_cnt < U_SUFFIX_MAX[idx]) ? alive_cnt : U_SUFFIX_MAX[idx];
    if (base + u_ub + cur_p2 < TARGET_TOTAL) return;

    if (base + cur_p2 >= TARGET_TOTAL) {
        FOUND_TARGET = 1;
        FOUND_S_LEN = cur_len;
        memcpy(FOUND_S, CUR_S, sizeof(int) * cur_len);
        FOUND_USED_R = used_r;
        return;
    }
    if (!alive) return;

    if (alive_cnt <= U_SUFFIX_MAX[idx]) {
        uint64_t matched = 0;
        int pairs_found = 0;
        int need_kill = (base + alive_cnt + cur_p2) - TARGET_TOTAL + 1;
        for (int ai = 0; ai < N_ACTIVE_PIDS; ai++) {
            int pid = ACTIVE_PIDS[ai];
            uint64_t cand = P_MEMBERS[pid] & alive & ~matched;
            if (__builtin_popcountll(cand) < 2) continue;
            const ProdPairs *pp = &PPAIRS[pid];
            for (int t = 0; t < pp->cnt; t++) {
                uint64_t m2 = (1ULL << pp->a[t]) | (1ULL << pp->b[t]);
                if ((cand & m2) == m2) {
                    matched |= m2;
                    cand &= ~m2;
                    pairs_found++;
                    if (pairs_found >= need_kill) return;
                }
            }
        }
    }

    int nxt = __builtin_ctzll(alive);
    uint64_t alive_next = alive & ~(1ULL << nxt);

    int added[64] = {0}, n_add = 0, ok = 1;
    uint64_t new_r = used_r;
    for (int k = 0; k < cur_len; k++) {
        int v = CUR_S[k];
        if (U_PAIR_RMASK[nxt][v] & FORBIDDEN_U_RMASK) { ok = 0; break; }
        int pid = PROD_ID[nxt][v];
        if (pid >= 0) {
            if (PROD_USED[pid]) { ok = 0; break; }
            PROD_USED[pid] = 1;
            added[n_add++] = pid;
            ACTIVE_PIDS[N_ACTIVE_PIDS++] = pid;
        }
        new_r |= U_PAIR_RMASK[nxt][v];
    }
    if (ok) {
        int new_p2 = (new_r == used_r) ? cur_p2 : get_exact_p2(new_r);
        if (new_p2 >= 0) {
            uint64_t new_s_mask = s_mask | (1ULL << nxt);
            uint64_t new_alive = alive_next;
            for (int a = 0; a < n_add; a++) {
                int pid = added[a];
                if (P_MEMBERS[pid] & new_alive) {
                    const ProdPairs *pp = &PPAIRS[pid];
                    for (int t = 0; t < pp->cnt; t++) {
                        uint8_t x = pp->a[t], y = pp->b[t];
                        if (new_s_mask & (1ULL << x)) new_alive &= ~(1ULL << y);
                        if (new_s_mask & (1ULL << y)) new_alive &= ~(1ULL << x);
                    }
                }
            }
            uint64_t scan = new_alive;
            while (scan) {
                int w = __builtin_ctzll(scan);
                scan &= scan - 1;
                if (U_PAIR_RMASK[nxt][w] & FORBIDDEN_U_RMASK) { new_alive &= ~(1ULL << w); continue; }
                int pid = PROD_ID[nxt][w];
                if (pid >= 0 && PROD_USED[pid]) new_alive &= ~(1ULL << w);
            }
            CUR_S[cur_len] = nxt;
            dfs_u(nxt + 1, cur_len + 1, new_s_mask, new_alive, new_r, new_p2);
        }
    }
    for (int a = 0; a < n_add; a++) {
        PROD_USED[added[a]] = 0;
        N_ACTIVE_PIDS--;
    }

    if (!FOUND_TARGET) {
        dfs_u(nxt + 1, cur_len, s_mask, alive_next, used_r, cur_p2);
    }
}

static int cmp_choice_desc(const void *a, const void *b) {
    const Choice *ca = (const Choice *)a;
    const Choice *cb = (const Choice *)b;
    if (ca->extra != cb->extra) return cb->extra - ca->extra;
    return __builtin_popcountll(ca->rmask) - __builtin_popcountll(cb->rmask);
}

static void verify_raw_set(int N, const int *elems, int cnt) {
    static uint8_t seen[30000];
    memset(seen, 0, sizeof(seen));
    for (int i = 0; i < cnt; i++) {
        if (elems[i] < 1 || elems[i] > N) { fprintf(stderr, "RANGE BUG %d\n", elems[i]); exit(2); }
        if (i > 0 && elems[i] <= elems[i - 1]) { fprintf(stderr, "SORT/DUP BUG\n"); exit(2); }
        for (int j = i + 1; j < cnt; j++) {
            int pr = elems[i] * elems[j];
            if (seen[pr]) { fprintf(stderr, "COLLISION BUG %d*%d=%d\n", elems[i], elems[j], pr); exit(2); }
            seen[pr] = 1;
        }
    }
}

static int LOCKED_2P_PRIME = -1;

static void reconstruct_and_verify(int N, int expected_sz, int *out_set, int *out_len) {
    int elems[256], cnt = 0;
    for (int i = 0; i < FOUND_S_LEN; i++) elems[cnt++] = U_VAL[FOUND_S[i]];
    for (int p = N / 2 + 1; p <= N; p++) if (is_prime(p)) elems[cnt++] = p;
    if (LOCKED_2P_PRIME > 0) {
        elems[cnt++] = LOCKED_2P_PRIME;
        elems[cnt++] = 2 * LOCKED_2P_PRIME;
    }
    int total_p2 = get_exact_p2_fast(FOUND_USED_R);
    uint64_t cur_r = FOUND_USED_R;
    int head_ex = 0;
    for (int hi = 0; hi < N_HEAD; hi++) {
        int bpi = HEAD_IDX[hi];
        int p = BP_LIST[bpi], m = BP_M[bpi];
        const Choice *ch = &HEAD_CH[hi][LAST_HEAD_CH[hi]];
        head_ex += ch->extra;
        cur_r |= ch->rmask;
        for (int b = 0; b < m; b++) if (ch->umask & (1 << b)) elems[cnt++] = (b + 1) * p;
    }
    int tail_target = total_p2 - head_ex;
    if (!recon_tail_rec(0, (uint32_t)(cur_r & DP_MASK), tail_target)) {
        fprintf(stderr, "RECONSTRUCT TAIL FAILED for N=%d!\n", N); exit(3);
    }
    for (int ti = 0; ti < N_TAIL_BP; ti++) {
        int p = TAIL_BP_LIST[ti], m = TAIL_BP_M[ti];
        uint16_t um = CHOICES[m][RECON_TAIL_CH[ti]].umask;
        for (int b = 0; b < m; b++) if (um & (1 << b)) elems[cnt++] = (b + 1) * p;
    }
    for (int i = 0; i < cnt; i++)
        for (int j = i + 1; j < cnt; j++)
            if (elems[i] > elems[j]) { int t = elems[i]; elems[i] = elems[j]; elems[j] = t; }
    if (cnt != expected_sz) { fprintf(stderr, "SIZE BUG %d != %d\n", cnt, expected_sz); exit(2); }
    verify_raw_set(N, elems, cnt);
    memcpy(out_set, elems, sizeof(int) * cnt);
    *out_len = cnt;
}

static int step_N(int N, int prev_F, int *witness, int *wlen, uint64_t *out_nodes, double *out_dt) {
    clock_t t0 = clock();
    if (N == 1) {
        witness[0] = 1; *wlen = 1; *out_nodes = 0; *out_dt = 0.0;
        return 1;
    }
    if (is_prime(N)) {
        witness[(*wlen)++] = N;
        verify_raw_set(N, witness, *wlen);
        *out_nodes = 0; *out_dt = 0.0;
        return prev_F + 1;
    }

    N_VAL = N;
    CUR_GEN++;
    TARGET_TOTAL = prev_F + 1;
    FOUND_TARGET = 0;
    EXTRA_FIXED_BASE = 0;
    LOCKED_2P_PRIME = -1;

    FREE_PRIMES_CNT = 0;
    N_BP = 0;
    for (int p = N; p >= 2; p--) {
        if (is_prime(p) && p * p > N) {
            int m = N / p;
            if (m == 1) FREE_PRIMES_CNT++;
            else { BP_LIST[N_BP] = p; BP_M[N_BP] = m; N_BP++; }
        }
    }
    for (int i = 0; i < N_BP / 2; i++) {
        int t = BP_LIST[i]; BP_LIST[i] = BP_LIST[N_BP - 1 - i]; BP_LIST[N_BP - 1 - i] = t;
        t = BP_M[i]; BP_M[i] = BP_M[N_BP - 1 - i]; BP_M[N_BP - 1 - i] = t;
    }
    M_MAX = (N_BP > 0) ? BP_M[0] : 1;

    memset(RATIO_ID, -1, sizeof(RATIO_ID));
    N_RATIOS = 0;
    int m_dp_lim = (M_MAX < 7) ? M_MAX : 7;
    for (int v = 2; v <= m_dp_lim; v++)
        for (int u = 1; u < v; u++)
            if (gcd(u, v) == 1) RATIO_ID[u][v] = N_RATIOS++;
    N_DP_RATIOS = N_RATIOS;
    DP_MASK = (N_DP_RATIOS == 64) ? ~0ULL : ((1ULL << N_DP_RATIOS) - 1ULL);
    for (int v = m_dp_lim + 1; v <= M_MAX; v++)
        for (int u = 1; u < v; u++)
            if (gcd(u, v) == 1) RATIO_ID[u][v] = N_RATIOS++;

    for (int m = 2; m <= M_MAX; m++) {
        Choice raw[4096];
        int nraw = 0;
        for (int mask = 1; mask < (1 << m); mask++) {
            int elems[20], k = 0;
            for (int b = 0; b < m; b++) if (mask & (1 << b)) elems[k++] = b + 1;
            int ok = 1, seen[400] = {0};
            uint64_t rm = 0;
            for (int i = 0; i < k && ok; i++) {
                for (int j = i + 1; j < k; j++) {
                    int pr = elems[i] * elems[j];
                    if (seen[pr]) { ok = 0; break; }
                    seen[pr] = 1;
                    int g = gcd(elems[i], elems[j]);
                    rm |= (1ULL << RATIO_ID[elems[i] / g][elems[j] / g]);
                }
            }
            if (!ok) continue;
            raw[nraw].rmask = rm;
            raw[nraw].extra = k - 1;
            raw[nraw].umask = (uint16_t)mask;
            nraw++;
        }
        int nkept = 0;
        for (int i = 0; i < nraw; i++) {
            int dom = 0;
            for (int j = 0; j < nraw; j++) {
                if (i == j) continue;
                if ((raw[j].rmask & raw[i].rmask) == raw[j].rmask) {
                    if (raw[j].extra > raw[i].extra) { dom = 1; break; }
                    if (raw[j].extra == raw[i].extra && raw[j].rmask != raw[i].rmask) { dom = 1; break; }
                    if (raw[j].extra == raw[i].extra && raw[j].rmask == raw[i].rmask && j < i) { dom = 1; break; }
                }
            }
            if (!dom) CHOICES[m][nkept++] = raw[i];
        }
        qsort(CHOICES[m], nkept, sizeof(Choice), cmp_choice_desc);
        N_CHOICES[m] = nkept;
    }

    FORCED_BP_IDX = -1;
    FORCED_BP_M_BIT = -1;
    for (int bi = 0; bi < N_BP; bi++) {
        if (N % BP_LIST[bi] == 0) {
            FORCED_BP_IDX = bi;
            FORCED_BP_M_BIT = (N / BP_LIST[bi]) - 1;
            break;
        }
    }

    /* Fast exact optimization for N = 2*p (p > sqrt(N), m = 2): the ONLY valid choice with m=2 & |N_p|>=2
     * is {1, 2} -> extra = 1, rmask = bit(1/2)! Lock it directly into init_r & EXTRA_FIXED_BASE! */
    uint64_t init_r = 0ULL;
    FORBIDDEN_U_RMASK = 0ULL;
    if (FORCED_BP_IDX >= 0 && BP_M[FORCED_BP_IDX] == 2) {
        LOCKED_2P_PRIME = BP_LIST[FORCED_BP_IDX];
        EXTRA_FIXED_BASE = 2; /* contributes 2 elements: {p, 2p}, while removed from N_BP */
        init_r = 1ULL << RATIO_ID[1][2];
        FORBIDDEN_U_RMASK = init_r;
        /* Remove FORCED_BP_IDX from BP_LIST */
        for (int bi = FORCED_BP_IDX; bi + 1 < N_BP; bi++) {
            BP_LIST[bi] = BP_LIST[bi + 1];
            BP_M[bi] = BP_M[bi + 1];
        }
        N_BP--;
        FORCED_BP_IDX = -1;
    }

    N_HEAD = 0;
    N_TAIL_BP = 0;
    for (int bi = 0; bi < N_BP; bi++) {
        if (BP_M[bi] > 7 || bi == FORCED_BP_IDX) {
            HEAD_IDX[N_HEAD] = bi;
            int m = BP_M[bi];
            if (bi == FORCED_BP_IDX) {
                Choice raw[4096];
                int nraw = 0;
                int req_bit = 1 << FORCED_BP_M_BIT;
                for (int mask = 1; mask < (1 << m); mask++) {
                    if (!(mask & req_bit)) continue;
                    int elems[20], k = 0;
                    for (int b = 0; b < m; b++) if (mask & (1 << b)) elems[k++] = b + 1;
                    if (k < 2) continue;
                    int ok = 1, seen[400] = {0};
                    uint64_t rm = 0;
                    for (int i = 0; i < k && ok; i++) {
                        for (int j = i + 1; j < k; j++) {
                            int pr = elems[i] * elems[j];
                            if (seen[pr]) { ok = 0; break; }
                            seen[pr] = 1;
                            int g = gcd(elems[i], elems[j]);
                            rm |= (1ULL << RATIO_ID[elems[i] / g][elems[j] / g]);
                        }
                    }
                    if (!ok) continue;
                    raw[nraw].rmask = rm;
                    raw[nraw].extra = k - 1;
                    raw[nraw].umask = (uint16_t)mask;
                    nraw++;
                }
                int nkept = 0;
                for (int i = 0; i < nraw; i++) {
                    int dom = 0;
                    for (int j = 0; j < nraw; j++) {
                        if (i == j) continue;
                        if ((raw[j].rmask & raw[i].rmask) == raw[j].rmask) {
                            if (raw[j].extra > raw[i].extra) { dom = 1; break; }
                            if (raw[j].extra == raw[i].extra && raw[j].rmask != raw[i].rmask) { dom = 1; break; }
                            if (raw[j].extra == raw[i].extra && raw[j].rmask == raw[i].rmask && j < i) { dom = 1; break; }
                        }
                    }
                    if (!dom) HEAD_CH[N_HEAD][nkept++] = raw[i];
                }
                qsort(HEAD_CH[N_HEAD], nkept, sizeof(Choice), cmp_choice_desc);
                N_HEAD_CH[N_HEAD] = nkept;
            } else {
                memcpy(HEAD_CH[N_HEAD], CHOICES[m], sizeof(Choice) * N_CHOICES[m]);
                N_HEAD_CH[N_HEAD] = N_CHOICES[m];
            }
            N_HEAD++;
        } else {
            TAIL_BP_LIST[N_TAIL_BP] = BP_LIST[bi];
            TAIL_BP_M[N_TAIL_BP] = BP_M[bi];
            N_TAIL_BP++;
        }
    }

    build_p2_tail_dp();

    N_U = 0;
    int forced_u_idx = -1;
    for (int x = 1; x <= N; x++) {
        int tmp = x;
        for (int p = 2; p * p <= N; p++)
            if (is_prime(p)) while (tmp % p == 0) tmp /= p;
        if (tmp == 1) {
            if (x == N) forced_u_idx = N_U;
            U_VAL[N_U++] = x;
        }
    }

    static int prod_cnt[30000], prod_map[30000];
    memset(prod_cnt, 0, sizeof(prod_cnt));
    for (int i = 0; i < N_U; i++)
        for (int j = i + 1; j < N_U; j++)
            prod_cnt[U_VAL[i] * U_VAL[j]]++;
    N_UPRODS = 0;
    for (int p = 0; p < 30000; p++) {
        if (prod_cnt[p] >= 2) {
            prod_map[p] = N_UPRODS;
            PPAIRS[N_UPRODS].cnt = 0;
            P_MEMBERS[N_UPRODS] = 0;
            N_UPRODS++;
        } else prod_map[p] = -1;
    }
    for (int i = 0; i < N_U; i++) {
        for (int j = 0; j < N_U; j++) {
            if (i == j) { PROD_ID[i][j] = -1; U_PAIR_RMASK[i][j] = 0; continue; }
            int a = U_VAL[i], b = U_VAL[j];
            if (a > b) { int t = a; a = b; b = t; }
            int pid = prod_map[a * b];
            PROD_ID[i][j] = pid;
            if (pid >= 0 && i < j) {
                ProdPairs *pp = &PPAIRS[pid];
                if (pp->cnt >= 32) { fprintf(stderr, "PPAIRS overflow\n"); exit(99); }
                pp->a[pp->cnt] = (uint8_t)i;
                pp->b[pp->cnt] = (uint8_t)j;
                pp->cnt++;
                P_MEMBERS[pid] |= (1ULL << i) | (1ULL << j);
            }
            int g = gcd(a, b);
            int ra = a / g, rb = b / g;
            U_PAIR_RMASK[i][j] = (rb <= M_MAX && RATIO_ID[ra][rb] >= 0) ? (1ULL << RATIO_ID[ra][rb]) : 0;
        }
    }

    U_SUFFIX_MAX[N_U] = 0;
    memset(PROD_USED, 0, sizeof(PROD_USED));
    uint64_t full_mask = (N_U == 64) ? ~0ULL : ((1ULL << N_U) - 1ULL);
    for (int idx = N_U - 1; idx >= 0; idx--) {
        sub_best = U_SUFFIX_MAX[idx + 1];
        CUR_S[0] = idx;
        uint64_t suffix_alive = full_mask & ~((1ULL << (idx + 1)) - 1ULL);
        solve_u_suffix(idx + 1, 1, suffix_alive);
        U_SUFFIX_MAX[idx] = sub_best;
    }

    NODE_COUNT = 0;
    N_ACTIVE_PIDS = 0;
    memset(PROD_USED, 0, sizeof(PROD_USED));
    int init_p2 = get_exact_p2(init_r);
    if (init_p2 >= 0) {
        if (forced_u_idx >= 0) {
            CUR_S[0] = forced_u_idx;
            uint64_t s_m = 1ULL << forced_u_idx;
            uint64_t al = full_mask & ~s_m;
            dfs_u(0, 1, s_m, al, init_r, init_p2);
        } else {
            dfs_u(0, 0, 0ULL, full_mask, init_r, init_p2);
        }
    }

    *out_nodes = NODE_COUNT;
    *out_dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (FOUND_TARGET) {
        reconstruct_and_verify(N, TARGET_TOTAL, witness, wlen);
        return TARGET_TOTAL;
    }
    return prev_F;
}

int main(int argc, char **argv) {
    int n_max = (argc >= 2) ? atoi(argv[1]) : 110;
    const char *out_json = (argc >= 3) ? argv[2] : NULL;
    FILE *jf = out_json ? fopen(out_json, "w") : NULL;
    if (jf) fprintf(jf, "{\n  \"n_max\": %d,\n  \"rows\": [\n", n_max);

    int witness[256] = {0}, wlen = 0, cur_F = 0;
    for (int N = 1; N <= n_max; N++) {
        uint64_t nodes = 0;
        double dt = 0.0;
        cur_F = step_N(N, cur_F, witness, &wlen, &nodes, &dt);
        printf("ENGINE=A N=%3d F=%2d nodes=%10llu dt=%.3fs\n", N, cur_F, (unsigned long long)nodes, dt);
        fflush(stdout);
        if (jf) {
            fprintf(jf, "    {\"n\": %d, \"F\": %d, \"nodes\": %llu, \"witness\": [",
                    N, cur_F, (unsigned long long)nodes);
            for (int i = 0; i < wlen; i++) fprintf(jf, "%s%d", i ? "," : "", witness[i]);
            fprintf(jf, "]}%s\n", (N < n_max) ? "," : "");
        }
    }
    if (jf) { fprintf(jf, "  ]\n}\n"); fclose(jf); }
    return 0;
}
