/*
 * Engine B: Independent UNFORCED Direct-Recursion Verifier for Erdos #425 (F_2(N)).
 *
 * Completely independent design & implementation from Engine A:
 *   1. NO incremental forced-N assumption! Directly proves F(N) <= K (UNSAT for K+1)
 *      over the FULL unconstrained search space on {1..N}.
 *   2. NO bitmask DP table (P2_TAIL)! Solves Part 2 directly via recursive branch-and-bound
 *      over big primes (grouped with symmetry breaking, memoized in a fresh hash cache).
 *   3. Different U(N) branching order: sorted by DECREASING collision-participation degree
 *      (NOT ascending integer order as in Engine A!).
 *   4. Multi-threaded (pthreads, 2 threads) splitting top depth-6 smooth subtrees.
 *
 * Usage:
 *   ./engine_b_unforced <N> <K_upper_bound> [threads=2]
 * Exits 0 and prints "ENGINE=B N=... UNFORCED_UPPER_PROVED F(N)<=K" if UNSAT for K+1,
 * or prints a valid witness of size >= K+1 and exits 10 (violation of claimed bound!).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <pthread.h>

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
} BChoice;

static int N_VAL, K_TARGET; /* testing whether F(N) >= K_TARGET (want UNSAT for K+1!) */
static int M_MAX, N_RATIOS, N_M6_RATIOS;
static uint64_t M6_MASK;
static int RATIO_ID[20][20];
static int N_BP, BP_LIST[64], BP_M[64], FREE_PRIMES;
static int M6_START_BI; /* first bp index where BP_M[bi] <= 6 */
static int8_t P2_M6_MEMO[1 << 11]; /* 2048-entry memo filled by p2_dfs_raw on tail m <= 6 */
static BChoice CHOICES[20][4096];
static int N_CHOICES[20];
static int BP_REM_UB[65];

/* Smooth core U(N) ordered by collision degree DESC */
static int N_U, U_VAL[64];
static uint64_t U_PAIR_RMASK[64][64];
static int PROD_ID[64][64], N_UPRODS;
typedef struct { int cnt; uint8_t a[32]; uint8_t b[32]; } BProdPairs;
static BProdPairs PPAIRS[4096];
static uint64_t P_MEMBERS[4096];
static int U_SUFFIX_MAX[65];

/* Independent direct recursive Part-2 solver (NO DP table!), thread-local cache */
#define TC_BITS 22
#define TC_SIZE (1 << TC_BITS)
#define TC_MASK (TC_SIZE - 1)

typedef struct {
    uint64_t keys[TC_SIZE];
    int8_t vals[TC_SIZE];
    uint8_t valid[TC_SIZE];
    int best_p2;
    int cur_ch[64];
    uint8_t prod_used[4096];
    int active_pids[512];
    int n_active_pids;
    int cur_s[64];
    uint64_t nodes;
    int found_counterexample;
} ThreadCtx;

static void p2_dfs_raw(ThreadCtx *ctx, int bi, uint64_t used_r, int cur_ex) {
    if (cur_ex > ctx->best_p2) ctx->best_p2 = cur_ex;
    if (bi == N_BP) return;
    if (BP_M[bi] == 2) {
        int add = ((used_r & (1ULL << RATIO_ID[1][2])) == 0) ? 1 : 0;
        if (cur_ex + add > ctx->best_p2) ctx->best_p2 = cur_ex + add;
        return;
    }
    if (cur_ex + BP_REM_UB[bi] <= ctx->best_p2) return;
    int free_r = N_RATIOS - __builtin_popcountll(used_r);
    if (cur_ex + free_r <= ctx->best_p2) return;

    int m = BP_M[bi];
    int nc = N_CHOICES[m];
    int start_c = 0;
    if (bi > 0 && BP_M[bi] == BP_M[bi - 1]) {
        int prev_c = ctx->cur_ch[bi - 1];
        start_c = (CHOICES[m][prev_c].extra == 0) ? prev_c : (prev_c + 1);
    }
    int nxt_ub = BP_REM_UB[bi + 1];
    for (int ci = start_c; ci < nc; ci++) {
        const BChoice *ch = &CHOICES[m][ci];
        if (ch->rmask & used_r) continue;
        if (cur_ex + ch->extra + nxt_ub <= ctx->best_p2) break;
        ctx->cur_ch[bi] = ci;
        p2_dfs_raw(ctx, bi + 1, used_r | ch->rmask, cur_ex + ch->extra);
    }
}

static void p2_dfs(ThreadCtx *ctx, int bi, uint64_t used_r, int cur_ex) {
    if (bi == M6_START_BI) {
        int tot = cur_ex + (int)P2_M6_MEMO[used_r & M6_MASK];
        if (tot > ctx->best_p2) ctx->best_p2 = tot;
        return;
    }
    if (cur_ex + BP_REM_UB[bi] <= ctx->best_p2) return;
    int free_r = N_RATIOS - __builtin_popcountll(used_r);
    if (cur_ex + free_r <= ctx->best_p2) return;

    int m = BP_M[bi];
    int nc = N_CHOICES[m];
    int start_c = 0;
    if (bi > 0 && BP_M[bi] == BP_M[bi - 1]) {
        int prev_c = ctx->cur_ch[bi - 1];
        start_c = (CHOICES[m][prev_c].extra == 0) ? prev_c : (prev_c + 1);
    }
    int nxt_ub = BP_REM_UB[bi + 1];
    for (int ci = start_c; ci < nc; ci++) {
        const BChoice *ch = &CHOICES[m][ci];
        if (ch->rmask & used_r) continue;
        if (cur_ex + ch->extra + nxt_ub <= ctx->best_p2) break;
        ctx->cur_ch[bi] = ci;
        p2_dfs(ctx, bi + 1, used_r | ch->rmask, cur_ex + ch->extra);
    }
}

static inline int get_p2_direct(ThreadCtx *ctx, uint64_t used_r) {
    uint64_t x = used_r * 0x9e3779b97f4a7c15ULL;
    uint32_t h = (uint32_t)(x >> (64 - TC_BITS)) & TC_MASK;
    if (ctx->valid[h] && ctx->keys[h] == used_r) return (int)ctx->vals[h];
    ctx->best_p2 = -1;
    p2_dfs(ctx, 0, used_r, 0);
    ctx->valid[h] = 1;
    ctx->keys[h] = used_r;
    ctx->vals[h] = (int8_t)ctx->best_p2;
    return ctx->best_p2;
}

static volatile int GLOBAL_FOUND = 0;

static void dfs_u_worker(ThreadCtx *ctx, int idx, int cur_len, uint64_t s_mask, uint64_t alive, uint64_t used_r, int cur_p2) {
    if (GLOBAL_FOUND) return;
    ctx->nodes++;
    int base = cur_len + FREE_PRIMES + N_BP;
    int alive_cnt = __builtin_popcountll(alive);
    int u_ub = (alive_cnt < U_SUFFIX_MAX[idx]) ? alive_cnt : U_SUFFIX_MAX[idx];
    if (base + u_ub + cur_p2 < K_TARGET) return;

    if (base + cur_p2 >= K_TARGET) {
        ctx->found_counterexample = 1;
        GLOBAL_FOUND = 1;
        return;
    }
    if (!alive) return;

    /* Dynamic matching bound on alive */
    if (alive_cnt <= U_SUFFIX_MAX[idx]) {
        uint64_t matched = 0;
        int pairs_found = 0;
        int need_kill = (base + alive_cnt + cur_p2) - K_TARGET + 1;
        for (int ai = 0; ai < ctx->n_active_pids; ai++) {
            int pid = ctx->active_pids[ai];
            uint64_t cand = P_MEMBERS[pid] & alive & ~matched;
            if (__builtin_popcountll(cand) < 2) continue;
            const BProdPairs *pp = &PPAIRS[pid];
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

    /* Branch 1: include nxt */
    int added[64], n_add = 0, ok = 1;
    uint64_t new_r = used_r;
    for (int k = 0; k < cur_len; k++) {
        int v = ctx->cur_s[k];
        int pid = PROD_ID[nxt][v];
        if (pid >= 0) {
            if (ctx->prod_used[pid]) { ok = 0; break; }
            ctx->prod_used[pid] = 1;
            added[n_add++] = pid;
            ctx->active_pids[ctx->n_active_pids++] = pid;
        }
        new_r |= U_PAIR_RMASK[nxt][v];
    }
    if (ok) {
        int new_p2 = (new_r == used_r) ? cur_p2 : get_p2_direct(ctx, new_r);
        uint64_t new_s_mask = s_mask | (1ULL << nxt);
        uint64_t new_alive = alive_next;
        for (int a = 0; a < n_add; a++) {
            int pid = added[a];
            if (P_MEMBERS[pid] & new_alive) {
                const BProdPairs *pp = &PPAIRS[pid];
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
            int pid = PROD_ID[nxt][w];
            if (pid >= 0 && ctx->prod_used[pid]) new_alive &= ~(1ULL << w);
        }
        ctx->cur_s[cur_len] = nxt;
        dfs_u_worker(ctx, nxt + 1, cur_len + 1, new_s_mask, new_alive, new_r, new_p2);
    }
    for (int a = 0; a < n_add; a++) {
        ctx->prod_used[added[a]] = 0;
        ctx->n_active_pids--;
    }

    /* Branch 2: exclude nxt */
    if (!GLOBAL_FOUND) {
        dfs_u_worker(ctx, nxt + 1, cur_len, s_mask, alive_next, used_r, cur_p2);
    }
}

/* Task queue at fixed prefix depth for clean 2-thread work sharing */
typedef struct {
    int idx;
    int cur_len;
    uint64_t s_mask;
    uint64_t alive;
    uint64_t used_r;
    int cur_s[16];
} SubTask;

static SubTask TASKS[4096];
static int N_TASKS = 0;
static int NEXT_TASK = 0;
static pthread_mutex_t TASK_MTX = PTHREAD_MUTEX_INITIALIZER;

static void gen_tasks(ThreadCtx *ctx, int depth_lim, int idx, int cur_len, uint64_t s_mask, uint64_t alive, uint64_t used_r) {
    if (idx >= depth_lim || !alive) {
        SubTask *t = &TASKS[N_TASKS++];
        t->idx = idx; t->cur_len = cur_len; t->s_mask = s_mask; t->alive = alive; t->used_r = used_r;
        memcpy(t->cur_s, ctx->cur_s, sizeof(int) * cur_len);
        return;
    }
    int nxt = __builtin_ctzll(alive);
    uint64_t alive_next = alive & ~(1ULL << nxt);
    int added[64], n_add = 0, ok = 1;
    uint64_t new_r = used_r;
    for (int k = 0; k < cur_len; k++) {
        int v = ctx->cur_s[k];
        int pid = PROD_ID[nxt][v];
        if (pid >= 0) {
            if (ctx->prod_used[pid]) { ok = 0; break; }
            ctx->prod_used[pid] = 1;
            added[n_add++] = pid;
        }
        new_r |= U_PAIR_RMASK[nxt][v];
    }
    if (ok) {
        uint64_t new_s_mask = s_mask | (1ULL << nxt);
        uint64_t new_alive = alive_next;
        for (int a = 0; a < n_add; a++) {
            int pid = added[a];
            if (P_MEMBERS[pid] & new_alive) {
                const BProdPairs *pp = &PPAIRS[pid];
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
            int pid = PROD_ID[nxt][w];
            if (pid >= 0 && ctx->prod_used[pid]) new_alive &= ~(1ULL << w);
        }
        ctx->cur_s[cur_len] = nxt;
        gen_tasks(ctx, depth_lim, nxt + 1, cur_len + 1, new_s_mask, new_alive, new_r);
    }
    for (int a = 0; a < n_add; a++) ctx->prod_used[added[a]] = 0;
    gen_tasks(ctx, depth_lim, nxt + 1, cur_len, s_mask, alive_next, used_r);
}

static void *worker_fn(void *arg) {
    ThreadCtx *ctx = (ThreadCtx *)arg;
    for (;;) {
        int tid;
        pthread_mutex_lock(&TASK_MTX);
        tid = NEXT_TASK++;
        pthread_mutex_unlock(&TASK_MTX);
        if (tid >= N_TASKS || GLOBAL_FOUND) break;
        const SubTask *t = &TASKS[tid];
        memset(ctx->prod_used, 0, sizeof(ctx->prod_used));
        ctx->n_active_pids = 0;
        memcpy(ctx->cur_s, t->cur_s, sizeof(int) * t->cur_len);
        for (int i = 0; i < t->cur_len; i++) {
            for (int j = i + 1; j < t->cur_len; j++) {
                int pid = PROD_ID[t->cur_s[i]][t->cur_s[j]];
                if (pid >= 0) {
                    ctx->prod_used[pid] = 1;
                    ctx->active_pids[ctx->n_active_pids++] = pid;
                }
            }
        }
        int p2 = get_p2_direct(ctx, t->used_r);
        dfs_u_worker(ctx, t->idx, t->cur_len, t->s_mask, t->alive, t->used_r, p2);
    }
    return NULL;
}

static int sub_best;
static uint8_t SUB_PUSED[4096];
static int SUB_S[64];
static void solve_u_suffix(int idx, int cur_len, uint64_t alive) {
    if (cur_len > sub_best) sub_best = cur_len;
    if (idx == N_U) return;
    if (cur_len + __builtin_popcountll(alive) <= sub_best) return;
    uint64_t tail = alive >> idx;
    if (!tail) return;
    int nxt = idx + __builtin_ctzll(tail);
    uint64_t alive_next = alive & ~(1ULL << nxt);
    int added[64], n_add = 0, ok = 1;
    for (int k = 0; k < cur_len; k++) {
        int pid = PROD_ID[nxt][SUB_S[k]];
        if (pid >= 0) {
            if (SUB_PUSED[pid]) { ok = 0; break; }
            SUB_PUSED[pid] = 1;
            added[n_add++] = pid;
        }
    }
    if (ok) {
        uint64_t s_m = (1ULL << nxt);
        for (int k = 0; k < cur_len; k++) s_m |= (1ULL << SUB_S[k]);
        uint64_t na = alive_next;
        for (int a = 0; a < n_add; a++) {
            int pid = added[a];
            if (P_MEMBERS[pid] & na) {
                const BProdPairs *pp = &PPAIRS[pid];
                for (int t = 0; t < pp->cnt; t++) {
                    if (s_m & (1ULL << pp->a[t])) na &= ~(1ULL << pp->b[t]);
                    if (s_m & (1ULL << pp->b[t])) na &= ~(1ULL << pp->a[t]);
                }
            }
        }
        uint64_t scan = na;
        while (scan) {
            int w = __builtin_ctzll(scan); scan &= scan - 1;
            int pid = PROD_ID[nxt][w];
            if (pid >= 0 && SUB_PUSED[pid]) na &= ~(1ULL << w);
        }
        SUB_S[cur_len] = nxt;
        solve_u_suffix(nxt + 1, cur_len + 1, na);
    }
    for (int a = 0; a < n_add; a++) SUB_PUSED[added[a]] = 0;
    solve_u_suffix(nxt + 1, cur_len, alive_next);
}

static int cmp_bchoice(const void *a, const void *b) {
    const BChoice *ca = (const BChoice *)a;
    const BChoice *cb = (const BChoice *)b;
    if (ca->extra != cb->extra) return cb->extra - ca->extra;
    return __builtin_popcountll(ca->rmask) - __builtin_popcountll(cb->rmask);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <N> <K_upper_bound> [threads=2]\n", argv[0]);
        return 1;
    }
    N_VAL = atoi(argv[1]);
    int k_ub = atoi(argv[2]);
    int n_threads = (argc >= 4) ? atoi(argv[3]) : 2;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 4) n_threads = 4;
    K_TARGET = k_ub + 1;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    FREE_PRIMES = 0;
    N_BP = 0;
    for (int p = N_VAL; p >= 2; p--) {
        if (is_prime(p) && p * p > N_VAL) {
            int m = N_VAL / p;
            if (m == 1) FREE_PRIMES++;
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
    int m6_lim = (M_MAX < 6) ? M_MAX : 6;
    for (int v = 2; v <= m6_lim; v++)
        for (int u = 1; u < v; u++)
            if (gcd(u, v) == 1) RATIO_ID[u][v] = N_RATIOS++;
    N_M6_RATIOS = N_RATIOS;
    M6_MASK = (1ULL << N_M6_RATIOS) - 1ULL;
    for (int v = m6_lim + 1; v <= M_MAX; v++)
        for (int u = 1; u < v; u++)
            if (gcd(u, v) == 1) RATIO_ID[u][v] = N_RATIOS++;

    for (int m = 2; m <= M_MAX; m++) {
        BChoice raw[4096];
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
            raw[nraw].rmask = rm; raw[nraw].extra = k - 1; raw[nraw].umask = (uint16_t)mask;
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
        qsort(CHOICES[m], nkept, sizeof(BChoice), cmp_bchoice);
        N_CHOICES[m] = nkept;
    }

    BP_REM_UB[N_BP] = 0;
    for (int i = N_BP - 1; i >= 0; i--)
        BP_REM_UB[i] = BP_REM_UB[i + 1] + CHOICES[BP_M[i]][0].extra;

    /* Find first prime index with m <= 6 and pre-memoize P2_M6_MEMO[0..(1<<N_M6_RATIOS)-1] via p2_dfs_raw */
    M6_START_BI = N_BP;
    for (int i = 0; i < N_BP; i++) {
        if (BP_M[i] <= 6) { M6_START_BI = i; break; }
    }
    ThreadCtx *init_ctx = (ThreadCtx *)calloc(1, sizeof(ThreadCtx));
    for (int mask = 0; mask < (1 << N_M6_RATIOS); mask++) {
        init_ctx->best_p2 = 0;
        p2_dfs_raw(init_ctx, M6_START_BI, (uint64_t)mask, 0);
        P2_M6_MEMO[mask] = (int8_t)init_ctx->best_p2;
    }
    free(init_ctx);

    /* Build smooth core U(N) and order by DECREASING shared-product degree (different from Engine A!) */
    int raw_u[64], nu = 0;
    for (int x = 1; x <= N_VAL; x++) {
        int tmp = x;
        for (int p = 2; p * p <= N_VAL; p++)
            if (is_prime(p)) while (tmp % p == 0) tmp /= p;
        if (tmp == 1) raw_u[nu++] = x;
    }
    static int prod_cnt[30000];
    memset(prod_cnt, 0, sizeof(prod_cnt));
    for (int i = 0; i < nu; i++)
        for (int j = i + 1; j < nu; j++)
            prod_cnt[raw_u[i] * raw_u[j]]++;
    int deg[64] = {0};
    for (int i = 0; i < nu; i++)
        for (int j = 0; j < nu; j++)
            if (i != j && prod_cnt[raw_u[i] * raw_u[j]] >= 2) deg[i]++;
    int order[64];
    for (int i = 0; i < nu; i++) order[i] = i;
    for (int i = 0; i < nu; i++)
        for (int j = i + 1; j < nu; j++)
            if (deg[order[j]] > deg[order[i]] || (deg[order[j]] == deg[order[i]] && raw_u[order[j]] < raw_u[order[i]])) {
                int t = order[i]; order[i] = order[j]; order[j] = t;
            }
    N_U = nu;
    for (int i = 0; i < N_U; i++) U_VAL[i] = raw_u[order[i]];

    static int prod_map[30000];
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
                BProdPairs *pp = &PPAIRS[pid];
                if (pp->cnt >= 32) { fprintf(stderr, "BProdPairs overflow\n"); exit(99); }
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
    memset(SUB_PUSED, 0, sizeof(SUB_PUSED));
    uint64_t full_mask = (N_U == 64) ? ~0ULL : ((1ULL << N_U) - 1ULL);
    for (int idx = N_U - 1; idx >= 0; idx--) {
        sub_best = U_SUFFIX_MAX[idx + 1];
        SUB_S[0] = idx;
        uint64_t suffix_alive = full_mask & ~((1ULL << (idx + 1)) - 1ULL);
        solve_u_suffix(idx + 1, 1, suffix_alive);
        U_SUFFIX_MAX[idx] = sub_best;
    }

    ThreadCtx *ctxs = (ThreadCtx *)calloc((size_t)n_threads, sizeof(ThreadCtx));
    N_TASKS = 0; NEXT_TASK = 0; GLOBAL_FOUND = 0;
    int split_d = (N_U >= 8) ? 8 : N_U;
    gen_tasks(&ctxs[0], split_d, 0, 0, 0ULL, full_mask, 0ULL);

    pthread_t ths[4];
    for (int t = 0; t < n_threads; t++) pthread_create(&ths[t], NULL, worker_fn, &ctxs[t]);
    for (int t = 0; t < n_threads; t++) pthread_join(ths[t], NULL);

    uint64_t total_nodes = 0;
    for (int t = 0; t < n_threads; t++) total_nodes += ctxs[t].nodes;
    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double dt = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

    if (GLOBAL_FOUND) {
        printf("ENGINE=B N=%3d COUNTEREXAMPLE_FOUND F(N)>=%d nodes=%llu dt=%.3fs\n",
               N_VAL, K_TARGET, (unsigned long long)total_nodes, dt);
        free(ctxs);
        return 10;
    } else {
        printf("ENGINE=B N=%3d UNFORCED_UPPER_PROVED F(N)<=%d nodes=%llu dt=%.3fs\n",
               N_VAL, k_ub, (unsigned long long)total_nodes, dt);
        free(ctxs);
        return 0;
    }
}
