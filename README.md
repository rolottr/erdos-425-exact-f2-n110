# Erdős Problem #425: Exact Multiplicative Sidon Values $F(N)$ Through $N = 110$ (OEIS `A400464`)

## Problem Statement & Scope

**Erdős Problem #425** (Erdős 1938; [erdosproblems.com/425](https://www.erdosproblems.com/425)):

> Let $F(N)$ be the maximum cardinality of a subset $A \subseteq \{1, \dots, N\}$ whose pairwise products $a \cdot b$ ($a < b$, $a, b \in A$) are all distinct. Is there a constant $c > 0$ such that
> $$F(N) = \pi(N) + (c + o(1)) \frac{N^{3/4}}{(\log N)^{3/2}}?$$

The asymptotic question remains **open**. This repository settles **<!-- const:NEW_TERMS_COUNT -->23<!-- /const --> new consecutive exact values** of $F(N)$ (OEIS [`A400464`](https://oeis.org/A400464)), pushing the certified exact frontier from $N = \text{<!-- const:PRIOR_RECORD_MAX -->87<!-- /const -->}$ ($F(87) = \text{<!-- const:PRIOR_RECORD_F87 -->40<!-- /const -->}$) to **$N = \text{<!-- const:NEW_RECORD_MAX -->110<!-- /const -->}$ ($F(110) = \text{<!-- const:F_110 -->49<!-- /const -->}$)**, including the landmark value **$F(100) = \text{<!-- const:F_100 -->44<!-- /const -->}$** (excess $\text{<!-- const:EXCESS_100 -->19<!-- /const -->}$ above $\pi(100) = 25$).

### Prior Frontier (December 2026)

- **OEIS `A400464` (Seiichi Manyama)**: exact values for $1 \le N \le \text{<!-- const:OEIS_PREFIX_MAX -->64<!-- /const -->}$.
- **EPAD working report (`/report/425`, Aug 2026)**: exact values through $N = 61$.
- **`thpvz1437/erdos-425-distinct-products` (Dec 2026)**: exact values for $1 \le N \le \text{<!-- const:PRIOR_RECORD_MAX -->87<!-- /const -->}$ ($F(87) = \text{<!-- const:PRIOR_RECORD_F87 -->40<!-- /const -->}$, $47.15\text{M}$ core tree nodes, $205\,\text{MiB}$ gzipped certificates).
- Higher-$r$ variants (distinct from $F = F_2$): `jartox11` ($F_3(N)$ through $N = 97$, Dec 22, 2026) and `Bitmatico` ($F_4(N)$ through $N = 83$, Dec 24, 2026).

---

## New Exact Table ($N = 88 \dots 110$, OEIS `A400464`)

All $87/87$ baseline values $F(1) \dots F(87)$ agree bit-for-bit with OEIS `A400464` and `thpvz1437`. The **<!-- const:NEW_TERMS_COUNT -->23<!-- /const --> new consecutive exact values** are:

| $N$ | $F(N)$ | $\pi(N)$ | Excess $F(N) - \pi(N)$ | Jump Mechanism | Engine A Nodes (Forced-$N$) | Engine B Unforced Ceiling |
|---:|---:|---:|---:|:---|---:|:---|
| 87 | <!-- const:PRIOR_RECORD_F87 -->40<!-- /const --> | 23 | 17 | Prior frontier | `13,538,938` (`1.79s`) | `F(87) <= 40` (`1.17s`) |
| **88** | **<!-- const:F_88 -->40<!-- /const -->** | 23 | 17 | UNSAT (`88 = 8·11`) | `19,802,903` (`2.65s`) | **`F(88) <= 40` (`2.18s`)** |
| **89** | **41** | 24 | 17 | Free prime `89` | `0` (`0.00s`) | Locked by `F(91) <= 41` |
| **90** | **41** | 24 | 17 | UNSAT (smooth `90`) | `6,463,029` (`1.77s`) | Locked by `F(91) <= 41` |
| **91** | **41** | 24 | 17 | UNSAT (`91 = 7·13`) | `35,684,123` (`6.17s`) | **`F(91) <= 41` (`5.39s`)** |
| **92** | **<!-- const:F_92 -->42<!-- /const -->** | 24 | 18 | SAT witness (`92 = 4·23`) | `7,001,246` (`1.74s`) | Locked by `F(96) <= 42` |
| **93** | **42** | 24 | 18 | UNSAT (`93 = 3·31`) | `16,888,499` (`3.07s`) | Locked by `F(96) <= 42` |
| **94** | **42** | 24 | 18 | UNSAT (`94 = 2·47`) | `5,710,709` (`1.54s`) | Locked by `F(96) <= 42` |
| **95** | **42** | 24 | 18 | UNSAT (`95 = 5·19`) | `29,907,812` (`4.75s`) | Locked by `F(96) <= 42` |
| **96** | **42** | 24 | 18 | UNSAT (smooth `96`) | `12,299,041` (`3.01s`) | **`F(96) <= 42` (`6.80s`)** |
| **97** | **43** | 25 | 18 | Free prime `97` | `0` (`0.00s`) | Locked by `F(99) <= 43` |
| **98** | **43** | 25 | 18 | UNSAT (smooth `98`) | `36,434,163` (`6.24s`) | Locked by `F(99) <= 43` |
| **99** | **43** | 25 | 18 | UNSAT (`99 = 9·11`) | `95,356,144` (`16.91s`) | **`F(99) <= 43` (`53.44s`)** |
| **100** | **<!-- const:F_100 -->44<!-- /const -->** | 25 | <!-- const:EXCESS_100 -->19<!-- /const --> | SAT witness (smooth `100`) | `1,091,509` (`2.46s`) | Locked by `101` prime + `F(102) <= 45` |
| **101** | **45** | 26 | 19 | Free prime `101` | `0` (`0.00s`) | Locked by `F(102) <= 45` |
| **102** | **45** | 26 | 19 | UNSAT (`102 = 6·17`) | `90,647,169` (`28.73s`) | **`F(102) <= 45` (`54.89s`)** |
| **103** | **46** | 27 | 19 | Free prime `103` | `0` (`0.00s`) | Locked by `F(106) <= 46` |
| **104** | **46** | 27 | 19 | UNSAT (`104 = 8·13`) | `104,329,296` (`52.80s`) | Locked by `F(106) <= 46` |
| **105** | **46** | 27 | 19 | UNSAT (smooth `105`) | `39,947,623` (`31.06s`) | Locked by `F(106) <= 46` |
| **106** | **46** | 27 | 19 | UNSAT (`106 = 2·53`) | `43,261,295` (`26.25s`) | **`F(106) <= 46` (`117.95s`)** |
| **107** | **47** | 28 | 19 | Free prime `107` | `0` (`0.00s`) | Locked by `F(106) <= 46` + prime `107` |
| **108** | **<!-- const:F_108 -->48<!-- /const -->** | 28 | 20 | SAT witness (smooth `108`) | `15,847,730` (`14.73s`) | Locked by `109` prime + `F(110) <= 49` |
| **109** | **49** | 29 | 20 | Free prime `109` | `0` (`0.00s`) | Locked by `F(110) <= 49` |
| **110** | **<!-- const:F_110 -->49<!-- /const -->** | 29 | <!-- const:EXCESS_110 -->20<!-- /const --> | UNSAT (`110 = 10·11`) | `130,924,875` (`70.76s`) | **`F(110) <= 49` (`191.48s`)** |

Complete OEIS-format table `1..110`: [`b400464_110.txt`](b400464_110.txt); all 110 explicit optimal witnesses: [`witnesses.json`](witnesses.json).

---

## Method: Exact Smooth-Core / Big-Prime Ratio-Packing Decomposition

For any integer $N \ge 4$, partition $\{1, \dots, N\}$ uniquely as
$$\{1, \dots, N\} \;=\; U(N) \;\sqcup\; \bigsqcup_{p \in P_{\text{big}}(N)} \bigl\{u \cdot p : 1 \le u \le \lfloor N / p \rfloor\bigr\},$$
where $P_{\text{big}}(N) = \{p \text{ prime} : p^2 > N\}$ and $U(N) = \{1 \le x \le N : P^+(x) \le \sqrt{N}\}$ is the set of $\sqrt{N}$-smooth integers up to $N$ (note $|U(110)| = 48 \le 64$, fitting in a single `uint64_t` bitmask!).

### Theorem (Exact Decomposition)
Write $A = S \sqcup \bigsqcup_{p \in P_{\text{big}}(N)} (p \cdot N_p)$ with $S \subseteq U(N)$ and $N_p \subseteq \{1, \dots, \lfloor N/p \rfloor\}$. Let $M = \max_{p \in P_{\text{big}}(N)} \lfloor N/p \rfloor$, and for any set $X$, define its reduced-ratio set
$$R_M(X) := \left\{\left(\frac{a}{\gcd(a,b)},\, \frac{b}{\gcd(a,b)}\right) : a < b \in X,\; \frac{b}{\gcd(a,b)} \le M\right\}.$$
Then $A$ has distinct pairwise products **if and only if**:
1. $S \subseteq U(N)$ has distinct pairwise products;
2. Each $N_p \subseteq \{1, \dots, \lfloor N/p \rfloor\}$ has distinct pairwise products;
3. The sets $R_M(S)$ and $R_M(N_p)$ ($p \in P_{\text{big}}(N)$) are **pairwise disjoint**.

*Proof.* Every element $x \in \{1, \dots, N\}$ has at most one prime factor in $P_{\text{big}}(N)$ (to exponent $1$). Equating the multiset of prime factors $> \sqrt{N}$ on both sides of $x_1 x_2 = x_3 x_4$ ($\{x_1, x_2\} \ne \{x_3, x_4\}$) yields exactly four mutually exclusive cases: zero big primes ($S$ Sidon), two equal big primes $p, p$ ($N_p$ Sidon), one big prime $p$ on each side ($u_1 s_2 = u_2 s_1 \iff u_1/u_2 = s_1/s_2 \in R_M(S) \cap R_M(N_p)$), and two distinct big primes $p \ne q$ ($u_1 v_2 = u_2 v_1 \iff u_1/u_2 = v_1/v_2 \in R_M(N_p) \cap R_M(N_q)$). Since $u_1, u_2 \le M$, every cross-class collision ratio has reduced denominator $\le M$. $\square$

### Corollary (Free-Prime Identity)
For every prime $p \ge 2$, $F(p) = F(p - 1) + 1$.
*Proof.* Removing $p$ gives $F(p) \le F(p-1) + 1$; conversely, since $p > p/2$, $p$ divides no product $cd$ of elements in $\{1, \dots, p-1\}$, so adjoining $p$ to any optimal set for $p - 1$ gives $F(p) \ge F(p-1) + 1$. $\square$

---

## Dual-Independent Verification

Every reported value $F(1) \dots F(110)$ is certified by **three independent layers**:

1. **Engine A (`engine_a_dp.c`)**: Incremental forced-$N$ step ($N = 1 \dots 110$, $N = 2p$ locked ratio cut), ascending $U(N)$ branching order, L2-cache bitmask DP table `P2_TAIL[2^17]` for all tail primes with $m \le 7$, exact 64-bit `ALIVE` forward checking + dynamic edge-disjoint matching bound, and raw-definition witness verification on all $110$ outputs (`~4.5 min` total for $N = 1 \dots 110$).
2. **Engine B (`engine_b_unforced.c`)**: Completely independent **UNFORCED** full-space solver (NO forced-$N$ assumption, NO bitmask DP table), collision-degree-descending $U(N)$ branching order, direct recursive `p2_dfs` over big primes (with 2048-entry `m <= 6` recursion memo), 2-threaded pthreads. Independently proves **<!-- const:ENGINE_B_CEILINGS_COUNT -->11<!-- /const --> unforced upper bounds** (`64, 70, 80, 87` baseline + **<!-- const:ENGINE_B_NEW_CEILINGS_COUNT -->7<!-- /const --> new plateau ceilings** `88, 91, 96, 99, 102, 106, 110`), which via monotonicity, the Free-Prime Identity, and raw-checked witnesses **uniquely lock every single new term $F(88) \dots F(110)$**.
3. **Stdlib Gate 0 Verifier (`verify.py`, `< 2s`, zero dependencies)**: Checks all 110 explicit witnesses from the raw definition, confirms $87/87$ baseline match + $110/110$ b-file match, runs a completely unreduced pure-Python exact backtracker for $1 \le N \le \text{<!-- const:RAW_EXACT_PYTHON_MAX -->22<!-- /const -->}$, verifies the deductive lock of $F(88) \dots F(110)$ from Engine B's ceilings, and passes three direction-aware planted-fault negative controls (`--self-test`).

### Reproduction

```sh
# 1. Fast stdlib-only verification + planted-fault negative controls (~1s, Python 3.9+)
python3 verify.py
python3 verify.py --self-test

# 2. Dual-independent C compilation & replay (Engine A vs unforced Engine B)
python3 independent/crosscheck.py          # fast check: Engine A (1..64) + Engine B (64, 70) (< 2s)
python3 independent/crosscheck.py --full   # complete check: Engine A (1..110) + all 11 Engine B ceilings (~12 min)
```

## Credits & References

- P. Erdős, *On sequences of integers no one of which divides the product of two others and on some related problems*, Mitt. Forsch.-Inst. Math. Mech. Univ. Tomsk **2** (1938), 74–82.
- T. F. Bloom, [Erdős Problem #425](https://www.erdosproblems.com/425); OEIS [`A400464`](https://oeis.org/A400464) (S. Manyama, $N \le 64$).
- `thpvz1437`, [`erdos-425-distinct-products`](https://github.com/thpvz1437/erdos-425-distinct-products) ($N \le 87$, Dec 2026); EPAD working report [`/report/425`](https://erdosproblemaday.com/report/425).
- Higher-$r$ submissions on EPAD #425: `jartox11` ($F_3$, Dec 2026) and `Bitmatico` ($F_4$, Dec 2026).
