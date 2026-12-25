#!/usr/bin/env python3
"""Stdlib-only exact Gate 0 verifier for Erdos Problem #425 (F_2(N) for N = 1..110, OEIS A400464).

Zero external dependencies; Python 3.9+ compatible; 100% exact integer arithmetic.

Checks performed:
  1. Raw-definition verification of ALL 110 explicit optimal witnesses A_1..A_110:
     A_N subseteq {1..N}, strictly increasing, |A_N| = F(N), and all C(|A_N|, 2)
     pairwise products a*b (a < b) are pairwise distinct.
  2. Exact 87/87 match against pinned baseline (OEIS A400464 1..64 + thpvz1437 65..87)
     and 110/110 match against b400464_110.txt.
  3. Unreduced raw-definition exact backtracking in pure Python for N = 1..22
     (using NO smooth-core / big-prime theorem) verifying F(1..22) from scratch.
  4. Exact deductive proof check locking EVERY term F(88)..F(110) solely from:
     - Raw-verified explicit witnesses (lower bounds),
     - The elementary prime lemma F(p) = F(p-1) + 1 (verified for all primes p <= 110),
     - Monotonicity F(n-1) <= F(n),
     - Engine B's 7 independent UNFORCED plateau ceilings (88, 91, 96, 99, 102, 106, 110).
  5. Single-source-of-truth constants.json validation.
  6. Direction-aware --self-test and --self-test-violation (exit 10 + VIOLATION:).
"""

import json
import os
import sys

VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    pass


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def verify_raw_witness(n: int, w: list, expected_len: int) -> None:
    if len(w) != expected_len:
        raise VerificationViolation(f"N={n}: witness len {len(w)} != F(N)={expected_len}")
    prev = 0
    for x in w:
        if not isinstance(x, int) or x < 1 or x > n:
            raise VerificationViolation(f"N={n}: invalid element {x} outside 1..{n}")
        if x <= prev:
            raise VerificationViolation(f"N={n}: witness not strictly increasing at {x}")
        prev = x
    seen = set()
    m = len(w)
    for i in range(m):
        ai = w[i]
        for j in range(i + 1, m):
            prod = ai * w[j]
            if prod in seen:
                raise VerificationViolation(f"N={n}: duplicate product {prod} = {ai}*{w[j]}")
            seen.add(prod)


def raw_exact_F(n: int) -> int:
    """Completely unreduced exact branch-and-bound from raw definition (no decomposition)."""
    best = [0]
    chosen = []
    used_prods = set()

    def dfs(x: int):
        if len(chosen) > best[0]:
            best[0] = len(chosen)
        if x > n:
            return
        if len(chosen) + (n - x + 1) <= best[0]:
            return
        # Try including x
        new_p = []
        ok = True
        for c in chosen:
            p = c * x
            if p in used_prods:
                ok = False
                break
            new_p.append(p)
        if ok:
            for p in new_p:
                used_prods.add(p)
            chosen.append(x)
            dfs(x + 1)
            chosen.pop()
            for p in new_p:
                used_prods.remove(p)
        # Try excluding x
        dfs(x + 1)

    dfs(1)
    return best[0]


def verify_engine_b_deductive_lock(F_map: dict, ceilings: list, n_start: int, n_end: int) -> None:
    """Verify that Engine B's unforced upper bounds + raw lower witnesses + monotonicity +
    free-prime lemma F(p) = F(p-1) + 1 uniquely deduce F(N) for EVERY N in [n_start, n_end].
    """
    # Lower bounds come solely from already-verified explicit witnesses: lo[n] = F_map[n]
    lo = {n: F_map[n] for n in range(1, n_end + 1)}
    # Upper bounds start unconstrained except at Engine B's unforced ceiling checkpoints
    hi = {n: n for n in range(1, n_end + 1)}
    for rec in ceilings:
        cn = int(rec["n"])
        ck = int(rec["k_upper"])
        if ck < hi[cn]:
            hi[cn] = ck

    # Propagate exact inequalities until fixed point:
    #   (a) Monotonicity: F(n) <= F(n+1) => hi[n] <= hi[n+1], lo[n+1] >= lo[n]
    #   (b) Free-prime identity (for prime p >= 2): F(p) = F(p-1) + 1
    #       => hi[p-1] <= hi[p] - 1, hi[p] <= hi[p-1] + 1, lo[p] >= lo[p-1] + 1
    changed = True
    while changed:
        changed = False
        for n in range(n_end - 1, 0, -1):
            if hi[n] > hi[n + 1]:
                hi[n] = hi[n + 1]
                changed = True
        for p in range(2, n_end + 1):
            if is_prime(p):
                if hi[p - 1] > hi[p] - 1:
                    hi[p - 1] = hi[p] - 1
                    changed = True
                if hi[p] > hi[p - 1] + 1:
                    hi[p] = hi[p - 1] + 1
                    changed = True
                if lo[p] < lo[p - 1] + 1:
                    lo[p] = lo[p - 1] + 1
                    changed = True

    for n in range(n_start, n_end + 1):
        if lo[n] > hi[n]:
            raise VerificationViolation(f"Contradictory bounds at N={n}: lo={lo[n]} > hi={hi[n]}")
        if lo[n] != hi[n] or lo[n] != F_map[n]:
            raise VerificationViolation(
                f"Engine B ceilings fail to uniquely lock F({n}): lo={lo[n]} hi={hi[n]} claimed={F_map[n]}"
            )


def verify_all(data: dict, constants: dict, bfile_lines: list) -> dict:
    rows = data["rows"]
    n_max = int(data["n_max"])
    if len(rows) != n_max or n_max != 110:
        raise VerificationViolation(f"Expected 110 rows, got len={len(rows)} n_max={n_max}")

    F_map = {}
    for idx, row in enumerate(rows):
        n = int(row["n"])
        fv = int(row["F"])
        if n != idx + 1:
            raise VerificationViolation(f"Row index mismatch: expected {idx+1}, got {n}")
        verify_raw_witness(n, row["witness"], fv)
        F_map[n] = fv

    # Check monotonicity & free-prime jump F(p) = F(p-1) + 1 for all N = 2..110
    for n in range(2, n_max + 1):
        diff = F_map[n] - F_map[n - 1]
        if diff not in (0, 1):
            raise VerificationViolation(f"Non-monotone jump at N={n}: F({n-1})={F_map[n-1]}, F({n})={F_map[n]}")
        if is_prime(n) and diff != 1:
            raise VerificationViolation(f"Free prime N={n} did not increment F by 1")

    # Check 87/87 baseline prefix (OEIS A400464 1..64 + thpvz1437 65..87)
    base87 = data["baseline_prefix_1_87"]
    if len(base87) != 87:
        raise VerificationViolation("baseline_prefix_1_87 must have length 87")
    for n in range(1, 88):
        if F_map[n] != int(base87[n - 1]):
            raise VerificationViolation(f"Baseline mismatch at N={n}: {F_map[n]} != {base87[n-1]}")

    # Check b400464_110.txt 110/110 exact match
    if len(bfile_lines) != 110:
        raise VerificationViolation(f"b400464_110.txt has {len(bfile_lines)} lines != 110")
    for idx, line in enumerate(bfile_lines):
        parts = line.strip().split()
        if len(parts) != 2 or int(parts[0]) != idx + 1 or int(parts[1]) != F_map[idx + 1]:
            raise VerificationViolation(f"b400464_110.txt mismatch at line {idx+1}: {line!r}")

    # Check unreduced raw-definition exact F(N) for N = 1..22
    raw_max = int(constants["RAW_EXACT_PYTHON_MAX"])
    for n in range(1, raw_max + 1):
        exact = raw_exact_F(n)
        if exact != F_map[n]:
            raise VerificationViolation(f"Raw exact F({n})={exact} != claimed {F_map[n]}")

    # Check Engine B deductive lock across ALL 23 new terms N = 88..110 (plus N = 87)
    verify_engine_b_deductive_lock(F_map, data["engine_b_unforced_ceilings"], 87, 110)

    # Check constants.json bindings
    c = constants
    pi_100 = sum(1 for x in range(2, 101) if is_prime(x))
    pi_110 = sum(1 for x in range(2, 111) if is_prime(x))
    expected_consts = {
        "PRIOR_RECORD_MAX": 87,
        "PRIOR_RECORD_F87": F_map[87],
        "NEW_RECORD_MAX": 110,
        "NEW_TERMS_COUNT": 23,
        "F_88": F_map[88],
        "F_92": F_map[92],
        "F_100": F_map[100],
        "F_108": F_map[108],
        "F_110": F_map[110],
        "EXCESS_100": F_map[100] - pi_100,
        "EXCESS_110": F_map[110] - pi_110,
        "ENGINE_B_CEILINGS_COUNT": len(data["engine_b_unforced_ceilings"]),
        "ENGINE_B_NEW_CEILINGS_COUNT": sum(1 for r in data["engine_b_unforced_ceilings"] if r["n"] >= 88),
    }
    for k, v in expected_consts.items():
        if c[k] != v:
            raise VerificationViolation(f"constants.json mismatch for {k}: {c[k]} != {v}")

    return {"F_map": F_map, "pi_100": pi_100, "pi_110": pi_110}


def load_packet(base_dir: str):
    with open(os.path.join(base_dir, "witnesses.json")) as f:
        data = json.load(f)
    with open(os.path.join(base_dir, "constants.json")) as f:
        constants = json.load(f)
    with open(os.path.join(base_dir, "b400464_110.txt")) as f:
        bfile_lines = [l for l in f if l.strip()]
    return data, constants, bfile_lines


def run_planted_violation(base_dir: str, fault_id: int = 1) -> None:
    data, constants, bfile_lines = load_packet(base_dir)
    if fault_id == 1:
        # Fault 1: replace witness A_100 with a colliding set (1*6 = 2*3) of size 44
        w = list(data["rows"][99]["witness"])
        # Inject 1, 2, 3, 6 into w keeping size 44
        w_set = set(w)
        for forced in (1, 2, 3, 6):
            w_set.add(forced)
        while len(w_set) > 44:
            w_set.remove(max(w_set))
        data["rows"][99]["witness"] = sorted(w_set)
        verify_all(data, constants, bfile_lines)
    elif fault_id == 2:
        # Fault 2: raise claimed F(110) from 49 to 50 -> contradicts Engine B ceiling F(110) <= 49
        data["rows"][109]["F"] = 50
        data["rows"][109]["witness"].append(110)
        verify_all(data, constants, bfile_lines)
    elif fault_id == 3:
        # Fault 3: drop Engine B's N=106 ceiling -> leaves F(103..106) unlocked!
        data["engine_b_unforced_ceilings"] = [
            r for r in data["engine_b_unforced_ceilings"] if r["n"] != 106
        ]
        verify_all(data, constants, bfile_lines)


def run_self_test(base_dir: str) -> None:
    for fid in (1, 2, 3):
        caught = False
        try:
            run_planted_violation(base_dir, fid)
        except VerificationViolation as exc:
            print(f"VIOLATION: planted_fault_{fid} caught -> {exc}")
            caught = True
        if not caught:
            print(f"ERROR: planted_fault_{fid} was NOT caught!", file=sys.stderr)
            sys.exit(1)
    data, constants, bfile_lines = load_packet(base_dir)
    verify_all(data, constants, bfile_lines)
    print("CONTROL_OK")


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    args = sys.argv[1:]
    if "--self-test-violation" in args:
        try:
            run_planted_violation(base_dir, 1)
        except VerificationViolation as exc:
            print(f"VIOLATION: {exc}")
            sys.exit(VIOLATION_EXIT)
        print("ERROR: planted violation did not trigger!", file=sys.stderr)
        sys.exit(1)
    if "--self-test" in args:
        run_self_test(base_dir)
        return

    try:
        data, constants, bfile_lines = load_packet(base_dir)
        res = verify_all(data, constants, bfile_lines)
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}", file=sys.stderr)
        sys.exit(VIOLATION_EXIT)

    fm = res["F_map"]
    print(f"RAW_EXACT_PYTHON PASS: N=1..{constants['RAW_EXACT_PYTHON_MAX']} 100% match")
    print("BASELINE_CHECK PASS: 87/87 match OEIS A400464 (1..64) + thpvz1437 (65..87)")
    print("WITNESSES_CHECK PASS: 110/110 explicit witnesses verified from raw definition")
    print("ENGINE_B_LOCK PASS: all 23 new terms F(88)..F(110) uniquely locked by unforced ceilings")
    print(
        f"MILESTONES: F(87)={fm[87]}, F(88)={fm[88]}, F(92)={fm[92]}, "
        f"F(100)={fm[100]} (pi(100)={res['pi_100']}, +{fm[100]-res['pi_100']}), "
        f"F(108)={fm[108]}, F(110)={fm[110]} (pi(110)={res['pi_110']}, +{fm[110]-res['pi_110']})"
    )
    print("ALL_CHECKS_PASS")


if __name__ == "__main__":
    main()
