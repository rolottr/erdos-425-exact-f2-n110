#!/usr/bin/env python3
"""Dual-independent C compilation & replay harness for Erdos #425 (Engine A vs Engine B).

Compiles BOTH independent C engines from source into a temporary directory:
  - Engine A (engine_a_dp.c): incremental forced-N, ascending U(N) order, L2-cache P2_TAIL DP.
  - Engine B (engine_b_unforced.c): UNFORCED full-space, degree-descending U(N) order,
    direct recursive p2_dfs (NO bitmask DP table), pthreads.

Default (fast local check, < 2s):
  - Engine A replays N = 1..64 and verifies 64/64 exact match with witnesses.json.
  - Engine B proves UNFORCED F(64) <= 31 and F(70) <= 33 directly from scratch.

Full mode (--full, ~12 min on 2 cores):
  - Engine A replays ALL N = 1..110 and verifies 110/110 exact match with witnesses.json.
  - Engine B proves ALL 11 UNFORCED plateau ceilings (64, 70, 80, 87, 88, 91, 96, 99, 102, 106, 110).
"""

import json
import os
import subprocess
import sys
import tempfile


def main():
    full_mode = "--full" in sys.argv[1:]
    ind_dir = os.path.dirname(os.path.abspath(__file__))
    root_dir = os.path.dirname(ind_dir)
    with open(os.path.join(root_dir, "witnesses.json")) as f:
        data = json.load(f)
    F_ref = {int(r["n"]): int(r["F"]) for r in data["rows"]}

    n_lim = 110 if full_mode else 64
    b_targets = (
        [(r["n"], r["k_upper"]) for r in data["engine_b_unforced_ceilings"]]
        if full_mode
        else [(64, 31), (70, 33)]
    )

    with tempfile.TemporaryDirectory() as tmp:
        bin_a = os.path.join(tmp, "engine_a_dp")
        bin_b = os.path.join(tmp, "engine_b_unforced")
        out_json = os.path.join(tmp, "replay_a.json")

        subprocess.run(
            ["cc", "-O3", "-Wall", "-Wextra", os.path.join(root_dir, "engine_a_dp.c"), "-o", bin_a],
            check=True,
        )
        subprocess.run(
            ["cc", "-O3", "-pthread", "-Wall", "-Wextra", os.path.join(root_dir, "engine_b_unforced.c"), "-o", bin_b],
            check=True,
        )

        # 1. Replay Engine A
        subprocess.run([bin_a, str(n_lim), out_json], check=True, stdout=subprocess.DEVNULL)
        with open(out_json) as f:
            rep = json.load(f)
        assert len(rep["rows"]) == n_lim
        for r in rep["rows"]:
            n, fv = int(r["n"]), int(r["F"])
            assert fv == F_ref[n], f"Engine A mismatch at N={n}: {fv} != {F_ref[n]}"
        print(f"ENGINE_A REPLAY PASS: N=1..{n_lim} 0-diff exact match (F({n_lim})={F_ref[n_lim]})")

        # 2. Replay Engine B (unforced upper bounds)
        for n, k_ub in b_targets:
            res = subprocess.run([bin_b, str(n), str(k_ub), "2"], capture_output=True, text=True, check=True)
            assert f"UNFORCED_UPPER_PROVED F(N)<={k_ub}" in res.stdout, res.stdout
            print(f"ENGINE_B REPLAY PASS: {res.stdout.strip()}")

    print("DUAL_CROSSCHECK_PASS")


if __name__ == "__main__":
    main()
