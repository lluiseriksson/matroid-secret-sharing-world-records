#!/usr/bin/env python3
"""
Extract the 9 remaining exact integer certificates so that ALL 9 LP optima in
Theorem 2 (coupled B1∩B2, solo B1, solo B2 across A, F, Q) have MATCHING exact
integer primal AND exact integer dual certificates (exact strong duality gap = 0).
"""
import json, math, os, time
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from extract_certificates import build_lp, exact_dual_via_sparsify_and_flint, lcm_list, OUT_DIR, SPECS

def extract_primal_exact_ipm_any(lp, label, exp_num, exp_den):
    import flint
    t0 = time.time()
    n_cols = lp["n_cols"]; R_col = lp["R_col"]; o0 = lp["base_orb"][1]
    c = np.zeros(n_cols); c[R_col] = 1.0
    res = linprog(c, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                  A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                  bounds=[(0.0, None)]*n_cols, method="highs-ipm")
    assert res.status == 0
    assert abs(res.fun - exp_num / exp_den) < 1e-8, f"{lp['name']} {label}: {res.fun} vs {exp_num}/{exp_den}"
    x_num = res.x
    for max_den in (1000, 10000, 100000, 1000000, 10000000):
        x_rat = [Fraction(float(v)).limit_denominator(max_den) for v in x_num]
        if x_rat[R_col] != Fraction(exp_num, exp_den): continue
        if x_rat[o0] != 1: continue
        if any(v < 0 for v in x_rat): continue
        ok_eq = True
        for items, rhs in zip(lp["eq_rows"], lp["eq_rhs"]):
            if sum(x_rat[col] * val for col, val in items) != int(rhs):
                ok_eq = False; break
        if not ok_eq: continue
        ok_ub = True
        for items in lp["ub_rows"]:
            if sum(x_rat[col] * val for col, val in items) > 0:
                ok_ub = False; break
        if ok_ub:
            L = lcm_list([f.denominator for f in x_rat])
            x_int = [int(f * L) for f in x_rat]
            print(f"  [PRIMAL {lp['name']} {label}] ({time.time()-t0:.2f}s) EXACT! R={x_int[R_col]}/{L} = {exp_num}/{exp_den} (L={L}, cols={n_cols})", flush=True)
            return {"label": label, "exp_num": exp_num, "exp_den": exp_den, "denom": L, "x_int": x_int}
    # If direct limit_denominator missed due to small interior face, add small L1 tie-breaker on x!
    print(f"  [PRIMAL {lp['name']} {label}] Direct denom missed; running simplex vertex polish...", flush=True)
    # Fix R = exp_num / exp_den and minimize sum(x) with highs-ds on tight constraints or highs-ipm
    c2 = np.ones(n_cols) * 1e-3; c2[R_col] = 100.0
    res2 = linprog(c2, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                   A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                   bounds=[(0.0, None)]*n_cols, method="highs-ipm")
    assert res2.status == 0 and abs(res2.x[R_col] - exp_num / exp_den) < 1e-8
    x_num = res2.x
    for max_den in (1000, 10000, 100000, 1000000, 10000000):
        x_rat = [Fraction(float(v)).limit_denominator(max_den) for v in x_num]
        if x_rat[R_col] != Fraction(exp_num, exp_den): continue
        if x_rat[o0] != 1: continue
        if any(v < 0 for v in x_rat): continue
        ok_eq = all(sum(x_rat[col] * val for col, val in items) == int(rhs) for items, rhs in zip(lp["eq_rows"], lp["eq_rhs"]))
        if not ok_eq: continue
        ok_ub = all(sum(x_rat[col] * val for col, val in items) <= 0 for items in lp["ub_rows"])
        if ok_ub:
            L = lcm_list([f.denominator for f in x_rat])
            x_int = [int(f * L) for f in x_rat]
            print(f"  [PRIMAL {lp['name']} {label}] ({time.time()-t0:.2f}s) EXACT after polish! R={x_int[R_col]}/{L} = {exp_num}/{exp_den} (L={L})", flush=True)
            return {"label": label, "exp_num": exp_num, "exp_den": exp_den, "denom": L, "x_int": x_int}
    raise RuntimeError(f"Could not rationalize primal for {lp['name']} {label}")

for nm in ("A", "F", "Q"):
    sp = SPECS[nm]
    path = os.path.join(OUT_DIR, f"cert_{nm}.json")
    with open(path, "r") as fh:
        cert = json.load(fh)
    print(f"\n================ COMPLETING STRONG DUALITY FOR {nm} ================", flush=True)
    # 1. Exact coupled primal witness
    lp_coupled = build_lp(nm, [sp["b1"], sp["b2"]])
    p_coupled = extract_primal_exact_ipm_any(lp_coupled, "coupled_B1_B2", sp["target"][0], sp["target"][1])
    # 2. Exact solo B1 dual certificate
    lp_b1 = build_lp(nm, [sp["b1"]])
    d_b1 = exact_dual_via_sparsify_and_flint(lp_b1, sp["solo_b1"][0], sp["solo_b1"][1])
    # 3. Exact solo B2 dual certificate
    lp_b2 = build_lp(nm, [sp["b2"]])
    d_b2 = exact_dual_via_sparsify_and_flint(lp_b2, sp["solo_b2"][0], sp["solo_b2"][1])

    cert["primal_coupled"] = p_coupled
    cert["dual_solo_B1"] = d_b1
    cert["dual_solo_B2"] = d_b2
    # Record exact deduplicated inequality count too
    cert["n_ub_dedup"] = len(lp_coupled["ub_rows"])
    with open(path, "w") as fh:
        json.dump(cert, fh, separators=(",", ":"))
    print(f"  Updated {path} ({os.path.getsize(path)//1024} KB, n_ub_dedup={cert['n_ub_dedup']})", flush=True)
