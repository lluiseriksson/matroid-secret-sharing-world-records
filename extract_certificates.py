import json, math, os, time
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack
from matroid_lib import STRUCTS, get_aut_group

OUT_DIR = "/srv/work/pc-main/scout-c73/matroid-ss-world-records/certificates"
os.makedirs(OUT_DIR, exist_ok=True)

def build_base(name):
    mq_strs, standing_rec = STRUCTS[name]
    g8, mq_masks = get_aut_group(mq_strs)
    g8 = sorted(g8)
    base_orb = [-1] * 256
    base_reps = []
    n_bo = 0
    for m in range(1, 256):
        if base_orb[m] != -1: continue
        oid = n_bo; n_bo += 1; base_reps.append(m)
        for g in g8:
            m2 = 0; x = m
            while x:
                lb = x & -x; m2 |= (1 << g[lb.bit_length()-1]); x ^= lb
            base_orb[m2] = oid
    return mq_strs, standing_rec, g8, mq_masks, base_orb, base_reps, n_bo

def build_block_min_typed(g8, base_orb, steps, extra_perms=None):
    n_vars = 8 + sum(len(s[0]) for s in steps)
    valid_perms = []
    for g in g8:
        ext = list(g) + [0] * (n_vars - 8)
        ok = True; cur = 8
        for src_blocks, cond_vars in steps:
            nb = len(src_blocks)
            if set(g[v] for v in cond_vars) != set(cond_vars): ok = False; break
            img = []
            for sb in src_blocks:
                im = 0; x = sb
                while x:
                    lb = x & -x; im |= (1 << g[lb.bit_length()-1]); x ^= lb
                img.append(im)
            perm_sb = []
            for im in img:
                if im in src_blocks: perm_sb.append(src_blocks.index(im))
                else: ok = False; break
            if not ok: break
            for k in range(nb): ext[cur + k] = cur + perm_sb[k]
            cur += nb
        if ok: valid_perms.append(tuple(ext))
    if extra_perms:
        for ep in extra_perms: valid_perms.append(tuple(ep))
    group = {tuple(range(n_vars))}; q = [tuple(range(n_vars))]
    while q:
        g = q.pop()
        for p in valid_perms:
            ng = tuple(p[g[i]] for i in range(n_vars))
            if ng not in group: group.add(ng); q.append(ng)
    group = sorted(group)
    N = 1 << n_vars
    orb = [-1] * N; reps = []; n_orb = 0
    for m in range(1, N):
        if orb[m] != -1: continue
        oid = n_orb; n_orb += 1; reps.append(m)
        for g in group:
            m2 = 0; x = m
            while x:
                lb = x & -x; m2 |= (1 << g[lb.bit_length() - 1]); x ^= lb
            orb[m2] = oid
    def mk_eq(terms):
        d = {}
        for mask, coeff in terms:
            if mask == 0: continue
            o = orb[mask]; d[o] = d.get(o, 0) + coeff
        return tuple(sorted((k, v) for k, v in d.items() if v != 0))
    ub_list = []; ub_seen = set(); all_m = N - 1
    for i in range(n_vars):
        o1, o2 = orb[all_m ^ (1<<i)], orb[all_m]
        if o1 != o2:
            items = tuple(sorted([(o1, 1), (o2, -1)]))
            if items not in ub_seen:
                ub_seen.add(items)
                ub_list.append((items, {"kind": "mono", "i": i, "m1": all_m ^ (1<<i), "m2": all_m}))
    for i in range(n_vars):
        bi = 1 << i
        for j in range(i + 1, n_vars):
            bj = 1 << j; bij = bi | bj; rem = all_m ^ bij; A = rem
            while True:
                oa, oai, oaj, oaij = orb[A], orb[A|bi], orb[A|bj], orb[A|bij]
                d = {}
                if oa != -1: d[oa] = d.get(oa, 0) + 1
                d[oaij] = d.get(oaij, 0) + 1
                d[oai] = d.get(oai, 0) - 1
                d[oaj] = d.get(oaj, 0) - 1
                items = tuple(sorted((k, v) for k, v in d.items() if v != 0))
                if items and items not in ub_seen:
                    ub_seen.add(items)
                    ub_list.append((items, {"kind": "submod", "i": i, "j": j, "A": A}))
                if A == 0: break
                A = (A - 1) & rem
    eq_list = []; eq_seen = set(); cur = 8
    for sidx, (src_blocks, cond_vars) in enumerate(steps):
        nb = len(src_blocks); new_vars = list(range(cur, cur + nb)); nc = len(cond_vars)
        for sc in range(1 << nc):
            bm = sum((1 << cond_vars[k]) for k in range(nc) if (sc >> k) & 1)
            for s1 in range(1, 1 << nb):
                m1 = bm; m2 = bm
                for k in range(nb):
                    if (s1 >> k) & 1: m1 |= (1 << new_vars[k]); m2 |= src_blocks[k]
                items = mk_eq([(m1, 1), (m2, -1)])
                if items and items not in eq_seen:
                    eq_seen.add(items)
                    eq_list.append((items, {"kind": "copy_marg", "step": sidx, "s_mask": s1, "w_mask": bm, "m1": m1, "m2": m2}))
        prev_all = (1 << cur) - 1; new_all = sum(1 << v for v in new_vars); cond_all = sum(1 << v for v in cond_vars)
        ci = mk_eq([(prev_all | new_all, 1), (cond_all, 1), (prev_all, -1), (new_all | cond_all, -1)])
        if ci and ci not in eq_seen:
            eq_seen.add(ci)
            eq_list.append((ci, {"kind": "copy_ci", "step": sidx, "prev": prev_all, "new": new_all, "cond": cond_all}))
        cur += nb
    coup_list = []; coup_seen = set()
    for m in range(1, 256):
        pair = (orb[m], base_orb[m])
        if pair not in coup_seen:
            coup_seen.add(pair)
            coup_list.append((pair, m))
    return {"n_orb": n_orb, "ub_list": ub_list, "eq_list": eq_list, "coup_list": coup_list,
            "group": group, "orb": orb, "reps": reps, "n_vars": n_vars, "steps": steps, "extra_perms": extra_perms}

def build_lp(name, block_specs):
    mq_strs, standing_rec, g8, mq_masks, base_orb, base_reps, n_bo = build_base(name)
    blocks = [build_block_min_typed(g8, base_orb, st, ep) for st, ep in block_specs]
    R_col = n_bo; offs = []; cur = n_bo + 1
    for blk in blocks: offs.append(cur); cur += blk["n_orb"]
    n_cols = cur
    ub_rows = []; ub_meta = []
    # Deduplicate share bounds by orbit of 1<<k
    sb_seen = set()
    for k in range(1, 8):
        ok = base_orb[1 << k]
        if ok not in sb_seen:
            sb_seen.add(ok)
            ub_rows.append(((ok, 1), (R_col, -1)))
            ub_meta.append({"blk": -1, "kind": "share_bound", "party": k})
    eq_rows = [((base_orb[1], 1),)]
    eq_meta = [{"blk": -1, "kind": "norm"}]
    eq_rhs = [1.0]
    eq_seen = set()
    o0 = base_orb[1]
    for m7 in range(1, 128):
        mv = m7 << 1; mv0 = mv | 1; ov, ov0 = base_orb[mv], base_orb[mv0]
        is_q = any((mv & qm) == qm for qm in mq_masks)
        d = {ov0: 1, ov: -1} if ov0 != ov else {}
        if not is_q: d[o0] = d.get(o0, 0) - 1
        items = tuple(sorted((k, v) for k, v in d.items() if v != 0))
        if items and items not in eq_seen:
            eq_seen.add(items)
            eq_rows.append(items); eq_rhs.append(0.0)
            eq_meta.append({"blk": -1, "kind": "auth" if is_q else "unauth", "V": mv})
    for bidx, (blk, off) in enumerate(zip(blocks, offs)):
        for items, meta in blk["ub_list"]:
            ub_rows.append(tuple((off + c, v) for c, v in items))
            m2 = dict(meta); m2["blk"] = bidx; ub_meta.append(m2)
        for items, meta in blk["eq_list"]:
            eq_rows.append(tuple((off + c, v) for c, v in items)); eq_rhs.append(0.0)
            m2 = dict(meta); m2["blk"] = bidx; eq_meta.append(m2)
        for (lo, bo), m8 in blk["coup_list"]:
            eq_rows.append(((off + lo, 1), (bo, -1))); eq_rhs.append(0.0)
            eq_meta.append({"blk": bidx, "kind": "couple", "m8": m8})
    ru, cu, du = [], [], []
    for r, items in enumerate(ub_rows):
        for col, val in items: ru.append(r); cu.append(col); du.append(val)
    A_ub = coo_matrix((du, (ru, cu)), shape=(len(ub_rows), n_cols)).tocsr()
    re_, ce, de = [], [], []
    for r, items in enumerate(eq_rows):
        for col, val in items: re_.append(r); ce.append(col); de.append(val)
    A_eq = coo_matrix((de, (re_, ce)), shape=(len(eq_rows), n_cols)).tocsr()
    return {
        "name": name, "mq_strs": mq_strs, "standing_rec": standing_rec,
        "g8": g8, "mq_masks": mq_masks, "base_orb": base_orb, "base_reps": base_reps,
        "n_bo": n_bo, "R_col": R_col, "offs": offs, "n_cols": n_cols, "blocks": blocks,
        "ub_rows": ub_rows, "ub_meta": ub_meta, "eq_rows": eq_rows, "eq_meta": eq_meta,
        "eq_rhs": eq_rhs, "A_ub": A_ub, "A_eq": A_eq
    }

def lcm_list(vals):
    L = 1
    for v in vals:
        L = math.lcm(L, v)
    return L

def exact_dual_via_sparsify_and_flint(lp, target_num, target_den):
    import flint
    t0 = time.time()
    n_cols = lp["n_cols"]; R_col = lp["R_col"]; o0 = lp["base_orb"][1]
    c = np.zeros(n_cols); c[R_col] = 1.0
    res = linprog(c, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                  A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                  bounds=[(0.0, None)]*n_cols, method="highs-ipm")
    assert res.status == 0
    target_val = target_num / target_den
    assert abs(res.fun - target_val) < 1e-8, f"got {res.fun} vs {target_val}"
    w_init = -res.ineqlin.marginals
    u_init = res.eqlin.marginals
    # Check active duals
    ub_act_idx = [i for i in range(len(lp["ub_rows"])) if w_init[i] > 1e-9]
    # Also keep ALL share_bound rows just in case
    for i in range(len(lp["ub_rows"])):
        if lp["ub_meta"][i]["kind"] == "share_bound" and i not in ub_act_idx:
            ub_act_idx.append(i)
    ub_act_idx = sorted(set(ub_act_idx))
    eq_act_idx = list(range(1, len(lp["eq_rows"])))  # keep all eqs (only 376..856!) for max sparsification freedom!

    # Solve Dual L1-Sparsification LP using highs-ds (simplex -> sparse rational vertex!):
    # Variables: w (len nu, >=0), u_pos (len ne, >=0), u_neg (len ne, >=0), s (len n_cols, >=0)
    # Constraints: A_ub_act^T w - A_eq_act^T (u_pos - u_neg) - s = rhs_dual
    # where rhs_dual = -c + (target_num/target_den)*e_{o0}
    # Wait: check sign! c + A_ub^T w - A_eq^T u - s = 0
    #   => A_ub^T w - A_eq_{>=1}^T u_{>=1} - s = -c + (N/D)*e_{o0} !!
    nu = len(ub_act_idx); ne = len(eq_act_idx)
    n_dvars = nu + 2 * ne + n_cols
    rows_d, cols_d, data_d = [], [], []
    for k, ri in enumerate(ub_act_idx):
        for col, val in lp["ub_rows"][ri]:
            rows_d.append(col); cols_d.append(k); data_d.append(float(val))
    for k, rj in enumerate(eq_act_idx):
        for col, val in lp["eq_rows"][rj]:
            rows_d.append(col); cols_d.append(nu + k); data_d.append(-float(val))
            rows_d.append(col); cols_d.append(nu + ne + k); data_d.append(float(val))
    for col in range(n_cols):
        rows_d.append(col); cols_d.append(nu + 2*ne + col); data_d.append(-1.0)
    A_d = coo_matrix((data_d, (rows_d, cols_d)), shape=(n_cols, n_dvars)).tocsr()
    b_d = np.zeros(n_cols)
    b_d[R_col] = -1.0
    b_d[o0] = target_num / target_den
    c_d = np.zeros(n_dvars)
    c_d[:nu] = 1.0
    c_d[nu:nu+2*ne] = 0.05
    c_d[nu+2*ne:] = 0.01
    res_d = linprog(c_d, A_eq=A_d, b_eq=b_d, bounds=[(0.0, None)]*n_dvars, method="highs-ds")
    assert res_d.status == 0, f"Dual L1 LP failed: {res_d.message}"
    xd = res_d.x
    w_sp = xd[:nu]
    u_sp = xd[nu:nu+ne] - xd[nu+ne:nu+2*ne]
    s_sp = xd[nu+2*ne:]
    nz_w = [k for k in range(nu) if w_sp[k] > 1e-10]
    nz_u = [k for k in range(ne) if abs(u_sp[k]) > 1e-10]
    nz_s = [k for k in range(n_cols) if s_sp[k] > 1e-10]
    print(f"  [{lp['name']}] Sparsified dual ({time.time()-t0:.2f}s): nz_w={len(nz_w)} (was {nu}), nz_u={len(nz_u)}/{ne}, nz_s={len(nz_s)}", flush=True)

    # First try direct rational reconstruction with limit_denominator(10^6)
    def try_direct_rat(max_den):
        W_f = {ub_act_idx[k]: Fraction(float(w_sp[k])).limit_denominator(max_den) for k in nz_w}
        U_f = {eq_act_idx[k]: Fraction(float(u_sp[k])).limit_denominator(max_den) for k in nz_u}
        S_f = {k: Fraction(float(s_sp[k])).limit_denominator(max_den) for k in nz_s}
        # Check exact residual
        res_col = [Fraction(0)] * n_cols
        res_col[R_col] += Fraction(1)
        res_col[o0] -= Fraction(target_num, target_den)
        for ri, fv in W_f.items():
            for col, val in lp["ub_rows"][ri]: res_col[col] += fv * val
        for rj, fv in U_f.items():
            for col, val in lp["eq_rows"][rj]: res_col[col] -= fv * val
        for col, fv in S_f.items():
            res_col[col] -= fv
        bad = [c for c in range(n_cols) if res_col[c] != 0]
        return bad, W_f, U_f, S_f

    bad, W_f, U_f, S_f = try_direct_rat(1000000)
    if len(bad) == 0:
        print(f"  [{lp['name']}] Direct rational reconstruction EXACT (0 bad cols)!", flush=True)
    else:
        print(f"  [{lp['name']}] Direct rational had {len(bad)} non-zero residual cols; solving EXACT rational system via FLINT...", flush=True)
        # Solve A_sub * y = b_exact over Q using FLINT fmpq_mat!
        # Keep only active rows (non-zero rows of A_sub)
        nv = len(nz_w) + len(nz_u) + len(nz_s)
        # Build sparse dict per row
        active_rows = set()
        col_entries = []
        for k in nz_w:
            ri = ub_act_idx[k]
            ent = lp["ub_rows"][ri]
            col_entries.append(ent)
            for r, _ in ent: active_rows.add(r)
        for k in nz_u:
            rj = eq_act_idx[k]
            ent = [(r, -v) for r, v in lp["eq_rows"][rj]]
            col_entries.append(ent)
            for r, _ in ent: active_rows.add(r)
        for col in nz_s:
            col_entries.append([(col, -1)])
            active_rows.add(col)
        active_rows.add(R_col); active_rows.add(o0)
        row_list = sorted(active_rows)
        row_pos = {r: idx for idx, r in enumerate(row_list)}
        nr = len(row_list)
        print(f"    FLINT exact solve: {nr} eqs x {nv} vars...", flush=True)
        # Build integer matrix M (nr x nv) and rational rhs (nr x 1) scaled by target_den
        t_f = time.time()
        M = flint.fmpq_mat(nr, nv)
        for j, ent in enumerate(col_entries):
            for r, v in ent:
                M[row_pos[r], j] = v
        rhs = flint.fmpq_mat(nr, 1)
        rhs[row_pos[R_col], 0] = flint.fmpq(-1)
        rhs[row_pos[o0], 0] = flint.fmpq(target_num, target_den)
        # If nr >= nv and full column rank, solve M^T M or use rref on [M | rhs]!
        aug = flint.fmpq_mat(nr, nv + 1)
        for j, ent in enumerate(col_entries):
            for r, v in ent:
                aug[row_pos[r], j] = v
        aug[row_pos[R_col], nv] = flint.fmpq(-1)
        aug[row_pos[o0], nv] = flint.fmpq(target_num, target_den)
        rref_m, rank = aug.rref()
        print(f"    FLINT rref done in {time.time()-t_f:.2f}s (rank={rank}, nr={nr}, nv={nv})", flush=True)
        # Extract particular solution (setting any free vars to 0)
        piv_cols = []
        y_sol = [Fraction(0)] * nv
        for r in range(rank):
            # find first nonzero col
            p = -1
            for j in range(nv + 1):
                if rref_m[r, j] != 0:
                    p = j; break
            assert p < nv, f"Inconsistent system at row {r}!"
            piv_cols.append((r, p))
        piv_set = {p for _, p in piv_cols}
        # Back-substitute (in rref, each pivot row only has 1 at p and 0 at other pivots; free vars = 0!)
        for r, p in piv_cols:
            qval = rref_m[r, nv]
            y_sol[p] = Fraction(int(qval.p), int(qval.q))
        W_f = {}; U_f = {}; S_f = {}
        idx = 0
        for k in nz_w:
            if y_sol[idx] != 0: W_f[ub_act_idx[k]] = y_sol[idx]
            idx += 1
        for k in nz_u:
            if y_sol[idx] != 0: U_f[eq_act_idx[k]] = y_sol[idx]
            idx += 1
        for col in nz_s:
            if y_sol[idx] != 0: S_f[col] = y_sol[idx]
            idx += 1
        assert all(v > 0 for v in W_f.values()), f"Negative W in FLINT solution! min={min(W_f.values())}"
        assert all(v > 0 for v in S_f.values()), f"Negative S in FLINT solution! min={min(S_f.values())}"

    # Clear denominators to PURE POSITIVE INTEGERS!
    all_denoms = [target_den] + [f.denominator for f in W_f.values()] + [f.denominator for f in U_f.values()] + [f.denominator for f in S_f.values()]
    L = lcm_list(all_denoms)
    D_int = L
    N_int = (L // target_den) * target_num
    W_int = {ri: int(fv * L) for ri, fv in W_f.items() if fv != 0}
    U_int = {rj: int(fv * L) for rj, fv in U_f.items() if fv != 0}
    S_int = {col: int(fv * L) for col, fv in S_f.items() if fv != 0}
    # Divide out global gcd!
    g_all = math.gcd(D_int, N_int)
    for v in W_int.values(): g_all = math.gcd(g_all, abs(v))
    for v in U_int.values(): g_all = math.gcd(g_all, abs(v))
    for v in S_int.values(): g_all = math.gcd(g_all, abs(v))
    D_int //= g_all; N_int //= g_all
    W_int = {k: v // g_all for k, v in W_int.items()}
    U_int = {k: v // g_all for k, v in U_int.items()}
    S_int = {k: v // g_all for k, v in S_int.items()}

    # STRICT EXACT INTEGER VERIFICATION!
    assert D_int > 0 and N_int > 0
    assert N_int * target_den == D_int * target_num
    assert all(v > 0 for v in W_int.values())
    assert all(v > 0 for v in S_int.values())
    acc = [0] * n_cols
    for ri, wv in W_int.items():
        for col, val in lp["ub_rows"][ri]:
            acc[col] += wv * (-val)
    for rj, uv in U_int.items():
        for col, val in lp["eq_rows"][rj]:
            acc[col] += uv * val
    for col, sv in S_int.items():
        acc[col] += sv
    assert acc[R_col] == D_int, f"R_col mismatch: {acc[R_col]} vs {D_int}"
    assert acc[o0] == -N_int, f"o0 mismatch: {acc[o0]} vs {-N_int}"
    for col in range(n_cols):
        if col != R_col and col != o0:
            assert acc[col] == 0, f"Col {col} mismatch: {acc[col]}"

    scale_k = D_int // target_den
    max_W = max(W_int.values())
    max_U = max(abs(v) for v in U_int.values())
    print(f"  [{lp['name']}] *** EXACT INT DUAL VERIFIED! *** {N_int}/{D_int} = {target_num}/{target_den} (scale={scale_k}) | |W|={len(W_int)} |U|={len(U_int)} |S|={len(S_int)} | max|W|={max_W} max|U|={max_U}", flush=True)
    return {
        "target_num": target_num, "target_den": target_den,
        "D": D_int, "N": N_int, "scale": scale_k,
        "W": [{"row": ri, "weight": W_int[ri], "meta": lp["ub_meta"][ri]} for ri in sorted(W_int)],
        "U": [{"row": rj, "weight": U_int[rj], "meta": lp["eq_meta"][rj]} for rj in sorted(U_int)],
        "S": [{"col": col, "weight": S_int[col]} for col in sorted(S_int)],
    }

def extract_primal_exact(name, block_spec, label, exp_num, exp_den):
    import flint
    lp = build_lp(name, [block_spec])
    n_cols = lp["n_cols"]; R_col = lp["R_col"]
    c = np.zeros(n_cols); c[R_col] = 1.0
    # Use highs-ds (simplex!) so primal solution is an EXACT rational vertex!
    res = linprog(c, A_ub=lp["A_ub"], b_ub=np.zeros(len(lp["ub_rows"])),
                  A_eq=lp["A_eq"], b_eq=np.array(lp["eq_rhs"]),
                  bounds=[(0.0, None)]*n_cols, method="highs-ds")
    assert res.status == 0
    assert abs(res.fun - exp_num / exp_den) < 1e-8, f"{name} {label}: got {res.fun} vs {exp_num}/{exp_den}"
    # Try direct limit_denominator first
    x_num = res.x
    for max_den in (1000, 10000, 100000, 1000000):
        x_rat = [Fraction(float(v)).limit_denominator(max_den) for v in x_num]
        if x_rat[R_col] != Fraction(exp_num, exp_den): continue
        if any(v < 0 for v in x_rat): continue
        ok_eq = True
        for items, rhs in zip(lp["eq_rows"], lp["eq_rhs"]):
            s = sum(x_rat[col] * val for col, val in items)
            if s != int(rhs): ok_eq = False; break
        if not ok_eq: continue
        ok_ub = True
        for items in lp["ub_rows"]:
            s = sum(x_rat[col] * val for col, val in items)
            if s > 0: ok_ub = False; break
        if ok_ub:
            L = lcm_list([f.denominator for f in x_rat])
            x_int = [int(f * L) for f in x_rat]
            print(f"  [PRIMAL {name} {label}] EXACT! R={x_int[R_col]}/{L} = {exp_num}/{exp_den} (L={L}, cols={n_cols})", flush=True)
            return {"label": label, "exp_num": exp_num, "exp_den": exp_den, "denom": L, "x_int": x_int}
    # Fallback: exact vertex via tight constraints + FLINT
    raise RuntimeError(f"Direct primal rationalization failed for {name} {label}")

p12 = list(range(12)); p12[8],p12[9],p12[10],p12[11] = 10,11,8,9
SPECS = {
    "A": {
        "target": (202, 177),
        "b1": ([([1<<0,1<<3,1<<4,1<<7],[1,2,5,6])], None),
        "b2": ([([(1<<0)|(1<<3),(1<<4)|(1<<7)],[1,2,5,6]),([(1<<0)|(1<<3),(1<<4)|(1<<7)],[1,2,5,6])], [p12]),
        "solo_b1": (57, 50),
        "solo_b2": (17, 15),
    },
    "F": {
        "target": (25, 22),
        "b1": ([([1<<0,1<<2,1<<4,1<<6],[1,3,5,7])], None),
        "b2": ([([(1<<0)|(1<<4),(1<<2)|(1<<6)],[1,3,5,7]),([(1<<0)|(1<<4),(1<<2)|(1<<6)],[1,3,5,7])], [p12]),
        "solo_b1": (17, 15),
        "solo_b2": (17, 15),
    },
    "Q": {
        "target": (67, 59),
        "b1": ([([1<<0,1<<2,1<<4,1<<6],[1,3,5,7])], None),
        "b2": ([([(1<<0)|(1<<4),(1<<2)|(1<<6)],[1,3,5,7]),([(1<<0)|(1<<4),(1<<2)|(1<<6)],[1,3,5,7])], [p12]),
        "solo_b1": (26, 23),
        "solo_b2": (17, 15),
    },
}

if __name__ == '__main__':
    for nm in ("A", "F", "Q"):
        sp = SPECS[nm]
        print(f"\n================ {nm} (target {sp['target'][0]}/{sp['target'][1]}) ================", flush=True)
        lp = build_lp(nm, [sp["b1"], sp["b2"]])
        dual_cert = exact_dual_via_sparsify_and_flint(lp, sp["target"][0], sp["target"][1])
        p1 = extract_primal_exact(nm, sp["b1"], "B1_solo", sp["solo_b1"][0], sp["solo_b1"][1])
        p2 = extract_primal_exact(nm, sp["b2"], "B2_solo", sp["solo_b2"][0], sp["solo_b2"][1])
        out = {
            "port": nm,
            "min_authorized": lp["mq_strs"],
            "standing_record": [lp["standing_rec"].numerator, lp["standing_rec"].denominator],
            "blocks": [
                {"name": "B1", "steps": sp["b1"][0], "extra_perms": sp["b1"][1], "n_orb": lp["blocks"][0]["n_orb"], "group_size": len(lp["blocks"][0]["group"])},
                {"name": "B2", "steps": sp["b2"][0], "extra_perms": sp["b2"][1], "n_orb": lp["blocks"][1]["n_orb"], "group_size": len(lp["blocks"][1]["group"])},
            ],
            "n_base_orb": lp["n_bo"],
            "g8_size": len(lp["g8"]),
            "R_col": lp["R_col"],
            "offs": lp["offs"],
            "n_cols": lp["n_cols"],
            "dual": dual_cert,
            "primal_solo_B1": p1,
            "primal_solo_B2": p2,
        }
        path = os.path.join(OUT_DIR, f"cert_{nm}.json")
        with open(path, "w") as f:
            json.dump(out, f, separators=(",", ":"))
        print(f"  Saved {path} ({os.path.getsize(path)//1024} KB)", flush=True)
