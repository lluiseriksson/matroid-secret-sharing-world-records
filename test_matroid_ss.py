"""
Completely code-independent pytest + SymPy exact rational verification suite
for all 18 exact certificates (9 duals + 9 primals = zero-gap strong duality)
on the non-representable rank-4 8-element matroid ports A, F, Q.
"""
import itertools
import json
import os
import pytest
import sympy as sp

import verify_matroid_ss_zero_float as vz

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certificates")


def load_cert(port):
    with open(os.path.join(CERT_DIR, f"cert_{port}.json"), "r", encoding="utf-8") as fh:
        return json.load(fh)


# --- Independent group & orbit reconstruction (zero shared code with Layer 1) ---
def _indep_perm_mask(mask, p):
    res = 0
    for i in range(len(p)):
        if (mask >> i) & 1:
            res |= 1 << p[i]
    return res


def _indep_aut8(min_auth_strs):
    mq_sets = {frozenset(int(c) for c in s) for s in min_auth_strs}
    g8 = []
    for p in itertools.permutations(range(1, 8)):
        full = (0,) + p
        if all(frozenset(full[x] for x in q) in mq_sets for q in mq_sets):
            g8.append(full)
    g8.sort()
    masks = [sum(1 << int(c) for c in s) for s in min_auth_strs]
    return g8, masks


def _indep_orbits(n_vars, grp):
    orb = [-1] * (1 << n_vars)
    nxt = 0
    for m in range(1, 1 << n_vars):
        if orb[m] == -1:
            for g in grp:
                orb[_indep_perm_mask(m, g)] = nxt
            nxt += 1
    return orb, nxt


def _indep_block_group(g8, steps, extra_perms):
    nv = 8 + sum(len(s[0]) for s in steps)
    gens = []
    for g in g8:
        ext = list(g) + [0] * (nv - 8)
        ok = True
        cur = 8
        for src_blocks, cond_vars in steps:
            if set(g[v] for v in cond_vars) != set(cond_vars):
                ok = False
                break
            imgs = [_indep_perm_mask(sb, g) for sb in src_blocks]
            if any(im not in src_blocks for im in imgs):
                ok = False
                break
            for k, im in enumerate(imgs):
                ext[cur + k] = cur + src_blocks.index(im)
            cur += len(src_blocks)
        if ok:
            gens.append(tuple(ext))
    if extra_perms:
        for ep in extra_perms:
            gens.append(tuple(ep))
    grp = {tuple(range(nv))}
    stack = [tuple(range(nv))]
    while stack:
        cur_g = stack.pop()
        for gen in gens:
            nxt = tuple(gen[cur_g[i]] for i in range(nv))
            if nxt not in grp:
                grp.add(nxt)
                stack.append(nxt)
    return sorted(grp), nv


def _verify_sympy_dual(dual, exp_rat, base_orb, n_bo, mq_masks, blk_infos):
    R_col = n_bo
    o0 = base_orb[1]
    offs = []
    cur = n_bo + 1
    for bi in blk_infos:
        offs.append(cur)
        cur += bi["n_orb"]
    n_cols = cur

    D = sp.Integer(dual["D"])
    N = sp.Integer(dual["N"])
    assert sp.Rational(N, D) == exp_rat
    assert len(dual["S"]) == 0

    acc = [sp.Rational(0) for _ in range(n_cols)]
    for e in dual["W"]:
        w = sp.Rational(e["weight"], D)
        assert w > 0
        m = e["meta"]
        k = m["kind"]
        if k == "share_bound":
            acc[R_col] += w
            acc[base_orb[1 << m["party"]]] -= w
        elif k == "mono":
            bi = blk_infos[m["blk"]]
            off = offs[m["blk"]]
            all_m = (1 << bi["nv"]) - 1
            acc[off + bi["orb"][all_m]] += w
            acc[off + bi["orb"][all_m ^ (1 << m["i"])]] -= w
        elif k == "submod":
            bi = blk_infos[m["blk"]]
            off = offs[m["blk"]]
            i, j, A = m["i"], m["j"], m["A"]
            acc[off + bi["orb"][A | (1 << i)]] += w
            acc[off + bi["orb"][A | (1 << j)]] += w
            acc[off + bi["orb"][A | (1 << i) | (1 << j)]] -= w
            if A:
                acc[off + bi["orb"][A]] -= w
        else:
            pytest.fail(f"Unexpected W kind {k}")

    for e in dual["U"]:
        u = sp.Rational(e["weight"], D)
        assert u != 0
        m = e["meta"]
        k = m["kind"]
        if k == "auth":
            V = m["V"]
            assert any((V & qm) == qm for qm in mq_masks)
            acc[base_orb[V | 1]] += u
            acc[base_orb[V]] -= u
        elif k == "unauth":
            V = m["V"]
            assert not any((V & qm) == qm for qm in mq_masks)
            acc[base_orb[V | 1]] += u
            acc[base_orb[V]] -= u
            acc[o0] -= u
        elif k == "copy_marg":
            bi = blk_infos[m["blk"]]
            off = offs[m["blk"]]
            acc[off + bi["orb"][m["m1"]]] += u
            acc[off + bi["orb"][m["m2"]]] -= u
        elif k == "copy_ci":
            bi = blk_infos[m["blk"]]
            off = offs[m["blk"]]
            acc[off + bi["orb"][m["prev"] | m["new"]]] += u
            acc[off + bi["orb"][m["cond"]]] += u
            acc[off + bi["orb"][m["prev"]]] -= u
            acc[off + bi["orb"][m["new"] | m["cond"]]] -= u
        elif k == "couple":
            bi = blk_infos[m["blk"]]
            off = offs[m["blk"]]
            acc[off + bi["orb"][m["m8"]]] += u
            acc[base_orb[m["m8"]]] -= u
        else:
            pytest.fail(f"Unexpected U kind {k}")

    assert acc[R_col] == sp.Rational(1)
    assert acc[o0] == -exp_rat
    for col in range(n_cols):
        if col not in (R_col, o0):
            assert acc[col] == 0


def _verify_sympy_primal(pw, exp_rat, base_orb, n_bo, mq_masks, blk_infos):
    L = sp.Integer(pw["denom"])
    x = [sp.Rational(v, L) for v in pw["x_int"]]
    R_col = n_bo
    o0 = base_orb[1]
    assert x[o0] == 1
    assert x[R_col] == exp_rat
    assert all(v >= 0 for v in x)
    for k in range(1, 8):
        assert x[base_orb[1 << k]] <= x[R_col]
    for m7 in range(1, 128):
        mv = m7 << 1
        is_q = any((mv & qm) == qm for qm in mq_masks)
        assert x[base_orb[mv | 1]] - x[base_orb[mv]] == (0 if is_q else 1)
    cur = n_bo + 1
    for bi in blk_infos:
        orb = bi["orb"]
        for m8 in range(1, 256):
            assert x[cur + orb[m8]] == x[base_orb[m8]]
        all_m = (1 << bi["nv"]) - 1
        for i in range(bi["nv"]):
            assert x[cur + orb[all_m ^ (1 << i)]] <= x[cur + orb[all_m]]
        for i in range(bi["nv"]):
            bi_m = 1 << i
            for j in range(i + 1, bi["nv"]):
                bj_m = 1 << j
                rem = all_m ^ (bi_m | bj_m)
                A = rem
                while True:
                    vA = 0 if A == 0 else x[cur + orb[A]]
                    assert vA + x[cur + orb[A | bi_m | bj_m]] <= x[cur + orb[A | bi_m]] + x[cur + orb[A | bj_m]]
                    if A == 0:
                        break
                    A = (A - 1) & rem
        cur_v = 8
        for src_blocks, cond_vars in bi["steps"]:
            nb = len(src_blocks)
            nc = len(cond_vars)
            for sc in range(1 << nc):
                bm = sum((1 << cond_vars[k]) for k in range(nc) if (sc >> k) & 1)
                for s1 in range(1, 1 << nb):
                    m1 = bm
                    m2 = bm
                    for k in range(nb):
                        if (s1 >> k) & 1:
                            m1 |= 1 << (cur_v + k)
                            m2 |= src_blocks[k]
                    assert x[cur + orb[m1]] == x[cur + orb[m2]]
            prev_all = (1 << cur_v) - 1
            new_all = sum(1 << (cur_v + k) for k in range(nb))
            cond_all = sum(1 << v for v in cond_vars)
            assert (
                x[cur + orb[prev_all | new_all]]
                + x[cur + orb[cond_all]]
                - x[cur + orb[prev_all]]
                - x[cur + orb[new_all | cond_all]]
            ) == 0
            cur_v += nb
        cur += bi["n_orb"]


def test_zero_float_ast_audit():
    assert vz.ast_zero_float_audit(os.path.abspath(vz.__file__)) == (0, 0, 0, 0)


@pytest.mark.parametrize(
    "port,exp_num,exp_den,stand_num,stand_den,b1_num,b1_den,b2_num,b2_den,g8_ord,gb_ords",
    [
        ("A", 202, 177, 57, 50, 57, 50, 17, 15, 24, (4, 8)),
        ("F", 25, 22, 17, 15, 17, 15, 17, 15, 8, (2, 2)),
        ("Q", 67, 59, 17, 15, 26, 23, 17, 15, 4, (1, 2)),
    ],
)
def test_independent_sympy_strong_duality_all_9_optima(
    port, exp_num, exp_den, stand_num, stand_den, b1_num, b1_den, b2_num, b2_den, g8_ord, gb_ords
):
    cert = load_cert(port)
    g8, mq_masks = _indep_aut8(cert["min_authorized"])
    assert len(g8) == g8_ord
    base_orb, n_bo = _indep_orbits(8, g8)

    blk_infos = []
    for idx, bspec in enumerate(cert["blocks"]):
        grp, nv = _indep_block_group(g8, bspec["steps"], bspec["extra_perms"])
        assert len(grp) == gb_ords[idx]
        # Verify true subgroup closure!
        grp_set = set(grp)
        for a in grp:
            for b in grp:
                assert tuple(a[b[i]] for i in range(nv)) in grp_set
        orb, n_orb = _indep_orbits(nv, grp)
        blk_infos.append({"orb": orb, "n_orb": n_orb, "nv": nv, "steps": bspec["steps"]})

    r_coup = sp.Rational(exp_num, exp_den)
    r_b1 = sp.Rational(b1_num, b1_den)
    r_b2 = sp.Rational(b2_num, b2_den)
    assert r_coup > sp.Rational(stand_num, stand_den)
    assert r_coup > max(r_b1, r_b2)

    # All 6 exact certificates for this port (coupled dual+primal, solo B1 dual+primal, solo B2 dual+primal)
    _verify_sympy_dual(cert["dual"], r_coup, base_orb, n_bo, mq_masks, blk_infos)
    _verify_sympy_primal(cert["primal_coupled"], r_coup, base_orb, n_bo, mq_masks, blk_infos)
    _verify_sympy_dual(cert["dual_solo_B1"], r_b1, base_orb, n_bo, mq_masks, [blk_infos[0]])
    _verify_sympy_primal(cert["primal_solo_B1"], r_b1, base_orb, n_bo, mq_masks, [blk_infos[0]])
    _verify_sympy_dual(cert["dual_solo_B2"], r_b2, base_orb, n_bo, mq_masks, [blk_infos[1]])
    _verify_sympy_primal(cert["primal_solo_B2"], r_b2, base_orb, n_bo, mq_masks, [blk_infos[1]])


def test_b2_tau_swap_and_combinatorics():
    expected_counts = {"A": (8, 24), "F": (9, 8), "Q": (12, 4)}
    for port, (n_min, g_ord) in expected_counts.items():
        cert = load_cert(port)
        assert len(cert["min_authorized"]) == n_min
        g8, _ = _indep_aut8(cert["min_authorized"])
        assert len(g8) == g_ord
        assert set("".join(cert["min_authorized"])) == set("1234567")
        b2 = cert["blocks"][1]
        assert len(b2["steps"]) == 2
        assert b2["steps"][0] == b2["steps"][1]
        assert b2["extra_perms"] == [[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9]]


def test_negative_controls_all_ports():
    total = 0
    for port in ("A", "F", "Q"):
        total += vz.run_negative_controls(load_cert(port))
    assert total == 36
