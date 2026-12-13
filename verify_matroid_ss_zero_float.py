#!/usr/bin/env python3
"""
Pure-stdlib, zero-float (AST=(0,0,0,0)) independent verifier for all 18 exact
integer certificates (9 exact duals + 9 exact primals = complete zero-gap strong
duality for coupled B1∩B2, solo B1, and solo B2) on the non-representable rank-4
8-element matroid secret-sharing ports:
  A = port(AG(3,2)') : sigma(A) >= 202/177  (breaks 57/50, Gurpinar 2022/2024)
  F = port(F_8)      : sigma(F) >= 25/22    (breaks 17/15, Gurpinar 2022/2024)
  Q = port(Q_8)      : sigma(Q) >= 67/59    (breaks 17/15, Gurpinar 2022/2024)
"""
import ast
import copy
import hashlib
import itertools
import json
import os
import sys
from fractions import Fraction

FORBIDDEN_IMPORTS = {
    "numpy", "scipy", "sympy", "mpmath", "decimal", "math", "cmath", "flint",
}

EXPECTED_PORTS = {
    "A": {
        "min_authorized": ["123", "145", "167", "246", "257", "347", "356", "1247"],
        "standing": Fraction(57, 50),
        "target": Fraction(202, 177),
        "solo_b1": Fraction(57, 50),
        "solo_b2": Fraction(17, 15),
        "g8_size": 24,
        "block_group_sizes": [4, 8],
    },
    "F": {
        "min_authorized": ["123", "145", "167", "246", "257", "347", "356", "1247", "1256"],
        "standing": Fraction(17, 15),
        "target": Fraction(25, 22),
        "solo_b1": Fraction(17, 15),
        "solo_b2": Fraction(17, 15),
        "g8_size": 8,
        "block_group_sizes": [2, 2],
    },
    "Q": {
        "min_authorized": [
            "123", "145", "167", "246", "257", "347",
            "1247", "1256", "1356", "2356", "3456", "3567",
        ],
        "standing": Fraction(17, 15),
        "target": Fraction(67, 59),
        "solo_b1": Fraction(26, 23),
        "solo_b2": Fraction(17, 15),
        "g8_size": 4,
        "block_group_sizes": [1, 2],
    },
}


def ast_zero_float_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    truediv_ops = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id == "float":
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                forbidden_imports += 1
        elif isinstance(node, ast.Div):
            truediv_ops += 1
    counts = (float_literals, float_calls, forbidden_imports, truediv_ops)
    if counts != (0, 0, 0, 0):
        raise AssertionError(f"Zero-float AST audit FAILED: {counts}")
    return counts


def compute_aut_group(min_auth_strs):
    mq = [frozenset(int(c) for c in s) for s in min_auth_strs]
    for i in range(len(mq)):
        for j in range(len(mq)):
            if i != j and mq[i].issubset(mq[j]):
                raise AssertionError(f"Non-minimal authorized sets: {mq[i]} subset {mq[j]}")
    mq_set = set(mq)
    auts = []
    for p in itertools.permutations(range(1, 8)):
        full = (0,) + p
        if all(frozenset(full[x] for x in q) in mq_set for q in mq_set):
            auts.append(full)
    auts.sort()
    masks = [sum(1 << int(c) for c in s) for s in min_auth_strs]
    return auts, masks


def apply_perm(mask, perm):
    out = 0
    x = mask
    while x:
        lb = x & -x
        out |= 1 << perm[lb.bit_length() - 1]
        x ^= lb
    return out


def compute_orbits(n_vars, group):
    n_masks = 1 << n_vars
    orb = [-1] * n_masks
    n_orb = 0
    for m in range(1, n_masks):
        if orb[m] != -1:
            continue
        oid = n_orb
        n_orb += 1
        for g in group:
            orb[apply_perm(m, g)] = oid
    return orb, n_orb


def build_block_group(g8, steps, extra_perms):
    n_vars = 8 + sum(len(s[0]) for s in steps)
    valid_perms = []
    for g in g8:
        ext = list(g) + [0] * (n_vars - 8)
        ok = True
        cur = 8
        for src_blocks, cond_vars in steps:
            nb = len(src_blocks)
            if set(g[v] for v in cond_vars) != set(cond_vars):
                ok = False
                break
            img = [apply_perm(sb, g) for sb in src_blocks]
            perm_sb = []
            for im in img:
                if im in src_blocks:
                    perm_sb.append(src_blocks.index(im))
                else:
                    ok = False
                    break
            if not ok:
                break
            for k in range(nb):
                ext[cur + k] = cur + perm_sb[k]
            cur += nb
        if ok:
            valid_perms.append(tuple(ext))
    if extra_perms:
        for ep in extra_perms:
            ep_t = tuple(ep)
            if len(ep_t) != n_vars or sorted(ep_t) != list(range(n_vars)):
                raise AssertionError(f"Invalid extra_perm: {ep_t}")
            if ep_t[:8] != tuple(range(8)):
                raise AssertionError(f"extra_perm does not fix base vars: {ep_t[:8]}")
            if len(steps) != 2 or steps[0] != steps[1]:
                raise AssertionError("extra_perm only permitted for identical 2-copy steps")
            nb = len(steps[0][0])
            expected_swap = tuple(range(8)) + tuple(range(8 + nb, 8 + 2 * nb)) + tuple(range(8, 8 + nb))
            if ep_t != expected_swap:
                raise AssertionError(f"Unsupported extra_perm: {ep_t} vs {expected_swap}")
            valid_perms.append(ep_t)
    group = {tuple(range(n_vars))}
    queue = [tuple(range(n_vars))]
    while queue:
        g = queue.pop()
        for p in valid_perms:
            ng = tuple(p[g[i]] for i in range(n_vars))
            if ng not in group:
                group.add(ng)
                queue.append(ng)
    return sorted(group), n_vars


def verify_dual_blockset(port, label, dual, exp_frac, base_orb, n_bo, mq_masks, active_blocks):
    """Verify an exact integer Farkas dual certificate over 1 or 2 blocks purely from semantic meta."""
    R_col = n_bo
    o0 = base_orb[1]
    offs = []
    cur = n_bo + 1
    for bi in active_blocks:
        offs.append(cur)
        cur += bi["n_orb"]
    n_cols = cur

    t_num = dual["target_num"]
    t_den = dual["target_den"]
    D = dual["D"]
    N = dual["N"]
    if not all(isinstance(v, int) for v in (t_num, t_den, D, N)):
        raise AssertionError(f"[{port}:{label}] Non-integer dual header")
    if D <= 0 or N <= 0 or t_num <= 0 or t_den <= 0:
        raise AssertionError(f"[{port}:{label}] Non-positive dual header")
    if Fraction(t_num, t_den) != exp_frac:
        raise AssertionError(f"[{port}:{label}] Target mismatch: {t_num}/{t_den} vs {exp_frac}")
    if N * t_den != D * t_num:
        raise AssertionError(f"[{port}:{label}] N/D != target_num/target_den")

    acc = [0] * n_cols
    counts = {}

    for entry in dual["W"]:
        w = entry["weight"]
        if not isinstance(w, int) or w <= 0:
            raise AssertionError(f"[{port}:{label}] Invalid inequality weight: {w}")
        meta = entry["meta"]
        kind = meta["kind"]
        bidx = meta["blk"]
        key = f"W:{kind}:b{bidx}"
        counts[key] = counts.get(key, 0) + 1
        if kind == "share_bound":
            if bidx != -1:
                raise AssertionError(f"[{port}:{label}] share_bound bad blk")
            p = meta["party"]
            if not (isinstance(p, int) and 1 <= p <= 7):
                raise AssertionError(f"[{port}:{label}] share_bound bad party {p}")
            acc[R_col] += w
            acc[base_orb[1 << p]] -= w
        elif kind == "mono":
            bi = active_blocks[bidx]
            off = offs[bidx]
            i = meta["i"]
            all_m = (1 << bi["n_vars"]) - 1
            if not (isinstance(i, int) and 0 <= i < bi["n_vars"]):
                raise AssertionError(f"[{port}:{label}] mono bad i")
            m1 = all_m ^ (1 << i)
            m2 = all_m
            if meta["m1"] != m1 or meta["m2"] != m2:
                raise AssertionError(f"[{port}:{label}] mono mask mismatch")
            acc[off + bi["orb"][m2]] += w
            acc[off + bi["orb"][m1]] -= w
        elif kind == "submod":
            bi = active_blocks[bidx]
            off = offs[bidx]
            i = meta["i"]
            j = meta["j"]
            A = meta["A"]
            all_m = (1 << bi["n_vars"]) - 1
            if not (isinstance(i, int) and isinstance(j, int) and 0 <= i < j < bi["n_vars"]):
                raise AssertionError(f"[{port}:{label}] submod bad i,j")
            if not (isinstance(A, int) and 0 <= A <= all_m):
                raise AssertionError(f"[{port}:{label}] submod bad A")
            if (A & (1 << i)) != 0 or (A & (1 << j)) != 0:
                raise AssertionError(f"[{port}:{label}] submod A overlaps i or j")
            orb = bi["orb"]
            acc[off + orb[A | (1 << i)]] += w
            acc[off + orb[A | (1 << j)]] += w
            acc[off + orb[A | (1 << i) | (1 << j)]] -= w
            if A != 0:
                acc[off + orb[A]] -= w
        else:
            raise AssertionError(f"[{port}:{label}] Unknown inequality kind: {kind}")

    for entry in dual["U"]:
        u = entry["weight"]
        if not isinstance(u, int) or u == 0:
            raise AssertionError(f"[{port}:{label}] Invalid equality weight: {u}")
        meta = entry["meta"]
        kind = meta["kind"]
        bidx = meta["blk"]
        key = f"U:{kind}:b{bidx}"
        counts[key] = counts.get(key, 0) + 1
        if kind in ("auth", "unauth"):
            if bidx != -1:
                raise AssertionError(f"[{port}:{label}] {kind} bad blk")
            V = meta["V"]
            if not (isinstance(V, int) and 2 <= V <= 254 and (V & 1) == 0):
                raise AssertionError(f"[{port}:{label}] {kind} bad V={V}")
            is_auth = any((V & qm) == qm for qm in mq_masks)
            if (kind == "auth") != is_auth:
                raise AssertionError(f"[{port}:{label}] {kind} misclassified V={V}")
            acc[base_orb[V | 1]] += u
            acc[base_orb[V]] -= u
            if kind == "unauth":
                acc[o0] -= u
        elif kind == "copy_marg":
            bi = active_blocks[bidx]
            off = offs[bidx]
            sidx = meta["step"]
            s1 = meta["s_mask"]
            bm = meta["w_mask"]
            src_blocks, cond_vars = bi["steps"][sidx]
            nb = len(src_blocks)
            cur_v = 8 + sum(len(bi["steps"][t][0]) for t in range(sidx))
            cond_all = sum(1 << v for v in cond_vars)
            if (bm & ~cond_all) != 0:
                raise AssertionError(f"[{port}:{label}] copy_marg w_mask outside cond_vars")
            if not (isinstance(s1, int) and 1 <= s1 < (1 << nb)):
                raise AssertionError(f"[{port}:{label}] copy_marg bad s_mask")
            m1 = bm
            m2 = bm
            for k in range(nb):
                if (s1 >> k) & 1:
                    m1 |= 1 << (cur_v + k)
                    m2 |= src_blocks[k]
            if meta["m1"] != m1 or meta["m2"] != m2:
                raise AssertionError(f"[{port}:{label}] copy_marg m1/m2 mismatch")
            acc[off + bi["orb"][m1]] += u
            acc[off + bi["orb"][m2]] -= u
        elif kind == "copy_ci":
            bi = active_blocks[bidx]
            off = offs[bidx]
            sidx = meta["step"]
            src_blocks, cond_vars = bi["steps"][sidx]
            nb = len(src_blocks)
            cur_v = 8 + sum(len(bi["steps"][t][0]) for t in range(sidx))
            prev_all = (1 << cur_v) - 1
            new_all = sum(1 << (cur_v + k) for k in range(nb))
            cond_all = sum(1 << v for v in cond_vars)
            if meta["prev"] != prev_all or meta["new"] != new_all or meta["cond"] != cond_all:
                raise AssertionError(f"[{port}:{label}] copy_ci mask mismatch")
            orb = bi["orb"]
            acc[off + orb[prev_all | new_all]] += u
            acc[off + orb[cond_all]] += u
            acc[off + orb[prev_all]] -= u
            acc[off + orb[new_all | cond_all]] -= u
        elif kind == "couple":
            bi = active_blocks[bidx]
            off = offs[bidx]
            m8 = meta["m8"]
            if not (isinstance(m8, int) and 1 <= m8 <= 255):
                raise AssertionError(f"[{port}:{label}] couple bad m8={m8}")
            acc[off + bi["orb"][m8]] += u
            acc[base_orb[m8]] -= u
        else:
            raise AssertionError(f"[{port}:{label}] Unknown equality kind: {kind}")

    for entry in dual["S"]:
        sv = entry["weight"]
        col = entry["col"]
        if not isinstance(sv, int) or sv <= 0:
            raise AssertionError(f"[{port}:{label}] Invalid slack weight: {sv}")
        acc[col] += sv

    if acc[R_col] != D:
        raise AssertionError(f"[{port}:{label}] R_col sum {acc[R_col]} != D={D}")
    if acc[o0] != -N:
        raise AssertionError(f"[{port}:{label}] o0 sum {acc[o0]} != -N={-N}")
    for col in range(n_cols):
        if col != R_col and col != o0 and acc[col] != 0:
            raise AssertionError(f"[{port}:{label}] Non-zero column cancellation at col {col}: {acc[col]}")
    return counts


def verify_primal_blockset(port, label, pw, exp_frac, base_orb, n_bo, mq_masks, active_blocks):
    """Verify an exact nonnegative integer primal polymatroid witness against ALL elementary constraints."""
    R_col = n_bo
    o0 = base_orb[1]
    offs = []
    cur = n_bo + 1
    for bi in active_blocks:
        offs.append(cur)
        cur += bi["n_orb"]
    expected_len = cur

    L = pw["denom"]
    x = pw["x_int"]
    if not isinstance(L, int) or L <= 0 or len(x) != expected_len:
        raise AssertionError(f"[{port}:{label}] bad length/denom")
    if any((not isinstance(v, int)) or v < 0 for v in x):
        raise AssertionError(f"[{port}:{label}] negative or non-int coordinate")
    if x[o0] != L:
        raise AssertionError(f"[{port}:{label}] H(S0)={x[o0]} != L={L}")
    if Fraction(x[R_col], L) != exp_frac:
        raise AssertionError(f"[{port}:{label}] R={x[R_col]}/{L} != {exp_frac}")

    for k in range(1, 8):
        if x[base_orb[1 << k]] > x[R_col]:
            raise AssertionError(f"[{port}:{label}] violates share bound k={k}")
    for m7 in range(1, 128):
        mv = m7 << 1
        is_auth = any((mv & qm) == qm for qm in mq_masks)
        lhs = x[base_orb[mv | 1]] - x[base_orb[mv]]
        rhs = 0 if is_auth else x[o0]
        if lhs != rhs:
            raise AssertionError(f"[{port}:{label}] violates access eq V={mv}")

    for bi, loc_off in zip(active_blocks, offs):
        orb = bi["orb"]
        for m8 in range(1, 256):
            if x[loc_off + orb[m8]] != x[base_orb[m8]]:
                raise AssertionError(f"[{port}:{label}] violates coupling m8={m8}")
        nv = bi["n_vars"]
        all_m = (1 << nv) - 1
        for i in range(nv):
            if x[loc_off + orb[all_m ^ (1 << i)]] > x[loc_off + orb[all_m]]:
                raise AssertionError(f"[{port}:{label}] violates mono i={i}")
        for i in range(nv):
            b_i = 1 << i
            for j in range(i + 1, nv):
                b_j = 1 << j
                rem = all_m ^ (b_i | b_j)
                A = rem
                while True:
                    vA = 0 if A == 0 else x[loc_off + orb[A]]
                    vAi = x[loc_off + orb[A | b_i]]
                    vAj = x[loc_off + orb[A | b_j]]
                    vAij = x[loc_off + orb[A | b_i | b_j]]
                    if vA + vAij > vAi + vAj:
                        raise AssertionError(f"[{port}:{label}] violates submod ({i},{j},{A})")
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
                    if x[loc_off + orb[m1]] != x[loc_off + orb[m2]]:
                        raise AssertionError(f"[{port}:{label}] violates copy_marg")
            prev_all = (1 << cur_v) - 1
            new_all = sum(1 << (cur_v + k) for k in range(nb))
            cond_all = sum(1 << v for v in cond_vars)
            ci_val = (
                x[loc_off + orb[prev_all | new_all]]
                + x[loc_off + orb[cond_all]]
                - x[loc_off + orb[prev_all]]
                - x[loc_off + orb[new_all | cond_all]]
            )
            if ci_val != 0:
                raise AssertionError(f"[{port}:{label}] violates copy_ci")
            cur_v += nb
    return Fraction(x[R_col], L)


def verify_single_port(cert):
    port = cert["port"]
    if port not in EXPECTED_PORTS:
        raise AssertionError(f"Unknown port: {port}")
    exp = EXPECTED_PORTS[port]
    if cert["min_authorized"] != exp["min_authorized"]:
        raise AssertionError(f"[{port}] min_authorized mismatch")

    g8, mq_masks = compute_aut_group(cert["min_authorized"])
    if len(g8) != exp["g8_size"] or len(g8) != cert["g8_size"]:
        raise AssertionError(f"[{port}] |Aut| mismatch: {len(g8)}")

    base_orb, n_bo = compute_orbits(8, g8)
    if n_bo != cert["n_base_orb"]:
        raise AssertionError(f"[{port}] n_base_orb mismatch: {n_bo} vs {cert['n_base_orb']}")

    blocks_info = []
    offs = []
    R_col = n_bo
    cur = n_bo + 1
    for idx, bspec in enumerate(cert["blocks"]):
        grp, n_vars = build_block_group(g8, bspec["steps"], bspec["extra_perms"])
        orb, n_orb = compute_orbits(n_vars, grp)
        if n_orb != bspec["n_orb"] or len(grp) != bspec["group_size"]:
            raise AssertionError(f"[{port}] Block {bspec['name']} orbit/group mismatch")
        if len(grp) != exp["block_group_sizes"][idx]:
            raise AssertionError(f"[{port}] Block {bspec['name']} group size {len(grp)} != expected")
        offs.append(cur)
        blocks_info.append({
            "name": bspec["name"],
            "steps": bspec["steps"],
            "extra_perms": bspec["extra_perms"],
            "n_vars": n_vars,
            "n_orb": n_orb,
            "orb": orb,
            "group": grp,
        })
        cur += n_orb
    n_cols = cur
    if R_col != cert["R_col"] or offs != cert["offs"] or n_cols != cert["n_cols"]:
        raise AssertionError(f"[{port}] Column layout mismatch")

    # 1. Verify Coupled Dual AND Coupled Primal (exact strong duality for B1 ∩ B2)
    counts = verify_dual_blockset(port, "dual_coupled", cert["dual"], exp["target"], base_orb, n_bo, mq_masks, blocks_info)
    v_coupled = verify_primal_blockset(port, "primal_coupled", cert["primal_coupled"], exp["target"], base_orb, n_bo, mq_masks, blocks_info)
    if v_coupled <= exp["standing"]:
        raise AssertionError(f"[{port}] Does not strictly beat standing record")

    # 2. Verify Solo B1 Dual AND Solo B1 Primal (exact strong duality for B1)
    verify_dual_blockset(port, "dual_solo_B1", cert["dual_solo_B1"], exp["solo_b1"], base_orb, n_bo, mq_masks, [blocks_info[0]])
    v_b1 = verify_primal_blockset(port, "primal_solo_B1", cert["primal_solo_B1"], exp["solo_b1"], base_orb, n_bo, mq_masks, [blocks_info[0]])

    # 3. Verify Solo B2 Dual AND Solo B2 Primal (exact strong duality for B2)
    verify_dual_blockset(port, "dual_solo_B2", cert["dual_solo_B2"], exp["solo_b2"], base_orb, n_bo, mq_masks, [blocks_info[1]])
    v_b2 = verify_primal_blockset(port, "primal_solo_B2", cert["primal_solo_B2"], exp["solo_b2"], base_orb, n_bo, mq_masks, [blocks_info[1]])

    # 4. Strict Coupling Synergy check
    if v_coupled <= max(v_b1, v_b2):
        raise AssertionError(f"[{port}] Strict synergy failed")

    return {
        "port": port,
        "bound": f"{v_coupled.numerator}/{v_coupled.denominator}",
        "standing": f"{exp['standing'].numerator}/{exp['standing'].denominator}",
        "solo_B1": f"{v_b1.numerator}/{v_b1.denominator}",
        "solo_B2": f"{v_b2.numerator}/{v_b2.denominator}",
        "g_blocks": [len(blocks_info[0]["group"]), len(blocks_info[1]["group"])],
        "D": cert["dual"]["D"],
        "N": cert["dual"]["N"],
        "n_W": len(cert["dual"]["W"]),
        "n_U": len(cert["dual"]["U"]),
        "n_S": len(cert["dual"]["S"]),
        "L_coupled": cert["primal_coupled"]["denom"],
        "L_b1": cert["primal_solo_B1"]["denom"],
        "L_b2": cert["primal_solo_B2"]["denom"],
        "counts": counts,
    }


def run_negative_controls(cert):
    def must_fail(label, mutator):
        c = copy.deepcopy(cert)
        mutator(c)
        try:
            verify_single_port(c)
        except AssertionError:
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED TO CATCH: {label}")

    must_fail("NC01: negative W weight", lambda c: c["dual"]["W"][0].__setitem__("weight", -1))
    must_fail("NC02: zero W weight", lambda c: c["dual"]["W"][0].__setitem__("weight", 0))
    must_fail("NC03: tampered target_num", lambda c: c["dual"].__setitem__("target_num", c["dual"]["target_num"] + 1))
    must_fail("NC04: tampered D", lambda c: c["dual"].__setitem__("D", c["dual"]["D"] - 1))

    def nc05(c):
        for e in c["dual"]["U"]:
            if e["meta"]["kind"] == "auth":
                e["meta"]["kind"] = "unauth"
                return
    must_fail("NC05: auth mislabeled unauth", nc05)

    def nc06(c):
        for e in c["dual"]["W"]:
            if e["meta"]["kind"] == "submod":
                e["meta"]["A"] |= 1 << e["meta"]["i"]
                return
    must_fail("NC06: invalid submod A overlaps i", nc06)

    def nc07(c):
        for e in c["dual"]["U"]:
            if e["meta"]["kind"] == "copy_marg":
                e["meta"]["m1"] ^= 1
                return
    must_fail("NC07: tampered copy_marg mask", nc07)

    def nc08(c):
        for e in c["dual"]["U"]:
            if e["meta"]["kind"] == "copy_ci":
                e["meta"]["prev"] ^= 1
                return
    must_fail("NC08: tampered copy_ci prev", nc08)

    must_fail("NC09: drop block B1 inequalities", lambda c: c["dual"].__setitem__(
        "W", [e for e in c["dual"]["W"] if e["meta"]["blk"] != 0]
    ))
    must_fail("NC10: drop block B2 inequalities", lambda c: c["dual"].__setitem__(
        "W", [e for e in c["dual"]["W"] if e["meta"]["blk"] != 1]
    ))
    must_fail("NC11: tamper primal coupled witness", lambda c: c["primal_coupled"]["x_int"].__setitem__(
        0, c["primal_coupled"]["x_int"][0] + 1
    ))
    must_fail("NC12: tamper solo B2 dual denominator", lambda c: c["dual_solo_B2"].__setitem__(
        "D", c["dual_solo_B2"]["D"] + 1
    ))
    return 12


def main():
    ast_counts = ast_zero_float_audit(os.path.abspath(__file__))
    print(f"AST_ZERO_FLOAT_AUDIT: PASS {ast_counts}")
    cert_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates")
    total_nc = 0
    for port in ("A", "F", "Q"):
        path = os.path.join(cert_dir, f"cert_{port}.json")
        with open(path, "rb") as fh:
            raw = fh.read()
        sha = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw.decode("utf-8"))
        summary = verify_single_port(cert)
        n_nc = run_negative_controls(cert)
        total_nc += n_nc
        print(
            f"[PASS] Port {port}: coupled={summary['bound']} (strong dual+primal L={summary['L_coupled']}) > "
            f"standing={summary['standing']} | solo B1={summary['solo_B1']} (L={summary['L_b1']}), "
            f"solo B2={summary['solo_B2']} (L={summary['L_b2']}) | |G_B|={summary['g_blocks']} | "
            f"exact {summary['N']}/{summary['D']} | |W|={summary['n_W']} |U|={summary['n_U']} |S|={summary['n_S']} | "
            f"NC={n_nc}/{n_nc} | sha256={sha[:16]}..."
        )
    print(f"STRONG_DUALITY_CERTIFICATES: PASS (18/18 exact dual+primal certificates verified)")
    print(f"NEGATIVE_CONTROLS: PASS ({total_nc}/{total_nc} mutations rejected across A, F, Q)")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
