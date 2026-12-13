#!/usr/bin/env python3
"""
Pure-stdlib, zero-float (AST=(0,0,0,0)) independent verifier for the exact
integer Farkas dual certificates and exact rational primal single-block
witnesses for non-representable rank-4 8-element matroid secret-sharing ports:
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
    },
    "F": {
        "min_authorized": ["123", "145", "167", "246", "257", "347", "356", "1247", "1256"],
        "standing": Fraction(17, 15),
        "target": Fraction(25, 22),
        "solo_b1": Fraction(17, 15),
        "solo_b2": Fraction(17, 15),
        "g8_size": 8,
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
    # Check antichain (minimality)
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
        # Soundness check: any extra_perm must fix base vars 0..7 pointwise and
        # only permute identical consecutive copy steps (same src_blocks & cond_vars).
        for ep in extra_perms:
            ep_t = tuple(ep)
            if len(ep_t) != n_vars or sorted(ep_t) != list(range(n_vars)):
                raise AssertionError(f"Invalid extra_perm: {ep_t}")
            if ep_t[:8] != tuple(range(8)):
                raise AssertionError(f"extra_perm does not fix base vars: {ep_t[:8]}")
            # Verify it maps identical copy steps onto each other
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
    for bspec in cert["blocks"]:
        grp, n_vars = build_block_group(g8, bspec["steps"], bspec["extra_perms"])
        orb, n_orb = compute_orbits(n_vars, grp)
        if n_orb != bspec["n_orb"] or len(grp) != bspec["group_size"]:
            raise AssertionError(f"[{port}] Block {bspec['name']} orbit/group mismatch")
        offs.append(cur)
        blocks_info.append({
            "name": bspec["name"],
            "steps": bspec["steps"],
            "extra_perms": bspec["extra_perms"],
            "n_vars": n_vars,
            "n_orb": n_orb,
            "orb": orb,
            "group": grp,
            "off": cur,
        })
        cur += n_orb
    n_cols = cur
    if R_col != cert["R_col"] or offs != cert["offs"] or n_cols != cert["n_cols"]:
        raise AssertionError(f"[{port}] Column layout mismatch")

    # 1. Verify exact integer Farkas dual certificate PURELY FROM SEMANTIC META
    dual = cert["dual"]
    t_num = dual["target_num"]
    t_den = dual["target_den"]
    D = dual["D"]
    N = dual["N"]
    if not all(isinstance(v, int) for v in (t_num, t_den, D, N)):
        raise AssertionError(f"[{port}] Non-integer dual header")
    if D <= 0 or N <= 0 or t_num <= 0 or t_den <= 0:
        raise AssertionError(f"[{port}] Non-positive dual header")
    if Fraction(t_num, t_den) != exp["target"]:
        raise AssertionError(f"[{port}] Target mismatch: {t_num}/{t_den} vs {exp['target']}")
    if N * t_den != D * t_num:
        raise AssertionError(f"[{port}] N/D != target_num/target_den")
    if Fraction(N, D) <= exp["standing"]:
        raise AssertionError(f"[{port}] Does not strictly beat standing record")

    acc = [0] * n_cols
    counts = {}

    def add_col(col, delta):
        acc[col] += delta

    for entry in dual["W"]:
        w = entry["weight"]
        if not isinstance(w, int) or w <= 0:
            raise AssertionError(f"[{port}] Invalid inequality weight: {w}")
        meta = entry["meta"]
        kind = meta["kind"]
        bidx = meta["blk"]
        key = f"W:{kind}:b{bidx}"
        counts[key] = counts.get(key, 0) + 1
        if kind == "share_bound":
            if bidx != -1:
                raise AssertionError(f"[{port}] share_bound bad blk")
            p = meta["party"]
            if not (isinstance(p, int) and 1 <= p <= 7):
                raise AssertionError(f"[{port}] share_bound bad party {p}")
            # a^T h = h(p) - R <= 0  =>  -a^T h = R - h(p) >= 0
            add_col(R_col, w)
            add_col(base_orb[1 << p], -w)
        elif kind == "mono":
            bi = blocks_info[bidx]
            i = meta["i"]
            all_m = (1 << bi["n_vars"]) - 1
            if not (isinstance(i, int) and 0 <= i < bi["n_vars"]):
                raise AssertionError(f"[{port}] mono bad i")
            m1 = all_m ^ (1 << i)
            m2 = all_m
            if meta["m1"] != m1 or meta["m2"] != m2:
                raise AssertionError(f"[{port}] mono mask mismatch")
            # a^T h = h(m1) - h(m2) <= 0 => -a^T h = h(m2) - h(m1) >= 0
            add_col(bi["off"] + bi["orb"][m2], w)
            add_col(bi["off"] + bi["orb"][m1], -w)
        elif kind == "submod":
            bi = blocks_info[bidx]
            i = meta["i"]
            j = meta["j"]
            A = meta["A"]
            all_m = (1 << bi["n_vars"]) - 1
            if not (isinstance(i, int) and isinstance(j, int) and 0 <= i < j < bi["n_vars"]):
                raise AssertionError(f"[{port}] submod bad i,j")
            if not (isinstance(A, int) and 0 <= A <= all_m):
                raise AssertionError(f"[{port}] submod bad A")
            if (A & (1 << i)) != 0 or (A & (1 << j)) != 0:
                raise AssertionError(f"[{port}] submod A overlaps i or j")
            # a^T h = h(A) + h(A|i|j) - h(A|i) - h(A|j) <= 0
            # => -a^T h = h(A|i) + h(A|j) - h(A) - h(A|i|j) >= 0
            off = bi["off"]
            orb = bi["orb"]
            add_col(off + orb[A | (1 << i)], w)
            add_col(off + orb[A | (1 << j)], w)
            add_col(off + orb[A | (1 << i) | (1 << j)], -w)
            if A != 0:
                add_col(off + orb[A], -w)
        else:
            raise AssertionError(f"[{port}] Unknown inequality kind: {kind}")

    o0 = base_orb[1]
    for entry in dual["U"]:
        u = entry["weight"]
        if not isinstance(u, int) or u == 0:
            raise AssertionError(f"[{port}] Invalid equality weight: {u}")
        meta = entry["meta"]
        kind = meta["kind"]
        bidx = meta["blk"]
        key = f"U:{kind}:b{bidx}"
        counts[key] = counts.get(key, 0) + 1
        if kind in ("auth", "unauth"):
            if bidx != -1:
                raise AssertionError(f"[{port}] {kind} bad blk")
            V = meta["V"]
            if not (isinstance(V, int) and 2 <= V <= 254 and (V & 1) == 0):
                raise AssertionError(f"[{port}] {kind} bad V={V}")
            is_auth = any((V & qm) == qm for qm in mq_masks)
            if (kind == "auth") != is_auth:
                raise AssertionError(f"[{port}] {kind} misclassified V={V}")
            # auth: h(V|1) - h(V) = 0
            # unauth: h(V|1) - h(V) - h(1) = 0
            add_col(base_orb[V | 1], u)
            add_col(base_orb[V], -u)
            if kind == "unauth":
                add_col(o0, -u)
        elif kind == "copy_marg":
            bi = blocks_info[bidx]
            sidx = meta["step"]
            s1 = meta["s_mask"]
            bm = meta["w_mask"]
            src_blocks, cond_vars = bi["steps"][sidx]
            nb = len(src_blocks)
            cur_v = 8 + sum(len(bi["steps"][t][0]) for t in range(sidx))
            cond_all = sum(1 << v for v in cond_vars)
            if (bm & ~cond_all) != 0:
                raise AssertionError(f"[{port}] copy_marg w_mask outside cond_vars")
            if not (isinstance(s1, int) and 1 <= s1 < (1 << nb)):
                raise AssertionError(f"[{port}] copy_marg bad s_mask")
            m1 = bm
            m2 = bm
            for k in range(nb):
                if (s1 >> k) & 1:
                    m1 |= 1 << (cur_v + k)
                    m2 |= src_blocks[k]
            if meta["m1"] != m1 or meta["m2"] != m2:
                raise AssertionError(f"[{port}] copy_marg m1/m2 mismatch")
            add_col(bi["off"] + bi["orb"][m1], u)
            add_col(bi["off"] + bi["orb"][m2], -u)
        elif kind == "copy_ci":
            bi = blocks_info[bidx]
            sidx = meta["step"]
            src_blocks, cond_vars = bi["steps"][sidx]
            nb = len(src_blocks)
            cur_v = 8 + sum(len(bi["steps"][t][0]) for t in range(sidx))
            prev_all = (1 << cur_v) - 1
            new_all = sum(1 << (cur_v + k) for k in range(nb))
            cond_all = sum(1 << v for v in cond_vars)
            if meta["prev"] != prev_all or meta["new"] != new_all or meta["cond"] != cond_all:
                raise AssertionError(f"[{port}] copy_ci mask mismatch")
            off = bi["off"]
            orb = bi["orb"]
            add_col(off + orb[prev_all | new_all], u)
            add_col(off + orb[cond_all], u)
            add_col(off + orb[prev_all], -u)
            add_col(off + orb[new_all | cond_all], -u)
        elif kind == "couple":
            bi = blocks_info[bidx]
            m8 = meta["m8"]
            if not (isinstance(m8, int) and 1 <= m8 <= 255):
                raise AssertionError(f"[{port}] couple bad m8={m8}")
            add_col(bi["off"] + bi["orb"][m8], u)
            add_col(base_orb[m8], -u)
        else:
            raise AssertionError(f"[{port}] Unknown equality kind: {kind}")

    for entry in dual["S"]:
        sv = entry["weight"]
        col = entry["col"]
        if not isinstance(sv, int) or sv <= 0:
            raise AssertionError(f"[{port}] Invalid slack weight: {sv}")
        add_col(col, sv)

    if acc[R_col] != D:
        raise AssertionError(f"[{port}] R_col sum {acc[R_col]} != D={D}")
    if acc[o0] != -N:
        raise AssertionError(f"[{port}] o0 sum {acc[o0]} != -N={-N}")
    for col in range(n_cols):
        if col != R_col and col != o0 and acc[col] != 0:
            raise AssertionError(f"[{port}] Non-zero column cancellation at col {col}: {acc[col]}")

    # 2. Verify BOTH exact integer primal single-block witnesses against ALL constraints!
    solo_vals = {}
    for bidx, pkey, exp_solo in (
        (0, "primal_solo_B1", exp["solo_b1"]),
        (1, "primal_solo_B2", exp["solo_b2"]),
    ):
        pw = cert[pkey]
        bi = blocks_info[bidx]
        L = pw["denom"]
        x = pw["x_int"]
        expected_len = n_bo + 1 + bi["n_orb"]
        if not isinstance(L, int) or L <= 0 or len(x) != expected_len:
            raise AssertionError(f"[{port}] {pkey} bad length/denom")
        if any((not isinstance(v, int)) or v < 0 for v in x):
            raise AssertionError(f"[{port}] {pkey} negative or non-int coordinate")
        if x[o0] != L:
            raise AssertionError(f"[{port}] {pkey} H(S0)={x[o0]} != L={L}")
        if Fraction(x[R_col], L) != exp_solo:
            raise AssertionError(f"[{port}] {pkey} R={x[R_col]}/{L} != {exp_solo}")
        # Share bounds
        for k in range(1, 8):
            if x[base_orb[1 << k]] > x[R_col]:
                raise AssertionError(f"[{port}] {pkey} violates share bound k={k}")
        # Access-structure equalities
        for m7 in range(1, 128):
            mv = m7 << 1
            is_auth = any((mv & qm) == qm for qm in mq_masks)
            lhs = x[base_orb[mv | 1]] - x[base_orb[mv]]
            rhs = 0 if is_auth else x[o0]
            if lhs != rhs:
                raise AssertionError(f"[{port}] {pkey} violates access eq V={mv}")
        # Block coupling equalities
        loc_off = n_bo + 1
        orb = bi["orb"]
        for m8 in range(1, 256):
            if x[loc_off + orb[m8]] != x[base_orb[m8]]:
                raise AssertionError(f"[{port}] {pkey} violates coupling m8={m8}")
        # ALL elementary monotonicity inequalities in 12 vars
        nv = bi["n_vars"]
        all_m = (1 << nv) - 1
        for i in range(nv):
            if x[loc_off + orb[all_m ^ (1 << i)]] > x[loc_off + orb[all_m]]:
                raise AssertionError(f"[{port}] {pkey} violates mono i={i}")
        # ALL elementary submodularity inequalities in 12 vars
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
                        raise AssertionError(f"[{port}] {pkey} violates submod ({i},{j},{A})")
                    if A == 0:
                        break
                    A = (A - 1) & rem
        # ALL Copy-Lemma equalities (17) marginal & (18) CI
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
                        raise AssertionError(f"[{port}] {pkey} violates copy_marg")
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
                raise AssertionError(f"[{port}] {pkey} violates copy_ci")
            cur_v += nb
        solo_vals[pkey] = Fraction(x[R_col], L)

    # Strict Super-Additivity check
    max_solo = max(solo_vals["primal_solo_B1"], solo_vals["primal_solo_B2"])
    if Fraction(N, D) <= max_solo:
        raise AssertionError(f"[{port}] Super-additivity failed: {N}/{D} <= {max_solo}")

    return {
        "port": port,
        "bound": f"{t_num}/{t_den}",
        "standing": f"{exp['standing'].numerator}/{exp['standing'].denominator}",
        "solo_B1": f"{solo_vals['primal_solo_B1'].numerator}/{solo_vals['primal_solo_B1'].denominator}",
        "solo_B2": f"{solo_vals['primal_solo_B2'].numerator}/{solo_vals['primal_solo_B2'].denominator}",
        "D": D,
        "N": N,
        "n_W": len(dual["W"]),
        "n_U": len(dual["U"]),
        "n_S": len(dual["S"]),
        "counts": counts,
    }


def run_negative_controls(cert_A):
    def must_fail(label, mutator):
        c = copy.deepcopy(cert_A)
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
    must_fail("NC11: tamper primal solo B1", lambda c: c["primal_solo_B1"]["x_int"].__setitem__(
        0, c["primal_solo_B1"]["x_int"][0] + 1
    ))
    must_fail("NC12: decrease primal solo B2 R", lambda c: c["primal_solo_B2"]["x_int"].__setitem__(
        c["R_col"], c["primal_solo_B2"]["x_int"][c["R_col"]] - 1
    ))
    return 12


def main():
    ast_counts = ast_zero_float_audit(os.path.abspath(__file__))
    print(f"AST_ZERO_FLOAT_AUDIT: PASS {ast_counts}")
    cert_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates")
    certs = {}
    for port in ("A", "F", "Q"):
        path = os.path.join(cert_dir, f"cert_{port}.json")
        with open(path, "rb") as fh:
            raw = fh.read()
        sha = hashlib.sha256(raw).hexdigest()
        cert = json.loads(raw.decode("utf-8"))
        certs[port] = cert
        summary = verify_single_port(cert)
        print(
            f"[PASS] Port {port}: {summary['bound']} > standing {summary['standing']} "
            f"(solo B1={summary['solo_B1']}, solo B2={summary['solo_B2']}) | "
            f"exact {summary['N']}/{summary['D']} | |W|={summary['n_W']} |U|={summary['n_U']} |S|={summary['n_S']} | "
            f"sha256={sha[:16]}..."
        )
        print(f"       Breakdown: {json.dumps(summary['counts'], sort_keys=True)}")
    n_nc = run_negative_controls(certs["A"])
    print(f"NEGATIVE_CONTROLS: PASS ({n_nc}/{n_nc} mutations rejected)")
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
