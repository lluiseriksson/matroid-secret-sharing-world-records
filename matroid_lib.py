import itertools, time
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

STRUCTS = {
    "A":    (["123","145","167","246","257","347","356","1247"], Fraction(57, 50)),
    "A*":   (["123","145","167","246","257","347","1356","2356","3456","3567"], Fraction(52, 45)),
    "F":    (["123","145","167","246","257","347","356","1247","1256"], Fraction(17, 15)),
    "F*":   (["123","145","167","246","257","1347","1356","2347","2356","3456","3457","3467","3567"], Fraction(8, 7)),
    "Fhat": (["123","145","167","246","257","347","1256","1356","2356","3456","3567"], Fraction(23, 20)),
    "Q":    (["123","145","167","246","257","347","1247","1256","1356","2356","3456","3567"], Fraction(17, 15)),
    "Q*":   (["123","145","167","246","257","1247","1347","1356","2347","2356","3456","3457","3467","3567"], Fraction(8, 7)),
}

def get_aut_group(min_auth_strs):
    mq = {frozenset(int(c) for c in s) for s in min_auth_strs}
    auts = []
    for p in itertools.permutations(range(1, 8)):
        full = (0,) + p
        if all(frozenset(full[x] for x in q) in mq for q in mq):
            auts.append(full)
    return auts, [sum(1<<int(c) for c in s) for s in min_auth_strs]

def build_block(g8, base_orb, steps, extra_perms=None):
    n_vars = 8 + sum(len(s[0]) for s in steps)
    def apply_p_mask(p, m):
        r = 0; x = m
        while x:
            lb = x & -x; r |= (1 << p[lb.bit_length() - 1]); x ^= lb
        return r
    valid_perms = []
    for g in g8:
        ext = list(g); ok = True; cur = 8
        for src_blocks, cond_vars in steps:
            if sorted(ext[v] for v in cond_vars) != sorted(cond_vars): ok = False; break
            s_imgs = [apply_p_mask(ext, b) for b in src_blocks]
            if sorted(s_imgs) != sorted(src_blocks): ok = False; break
            for b_img in s_imgs: ext.append(cur + src_blocks.index(b_img))
            cur += len(src_blocks)
        if ok: valid_perms.append(tuple(ext))
    if extra_perms:
        for ep in extra_perms: valid_perms.append(tuple(ep))
    group = {tuple(range(n_vars))}; q = [tuple(range(n_vars))]
    while q:
        g = q.pop()
        for p in valid_perms:
            ng = tuple(p[g[i]] for i in range(n_vars))
            if ng not in group: group.add(ng); q.append(ng)
    group = list(group)
    N = 1 << n_vars
    orb = [-1] * N; n_orb = 0
    for m in range(1, N):
        if orb[m] != -1: continue
        oid = n_orb; n_orb += 1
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
    ub_set = set(); all_m = N - 1
    for i in range(n_vars):
        o1, o2 = orb[all_m ^ (1<<i)], orb[all_m]
        if o1 != o2: ub_set.add(((o1, 1), (o2, -1)))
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
                if items: ub_set.add(items)
                if A == 0: break
                A = (A - 1) & rem
    eq_set = set(); cur = 8
    for src_blocks, cond_vars in steps:
        nb = len(src_blocks); new_vars = list(range(cur, cur + nb)); nc = len(cond_vars)
        for sc in range(1 << nc):
            bm = sum((1 << cond_vars[k]) for k in range(nc) if (sc >> k) & 1)
            for s1 in range(1 << nb):
                for s2 in range(1 << nb):
                    m1 = bm; m2 = bm
                    for k in range(nb):
                        if (s1 >> k) & 1: m1 |= (1 << new_vars[k]); m2 |= src_blocks[k]
                        if (s2 >> k) & 1: m1 |= src_blocks[k]; m2 |= (1 << new_vars[k])
                    if m1 != m2 and m1 > 0 and m2 > 0:
                        items = mk_eq([(m1, 1), (m2, -1)])
                        if items: eq_set.add(items)
        prev_all = (1 << cur) - 1; new_all = sum(1 << v for v in new_vars); cond_all = sum(1 << v for v in cond_vars)
        ci = mk_eq([(prev_all | new_all, 1), (cond_all, 1), (prev_all, -1), (new_all | cond_all, -1)])
        if ci: eq_set.add(ci)
        cur += nb
    couplings = list({(orb[m], base_orb[m]) for m in range(1, 256)})
    return n_orb, list(ub_set), list(eq_set), couplings, len(group)
