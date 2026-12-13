#!/usr/bin/env python3
"""Generate fast-elaborating pure-Init Lean 4.36.0 certificate modules CertA, CertF, CertQ."""
import json, os
import verify_matroid_ss_zero_float as vz

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(BASE_DIR, "certificates")
LEAN_DIR = os.path.join(BASE_DIR, "lean")
os.makedirs(LEAN_DIR, exist_ok=True)

DEPTH = 13

def build_nattree_dict(d_map, depth=DEPTH):
    if not d_map:
        return ".empty"
    if depth == 0:
        assert len(d_map) == 1 and 0 in d_map
        return f"(.leaf {d_map[0]})"
    left = {}
    right = {}
    for k, v in d_map.items():
        if k % 2 == 0:
            left[k // 2] = v
        else:
            right[k // 2] = v
    return f"(.node {build_nattree_dict(left, depth - 1)} {build_nattree_dict(right, depth - 1)})"

def emit_split_nattree(name, d_map, depth=DEPTH):
    """Split a depth-13 NatTree into 8 depth-10 sub-definitions for instant elaboration."""
    buckets = [{} for _ in range(8)]
    for k, v in d_map.items():
        b0 = k & 1
        b1 = (k >> 1) & 1
        b2 = (k >> 2) & 1
        idx = b0 * 4 + b1 * 2 + b2
        buckets[idx][k >> 3] = v
    lines = []
    for idx in range(8):
        lines.append(f"private def {name}_{idx} : NatTree := {build_nattree_dict(buckets[idx], depth - 3)}")
    lines.append(
        f"def {name} : NatTree := .node (.node (.node {name}_0 {name}_1) (.node {name}_2 {name}_3)) "
        f"(.node (.node {name}_4 {name}_5) (.node {name}_6 {name}_7))"
    )
    return "\n".join(lines)

def emit_chunked_list(name, ty, items, chunk_size=150):
    chunks = [items[i:i + chunk_size] for i in range(0, len(items), chunk_size)]
    lines = []
    cnames = []
    for ci, ch in enumerate(chunks):
        cn = f"{name}_c{ci}"
        cnames.append(cn)
        lines.append(f"private def {cn} : List ({ty}) := [\n" + ",\n".join(ch) + "\n]")
    lines.append(f"def {name} : List ({ty}) := " + " ++ ".join(cnames))
    return "\n".join(lines)

def compute_orbits_and_witnesses(n_vars, group):
    N = 1 << n_vars
    orb = [-1] * N
    wit_g = [-1] * N
    reps = {}
    n_orb = 0
    for m in range(1, N):
        if orb[m] != -1:
            continue
        oid = n_orb
        n_orb += 1
        reps[oid] = m
        for gi, g in enumerate(group):
            m2 = vz.apply_perm(m, g)
            if orb[m2] == -1:
                orb[m2] = oid
                wit_g[m2] = gi
    for m in range(1, N):
        assert vz.apply_perm(reps[orb[m]], group[wit_g[m]]) == m
    return orb, wit_g, reps, n_orb

def fmt_list_nat(lst):
    return "[" + ", ".join(str(x) for x in lst) + "]"

def fmt_group(grp):
    return "[\n  " + ",\n  ".join(fmt_list_nat(g) for g in grp) + "\n]"

def fmt_steps(steps):
    out = []
    cur = 8
    for src_blocks, cond_vars in steps:
        out.append(f"{{ prevVars := {cur}, srcBlocks := {fmt_list_nat(src_blocks)}, condVars := {fmt_list_nat(cond_vars)} }}")
        cur += len(src_blocks)
    return "[" + ", ".join(out) + "]"

def generate_port(port):
    with open(os.path.join(CERT_DIR, f"cert_{port}.json"), "r") as fh:
        cert = json.load(fh)
    g8, mq_masks = vz.compute_aut_group(cert["min_authorized"])
    orb0, wit0, rep0, n_bo = compute_orbits_and_witnesses(8, g8)

    b1_spec = cert["blocks"][0]
    b2_spec = cert["blocks"][1]
    gB1, _ = vz.build_block_group(g8, b1_spec["steps"], b1_spec["extra_perms"])
    gB2, _ = vz.build_block_group(g8, b2_spec["steps"], b2_spec["extra_perms"])
    orb1, wit1, rep1, n_o1 = compute_orbits_and_witnesses(12, gB1)
    orb2, wit2, rep2, n_o2 = compute_orbits_and_witnesses(12, gB2)

    assert n_bo == cert["n_base_orb"]
    assert n_o1 == b1_spec["n_orb"] and n_o2 == b2_spec["n_orb"]

    def w0(m): return f"({orb0[m]}, {wit0[m]})"
    def w1(m): return f"({orb1[m]}, {wit1[m]})"
    def w2(m): return f"({orb2[m]}, {wit2[m]})"
    def wb(blk, m): return w1(m) if blk == 0 else w2(m)

    dual = cert["dual"]
    ineq_lines = []
    for e in dual["W"]:
        w = e["weight"]
        m = e["meta"]
        k = m["kind"]
        if k == "share_bound":
            p = m["party"]
            ineq_lines.append(f"  ({w}, .shareBound {p} {w0(1 << p)})")
        elif k == "mono":
            blk = m["blk"]; i = m["i"]
            ineq_lines.append(f"  ({w}, .mono {blk} {i} {wb(blk, 4095 - (1 << i))} {wb(blk, 4095)})")
        elif k == "submod":
            blk = m["blk"]; i = m["i"]; j = m["j"]; A = m["A"]
            wA = "(0, 0)" if A == 0 else wb(blk, A)
            ineq_lines.append(
                f"  ({w}, .submod {blk} {i} {j} {A} {wA} {wb(blk, A | (1 << i))} {wb(blk, A | (1 << j))} {wb(blk, A | (1 << i) | (1 << j))})"
            )
        else:
            raise ValueError(k)

    eq_lines = []
    for e in dual["U"]:
        u = e["weight"]
        m = e["meta"]
        k = m["kind"]
        if k == "auth":
            V = m["V"]
            eq_lines.append(f"  ({u}, .auth {V} {w0(V | 1)} {w0(V)})")
        elif k == "unauth":
            V = m["V"]
            eq_lines.append(f"  ({u}, .unauth {V} {w0(V | 1)} {w0(V)} {w0(1)})")
        elif k == "copy_marg":
            blk = m["blk"]; sidx = m["step"]; s1 = m["s_mask"]; bm = m["w_mask"]
            eq_lines.append(f"  ({u}, .copyMarg {blk} {sidx} {s1} {bm} {wb(blk, m['m1'])} {wb(blk, m['m2'])})")
        elif k == "copy_ci":
            blk = m["blk"]; sidx = m["step"]
            pn = m["prev"] | m["new"]; cc = m["cond"]; pp = m["prev"]; nc = m["new"] | m["cond"]
            eq_lines.append(f"  ({u}, .copyCI {blk} {sidx} {wb(blk, pn)} {wb(blk, cc)} {wb(blk, pp)} {wb(blk, nc)})")
        elif k == "couple":
            blk = m["blk"]; m8 = m["m8"]
            eq_lines.append(f"  ({u}, .couple {blk} {m8} {wb(blk, m8)} {w0(m8)})")
        else:
            raise ValueError(k)

    t_num = dual["target_num"]; t_den = dual["target_den"]
    D = dual["D"]; N = dual["N"]; scale = dual["scale"]
    s_num, s_den = cert["standing_record"]
    b1_num = cert["primal_solo_B1"]["exp_num"]; b1_den = cert["primal_solo_B1"]["exp_den"]
    b2_num = cert["primal_solo_B2"]["exp_num"]; b2_den = cert["primal_solo_B2"]["exp_den"]

    code = f"""import MatroidSSCore

/-!
# Cert{port}: Lean 4.36.0 Kernel-Verified World Record for Matroid Port `{port}`
  sigma({port}) >= {t_num}/{t_den}  (strictly beats standing record {s_num}/{s_den}, Gurpinar 2022/2024)
  Strict coupling synergy: {t_num}/{t_den} > max(B1={b1_num}/{b1_den}, B2={b2_num}/{b2_den}).
  Exact integer Farkas identity: {N} * H(S_0) <= {D} * R (scale = {scale}, |W| = {len(ineq_lines)}, |U| = {len(eq_lines)}).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 40000000

namespace MatroidSS.Port{port}

def minAuth{port} : List Nat := {fmt_list_nat(mq_masks)}
def g8_{port} : List (List Nat) := {fmt_group(g8)}
def gB1_{port} : List (List Nat) := {fmt_group(gB1)}
def gB2_{port} : List (List Nat) := {fmt_group(gB2)}
def steps1_{port} : List CopyStep := {fmt_steps(b1_spec["steps"])}
def steps2_{port} : List CopyStep := {fmt_steps(b2_spec["steps"])}

{emit_split_nattree(f"rep0_{port}", rep0)}

{emit_split_nattree(f"rep1_{port}", rep1)}

{emit_split_nattree(f"rep2_{port}", rep2)}

{emit_chunked_list(f"ineqs_{port}", "Int × IneqRule", ineq_lines, 150)}

{emit_chunked_list(f"eqs_{port}", "Int × EqRule", eq_lines, 150)}

def cert{port} : DualCert := {{
  minAuth := minAuth{port}
  g8      := g8_{port}
  gB1     := gB1_{port}
  gB2     := gB2_{port}
  steps1  := steps1_{port}
  steps2  := steps2_{port}
  rep0    := rep0_{port}
  rep1    := rep1_{port}
  rep2    := rep2_{port}
  rCol    := {cert["R_col"]}
  o0      := {orb0[1]}
  off1    := {cert["offs"][0]}
  off2    := {cert["offs"][1]}
  nCols   := {cert["n_cols"]}
  D       := {D}
  N       := {N}
  ineqs   := ineqs_{port}
  eqs     := eqs_{port}
}}

theorem cert{port}_valid : verifyDualCert cert{port} = true := by
  decide

/-- **World-Record Theorem for Matroid Port `{port}`**:
    Every symmetry-averaged multi-block coupled secret-sharing scheme for `{port}`
    satisfies `{t_num} * H(S_0) <= {t_den} * R`. -/
theorem matroid_{port}_world_record
    (S : SymMultiBlockScheme minAuth{port} g8_{port} gB1_{port} gB2_{port} steps1_{port} steps2_{port}) :
    ({t_num} : Int) * S.h0 1 ≤ ({t_den} : Int) * S.R := by
  have h := verifyDualCert_sound cert{port} cert{port}_valid S
  change ({N} : Int) * S.h0 1 ≤ ({D} : Int) * S.R at h
  omega

/-- Strict improvement over standing record {s_num}/{s_den} (Gurpinar ISIT 2022 / Kybernetika 2024 Thm 4.2 / arXiv:2310.09232 Thm 4.6). -/
theorem matroid_{port}_beats_standing :
    ({t_num} : Nat) * {s_den} > {s_num} * {t_den} := by
  decide

/-- Strict coupling synergy over single-block ceilings B1={b1_num}/{b1_den} and B2={b2_num}/{b2_den}. -/
theorem matroid_{port}_superadditive :
    ({t_num} : Nat) * {b1_den} > {b1_num} * {t_den} ∧
    ({t_num} : Nat) * {b2_den} > {b2_num} * {t_den} := by
  decide

end MatroidSS.Port{port}
"""
    out_path = os.path.join(LEAN_DIR, f"Cert{port}.lean")
    with open(out_path, "w") as fh:
        fh.write(code)
    print(f"Generated {out_path} ({os.path.getsize(out_path)//1024} KB, |W|={len(ineq_lines)}, |U|={len(eq_lines)})")

for p in ("A", "F", "Q"):
    generate_port(p)
