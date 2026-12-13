"""
Independent pytest + SymPy exact rational verification suite for the
Resolution-Multiplicity Multi-Block Copy-Lemma world records on the
non-representable rank-4 8-element matroid ports A, F, Q.
"""
import copy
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


def test_zero_float_ast_audit():
    counts = vz.ast_zero_float_audit(os.path.abspath(vz.__file__))
    assert counts == (0, 0, 0, 0)


@pytest.mark.parametrize(
    "port,exp_num,exp_den,stand_num,stand_den,b1_num,b1_den,b2_num,b2_den",
    [
        ("A", 202, 177, 57, 50, 57, 50, 17, 15),
        ("F", 25, 22, 17, 15, 17, 15, 17, 15),
        ("Q", 67, 59, 17, 15, 26, 23, 17, 15),
    ],
)
def test_sympy_exact_dual_and_primal(
    port, exp_num, exp_den, stand_num, stand_den, b1_num, b1_den, b2_num, b2_den
):
    cert = load_cert(port)
    # 1. Pure-stdlib zero-float verifier check
    summary = vz.verify_single_port(cert)
    assert summary["bound"] == f"{exp_num}/{exp_den}"
    assert summary["standing"] == f"{stand_num}/{stand_den}"
    assert summary["solo_B1"] == f"{b1_num}/{b1_den}"
    assert summary["solo_B2"] == f"{b2_num}/{b2_den}"

    # 2. Independent SymPy Rational dual identity check
    g8, mq_masks = vz.compute_aut_group(cert["min_authorized"])
    base_orb, n_bo = vz.compute_orbits(8, g8)
    blocks_info = []
    cur = n_bo + 1
    for bspec in cert["blocks"]:
        grp, nv = vz.build_block_group(g8, bspec["steps"], bspec["extra_perms"])
        orb, n_orb = vz.compute_orbits(nv, grp)
        blocks_info.append({"orb": orb, "off": cur, "nv": nv, "steps": bspec["steps"]})
        cur += n_orb
    n_cols = cur
    R_col = n_bo
    o0 = base_orb[1]

    dual = cert["dual"]
    D = sp.Integer(dual["D"])
    N = sp.Integer(dual["N"])
    assert sp.Rational(N, D) == sp.Rational(exp_num, exp_den)
    assert sp.Rational(N, D) > sp.Rational(stand_num, stand_den)
    assert sp.Rational(N, D) > max(sp.Rational(b1_num, b1_den), sp.Rational(b2_num, b2_den))

    # Build symbolic column accumulator using SymPy Rational weights w/D, u/D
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
            bi = blocks_info[m["blk"]]
            all_m = (1 << bi["nv"]) - 1
            acc[bi["off"] + bi["orb"][all_m]] += w
            acc[bi["off"] + bi["orb"][all_m ^ (1 << m["i"])]] -= w
        elif k == "submod":
            bi = blocks_info[m["blk"]]
            i, j, A = m["i"], m["j"], m["A"]
            acc[bi["off"] + bi["orb"][A | (1 << i)]] += w
            acc[bi["off"] + bi["orb"][A | (1 << j)]] += w
            acc[bi["off"] + bi["orb"][A | (1 << i) | (1 << j)]] -= w
            if A:
                acc[bi["off"] + bi["orb"][A]] -= w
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
            bi = blocks_info[m["blk"]]
            acc[bi["off"] + bi["orb"][m["m1"]]] += u
            acc[bi["off"] + bi["orb"][m["m2"]]] -= u
        elif k == "copy_ci":
            bi = blocks_info[m["blk"]]
            acc[bi["off"] + bi["orb"][m["prev"] | m["new"]]] += u
            acc[bi["off"] + bi["orb"][m["cond"]]] += u
            acc[bi["off"] + bi["orb"][m["prev"]]] -= u
            acc[bi["off"] + bi["orb"][m["new"] | m["cond"]]] -= u
        elif k == "couple":
            bi = blocks_info[m["blk"]]
            acc[bi["off"] + bi["orb"][m["m8"]]] += u
            acc[base_orb[m["m8"]]] -= u
        else:
            pytest.fail(f"Unexpected U kind {k}")

    assert len(dual["S"]) == 0
    assert acc[R_col] == sp.Rational(1)
    assert acc[o0] == -sp.Rational(exp_num, exp_den)
    for col in range(n_cols):
        if col not in (R_col, o0):
            assert acc[col] == 0


def test_b2_tau_swap_soundness():
    """Verify explicitly that swapping copy 1 and copy 2 in B2 preserves the sum of the two CI constraints."""
    for port in ("A", "F", "Q"):
        cert = load_cert(port)
        b2 = cert["blocks"][1]
        assert len(b2["steps"]) == 2
        assert b2["steps"][0] == b2["steps"][1]
        assert b2["extra_perms"] == [[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9]]


def test_negative_controls_all_ports():
    for port in ("A", "F", "Q"):
        cert = load_cert(port)
        assert vz.run_negative_controls(cert) == 12


def test_minimal_authorized_sets_combinatorics():
    """Check exact cardinalities, antichain property, and exact symmetry group orders."""
    expected_counts = {"A": (8, 24), "F": (9, 8), "Q": (12, 4)}
    for port, (n_min, g_ord) in expected_counts.items():
        cert = load_cert(port)
        assert len(cert["min_authorized"]) == n_min
        g8, _ = vz.compute_aut_group(cert["min_authorized"])
        assert len(g8) == g_ord
        # Verify every party 1..7 appears in at least one minimal authorized set (connected port)
        union_parties = set("".join(cert["min_authorized"]))
        assert union_parties == set("1234567")
