# Certified World-Record Information Ratio Lower Bounds for Non-Representable Rank-4 Matroid Secret-Sharing Ports

Companion verification repository for **Lluis Eriksson**, *"Resolution--Multiplicity Duality in Coupled Copy-Lemma Projections: Certified World-Record Information Ratio Lower Bounds for Non-Representable Rank-4 Matroid Secret-Sharing Ports"* (2026).

## Main Results

We simultaneously break the standing lower bounds of Gurpinar (ISIT 2022, Theorem 2; *Kybernetika* 60(5), pp. 553-575, 2024, Theorem 4.2; extended preprint `arXiv:2310.09232`, Theorem 4.6) on three classic non-representable rank-4 8-element matroid ports by coupling the projected 12-variable Shannon--Copy-Lemma relaxations $\mathcal{P}_{B_1}$ (single-copy unlumped) and $\mathcal{P}_{B_2}$ (two-copy lumped pairs) on the shared $G_8$-symmetrized base polymatroid cone $\Gamma_8 / G_8$:

| Port | Matroid | Standing Record (Gurpinar 2022/2024) | Solo $\mathcal{P}_{B_1}$ | Solo $\mathcal{P}_{B_2}$ | **Coupled $\mathcal{P}_{B_1} \cap \mathcal{P}_{B_2}$ (This Work)** | Exact Gain |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| $A$ | $\operatorname{port}(AG(3,2)')$ | $57/50 = 1.14000$ | $57/50$ | $17/15$ | **$202/177 \approx 1.14124$** | $+11/8850$ |
| $F$ | $\operatorname{port}(F_8)$ | $17/15 \approx 1.13333$ | $17/15$ | $17/15$ | **$25/22 \approx 1.13636$** | $+1/330$ |
| $Q$ | $\operatorname{port}(Q_8)$ | $17/15 \approx 1.13333$ | $26/23$ | $17/15$ | **$67/59 \approx 1.13559$** | $+2/885$ |

All nine LP optima exhibit **strict coupling synergy** ($\operatorname{opt}(\mathcal{P}_{B_1} \cap \mathcal{P}_{B_2}) > \max(\operatorname{opt}(\mathcal{P}_{B_1}), \operatorname{opt}(\mathcal{P}_{B_2}))$) and are certified with **exact zero duality gap** by **18 exact integer primal and zero-slack dual certificates** ($|S|=0$; block stabilizer orders $|G_{B_1}|, |G_{B_2}|$ equal $(4,8)$ for $A$, $(2,2)$ for $F$, and $(1,2)$ for $Q$).

## Three-Layer Verification

### 1. Pure-Stdlib Zero-Float Verifier (`AST=(0,0,0,0)`)
```bash
python3 verify_matroid_ss_zero_float.py
```
Verifies all **18 exact strong-duality certificates** (9 exact duals + 9 exact primals) from semantic constraint tags and executes 12 planted negative controls on each of $A, F, Q$ (**36/36** mutations rejected).

### 2. Code-Independent `pytest` + `SymPy` Suite
```bash
pytest -q -W error test_matroid_ss.py
```
Independently reconstructs all symmetry groups (with subgroup closure checks) and orbits without importing Layer 1 orbit helpers, and re-verifies all 18 certificates in `sympy.Rational`.

### 3. Standalone Pure-`Init` Lean 4.36.0 Kernel Proofs
```bash
cd lean
export LEAN_PATH="$PWD"
lean -DwarningAsError=true -o MatroidSSCore.olean MatroidSSCore.lean
lean -DwarningAsError=true -o CertA.olean CertA.lean
lean -DwarningAsError=true -o CertF.olean CertF.lean
lean -DwarningAsError=true -o CertQ.olean CertQ.lean
lean -DwarningAsError=true -o MatroidSSWorldRecords.olean MatroidSSWorldRecords.lean
lean -DwarningAsError=true AuditAxioms.lean
```
Zero Mathlib, zero `sorry`, zero `native_decide`; `#print axioms` reports strictly the standard Lean core axioms `[propext, Classical.choice, Quot.sound]` (and `[propext]` for the three symmetry-group validity theorems).

## License

MIT License (see `LICENSE`).
