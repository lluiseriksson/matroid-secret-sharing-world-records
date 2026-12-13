# Certified World-Record Information Ratio Lower Bounds for Non-Representable Rank-4 Matroid Secret-Sharing Ports

Companion verification repository for **Lluis Eriksson**, *"Resolution--Multiplicity Duality in Coupled Copy-Lemma Projections: Certified World-Record Information Ratio Lower Bounds for Non-Representable Rank-4 Matroid Secret-Sharing Ports"* (2026).

## Main Results

We simultaneously break the standing lower bounds of Gurpinar (ISIT 2022; *Kybernetika* 60(5), 2024, Theorem 4.6) on three classic non-representable rank-4 8-element matroid ports by coupling a 12-variable single-copy unlumped block ($B_1$) with a 12-variable two-copy lumped-pair block ($B_2$) onto the shared 8-variable symmetry-reduced base entropy cone:

| Port | Matroid | Standing Record (Gurpinar 2022/2024) | Solo $B_1$ | Solo $B_2$ | **Coupled $B_1 \cap B_2$ (This Work)** | Exact Gain |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| $A$ | $\operatorname{port}(AG(3,2)')$ | $57/50 = 1.14000$ | $57/50$ | $17/15$ | **$202/177 \approx 1.14124$** | $+11/8850$ |
| $F$ | $\operatorname{port}(F_8)$ | $17/15 \approx 1.13333$ | $17/15$ | $17/15$ | **$25/22 \approx 1.13636$** | $+1/330$ |
| $Q$ | $\operatorname{port}(Q_8)$ | $17/15 \approx 1.13333$ | $26/23$ | $17/15$ | **$67/59 \approx 1.13559$** | $+2/885$ |

All three bounds exhibit **strict super-additivity** ($\operatorname{opt}(B_1 \cap B_2) > \max(\operatorname{opt}(B_1), \operatorname{opt}(B_2))$), certified unconditionally by six exact integer primal single-block witnesses and three zero-slack ($|S|=0$) exact integer Farkas dual certificates.

## Three-Layer Independent Verification

### 1. Pure-Stdlib Zero-Float Verifier (`AST=(0,0,0,0)`)
```bash
python3 verify_matroid_ss_zero_float.py
```
Independently re-derives $\operatorname{Aut}(\Gamma)$, $G_{B_1}$, $G_{B_2}$, and all orbit maps from the minimal authorized sets, validates every semantic constraint tag, checks exact integer column cancellation, checks all 6 exact integer primal witnesses against every elementary Shannon and Copy-Lemma constraint, and executes 12 planted negative controls on each port.

### 2. `pytest` + Independent `SymPy` Cross-Verification
```bash
pytest -q -W error test_matroid_ss.py
```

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
Zero Mathlib, zero `sorry`, zero `native_decide`; `#print axioms` reports strictly the standard Lean core axioms `[propext, Classical.choice, Quot.sound]` (and `[propext]` for the symmetry-group validity theorems).

## License

MIT License (see `LICENSE`).
