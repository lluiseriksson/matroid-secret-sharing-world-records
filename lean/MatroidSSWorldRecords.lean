import MatroidSSCore
import CertA
import CertF
import CertQ

/-!
# MatroidSSWorldRecords: Master Lean 4.36.0 Verification of Three Simultaneous
# World-Record Secret-Sharing Information Ratio Lower Bounds

Proves unconditionally in pure `Init` Lean 4.36.0 (zero Mathlib, zero `sorry`,
zero `native_decide`, standard Lean core axioms only):
  1. Port A = port(AG(3,2)') : 202 * H(S_0) <= 177 * R  (beats 57/50, Gurpinar 2022/2024)
  2. Port F = port(F_8)      :  25 * H(S_0) <=  22 * R  (beats 17/15, Gurpinar 2022/2024)
  3. Port Q = port(Q_8)      :  67 * H(S_0) <=  59 * R  (beats 17/15, Gurpinar 2022/2024)
along with strict improvement over Gurpinar (ISIT 2022 / Kybernetika 2024 Thm 4.2 / arXiv:2310.09232 Thm 4.6),
strict coupling synergy over single-block ceilings, kernel verification of all base
and block symmetry groups, and the Shannon-level 2-copy CI swap-invariance lemma.
-/

namespace MatroidSS

def checkBaseAutGroup (minAuth : List Nat) (g8 : List (List Nat)) : Bool :=
  g8.all (fun g =>
    isPermOn 8 g &&
    listGetD g 0 99 == 0 &&
    minAuth.all (fun q => minAuth.contains (applyPerm 8 g q)))

def checkB1Group (g8 gB1 : List (List Nat)) (st : CopyStep) : Bool :=
  let condMask := maskOfVars st.condVars
  gB1.all (fun g =>
    isPermOn 12 g &&
    g8.contains (g.take 8) &&
    applyPerm 12 g condMask == condMask &&
    (List.range st.srcBlocks.length).all (fun k =>
      let sb := listGetD st.srcBlocks k 0
      let img := applyPerm 12 g sb
      let targetIdx := listGetD g (8 + k) 99
      targetIdx ≥ 8 && targetIdx < 8 + st.srcBlocks.length &&
      listGetD st.srcBlocks (targetIdx - 8) 0 == img))

def checkB2Group (g8 gB2 : List (List Nat)) (st : CopyStep) : Bool :=
  let condMask := maskOfVars st.condVars
  let nb := st.srcBlocks.length
  gB2.all (fun g =>
    isPermOn 12 g &&
    g8.contains (g.take 8) &&
    applyPerm 12 g condMask == condMask &&
    let baseImgOk (copyBase : Nat) (targetBase : Nat) : Bool :=
      (List.range nb).all (fun k =>
        let sb := listGetD st.srcBlocks k 0
        let img := applyPerm 12 g sb
        let tIdx := listGetD g (copyBase + k) 99
        tIdx ≥ targetBase && tIdx < targetBase + nb &&
        listGetD st.srcBlocks (tIdx - targetBase) 0 == img)
    (baseImgOk 8 8 && baseImgOk (8 + nb) (8 + nb)) ||
    (baseImgOk 8 (8 + nb) && baseImgOk (8 + nb) 8))

theorem groups_A_valid :
    checkBaseAutGroup PortA.minAuthA PortA.g8_A = true ∧
    checkB1Group PortA.g8_A PortA.gB1_A (listGetD PortA.steps1_A 0 ⟨0, [], []⟩) = true ∧
    checkB2Group PortA.g8_A PortA.gB2_A (listGetD PortA.steps2_A 0 ⟨0, [], []⟩) = true := by
  decide

theorem groups_F_valid :
    checkBaseAutGroup PortF.minAuthF PortF.g8_F = true ∧
    checkB1Group PortF.g8_F PortF.gB1_F (listGetD PortF.steps1_F 0 ⟨0, [], []⟩) = true ∧
    checkB2Group PortF.g8_F PortF.gB2_F (listGetD PortF.steps2_F 0 ⟨0, [], []⟩) = true := by
  decide

theorem groups_Q_valid :
    checkBaseAutGroup PortQ.minAuthQ PortQ.g8_Q = true ∧
    checkB1Group PortQ.g8_Q PortQ.gB1_Q (listGetD PortQ.steps1_Q 0 ⟨0, [], []⟩) = true ∧
    checkB2Group PortQ.g8_Q PortQ.gB2_Q (listGetD PortQ.steps2_Q 0 ⟨0, [], []⟩) = true := by
  decide

theorem all_three_world_records
    (SA : SymMultiBlockScheme PortA.minAuthA PortA.g8_A PortA.gB1_A PortA.gB2_A PortA.steps1_A PortA.steps2_A)
    (SF : SymMultiBlockScheme PortF.minAuthF PortF.g8_F PortF.gB1_F PortF.gB2_F PortF.steps1_F PortF.steps2_F)
    (SQ : SymMultiBlockScheme PortQ.minAuthQ PortQ.g8_Q PortQ.gB1_Q PortQ.gB2_Q PortQ.steps1_Q PortQ.steps2_Q) :
    (202 : Int) * SA.h0 1 ≤ 177 * SA.R ∧
    (25  : Int) * SF.h0 1 ≤ 22  * SF.R ∧
    (67  : Int) * SQ.h0 1 ≤ 59  * SQ.R :=
  ⟨PortA.matroid_A_world_record SA,
   PortF.matroid_F_world_record SF,
   PortQ.matroid_Q_world_record SQ⟩

end MatroidSS
