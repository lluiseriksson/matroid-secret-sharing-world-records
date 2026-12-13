/-!
# MatroidSSCore: Pure-`Init` Lean 4.36.0 Kernel Engine for Multi-Block
# Copy-Lemma Secret-Sharing Lower Bounds (Resolution-Multiplicity Duality)

Zero `import` (pure `Init`), zero `sorry`, zero `native_decide`, standard Lean core axioms only.
-/

namespace MatroidSS

/-! ## 1. Bitmask and Permutation Primitives -/

def bitSet (m i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

def applyPermLoop (g : List Nat) (m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    match g with
    | [] => acc
    | gi :: gs =>
      let acc' := if m % 2 == 1 then acc + (2 ^ gi) else acc
      applyPermLoop gs (m / 2) n acc'

def applyPerm (nVars : Nat) (g : List Nat) (m : Nat) : Nat :=
  applyPermLoop g m nVars 0

def listGetD {α : Type} (l : List α) (i : Nat) (d : α) : α :=
  match l, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD xs n d

def isPermOn (nVars : Nat) (g : List Nat) : Bool :=
  g.length == nVars &&
  (List.range nVars).all (fun i =>
    let gi := listGetD g i nVars
    gi < nVars) &&
  (List.range nVars).all (fun y =>
    (List.range nVars).any (fun i => listGetD g i nVars == y))

def isAuthMask (minAuth : List Nat) (vMask : Nat) : Bool :=
  minAuth.any (fun q => (vMask &&& q) == q)

/-! ## 2. Pure-`Init` Depth-`d` Binary Trees (O(d) Kernel Lookup & Accumulation) -/

inductive NatTree where
  | empty : NatTree
  | leaf  : Nat → NatTree
  | node  : NatTree → NatTree → NatTree

def NatTree.get : Nat → Nat → NatTree → Nat
  | _, _, .empty => 0
  | _, _, .leaf v => v
  | 0, _, .node _ _ => 0
  | d + 1, k, .node l r =>
    if k % 2 == 0 then NatTree.get d (k / 2) l
    else NatTree.get d (k / 2) r

inductive CoeffTree where
  | zero : CoeffTree
  | leaf : Int → CoeffTree
  | node : CoeffTree → CoeffTree → CoeffTree

def CoeffTree.add : Nat → Nat → Int → CoeffTree → CoeffTree
  | 0, _, v, .zero => .leaf v
  | 0, _, v, .leaf x => .leaf (x + v)
  | 0, _, v, .node _ _ => .leaf v
  | d + 1, k, v, .zero =>
    if k % 2 == 0 then .node (CoeffTree.add d (k / 2) v .zero) .zero
    else .node .zero (CoeffTree.add d (k / 2) v .zero)
  | d + 1, k, v, .leaf _ =>
    if k % 2 == 0 then .node (CoeffTree.add d (k / 2) v .zero) .zero
    else .node .zero (CoeffTree.add d (k / 2) v .zero)
  | d + 1, k, v, .node l r =>
    if k % 2 == 0 then .node (CoeffTree.add d (k / 2) v l) r
    else .node l (CoeffTree.add d (k / 2) v r)

def CoeffTree.isAllZero : CoeffTree → Bool
  | .zero => true
  | .leaf v => v == 0
  | .node l r => l.isAllZero && r.isAllZero

def CoeffTree.eval (f : Nat → Int) : Nat → Nat → Nat → CoeffTree → Int
  | _, _, _, .zero => 0
  | 0, base, _, .leaf v => v * f base
  | _ + 1, _, _, .leaf _ => 0
  | 0, _, _, .node _ _ => 0
  | d + 1, base, step, .node l r =>
    CoeffTree.eval f d base (2 * step) l +
    CoeffTree.eval f d (base + step) (2 * step) r

/-! ### Exact Soundness Theorems for `CoeffTree` -/

theorem eval_of_isAllZero (f : Nat → Int) :
    ∀ (d base step : Nat) (t : CoeffTree),
      t.isAllZero = true → CoeffTree.eval f d base step t = 0
  | d, _, _, .zero, _ => by cases d <;> rfl
  | 0, base, _, .leaf v, h => by
    simp [CoeffTree.isAllZero] at h
    simp [CoeffTree.eval, h]
  | d + 1, _, _, .leaf _, _ => rfl
  | 0, _, _, .node _ _, _ => rfl
  | d + 1, base, step, .node l r, h => by
    simp [CoeffTree.isAllZero] at h
    rcases h with ⟨hl, hr⟩
    simp [CoeffTree.eval, eval_of_isAllZero f d base (2 * step) l hl,
          eval_of_isAllZero f d (base + step) (2 * step) r hr]

private theorem mul_two_div_even (step k : Nat) (h : k % 2 = 0) :
    2 * step * (k / 2) = step * k := by
  have hk : 2 * (k / 2) = k := by omega
  calc 2 * step * (k / 2) = step * 2 * (k / 2) := by rw [Nat.mul_comm 2 step]
    _ = step * (2 * (k / 2)) := by rw [Nat.mul_assoc]
    _ = step * k := by rw [hk]

private theorem mul_two_div_odd (step k : Nat) (h : k % 2 = 1) :
    step + 2 * step * (k / 2) = step * k := by
  have hk : 1 + 2 * (k / 2) = k := by omega
  calc step + 2 * step * (k / 2) = step * 1 + step * (2 * (k / 2)) := by
        rw [Nat.mul_one, Nat.mul_comm 2 step, Nat.mul_assoc]
    _ = step * (1 + 2 * (k / 2)) := by rw [Nat.mul_add]
    _ = step * k := by rw [hk]

private theorem eval_add_zero (f : Nat → Int) :
    ∀ (d base step k : Nat) (v : Int),
      k < 2 ^ d →
      CoeffTree.eval f d base step (CoeffTree.add d k v .zero) =
      v * f (base + step * k)
  | 0, base, step, k, v, hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [CoeffTree.add, CoeffTree.eval]
  | d + 1, base, step, k, v, hk => by
    have hq : k / 2 < 2 ^ d := by omega
    by_cases hmod : k % 2 == 0
    · have hmod0 : k % 2 = 0 := by exact beq_iff_eq.mp hmod
      have heq : base + 2 * step * (k / 2) = base + step * k := by
        rw [mul_two_div_even step k hmod0]
      simp [CoeffTree.add, hmod, CoeffTree.eval, eval_add_zero f d base (2 * step) (k / 2) v hq, heq]
    · have hmod1 : k % 2 = 1 := by
        have hne : k % 2 ≠ 0 := fun he => hmod (beq_iff_eq.mpr he)
        omega
      have heq : base + step + 2 * step * (k / 2) = base + step * k := by
        rw [Nat.add_assoc, mul_two_div_odd step k hmod1]
      simp [CoeffTree.add, hmod, CoeffTree.eval, eval_add_zero f d (base + step) (2 * step) (k / 2) v hq, heq]

/-- Valid tree shape predicate: leaves only at depth 0, nodes only at depth > 0. -/
def CoeffTree.wf : Nat → CoeffTree → Prop
  | _, .zero => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ => False
  | d + 1, .node l r => l.wf d ∧ r.wf d

private theorem wf_zero (d : Nat) : CoeffTree.wf d .zero := by
  cases d <;> trivial

theorem wf_add : ∀ (d k : Nat) (v : Int) (t : CoeffTree),
    t.wf d → (CoeffTree.add d k v t).wf d
  | 0, _, _, .zero, _ => trivial
  | 0, _, _, .leaf _, _ => trivial
  | 0, _, _, .node _ _, h => False.elim h
  | d + 1, k, v, .zero, _ => by
    by_cases hmod : k % 2 == 0
    · simp [CoeffTree.add, hmod, CoeffTree.wf]
      exact wf_add d (k / 2) v .zero (wf_zero d)
    · simp [CoeffTree.add, hmod, CoeffTree.wf]
      exact wf_add d (k / 2) v .zero (wf_zero d)
  | d + 1, _, _, .leaf _, h => False.elim h
  | d + 1, k, v, .node l r, ⟨hl, hr⟩ => by
    by_cases hmod : k % 2 == 0
    · simp [CoeffTree.add, hmod, CoeffTree.wf]
      exact ⟨wf_add d (k / 2) v l hl, hr⟩
    · simp [CoeffTree.add, hmod, CoeffTree.wf]
      exact ⟨hl, wf_add d (k / 2) v r hr⟩

theorem eval_add (f : Nat → Int) :
    ∀ (d base step k : Nat) (v : Int) (t : CoeffTree),
      t.wf d → k < 2 ^ d →
      CoeffTree.eval f d base step (CoeffTree.add d k v t) =
      CoeffTree.eval f d base step t + v * f (base + step * k)
  | 0, base, step, k, v, .zero, _, hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [CoeffTree.add, CoeffTree.eval]
  | 0, base, step, k, v, .leaf x, _, hk => by
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0
    simp [CoeffTree.add, CoeffTree.eval, Int.add_mul]
  | 0, _, _, _, _, .node _ _, hwf, _ => False.elim hwf
  | d + 1, base, step, k, v, .zero, _, hk => by
    simp [CoeffTree.eval, eval_add_zero f (d + 1) base step k v hk]
  | d + 1, _, _, _, _, .leaf _, hwf, _ => False.elim hwf
  | d + 1, base, step, k, v, .node l r, ⟨hl, hr⟩, hk => by
    have hq : k / 2 < 2 ^ d := by omega
    by_cases hmod : k % 2 == 0
    · have hmod0 : k % 2 = 0 := beq_iff_eq.mp hmod
      have heq : base + 2 * step * (k / 2) = base + step * k := by
        rw [mul_two_div_even step k hmod0]
      simp [CoeffTree.add, hmod, CoeffTree.eval,
            eval_add f d base (2 * step) (k / 2) v l hl hq, heq]
      omega
    · have hmod1 : k % 2 = 1 := by
        have hne : k % 2 ≠ 0 := fun he => hmod (beq_iff_eq.mpr he)
        omega
      have heq : base + step + 2 * step * (k / 2) = base + step * k := by
        rw [Nat.add_assoc, mul_two_div_odd step k hmod1]
      simp [CoeffTree.add, hmod, CoeffTree.eval,
            eval_add f d (base + step) (2 * step) (k / 2) v r hr hq, heq]
      omega

/-! ## 3. Abstract Multi-Block Coupled Secret-Sharing Model -/

/-- A copy step copies `srcBlocks` (bitmasks in `0..2^prevVars-1`) into new variables
    `prevVars .. prevVars + srcBlocks.length - 1` conditionally independently over `condVars`. -/
structure CopyStep where
  prevVars  : Nat
  srcBlocks : List Nat
  condVars  : List Nat

def maskOfVars (vs : List Nat) : Nat :=
  vs.foldl (fun acc v => acc ||| (2 ^ v)) 0

def copyMasks (st : CopyStep) (sMask wMask : Nat) : Nat × Nat :=
  let rec go (k : Nat) : List Nat → Nat × Nat
    | [] => (wMask, wMask)
    | sb :: rest =>
      let (m1, m2) := go (k + 1) rest
      if (sMask / (2 ^ k)) % 2 == 1 then
        (m1 ||| (2 ^ (st.prevVars + k)), m2 ||| sb)
      else (m1, m2)
  go 0 st.srcBlocks

/-- Abstract 12-variable polymatroid satisfying Shannon monotonicity, submodularity,
    and Copy-Lemma marginal identity (17) + conditional independence (18) for `steps`. -/
structure BlockPolymatroid (nVars : Nat) (steps : List CopyStep) where
  h        : Nat → Int
  h_empty  : h 0 = 0
  h_mono   : ∀ i, i < nVars → h (((2 ^ nVars) - 1) - (2 ^ i)) ≤ h ((2 ^ nVars) - 1)
  h_submod : ∀ i j A, i < j → j < nVars → A < 2 ^ nVars →
               (A &&& (2 ^ i)) = 0 → (A &&& (2 ^ j)) = 0 →
               h A + h (A ||| (2 ^ i) ||| (2 ^ j)) ≤ h (A ||| (2 ^ i)) + h (A ||| (2 ^ j))
  h_marg   : ∀ st, st ∈ steps → ∀ sMask wMask,
               let condAll := maskOfVars st.condVars
               (wMask &&& condAll) = wMask →
               1 ≤ sMask → sMask < 2 ^ st.srcBlocks.length →
               let (m1, m2) := copyMasks st sMask wMask
               h m1 = h m2
  h_ci     : ∀ st, st ∈ steps →
               let prevAll := (2 ^ st.prevVars) - 1
               let newAll  := ((2 ^ st.srcBlocks.length) - 1) * (2 ^ st.prevVars)
               let condAll := maskOfVars st.condVars
               h (prevAll ||| newAll) + h condAll = h prevAll + h (newAll ||| condAll)

/-- Abstract symmetry-averaged multi-block coupled secret-sharing scheme for an
    access structure `minAuth` with symmetry groups `g8`, `gB1`, `gB2`. -/
structure SymMultiBlockScheme
    (minAuth : List Nat)
    (g8 gB1 gB2 : List (List Nat))
    (steps1 steps2 : List CopyStep) where
  R       : Int
  h0      : Nat → Int
  b1      : BlockPolymatroid 12 steps1
  b2      : BlockPolymatroid 12 steps2
  h0_sym  : ∀ g, g ∈ g8 → ∀ m, m < 256 → h0 (applyPerm 8 g m) = h0 m
  b1_sym  : ∀ g, g ∈ gB1 → ∀ m, m < 4096 → b1.h (applyPerm 12 g m) = b1.h m
  b2_sym  : ∀ g, g ∈ gB2 → ∀ m, m < 4096 → b2.h (applyPerm 12 g m) = b2.h m
  h0_share : ∀ k, 1 ≤ k → k ≤ 7 → h0 (2 ^ k) ≤ R
  h0_auth  : ∀ V, 2 ≤ V → V ≤ 254 → V % 2 = 0 →
               isAuthMask minAuth V = true → h0 (V ||| 1) = h0 V
  h0_unauth : ∀ V, 2 ≤ V → V ≤ 254 → V % 2 = 0 →
               isAuthMask minAuth V = false → h0 (V ||| 1) = h0 V + h0 1
  coup1   : ∀ m, 1 ≤ m → m ≤ 255 → b1.h m = h0 m
  coup2   : ∀ m, 1 ≤ m → m ≤ 255 → b2.h m = h0 m

/-! ## 4. Algebraic Symmetry-Invariance of the 2-Copy CI Swap (τ-Swap Lemma) -/

/-- Pure Shannon proof that for two conditionally independent copies `(Y1, Y2)` of a block
    given `Z`, the pair of Copy-Lemma CI equalities `I(Y1; X | Z) = 0` and
    `I(Y2; X, Y1 | Z) = 0` is invariant under swapping `Y1` and `Y2`, using only
    submodularity (no extra i.i.d. distributional axiom required). -/
theorem two_copy_ci_swap_invariant
    (hX hZ hY1Z hY2Z hXY1 hXY2 hXY1Y2 : Int)
    (h_ci1 : hXY1 + hZ = hX + hY1Z)
    (h_ci2 : hXY1Y2 + hZ = hXY1 + hY2Z)
    (h_sub1 : hXY2 + hZ ≤ hX + hY2Z)
    (h_sub2 : hXY1Y2 + hZ ≤ hXY2 + hY1Z) :
    hXY2 + hZ = hX + hY2Z ∧ hXY1Y2 + hZ = hXY2 + hY1Z := by
  omega

/-! ## 5. Semantic Farkas Dual Certificate Representation & Sound Verifier -/

/-- Witness `(orb, gIdx)` certifying `applyPerm nVars (G[gIdx]) (rep[orb]) = mask`. -/
abbrev OrbWit := Nat × Nat

inductive IneqRule where
  | shareBound (party : Nat) (wP : OrbWit)
  | mono       (blk i : Nat) (wM1 wM2 : OrbWit)
  | submod     (blk i j A : Nat) (wA wAi wAj wAij : OrbWit)

inductive EqRule where
  | auth     (V : Nat) (wV1 wV : OrbWit)
  | unauth   (V : Nat) (wV1 wV w1 : OrbWit)
  | copyMarg (blk stepIdx sMask wMask : Nat) (wM1 wM2 : OrbWit)
  | copyCI   (blk stepIdx : Nat) (wPN wC wP wNC : OrbWit)
  | couple   (blk m8 : Nat) (wLoc wBase : OrbWit)

structure DualCert where
  minAuth : List Nat
  g8      : List (List Nat)
  gB1     : List (List Nat)
  gB2     : List (List Nat)
  steps1  : List CopyStep
  steps2  : List CopyStep
  rep0    : NatTree
  rep1    : NatTree
  rep2    : NatTree
  rCol    : Nat
  o0      : Nat
  off1    : Nat
  off2    : Nat
  nCols   : Nat
  D       : Int
  N       : Int
  ineqs   : List (Int × IneqRule)
  eqs     : List (Int × EqRule)

def depth : Nat := 13
def repDepth : Nat := 13

def checkWit (nVars : Nat) (G : List (List Nat)) (rep : NatTree) (mask : Nat) (w : OrbWit) : Bool :=
  let (o, gi) := w
  gi < G.length &&
  let r := NatTree.get repDepth o rep
  r < 2 ^ nVars &&
  applyPerm nVars (listGetD G gi []) r == mask

private theorem listGetD_mem {α : Type} (d : α) :
    ∀ (L : List α) (i : Nat), i < L.length → listGetD L i d ∈ L
  | [], _ => fun hi => by simp at hi
  | x :: _, 0 => fun _ => by simp [listGetD]
  | _ :: xs, n + 1 => fun hi => by
    simp only [listGetD, List.mem_cons]
    right
    exact listGetD_mem d xs n (by simp at hi; omega)

private theorem eq_true_of_not_bang (b : Bool) (h : ¬ (!b) = true) : b = true := by
  cases b
  · exfalso; exact h rfl
  · rfl

theorem eval_of_checkWit
    (nVars : Nat) (G : List (List Nat)) (rep : NatTree)
    (h : Nat → Int)
    (hsym : ∀ g, g ∈ G → ∀ m, m < 2 ^ nVars → h (applyPerm nVars g m) = h m)
    (mask : Nat) (w : OrbWit)
    (hok : checkWit nVars G rep mask w = true) :
    h mask = h (NatTree.get repDepth w.1 rep) := by
  rcases w with ⟨o, gi⟩
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨hgi, hr, hap⟩
  have hmem : listGetD G gi [] ∈ G := listGetD_mem [] G gi hgi
  rw [← hap]
  exact hsym (listGetD G gi []) hmem (NatTree.get repDepth o rep) hr

/-- Canonical orbit-indexed vector induced by a `SymMultiBlockScheme`. -/
def orbitVec (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (col : Nat) : Int :=
  if col == c.rCol then S.R
  else if col < c.rCol then S.h0 (NatTree.get repDepth col c.rep0)
  else if col < c.off2 then S.b1.h (NatTree.get repDepth (col - c.off1) c.rep1)
  else S.b2.h (NatTree.get repDepth (col - c.off2) c.rep2)

/-- Check + accumulate a single inequality row `w * (-a^T h >= 0)` into `CoeffTree`. -/
def checkAndAddIneq (c : DualCert) (t : CoeffTree) (item : Int × IneqRule) : Option CoeffTree :=
  let (w, rule) := item
  if w ≤ 0 then none else
  match rule with
  | .shareBound party wP =>
    if 1 ≤ party && party ≤ 7 &&
       wP.1 < c.rCol && c.rCol < 2 ^ depth &&
       checkWit 8 c.g8 c.rep0 (2 ^ party) wP then
      let t1 := CoeffTree.add depth c.rCol w t
      some (CoeffTree.add depth wP.1 (-w) t1)
    else none
  | .mono blk i wM1 wM2 =>
    if i < 12 then
      let m2 := 4095
      let m1 := 4095 - (2 ^ i)
      if blk == 0 then
        let c1 := c.off1 + wM1.1
        let c2 := c.off1 + wM2.1
        if c.rCol < c1 && c1 < c.off2 && c.rCol < c2 && c2 < c.off2 &&
           c1 < 2 ^ depth && c2 < 2 ^ depth &&
           checkWit 12 c.gB1 c.rep1 m1 wM1 && checkWit 12 c.gB1 c.rep1 m2 wM2 then
          let t1 := CoeffTree.add depth c2 w t
          some (CoeffTree.add depth c1 (-w) t1)
        else none
      else if blk == 1 then
        let c1 := c.off2 + wM1.1
        let c2 := c.off2 + wM2.1
        if c.off2 ≤ c1 && c.off2 ≤ c2 &&
           c1 < 2 ^ depth && c2 < 2 ^ depth &&
           checkWit 12 c.gB2 c.rep2 m1 wM1 && checkWit 12 c.gB2 c.rep2 m2 wM2 then
          let t1 := CoeffTree.add depth c2 w t
          some (CoeffTree.add depth c1 (-w) t1)
        else none
      else none
    else none
  | .submod blk i j A wA wAi wAj wAij =>
    if i < j && j < 12 && A < 4096 &&
       (A &&& (2 ^ i)) == 0 && (A &&& (2 ^ j)) == 0 then
      let mAi := A ||| (2 ^ i)
      let mAj := A ||| (2 ^ j)
      let mAij := mAi ||| (2 ^ j)
      if blk == 0 then
        let cAi := c.off1 + wAi.1
        let cAj := c.off1 + wAj.1
        let cAij := c.off1 + wAij.1
        let baseOk :=
          c.rCol < cAi && cAi < c.off2 && cAi < 2 ^ depth &&
          c.rCol < cAj && cAj < c.off2 && cAj < 2 ^ depth &&
          c.rCol < cAij && cAij < c.off2 && cAij < 2 ^ depth &&
          checkWit 12 c.gB1 c.rep1 mAi wAi &&
          checkWit 12 c.gB1 c.rep1 mAj wAj &&
          checkWit 12 c.gB1 c.rep1 mAij wAij
        if !baseOk then none else
        let t1 := CoeffTree.add depth cAi w t
        let t2 := CoeffTree.add depth cAj w t1
        let t3 := CoeffTree.add depth cAij (-w) t2
        if A == 0 then some t3
        else
          let cA := c.off1 + wA.1
          if c.rCol < cA && cA < c.off2 && cA < 2 ^ depth &&
             checkWit 12 c.gB1 c.rep1 A wA then
            some (CoeffTree.add depth cA (-w) t3)
          else none
      else if blk == 1 then
        let cAi := c.off2 + wAi.1
        let cAj := c.off2 + wAj.1
        let cAij := c.off2 + wAij.1
        let baseOk :=
          c.off2 ≤ cAi && cAi < 2 ^ depth &&
          c.off2 ≤ cAj && cAj < 2 ^ depth &&
          c.off2 ≤ cAij && cAij < 2 ^ depth &&
          checkWit 12 c.gB2 c.rep2 mAi wAi &&
          checkWit 12 c.gB2 c.rep2 mAj wAj &&
          checkWit 12 c.gB2 c.rep2 mAij wAij
        if !baseOk then none else
        let t1 := CoeffTree.add depth cAi w t
        let t2 := CoeffTree.add depth cAj w t1
        let t3 := CoeffTree.add depth cAij (-w) t2
        if A == 0 then some t3
        else
          let cA := c.off2 + wA.1
          if c.off2 ≤ cA && cA < 2 ^ depth &&
             checkWit 12 c.gB2 c.rep2 A wA then
            some (CoeffTree.add depth cA (-w) t3)
          else none
      else none
    else none

/-- Check + accumulate a single equality row `u * (e^T h = 0)` into `CoeffTree`. -/
def checkAndAddEq (c : DualCert) (t : CoeffTree) (item : Int × EqRule) : Option CoeffTree :=
  let (u, rule) := item
  match rule with
  | .auth V wV1 wV =>
    if 2 ≤ V && V ≤ 254 && V % 2 == 0 && isAuthMask c.minAuth V &&
       wV1.1 < c.rCol && wV.1 < c.rCol && wV1.1 < 2 ^ depth && wV.1 < 2 ^ depth &&
       checkWit 8 c.g8 c.rep0 (V ||| 1) wV1 && checkWit 8 c.g8 c.rep0 V wV then
      let t1 := CoeffTree.add depth wV1.1 u t
      some (CoeffTree.add depth wV.1 (-u) t1)
    else none
  | .unauth V wV1 wV w1 =>
    if 2 ≤ V && V ≤ 254 && V % 2 == 0 && !(isAuthMask c.minAuth V) &&
       wV1.1 < c.rCol && wV.1 < c.rCol && w1.1 < c.rCol &&
       wV1.1 < 2 ^ depth && wV.1 < 2 ^ depth && w1.1 < 2 ^ depth &&
       checkWit 8 c.g8 c.rep0 (V ||| 1) wV1 &&
       checkWit 8 c.g8 c.rep0 V wV &&
       checkWit 8 c.g8 c.rep0 1 w1 then
      let t1 := CoeffTree.add depth wV1.1 u t
      let t2 := CoeffTree.add depth wV.1 (-u) t1
      some (CoeffTree.add depth w1.1 (-u) t2)
    else none
  | .copyMarg blk stepIdx sMask wMask wM1 wM2 =>
    if blk == 0 then
      match c.steps1[stepIdx]? with
      | none => none
      | some st =>
        let condAll := maskOfVars st.condVars
        if (wMask &&& condAll) == wMask && 1 ≤ sMask && sMask < 2 ^ st.srcBlocks.length then
          let (m1, m2) := copyMasks st sMask wMask
          let c1 := c.off1 + wM1.1
          let c2 := c.off1 + wM2.1
          if c.rCol < c1 && c1 < c.off2 && c.rCol < c2 && c2 < c.off2 &&
             c1 < 2 ^ depth && c2 < 2 ^ depth &&
             checkWit 12 c.gB1 c.rep1 m1 wM1 && checkWit 12 c.gB1 c.rep1 m2 wM2 then
            let t1 := CoeffTree.add depth c1 u t
            some (CoeffTree.add depth c2 (-u) t1)
          else none
        else none
    else if blk == 1 then
      match c.steps2[stepIdx]? with
      | none => none
      | some st =>
        let condAll := maskOfVars st.condVars
        if (wMask &&& condAll) == wMask && 1 ≤ sMask && sMask < 2 ^ st.srcBlocks.length then
          let (m1, m2) := copyMasks st sMask wMask
          let c1 := c.off2 + wM1.1
          let c2 := c.off2 + wM2.1
          if c.off2 ≤ c1 && c.off2 ≤ c2 && c1 < 2 ^ depth && c2 < 2 ^ depth &&
             checkWit 12 c.gB2 c.rep2 m1 wM1 && checkWit 12 c.gB2 c.rep2 m2 wM2 then
            let t1 := CoeffTree.add depth c1 u t
            some (CoeffTree.add depth c2 (-u) t1)
          else none
        else none
    else none
  | .copyCI blk stepIdx wPN wC wP wNC =>
    if blk == 0 then
      match c.steps1[stepIdx]? with
      | none => none
      | some st =>
        let prevAll := (2 ^ st.prevVars) - 1
        let newAll  := ((2 ^ st.srcBlocks.length) - 1) * (2 ^ st.prevVars)
        let condAll := maskOfVars st.condVars
        let cPN := c.off1 + wPN.1; let cC := c.off1 + wC.1
        let cP  := c.off1 + wP.1;  let cNC := c.off1 + wNC.1
        if c.rCol < cPN && cPN < c.off2 && cPN < 2 ^ depth &&
           c.rCol < cC  && cC  < c.off2 && cC  < 2 ^ depth &&
           c.rCol < cP  && cP  < c.off2 && cP  < 2 ^ depth &&
           c.rCol < cNC && cNC < c.off2 && cNC < 2 ^ depth &&
           checkWit 12 c.gB1 c.rep1 (prevAll ||| newAll) wPN &&
           checkWit 12 c.gB1 c.rep1 condAll wC &&
           checkWit 12 c.gB1 c.rep1 prevAll wP &&
           checkWit 12 c.gB1 c.rep1 (newAll ||| condAll) wNC then
          let t1 := CoeffTree.add depth cPN u t
          let t2 := CoeffTree.add depth cC u t1
          let t3 := CoeffTree.add depth cP (-u) t2
          some (CoeffTree.add depth cNC (-u) t3)
        else none
    else if blk == 1 then
      match c.steps2[stepIdx]? with
      | none => none
      | some st =>
        let prevAll := (2 ^ st.prevVars) - 1
        let newAll  := ((2 ^ st.srcBlocks.length) - 1) * (2 ^ st.prevVars)
        let condAll := maskOfVars st.condVars
        let cPN := c.off2 + wPN.1; let cC := c.off2 + wC.1
        let cP  := c.off2 + wP.1;  let cNC := c.off2 + wNC.1
        if c.off2 ≤ cPN && cPN < 2 ^ depth &&
           c.off2 ≤ cC  && cC  < 2 ^ depth &&
           c.off2 ≤ cP  && cP  < 2 ^ depth &&
           c.off2 ≤ cNC && cNC < 2 ^ depth &&
           checkWit 12 c.gB2 c.rep2 (prevAll ||| newAll) wPN &&
           checkWit 12 c.gB2 c.rep2 condAll wC &&
           checkWit 12 c.gB2 c.rep2 prevAll wP &&
           checkWit 12 c.gB2 c.rep2 (newAll ||| condAll) wNC then
          let t1 := CoeffTree.add depth cPN u t
          let t2 := CoeffTree.add depth cC u t1
          let t3 := CoeffTree.add depth cP (-u) t2
          some (CoeffTree.add depth cNC (-u) t3)
        else none
    else none
  | .couple blk m8 wLoc wBase =>
    if 1 ≤ m8 && m8 ≤ 255 && wBase.1 < c.rCol && wBase.1 < 2 ^ depth &&
       checkWit 8 c.g8 c.rep0 m8 wBase then
      if blk == 0 then
        let cL := c.off1 + wLoc.1
        if c.rCol < cL && cL < c.off2 && cL < 2 ^ depth &&
           checkWit 12 c.gB1 c.rep1 m8 wLoc then
          let t1 := CoeffTree.add depth cL u t
          some (CoeffTree.add depth wBase.1 (-u) t1)
        else none
      else if blk == 1 then
        let cL := c.off2 + wLoc.1
        if c.off2 ≤ cL && cL < 2 ^ depth &&
           checkWit 12 c.gB2 c.rep2 m8 wLoc then
          let t1 := CoeffTree.add depth cL u t
          some (CoeffTree.add depth wBase.1 (-u) t1)
        else none
      else none
    else none

def foldMOpt {α β : Type} (f : β → α → Option β) : β → List α → Option β
  | acc, [] => some acc
  | acc, x :: xs =>
    match f acc x with
    | none => none
    | some acc' => foldMOpt f acc' xs

def verifyDualCert (c : DualCert) : Bool :=
  if !(c.rCol < c.off1 && c.off1 < c.off2 && c.rCol < 2 ^ depth &&
       c.o0 < c.rCol && c.o0 < 2 ^ depth &&
       NatTree.get repDepth c.o0 c.rep0 == 1) then false
  else
  match foldMOpt (checkAndAddIneq c) .zero c.ineqs with
  | none => false
  | some t1 =>
    match foldMOpt (checkAndAddEq c) t1 c.eqs with
    | none => false
    | some t2 =>
      let t3 := CoeffTree.add depth c.rCol (-c.D) t2
      let t4 := CoeffTree.add depth c.o0 c.N t3
      t4.isAllZero

/-! ### Complete Soundness Proof of `verifyDualCert` -/

private theorem orbitVec_base (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (o : Nat) (ho : o < c.rCol) :
    orbitVec c S o = S.h0 (NatTree.get repDepth o c.rep0) := by
  have hne : (o == c.rCol) = false := beq_false_of_ne (Nat.ne_of_lt ho)
  simp [orbitVec, hne, ho]

private theorem orbitVec_R (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2) :
    orbitVec c S c.rCol = S.R := by
  simp [orbitVec]

private theorem orbitVec_b1 (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (o : Nat) (h1 : c.rCol < c.off1 + o) (h2 : c.off1 + o < c.off2) :
    orbitVec c S (c.off1 + o) = S.b1.h (NatTree.get repDepth o c.rep1) := by
  have hne : (c.off1 + o == c.rCol) = false := beq_false_of_ne (Nat.ne_of_gt h1)
  have hnl : ¬ (c.off1 + o < c.rCol) := Nat.not_lt.mpr (Nat.le_of_lt h1)
  have hsub : c.off1 + o - c.off1 = o := Nat.add_sub_cancel_left c.off1 o
  simp [orbitVec, hne, hnl, h2, hsub]

private theorem orbitVec_b2 (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (hro : c.rCol < c.off2) (o : Nat) :
    orbitVec c S (c.off2 + o) = S.b2.h (NatTree.get repDepth o c.rep2) := by
  have h1 : c.rCol < c.off2 + o := by omega
  have hne : (c.off2 + o == c.rCol) = false := beq_false_of_ne (Nat.ne_of_gt h1)
  have hnl : ¬ (c.off2 + o < c.rCol) := Nat.not_lt.mpr (Nat.le_of_lt h1)
  have hnl2 : ¬ (c.off2 + o < c.off2) := by omega
  have hsub : c.off2 + o - c.off2 = o := Nat.add_sub_cancel_left c.off2 o
  simp [orbitVec, hne, hnl, hnl2, hsub]

private theorem mem_of_getElem?_eq_some {α : Type} :
    ∀ (l : List α) (i : Nat) (x : α), l[i]? = some x → x ∈ l
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by simp at h; subst h; simp
  | y :: ys, n + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    exact List.mem_cons_of_mem y (mem_of_getElem?_eq_some ys n x h)

private theorem checkAndAddIneq_sound (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (hro : c.rCol < c.off2)
    (t t' : CoeffTree) (item : Int × IneqRule)
    (hwf : t.wf depth)
    (hok : checkAndAddIneq c t item = some t') :
    t'.wf depth ∧
    CoeffTree.eval (orbitVec c S) depth 0 1 t ≤ CoeffTree.eval (orbitVec c S) depth 0 1 t' := by
  rcases item with ⟨w, rule⟩
  simp only [checkAndAddIneq] at hok
  split at hok
  · contradiction
  rename_i hw_not
  have hw_pos : 0 < w := by omega
  cases rule with
  | shareBound party wP =>
    simp only at hok
    split at hok
    · rename_i hcond
      injection hok with ht'; subst ht'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨hp1, hp7⟩, hwp⟩, hrc⟩, hwit⟩
      have hwf1 : (CoeffTree.add depth c.rCol w t).wf depth := wf_add depth c.rCol w t hwf
      refine ⟨wf_add depth wP.1 (-w) _ hwf1, ?_⟩
      have hwp_d : wP.1 < 2 ^ depth := by omega
      rw [eval_add _ depth 0 1 wP.1 (-w) _ hwf1 hwp_d,
          eval_add _ depth 0 1 c.rCol w t hwf hrc]
      simp only [Nat.zero_add, Nat.one_mul]
      rw [orbitVec_R c S, orbitVec_base c S wP.1 hwp]
      have hrep := eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym (2 ^ party) wP hwit
      rw [← hrep]
      have hsh := S.h0_share party hp1 hp7
      have hmul : 0 ≤ w * (S.R - S.h0 (2 ^ party)) := Int.mul_nonneg (by omega) (by omega)
      have hlin : w * S.R + -w * S.h0 (2 ^ party) = w * (S.R - S.h0 (2 ^ party)) := by
        rw [Int.mul_sub, Int.neg_mul]; omega
      omega
    · contradiction
  | mono blk i wM1 wM2 =>
    simp only at hok
    split at hok
    · rename_i hi12
      split at hok
      · split at hok
        · rename_i hcond
          injection hok with ht'; subst ht'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hc1a, hc1b⟩, hc2a⟩, hc2b⟩, hc1d⟩, hc2d⟩, hw1⟩, hw2⟩
          have hwf1 := wf_add depth (c.off1 + wM2.1) w t hwf
          refine ⟨wf_add depth (c.off1 + wM1.1) (-w) _ hwf1, ?_⟩
          rw [eval_add _ depth 0 1 (c.off1 + wM1.1) (-w) _ hwf1 hc1d,
              eval_add _ depth 0 1 (c.off1 + wM2.1) w t hwf hc2d]
          simp only [Nat.zero_add, Nat.one_mul]
          rw [orbitVec_b1 c S wM1.1 hc1a hc1b, orbitVec_b1 c S wM2.1 hc2a hc2b]
          rw [← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (4095 - 2 ^ i) wM1 hw1,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym 4095 wM2 hw2]
          have hm : S.b1.h (4095 - 2 ^ i) ≤ S.b1.h 4095 := S.b1.h_mono i hi12
          have hmul : 0 ≤ w * (S.b1.h 4095 - S.b1.h (4095 - 2 ^ i)) :=
            Int.mul_nonneg (by omega) (by omega)
          have hlin : w * S.b1.h 4095 + -w * S.b1.h (4095 - 2 ^ i) =
                      w * (S.b1.h 4095 - S.b1.h (4095 - 2 ^ i)) := by
            rw [Int.mul_sub, Int.neg_mul]; omega
          omega
        · contradiction
      · split at hok
        · split at hok
          · rename_i hcond
            injection hok with ht'; subst ht'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨⟨⟨⟨_, _⟩, hc1d⟩, hc2d⟩, hw1⟩, hw2⟩
            have hwf1 := wf_add depth (c.off2 + wM2.1) w t hwf
            refine ⟨wf_add depth (c.off2 + wM1.1) (-w) _ hwf1, ?_⟩
            rw [eval_add _ depth 0 1 (c.off2 + wM1.1) (-w) _ hwf1 hc1d,
                eval_add _ depth 0 1 (c.off2 + wM2.1) w t hwf hc2d]
            simp only [Nat.zero_add, Nat.one_mul]
            rw [orbitVec_b2 c S hro wM1.1, orbitVec_b2 c S hro wM2.1]
            rw [← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (4095 - 2 ^ i) wM1 hw1,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym 4095 wM2 hw2]
            have hm : S.b2.h (4095 - 2 ^ i) ≤ S.b2.h 4095 := S.b2.h_mono i hi12
            have hmul : 0 ≤ w * (S.b2.h 4095 - S.b2.h (4095 - 2 ^ i)) :=
              Int.mul_nonneg (by omega) (by omega)
            have hlin : w * S.b2.h 4095 + -w * S.b2.h (4095 - 2 ^ i) =
                        w * (S.b2.h 4095 - S.b2.h (4095 - 2 ^ i)) := by
              rw [Int.mul_sub, Int.neg_mul]; omega
            omega
          · contradiction
        · contradiction
    · contradiction
  | submod blk i j A wA wAi wAj wAij =>
    simp only at hok
    split at hok
    · rename_i hidx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hidx
      rcases hidx with ⟨⟨⟨⟨hij, hj12⟩, hA4096⟩, hAi0⟩, hAj0⟩
      split at hok
      · split at hok
        · contradiction
        rename_i hnb
        have hbase := eq_true_of_not_bang _ hnb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
        rcases hbase with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hid⟩, hj1⟩, hj2⟩, hjd⟩, hij1⟩, hij2⟩, hijd⟩, hwi⟩, hwj⟩, hwij⟩
        have hsub := S.b1.h_submod i j A hij hj12 hA4096 hAi0 hAj0
        have hwf1 := wf_add depth (c.off1 + wAi.1) w t hwf
        have hwf2 := wf_add depth (c.off1 + wAj.1) w _ hwf1
        have hwf3 := wf_add depth (c.off1 + wAij.1) (-w) _ hwf2
        split at hok
        · rename_i hA0
          have hA0' : A = 0 := beq_iff_eq.mp hA0
          injection hok with ht'; subst ht'
          refine ⟨hwf3, ?_⟩
          rw [eval_add _ depth 0 1 (c.off1 + wAij.1) (-w) _ hwf2 hijd,
              eval_add _ depth 0 1 (c.off1 + wAj.1) w _ hwf1 hjd,
              eval_add _ depth 0 1 (c.off1 + wAi.1) w t hwf hid]
          simp only [Nat.zero_add, Nat.one_mul]
          rw [orbitVec_b1 c S wAi.1 hi1 hi2, orbitVec_b1 c S wAj.1 hj1 hj2,
              orbitVec_b1 c S wAij.1 hij1 hij2]
          rw [← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (A ||| 2 ^ i) wAi hwi,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (A ||| 2 ^ j) wAj hwj,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (A ||| 2 ^ i ||| 2 ^ j) wAij hwij]
          rw [hA0', S.b1.h_empty] at hsub
          have hmul : 0 ≤ w * (S.b1.h (A ||| 2 ^ i) + S.b1.h (A ||| 2 ^ j) - S.b1.h (A ||| 2 ^ i ||| 2 ^ j)) :=
            Int.mul_nonneg (by omega) (by rw [hA0']; omega)
          have hlin : w * S.b1.h (A ||| 2 ^ i) + w * S.b1.h (A ||| 2 ^ j) + -w * S.b1.h (A ||| 2 ^ i ||| 2 ^ j) =
                      w * (S.b1.h (A ||| 2 ^ i) + S.b1.h (A ||| 2 ^ j) - S.b1.h (A ||| 2 ^ i ||| 2 ^ j)) := by
            rw [Int.mul_sub, Int.mul_add, Int.neg_mul]; omega
          omega
        · split at hok
          · rename_i hAcond
            injection hok with ht'; subst ht'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hAcond
            rcases hAcond with ⟨⟨⟨hA1, hA2⟩, hAd⟩, hwA⟩
            refine ⟨wf_add depth (c.off1 + wA.1) (-w) _ hwf3, ?_⟩
            rw [eval_add _ depth 0 1 (c.off1 + wA.1) (-w) _ hwf3 hAd,
                eval_add _ depth 0 1 (c.off1 + wAij.1) (-w) _ hwf2 hijd,
                eval_add _ depth 0 1 (c.off1 + wAj.1) w _ hwf1 hjd,
                eval_add _ depth 0 1 (c.off1 + wAi.1) w t hwf hid]
            simp only [Nat.zero_add, Nat.one_mul]
            rw [orbitVec_b1 c S wA.1 hA1 hA2, orbitVec_b1 c S wAi.1 hi1 hi2,
                orbitVec_b1 c S wAj.1 hj1 hj2, orbitVec_b1 c S wAij.1 hij1 hij2]
            rw [← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym A wA hwA,
                ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (A ||| 2 ^ i) wAi hwi,
                ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (A ||| 2 ^ j) wAj hwj,
                ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (A ||| 2 ^ i ||| 2 ^ j) wAij hwij]
            have hmul : 0 ≤ w * (S.b1.h (A ||| 2 ^ i) + S.b1.h (A ||| 2 ^ j) - S.b1.h (A ||| 2 ^ i ||| 2 ^ j) - S.b1.h A) :=
              Int.mul_nonneg (by omega) (by omega)
            have hlin : w * S.b1.h (A ||| 2 ^ i) + w * S.b1.h (A ||| 2 ^ j) + -w * S.b1.h (A ||| 2 ^ i ||| 2 ^ j) + -w * S.b1.h A =
                        w * (S.b1.h (A ||| 2 ^ i) + S.b1.h (A ||| 2 ^ j) - S.b1.h (A ||| 2 ^ i ||| 2 ^ j) - S.b1.h A) := by
              rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.neg_mul]; omega
            omega
          · contradiction
      · split at hok
        · split at hok
          · contradiction
          rename_i hnb
          have hbase := eq_true_of_not_bang _ hnb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
          rcases hbase with ⟨⟨⟨⟨⟨⟨⟨⟨_, hid⟩, _⟩, hjd⟩, _⟩, hijd⟩, hwi⟩, hwj⟩, hwij⟩
          have hsub := S.b2.h_submod i j A hij hj12 hA4096 hAi0 hAj0
          have hwf1 := wf_add depth (c.off2 + wAi.1) w t hwf
          have hwf2 := wf_add depth (c.off2 + wAj.1) w _ hwf1
          have hwf3 := wf_add depth (c.off2 + wAij.1) (-w) _ hwf2
          split at hok
          · rename_i hA0
            have hA0' : A = 0 := beq_iff_eq.mp hA0
            injection hok with ht'; subst ht'
            refine ⟨hwf3, ?_⟩
            rw [eval_add _ depth 0 1 (c.off2 + wAij.1) (-w) _ hwf2 hijd,
                eval_add _ depth 0 1 (c.off2 + wAj.1) w _ hwf1 hjd,
                eval_add _ depth 0 1 (c.off2 + wAi.1) w t hwf hid]
            simp only [Nat.zero_add, Nat.one_mul]
            rw [orbitVec_b2 c S hro wAi.1, orbitVec_b2 c S hro wAj.1, orbitVec_b2 c S hro wAij.1]
            rw [← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (A ||| 2 ^ i) wAi hwi,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (A ||| 2 ^ j) wAj hwj,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (A ||| 2 ^ i ||| 2 ^ j) wAij hwij]
            rw [hA0', S.b2.h_empty] at hsub
            have hmul : 0 ≤ w * (S.b2.h (A ||| 2 ^ i) + S.b2.h (A ||| 2 ^ j) - S.b2.h (A ||| 2 ^ i ||| 2 ^ j)) :=
              Int.mul_nonneg (by omega) (by rw [hA0']; omega)
            have hlin : w * S.b2.h (A ||| 2 ^ i) + w * S.b2.h (A ||| 2 ^ j) + -w * S.b2.h (A ||| 2 ^ i ||| 2 ^ j) =
                        w * (S.b2.h (A ||| 2 ^ i) + S.b2.h (A ||| 2 ^ j) - S.b2.h (A ||| 2 ^ i ||| 2 ^ j)) := by
              rw [Int.mul_sub, Int.mul_add, Int.neg_mul]; omega
            omega
          · split at hok
            · rename_i hAcond
              injection hok with ht'; subst ht'
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hAcond
              rcases hAcond with ⟨⟨_, hAd⟩, hwA⟩
              refine ⟨wf_add depth (c.off2 + wA.1) (-w) _ hwf3, ?_⟩
              rw [eval_add _ depth 0 1 (c.off2 + wA.1) (-w) _ hwf3 hAd,
                  eval_add _ depth 0 1 (c.off2 + wAij.1) (-w) _ hwf2 hijd,
                  eval_add _ depth 0 1 (c.off2 + wAj.1) w _ hwf1 hjd,
                  eval_add _ depth 0 1 (c.off2 + wAi.1) w t hwf hid]
              simp only [Nat.zero_add, Nat.one_mul]
              rw [orbitVec_b2 c S hro wA.1, orbitVec_b2 c S hro wAi.1,
                  orbitVec_b2 c S hro wAj.1, orbitVec_b2 c S hro wAij.1]
              rw [← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym A wA hwA,
                  ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (A ||| 2 ^ i) wAi hwi,
                  ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (A ||| 2 ^ j) wAj hwj,
                  ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (A ||| 2 ^ i ||| 2 ^ j) wAij hwij]
              have hmul : 0 ≤ w * (S.b2.h (A ||| 2 ^ i) + S.b2.h (A ||| 2 ^ j) - S.b2.h (A ||| 2 ^ i ||| 2 ^ j) - S.b2.h A) :=
                Int.mul_nonneg (by omega) (by omega)
              have hlin : w * S.b2.h (A ||| 2 ^ i) + w * S.b2.h (A ||| 2 ^ j) + -w * S.b2.h (A ||| 2 ^ i ||| 2 ^ j) + -w * S.b2.h A =
                          w * (S.b2.h (A ||| 2 ^ i) + S.b2.h (A ||| 2 ^ j) - S.b2.h (A ||| 2 ^ i ||| 2 ^ j) - S.b2.h A) := by
                rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.neg_mul]; omega
              omega
            · contradiction
        · contradiction
    · contradiction

private theorem checkAndAddEq_sound (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (hro : c.rCol < c.off2)
    (t t' : CoeffTree) (item : Int × EqRule)
    (hwf : t.wf depth)
    (hok : checkAndAddEq c t item = some t') :
    t'.wf depth ∧
    CoeffTree.eval (orbitVec c S) depth 0 1 t' = CoeffTree.eval (orbitVec c S) depth 0 1 t := by
  rcases item with ⟨u, rule⟩
  simp only [checkAndAddEq] at hok
  cases rule with
  | auth V wV1 wV =>
    simp only at hok
    split at hok
    · rename_i hc
      injection hok with ht'; subst ht'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hV2, hV254⟩, hVeven⟩, hauth⟩, hv1r⟩, hvr⟩, hv1d⟩, hvd⟩, hw1⟩, hw2⟩
      have hwf1 := wf_add depth wV1.1 u t hwf
      refine ⟨wf_add depth wV.1 (-u) _ hwf1, ?_⟩
      rw [eval_add _ depth 0 1 wV.1 (-u) _ hwf1 hvd,
          eval_add _ depth 0 1 wV1.1 u t hwf hv1d]
      simp only [Nat.zero_add, Nat.one_mul]
      rw [orbitVec_base c S wV1.1 hv1r, orbitVec_base c S wV.1 hvr,
          ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym (V ||| 1) wV1 hw1,
          ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym V wV hw2,
          S.h0_auth V hV2 hV254 hVeven hauth, Int.neg_mul]
      omega
    · contradiction
  | unauth V wV1 wV w1 =>
    simp only at hok
    split at hok
    · rename_i hc
      injection hok with ht'; subst ht'
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hV2, hV254⟩, hVeven⟩, hunauth⟩, hv1r⟩, hvr⟩, h1r⟩, hv1d⟩, hvd⟩, h1d⟩, hw1⟩, hw2⟩, hw3⟩
      have hwf1 := wf_add depth wV1.1 u t hwf
      have hwf2 := wf_add depth wV.1 (-u) _ hwf1
      refine ⟨wf_add depth w1.1 (-u) _ hwf2, ?_⟩
      rw [eval_add _ depth 0 1 w1.1 (-u) _ hwf2 h1d,
          eval_add _ depth 0 1 wV.1 (-u) _ hwf1 hvd,
          eval_add _ depth 0 1 wV1.1 u t hwf hv1d]
      simp only [Nat.zero_add, Nat.one_mul]
      rw [orbitVec_base c S wV1.1 hv1r, orbitVec_base c S wV.1 hvr, orbitVec_base c S w1.1 h1r,
          ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym (V ||| 1) wV1 hw1,
          ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym V wV hw2,
          ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym 1 w1 hw3,
          S.h0_unauth V hV2 hV254 hVeven hunauth, Int.mul_add, Int.neg_mul, Int.neg_mul]
      omega
    · contradiction
  | copyMarg blk stepIdx sMask wMask wM1 wM2 =>
    simp only at hok
    split at hok
    · cases hget : c.steps1[stepIdx]? with
      | none => rw [hget] at hok; contradiction
      | some st =>
        rw [hget] at hok; simp only at hok
        split at hok
        · rename_i hsc
          split at hok
          · rename_i hc
            injection hok with ht'; subst ht'
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc hc
            rcases hsc with ⟨⟨hwm, hs1⟩, hslt⟩
            rcases hc with ⟨⟨⟨⟨⟨⟨⟨hc1a, hc1b⟩, hc2a⟩, hc2b⟩, hc1d⟩, hc2d⟩, hw1⟩, hw2⟩
            have hwf1 := wf_add depth (c.off1 + wM1.1) u t hwf
            refine ⟨wf_add depth (c.off1 + wM2.1) (-u) _ hwf1, ?_⟩
            rw [eval_add _ depth 0 1 (c.off1 + wM2.1) (-u) _ hwf1 hc2d,
                eval_add _ depth 0 1 (c.off1 + wM1.1) u t hwf hc1d]
            simp only [Nat.zero_add, Nat.one_mul]
            rw [orbitVec_b1 c S wM1.1 hc1a hc1b, orbitVec_b1 c S wM2.1 hc2a hc2b,
                ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (copyMasks st sMask wMask).1 wM1 hw1,
                ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym (copyMasks st sMask wMask).2 wM2 hw2]
            have hmem := mem_of_getElem?_eq_some c.steps1 stepIdx st hget
            have hmarg := S.b1.h_marg st hmem sMask wMask hwm hs1 hslt
            simp only at hmarg
            rw [hmarg, Int.neg_mul]; omega
          · contradiction
        · contradiction
    · split at hok
      · cases hget : c.steps2[stepIdx]? with
        | none => rw [hget] at hok; contradiction
        | some st =>
          rw [hget] at hok; simp only at hok
          split at hok
          · rename_i hsc
            split at hok
            · rename_i hc
              injection hok with ht'; subst ht'
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsc hc
              rcases hsc with ⟨⟨hwm, hs1⟩, hslt⟩
              rcases hc with ⟨⟨⟨⟨⟨_, _⟩, hc1d⟩, hc2d⟩, hw1⟩, hw2⟩
              have hwf1 := wf_add depth (c.off2 + wM1.1) u t hwf
              refine ⟨wf_add depth (c.off2 + wM2.1) (-u) _ hwf1, ?_⟩
              rw [eval_add _ depth 0 1 (c.off2 + wM2.1) (-u) _ hwf1 hc2d,
                  eval_add _ depth 0 1 (c.off2 + wM1.1) u t hwf hc1d]
              simp only [Nat.zero_add, Nat.one_mul]
              rw [orbitVec_b2 c S hro wM1.1, orbitVec_b2 c S hro wM2.1,
                  ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (copyMasks st sMask wMask).1 wM1 hw1,
                  ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym (copyMasks st sMask wMask).2 wM2 hw2]
              have hmem := mem_of_getElem?_eq_some c.steps2 stepIdx st hget
              have hmarg := S.b2.h_marg st hmem sMask wMask hwm hs1 hslt
              simp only at hmarg
              rw [hmarg, Int.neg_mul]; omega
            · contradiction
          · contradiction
      · contradiction
  | copyCI blk stepIdx wPN wC wP wNC =>
    simp only at hok
    split at hok
    · cases hget : c.steps1[stepIdx]? with
      | none => rw [hget] at hok; contradiction
      | some st =>
        rw [hget] at hok; simp only at hok
        split at hok
        · rename_i hc
          injection hok with ht'; subst ht'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1a, h1b⟩, h1d⟩, h2a⟩, h2b⟩, h2d⟩, h3a⟩, h3b⟩, h3d⟩, h4a⟩, h4b⟩, h4d⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩
          have hwf1 := wf_add depth (c.off1 + wPN.1) u t hwf
          have hwf2 := wf_add depth (c.off1 + wC.1) u _ hwf1
          have hwf3 := wf_add depth (c.off1 + wP.1) (-u) _ hwf2
          refine ⟨wf_add depth (c.off1 + wNC.1) (-u) _ hwf3, ?_⟩
          rw [eval_add _ depth 0 1 (c.off1 + wNC.1) (-u) _ hwf3 h4d,
              eval_add _ depth 0 1 (c.off1 + wP.1) (-u) _ hwf2 h3d,
              eval_add _ depth 0 1 (c.off1 + wC.1) u _ hwf1 h2d,
              eval_add _ depth 0 1 (c.off1 + wPN.1) u t hwf h1d]
          simp only [Nat.zero_add, Nat.one_mul]
          rw [orbitVec_b1 c S wPN.1 h1a h1b, orbitVec_b1 c S wC.1 h2a h2b,
              orbitVec_b1 c S wP.1 h3a h3b, orbitVec_b1 c S wNC.1 h4a h4b,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym _ wPN hw1,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym _ wC hw2,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym _ wP hw3,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym _ wNC hw4]
          have hci := S.b1.h_ci st (mem_of_getElem?_eq_some c.steps1 stepIdx st hget)
          simp only at hci
          have hmul : u * (S.b1.h ((2 ^ st.prevVars - 1) ||| (2 ^ st.srcBlocks.length - 1) * 2 ^ st.prevVars) + S.b1.h (maskOfVars st.condVars)) =
                      u * (S.b1.h (2 ^ st.prevVars - 1) + S.b1.h ((2 ^ st.srcBlocks.length - 1) * 2 ^ st.prevVars ||| maskOfVars st.condVars)) :=
            congrArg (u * ·) hci
          rw [Int.mul_add, Int.mul_add] at hmul
          rw [Int.neg_mul, Int.neg_mul]; omega
        · contradiction
    · split at hok
      · cases hget : c.steps2[stepIdx]? with
        | none => rw [hget] at hok; contradiction
        | some st =>
          rw [hget] at hok; simp only at hok
          split at hok
          · rename_i hc
            injection hok with ht'; subst ht'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h1d⟩, _⟩, h2d⟩, _⟩, h3d⟩, _⟩, h4d⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩
            have hwf1 := wf_add depth (c.off2 + wPN.1) u t hwf
            have hwf2 := wf_add depth (c.off2 + wC.1) u _ hwf1
            have hwf3 := wf_add depth (c.off2 + wP.1) (-u) _ hwf2
            refine ⟨wf_add depth (c.off2 + wNC.1) (-u) _ hwf3, ?_⟩
            rw [eval_add _ depth 0 1 (c.off2 + wNC.1) (-u) _ hwf3 h4d,
                eval_add _ depth 0 1 (c.off2 + wP.1) (-u) _ hwf2 h3d,
                eval_add _ depth 0 1 (c.off2 + wC.1) u _ hwf1 h2d,
                eval_add _ depth 0 1 (c.off2 + wPN.1) u t hwf h1d]
            simp only [Nat.zero_add, Nat.one_mul]
            rw [orbitVec_b2 c S hro wPN.1, orbitVec_b2 c S hro wC.1,
                orbitVec_b2 c S hro wP.1, orbitVec_b2 c S hro wNC.1,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym _ wPN hw1,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym _ wC hw2,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym _ wP hw3,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym _ wNC hw4]
            have hci := S.b2.h_ci st (mem_of_getElem?_eq_some c.steps2 stepIdx st hget)
            simp only at hci
            have hmul : u * (S.b2.h ((2 ^ st.prevVars - 1) ||| (2 ^ st.srcBlocks.length - 1) * 2 ^ st.prevVars) + S.b2.h (maskOfVars st.condVars)) =
                        u * (S.b2.h (2 ^ st.prevVars - 1) + S.b2.h ((2 ^ st.srcBlocks.length - 1) * 2 ^ st.prevVars ||| maskOfVars st.condVars)) :=
              congrArg (u * ·) hci
            rw [Int.mul_add, Int.mul_add] at hmul
            rw [Int.neg_mul, Int.neg_mul]; omega
          · contradiction
      · contradiction
  | couple blk m8 wLoc wBase =>
    simp only at hok
    split at hok
    · rename_i hmb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmb
      rcases hmb with ⟨⟨⟨⟨hm1, hm255⟩, hbr⟩, hbd⟩, hwb⟩
      split at hok
      · split at hok
        · rename_i hc
          injection hok with ht'; subst ht'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          rcases hc with ⟨⟨⟨hla, hlb⟩, hld⟩, hwl⟩
          have hwf1 := wf_add depth (c.off1 + wLoc.1) u t hwf
          refine ⟨wf_add depth wBase.1 (-u) _ hwf1, ?_⟩
          rw [eval_add _ depth 0 1 wBase.1 (-u) _ hwf1 hbd,
              eval_add _ depth 0 1 (c.off1 + wLoc.1) u t hwf hld]
          simp only [Nat.zero_add, Nat.one_mul]
          rw [orbitVec_b1 c S wLoc.1 hla hlb, orbitVec_base c S wBase.1 hbr,
              ← eval_of_checkWit 12 c.gB1 c.rep1 S.b1.h S.b1_sym m8 wLoc hwl,
              ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym m8 wBase hwb,
              S.coup1 m8 hm1 hm255, Int.neg_mul]
          omega
        · contradiction
      · split at hok
        · split at hok
          · rename_i hc
            injection hok with ht'; subst ht'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            rcases hc with ⟨⟨_, hld⟩, hwl⟩
            have hwf1 := wf_add depth (c.off2 + wLoc.1) u t hwf
            refine ⟨wf_add depth wBase.1 (-u) _ hwf1, ?_⟩
            rw [eval_add _ depth 0 1 wBase.1 (-u) _ hwf1 hbd,
                eval_add _ depth 0 1 (c.off2 + wLoc.1) u t hwf hld]
            simp only [Nat.zero_add, Nat.one_mul]
            rw [orbitVec_b2 c S hro wLoc.1, orbitVec_base c S wBase.1 hbr,
                ← eval_of_checkWit 12 c.gB2 c.rep2 S.b2.h S.b2_sym m8 wLoc hwl,
                ← eval_of_checkWit 8 c.g8 c.rep0 S.h0 S.h0_sym m8 wBase hwb,
                S.coup2 m8 hm1 hm255, Int.neg_mul]
            omega
          · contradiction
        · contradiction
    · contradiction

private theorem foldM_ineqs_sound (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (hro : c.rCol < c.off2) :
    ∀ (l : List (Int × IneqRule)) (t t' : CoeffTree),
      t.wf depth →
      foldMOpt (checkAndAddIneq c) t l = some t' →
      t'.wf depth ∧
      CoeffTree.eval (orbitVec c S) depth 0 1 t ≤ CoeffTree.eval (orbitVec c S) depth 0 1 t'
  | [], t, t', hwf, hok => by
    simp only [foldMOpt] at hok; injection hok with h; subst h
    exact ⟨hwf, Int.le_refl _⟩
  | x :: xs, t, t', hwf, hok => by
    simp only [foldMOpt] at hok
    cases hx : checkAndAddIneq c t x with
    | none => rw [hx] at hok; contradiction
    | some t1 =>
      rw [hx] at hok
      have ⟨hwf1, hle1⟩ := checkAndAddIneq_sound c S hro t t1 x hwf hx
      have ⟨hwf2, hle2⟩ := foldM_ineqs_sound c S hro xs t1 t' hwf1 hok
      exact ⟨hwf2, Int.le_trans hle1 hle2⟩

private theorem foldM_eqs_sound (c : DualCert)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2)
    (hro : c.rCol < c.off2) :
    ∀ (l : List (Int × EqRule)) (t t' : CoeffTree),
      t.wf depth →
      foldMOpt (checkAndAddEq c) t l = some t' →
      t'.wf depth ∧
      CoeffTree.eval (orbitVec c S) depth 0 1 t' = CoeffTree.eval (orbitVec c S) depth 0 1 t
  | [], t, t', hwf, hok => by
    simp only [foldMOpt] at hok; injection hok with h; subst h
    exact ⟨hwf, rfl⟩
  | x :: xs, t, t', hwf, hok => by
    simp only [foldMOpt] at hok
    cases hx : checkAndAddEq c t x with
    | none => rw [hx] at hok; contradiction
    | some t1 =>
      rw [hx] at hok
      have ⟨hwf1, heq1⟩ := checkAndAddEq_sound c S hro t t1 x hwf hx
      have ⟨hwf2, heq2⟩ := foldM_eqs_sound c S hro xs t1 t' hwf1 hok
      exact ⟨hwf2, heq2.trans heq1⟩

/-- **Master Soundness Theorem**: whenever `verifyDualCert c = true`, EVERY
    `SymMultiBlockScheme` for `(c.minAuth, c.g8, c.gB1, c.gB2, c.steps1, c.steps2)`
    unconditionally satisfies `c.D * S.R >= c.N * S.h0 1`. -/
theorem verifyDualCert_sound (c : DualCert)
    (hok : verifyDualCert c = true)
    (S : SymMultiBlockScheme c.minAuth c.g8 c.gB1 c.gB2 c.steps1 c.steps2) :
    c.N * S.h0 1 ≤ c.D * S.R := by
  simp only [verifyDualCert] at hok
  split at hok
  · contradiction
  rename_i hnh
  have hhdr := eq_true_of_not_bang _ hnh
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨hr1, h12⟩, hrd⟩, ho0r⟩, ho0d⟩, hrep01⟩
  have hro : c.rCol < c.off2 := Nat.lt_trans hr1 h12
  cases hf1 : foldMOpt (checkAndAddIneq c) .zero c.ineqs with
  | none => rw [hf1] at hok; contradiction
  | some t1 =>
    rw [hf1] at hok; dsimp only at hok
    cases hf2 : foldMOpt (checkAndAddEq c) t1 c.eqs with
    | none => rw [hf2] at hok; contradiction
    | some t2 =>
      rw [hf2] at hok; dsimp only at hok
      have ⟨hwf1, hle1⟩ := foldM_ineqs_sound c S hro c.ineqs .zero t1 (wf_zero depth) hf1
      have ⟨hwf2, heq2⟩ := foldM_eqs_sound c S hro c.eqs t1 t2 hwf1 hf2
      have h0_eval : CoeffTree.eval (orbitVec c S) depth 0 1 .zero = 0 := rfl
      have ht2_nonneg : 0 ≤ CoeffTree.eval (orbitVec c S) depth 0 1 t2 := by
        rw [heq2]; exact h0_eval ▸ hle1
      have hwf3 := wf_add depth c.rCol (-c.D) t2 hwf2
      have hzero := eval_of_isAllZero (orbitVec c S) depth 0 1
        (CoeffTree.add depth c.o0 c.N (CoeffTree.add depth c.rCol (-c.D) t2)) hok
      rw [eval_add _ depth 0 1 c.o0 c.N _ hwf3 ho0d,
          eval_add _ depth 0 1 c.rCol (-c.D) t2 hwf2 hrd] at hzero
      simp only [Nat.zero_add, Nat.one_mul] at hzero
      rw [orbitVec_R c S, orbitVec_base c S c.o0 ho0r, hrep01, Int.neg_mul] at hzero
      omega

end MatroidSS
