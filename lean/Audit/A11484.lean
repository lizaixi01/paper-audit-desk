import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11484

-- A variable subset is its indicator function. none is the one signal.
-- The two noise coordinates are some true and some false.
abbrev SelRow := Option Bool → Bool

noncomputable def stBit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def stNoise (v : SelRow) : ℝ :=
  stBit (v (some true)) + stBit (v (some false))

variable {D : Type} [Fintype D] {J : Type} [Fintype J]

-- A row is uniform on D. The ordered pair has the product law.
noncomputable def stMean (f : D → ℝ) : ℝ :=
  (∑ z, f z) / Fintype.card D

noncomputable def stIID (f : D → D → ℝ) : ℝ :=
  stMean fun x => stMean fun y => f x y

-- L286-294. For n=2 there are two equiprobable subsamples without replacement.
noncomputable def stHalf (f : D → ℝ) : ℝ :=
  stIID fun x y => (f x + f y) / 2

-- Use the same selector on a singleton and on the sum of both rows.
-- Addition in D is commutative, so the full-sample rule is symmetric.
noncomputable def stFull [AddCommGroup D] (f : D → ℝ) : ℝ :=
  stIID fun x y => f (x+y)

-- L435-438. Invariance in law of the entire two-coordinate noise vector
-- under its only nonidentity permutation, tested against all real functions.
def stExchange (E : (D → ℝ) → ℝ) (v : D → SelRow) : Prop :=
  ∀ g : Bool → Bool → ℝ,
    E (fun z => g (v z (some true)) (v z (some false))) =
    E (fun z => g (v z (some false)) (v z (some true)))

-- L439-440. Signal and noise cardinalities are 1 and 2.
def stGuess (E : (D → ℝ) → ℝ) (v : D → SelRow) : Prop :=
  0 < E (fun z => stNoise (v z)) ∧
  (1 : ℝ)/2 ≤ E (fun z => stBit (v z none)) / E (fun z => stNoise (v z))

-- L424-431. Union along the tuning path for a given data set.
def stUnion (F : J → D → SelRow) (z : D) (i : Option Bool) : Bool :=
  decide (∃ j, F j z i = true)

noncomputable def stQ (F : J → D → SelRow) : ℝ :=
  stHalf fun z => stBit (stUnion F z none) + stNoise (stUnion F z)

-- L389-393. For a nonempty finite grid a maximum reaches the threshold
-- exactly when at least one parameter reaches it, on this fixed data set.
noncomputable def stStable (F : J → D → SelRow) (π : ℝ) (x y : D) (i : Option Bool) : Bool :=
  decide (∃ j, π ≤ (stBit (F j x i) + stBit (F j y i))/2)

noncomputable def stEV (F : J → D → SelRow) (π : ℝ) : ℝ :=
  stIID fun x y => stNoise (stStable F π x y)

-- [REPAIR] CONSERVATIVE_NARROWING: take n=2 iid uniform observations on a
-- nonempty finite abelian group, p=3 and deterministic selectors (L252-269).
-- A finite grid J is indexed by distinct positive real tuning values.
-- [REPAIR] IMPLICIT_GUARD: require 1/2 < π < 1 and positive denominators.
-- [REPAIR] CONSERVATIVE_NARROWING: require both hypotheses at each fixed
-- parameter for the half and full samples. Also impose the journal version
-- of (8) on the path union for both sizes. No joint path symmetry is printed.
def claim_1 : Prop :=
  ∀ (D J : Type) [Fintype D] [Nonempty D] [AddCommGroup D] [Fintype J] [Nonempty J]
    (tune : J → ℝ) (F : J → D → SelRow) (π : ℝ),
    Function.Injective tune → (∀ j, 0 < tune j) → 1/2 < π → π < 1 →
    (∀ j, stExchange stHalf (F j) ∧ stExchange stFull (F j) ∧
      stGuess stHalf (F j) ∧ stGuess stFull (F j)) →
    stGuess stHalf (stUnion F) → stGuess stFull (stUnion F) →
    stEV F π ≤ (1/(2*π-1)) * (stQ F ^ 2 / 3)

variable {D : Type} [Fintype D]

lemma stPlus (f g : D → ℝ) :
    stMean (fun x => f x + g x) = stMean f + stMean g := by
  unfold stMean
  rw [Finset.sum_add_distrib, add_div]

lemma stMinus (f g : D → ℝ) :
    stMean (fun x => f x - g x) = stMean f - stMean g := by
  unfold stMean
  rw [Finset.sum_sub_distrib, sub_div]

lemma stScale (f : D → ℝ) (a : ℝ) :
    stMean (fun x => f x * a) = stMean f * a := by
  unfold stMean
  rw [← Finset.sum_mul]
  ring

lemma stDivide (f : D → ℝ) (a : ℝ) :
    stMean (fun x => f x / a) = stMean f / a := by
  simp only [div_eq_mul_inv, stScale]

lemma stTransposition (v : D → SelRow)
    (h : stMean (fun z => stBit (v z (some true))) =
      stMean (fun z => stBit (v z (some false)))) :
    stExchange stMean v := by
  intro g
  have flip (a b : Bool) : g a b - g b a =
      (stBit a - stBit b) * (g true false - g false true) := by
    cases a <;> cases b <;> simp [stBit]
  apply sub_eq_zero.mp
  rw [← stMinus]
  conv_lhs =>
    arg 1
    ext z
    rw [flip]
  rw [stScale, stMinus, h, sub_self, zero_mul]

variable [Nonempty D]

lemma stConst (c : ℝ) : stMean (fun _ : D => c) = c := by
  have h : (Fintype.card D : ℝ) ≠ 0 := by positivity
  unfold stMean
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c h

lemma stHalf_eq : (stHalf : (D → ℝ) → ℝ) = stMean := by
  funext f
  unfold stHalf stIID
  simp_rw [stDivide, stPlus, stConst]
  ring

lemma stFull_eq [AddCommGroup D] : (stFull : (D → ℝ) → ℝ) = stMean := by
  funext f
  have h (x : D) : stMean (fun y => f (x + y)) = stMean f := by
    unfold stMean
    rw [show (∑ y, f (x+y)) = ∑ y, f y from Equiv.sum_comp (Equiv.addLeft x) f]
  unfold stFull stIID
  simp_rw [h]
  exact stConst _

abbrev StObs := Fin 16
abbrev StGrid := {S : Finset StObs // S.card = 2}

lemma stCover (x y : StObs) : ∃ j : StGrid, x ∈ j.val ∧ y ∈ j.val := by
  by_cases e : x = y
  · subst y
    obtain ⟨z,hz⟩ := exists_ne x
    exact ⟨⟨{x,z},by simp [Ne.symm hz]⟩, by simp, by simp⟩
  · exact ⟨⟨{x,y},by simp [e]⟩, by simp, by simp⟩

lemma stMass (s : Finset StObs) :
    stMean (fun x => stBit (decide (x ∈ s))) = (s.card : ℝ) / 16 := by
  simp [stMean, stBit, StObs]

def stRule (a b : Finset StObs) (j : StGrid) (x : StObs) : SelRow
  | none => decide (x ∈ a)
  | some true => decide (x ∈ j.val)
  | some false => decide (x ∈ b)

lemma stPointwise (a b : Finset StObs) (ha : a.card = 9) (hb : b.card = 2)
    (j : StGrid) :
    stExchange stMean (stRule a b j) ∧ stGuess stMean (stRule a b j) := by
  constructor
  · apply stTransposition
    simp only [stRule, stMass, j.property, hb]
  · unfold stGuess stNoise
    rw [stPlus]
    simp only [stRule, stMass, j.property, ha, hb]
    norm_num

def stAlong (a b : Finset StObs) (x : StObs) : SelRow
  | none => decide (x ∈ a)
  | some true => true
  | some false => decide (x ∈ b)

lemma stAlong_eq (a b : Finset StObs) : stUnion (stRule a b) = stAlong a b := by
  funext x i
  obtain ⟨j,hj,_⟩ := stCover x x
  have : Nonempty StGrid := ⟨j⟩
  rcases i with _ | (_ | _)
  · simp [stUnion, stRule, stAlong]
  · simp [stUnion, stRule, stAlong]
  · simp [stUnion, stRule, stAlong]
    exact ⟨j.val,j.property,hj⟩

lemma stCounts (a b : Finset StObs) (ha : a.card = 9) (hb : b.card = 2) :
    stMean (fun z => stBit (stUnion (stRule a b) z none)) = 9/16 ∧
    stMean (fun z => stNoise (stUnion (stRule a b) z)) = 9/8 := by
  rw [stAlong_eq]
  unfold stNoise
  rw [stPlus]
  simp only [stAlong, stMass, stConst, ha, hb]
  norm_num [stBit]

lemma stPairCount (a b : Finset StObs) (x y : StObs) :
    stNoise (stStable (stRule a b) (49/50) x y) =
      1 + stBit (decide (y ∈ b)) * stBit (decide (x ∈ b)) := by
  obtain ⟨j,hx,hy⟩ := stCover x y
  have h : stStable (stRule a b) (49/50) x y (some true) = true := by
    unfold stStable
    apply decide_eq_true
    refine ⟨j, ?_⟩
    norm_num [stRule, hx, hy, stBit]
  unfold stNoise
  rw [h]
  have : Nonempty StGrid := ⟨j⟩
  by_cases h₁ : x ∈ b <;> by_cases h₂ : y ∈ b <;>
    norm_num [stStable,stRule,stBit,h₁,h₂]

lemma stEVExact (a b : Finset StObs) (hb : b.card = 2) :
    stEV (stRule a b) (49/50) = 65/64 := by
  unfold stEV stIID
  simp_rw [stPairCount,stPlus,stConst,stScale,stMass]
  simp_rw [mul_comm ((b.card : ℝ) / 16), stScale, stMass]
  norm_num [hb]

-- Relabel the 120 two-point subsets by positive real tuning parameters.
noncomputable def stTune (j : StGrid) : ℝ :=
  ((Fintype.equivFin StGrid j).val : ℝ) + 1

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let a := Finset.Iio (9 : StObs)
  let b := Finset.Iio (2 : StObs)
  have ha : a.card = 9 := Fin.card_Iio _
  have hb : b.card = 2 := Fin.card_Iio _
  have : Nonempty StGrid := ⟨⟨b,hb⟩⟩
  have hinj : Function.Injective stTune := by
    intro i j hij
    unfold stTune at hij
    apply (Fintype.equivFin StGrid).injective
    apply Fin.ext
    exact_mod_cast add_right_cancel hij
  have hpos (j : StGrid) : 0 < stTune j := by unfold stTune; positivity
  have hh := h StObs StGrid stTune (stRule a b) (49/50) hinj hpos (by norm_num) (by norm_num)
  unfold stQ at hh
  rw [stHalf_eq, stFull_eq] at hh
  have hfix := stPointwise a b ha hb
  obtain ⟨hs,hn⟩ := stCounts a b ha hb
  have hg : stGuess stMean (stUnion (stRule a b)) := by
    unfold stGuess
    rw [hs,hn]
    norm_num
  specialize hh (fun j => ⟨(hfix j).1,(hfix j).1,(hfix j).2,(hfix j).2⟩) hg hg
  rw [stPlus,hs,hn] at hh
  rw [stEVExact a b hb] at hh
  norm_num at hh

end Audit.A11484
