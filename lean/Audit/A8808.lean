import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Bounds.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8808

def kkProperty {X : Type} [Fintype X] (H : Finset (Finset X)) : Prop :=
  H.Nonempty ∧ H ≠ Finset.univ ∧ ∀ A ∈ H, ∀ B : Finset X, A ⊆ B → B ∈ H

noncomputable def kkEll {X : Type} [DecidableEq X] (H : Finset (Finset X)) : ℕ :=
  max 2 ((H.filter (fun A => ∀ B ∈ H, B ⊆ A → B = A)).sup Finset.card)

def kkThreshold {X : Type} [Fintype X] (H : Finset (Finset X)) (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧
    (∑ A ∈ H, p ^ A.card * (1 - p) ^ (Fintype.card X - A.card)) = 1 / 2

def kkSmall {X : Type} (H : Finset (Finset X)) (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ G : Finset (Finset X),
    (∀ A ∈ H, ∃ S ∈ G, S ⊆ A) ∧ (∑ S ∈ G, p ^ S.card) ≤ 1 / 2

def kkWeakSmall {X : Type} [Fintype X] (H : Finset (Finset X)) (p : ℝ) : Prop :=
  p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ w : Finset X → ℝ,
    (∀ S, 0 ≤ w S) ∧ (∀ A ∈ H, 1 ≤ ∑ S ∈ A.powerset, w S) ∧
    (∑ S : Finset X, w S * p ^ S.card) ≤ 1 / 2

def claim_1 : Prop :=
  ∃ K : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X)),
    kkProperty H → ∃ pc q : ℝ, kkThreshold H pc ∧ IsGreatest {p | kkSmall H p} q ∧
      pc ≤ K * q * Real.logb 2 (kkEll H : ℝ)

def claim_2 : Prop :=
  ∃ K : ℝ, ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X)),
    kkProperty H → ∃ pc qf : ℝ, kkThreshold H pc ∧ IsGreatest {p | kkWeakSmall H p} qf ∧
      pc < K * qf * Real.logb 2 (kkEll H : ℝ)

open scoped Classical

-- The paper suppresses integer rounding. Round upwards and take all
-- vertices when the nominal sample size would exceed the ground set.
noncomputable def koSize (n : ℕ) (r : ℝ) : ℕ := min n ⌈r⌉₊

def koBound {X : Type} (H : Finset (Finset X)) (l : ℝ) : Prop :=
  ∀ S ∈ H, (S.card : ℝ) ≤ l

def koHit {X : Type} (H : Finset (Finset X)) (W : Finset X) : Prop :=
  ∃ S ∈ H, S ⊆ W

def koSmall {X : Type} (H : Finset (Finset X)) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset X), (∀ S ∈ H, koHit G S) ∧
    (∑ U ∈ G, p ^ U.card) ≤ 1 / 2

noncomputable def koSamples (X : Type) [Fintype X] (w : ℕ) : Finset (Finset X) :=
  Finset.powersetCard w (Finset.univ : Finset X)

-- Uniform small-o in the edge bound. Base two as in Notations and Conventions.
def claim_3 : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℝ,
    ∀ l : ℝ, 2 ≤ l → l₀ ≤ l →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X)) (p : ℝ),
      0 ≤ p → p ≤ 1 → H.Nonempty → koBound H l → ¬ koSmall H p →
      let n := Fintype.card X
      let A := koSamples X (koSize n (L * p * Real.logb 2 l * n))
      (1 - ε) * (A.card : ℝ) ≤ ((A.filter (koHit H)).card : ℝ)

-- Edge witnesses ensure that tied fragments may be chosen arbitrarily.
def koChoice {X : Type} [DecidableEq X] (H : Finset (Finset X))
    (W S T : Finset X) : Prop :=
  (∃ E ∈ H, E ⊆ W ∪ S ∧ T = E \ W) ∧
    ∀ E ∈ H, E ⊆ W ∪ S → T.card ≤ (E \ W).card

noncomputable def koLarge {X : Type} [DecidableEq X] (H : Finset (Finset X))
    (l : ℝ) (T : Finset X → Finset X → Finset X) (W : Finset X) :
    Finset (Finset X) :=
  (H.filter (fun S => (9 / 10 : ℝ) * l ≤ ((T S W).card : ℝ))).image (fun S => T S W)

-- The expected cost of the distinct large fragments, strictly bounded.
def claim_4 : Prop :=
  ∃ L₀ : ℝ, 1 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X)) (p l : ℝ),
      0 ≤ p → p ≤ 1 → 0 < l → koBound H l →
      let n := Fintype.card X
      let A := koSamples X (koSize n (L * p * n))
      ∀ T : Finset X → Finset X → Finset X,
        (∀ W ∈ A, ∀ S ∈ H, koChoice H W S (T S W)) →
        (∑ W ∈ A, ∑ U ∈ koLarge H l T W, p ^ U.card) <
          (A.card : ℝ) * Real.rpow L (-(8 / 10 : ℝ) * l)

-- Index i below corresponds to the paper's step i+1.
-- The thresholds b i may be any real cutoffs, including (0.9)^(i+1) times ell.
def kpSpec {X : Type} [DecidableEq X] (H : Finset (Finset X))
    (W S T : Finset X) : Prop :=
  (∃ A ∈ H, A ⊆ W ∪ S ∧ T = A \ W) ∧
  ∀ A ∈ H, A ⊆ W ∪ S → T.card ≤ (A \ W).card

noncomputable def kpLarge {X : Type} [DecidableEq X]
    (H : Finset (Finset X)) (T : Finset X → Finset X) (b : ℝ) : Finset (Finset X) :=
  H.filter fun S => b ≤ ((T S).card : ℝ)

noncomputable def kpNext {X : Type} [DecidableEq X]
    (H : Finset (Finset X)) (T : Finset X → Finset X) (b : ℝ) : Finset (Finset X) :=
  (H \ kpLarge H T b).image T

noncomputable def kpIter {X : Type} [DecidableEq X]
    (H : Finset (Finset X)) (T : ℕ → Finset X → Finset X) (b : ℕ → ℝ) :
    ℕ → Finset (Finset X)
  | 0 => H
  | i+1 => kpNext (kpIter H T b i) (T i) (b i)

noncomputable def kpCover {X : Type} [DecidableEq X]
    (H : Finset (Finset X)) (T : ℕ → Finset X → Finset X) (b : ℕ → ℝ) (n : ℕ) :=
  (Finset.range n).biUnion fun i => (kpLarge (kpIter H T b i) (T i) (b i)).image (T i)

-- Pointwise in the draws W, with arbitrary choices among minimum fragments.
-- Only the final cutoff, not the sampling distribution or earlier bounds, is needed.
def claim_5 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Finset (Finset X))
    (W : ℕ → Finset X) (T : ℕ → Finset X → Finset X) (b : ℕ → ℝ) (m : ℕ),
    b m < 1 →
    (∀ i ≤ m, ∀ S ∈ kpIter H T b i, kpSpec (kpIter H T b i) (W i) S (T i S)) →
    (∃ A ∈ H, A ⊆ (Finset.range (m+1)).biUnion W) ∨
    ∀ S ∈ H, ∃ U ∈ kpCover H T b (m+1), U ⊆ S

theorem prove_claim_5 : claim_5 := by
  intro X _ _ H W T b m hb hT
  have capture (i : ℕ) (hi : i ≤ m) :
      ∀ S ∈ kpIter H T b i, ∃ A ∈ H, A ⊆ (Finset.range (m+1)).biUnion W ∪ S := by
    induction i with
    | zero =>
      intro S hS
      exact ⟨S,hS,fun _ hx => Finset.mem_union.mpr (Or.inr hx)⟩
    | succ i ih =>
      intro S hS
      rw [kpIter, kpNext] at hS
      obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hS
      have hi' := Nat.le_of_succ_le hi
      obtain ⟨B,hB,_,eq⟩ := (hT i hi' U (Finset.mem_sdiff.mp hU).1).1
      obtain ⟨A,hA,sub⟩ := ih hi' B hB
      refine ⟨A,hA,?_⟩
      intro x hx
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp (sub hx) with hw | hxB
      · exact Or.inl hw
      by_cases hw : x ∈ W i
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi'),hw⟩)
      · rw [eq]
        exact Or.inr (Finset.mem_sdiff.mpr ⟨hxB,hw⟩)
  by_cases win : ∃ A ∈ H, A ⊆ (Finset.range (m+1)).biUnion W
  · exact Or.inl win
  right
  intro S hS
  by_contra h
  have walk (i : ℕ) (hi : i ≤ m+1) : ∃ U ∈ kpIter H T b i, U ⊆ S := by
    induction i with
    | zero => exact ⟨S,hS,fun _ hx => hx⟩
    | succ i ih =>
      have hi' : i ≤ m := Nat.le_of_succ_le_succ hi
      obtain ⟨U,hU,sub⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨B,_,leB,eq⟩ := (hT i hi' U hU).1
      have st : T i U ⊆ S := by
        rw [eq]
        intro x hx
        obtain ⟨hxB,hxW⟩ := Finset.mem_sdiff.mp hx
        exact sub ((Finset.mem_union.mp (leB hxB)).resolve_left hxW)
      have small : U ∉ kpLarge (kpIter H T b i) (T i) (b i) := by
        intro hu
        exact h ⟨T i U,Finset.mem_biUnion.mpr
          ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi'),Finset.mem_image.mpr ⟨U,hu,rfl⟩⟩,st⟩
      rw [kpIter, kpNext]
      exact ⟨T i U,Finset.mem_image.mpr ⟨U,Finset.mem_sdiff.mpr ⟨hU,small⟩,rfl⟩,st⟩
  obtain ⟨U,hU,_⟩ := walk (m+1) le_rfl
  rw [kpIter,kpNext] at hU
  obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨hv,hs⟩ := Finset.mem_sdiff.mp hV
  have lt : ((T m V).card : ℝ) < 1 := lt_trans (lt_of_not_ge
    (fun hge => hs (Finset.mem_filter.mpr ⟨hv,hge⟩))) hb
  have empty : T m V = ∅ := by
    have cn : (T m V).card < 1 := by exact_mod_cast lt
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ cn))
  obtain ⟨B,hB,_,eq⟩ := (hT m le_rfl V hv).1
  obtain ⟨A,hA,sub⟩ := capture m le_rfl B hB
  apply win
  refine ⟨A,hA,?_⟩
  intro x hx
  rcases Finset.mem_union.mp (sub hx) with hw | hxB
  · exact hw
  apply Finset.mem_biUnion.mpr
  refine ⟨m,Finset.mem_range.mpr (Nat.lt_succ_self m),?_⟩
  by_contra hw
  have hxT : x ∈ T m V := by rw [eq]; exact Finset.mem_sdiff.mpr ⟨hxB,hw⟩
  rw [empty] at hxT
  exact Finset.notMem_empty x hxT

end Audit.A8808
