import Mathlib.Analysis.Real.Cardinality
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

set_option autoImplicit false

namespace Audit.A2564

def ValidIntervals {V : Type} (l r : V → ℝ) : Prop :=
  ∀ v, l v ≤ r v

def ProperIntervals {V : Type} (l r : V → ℝ) : Prop :=
  ∀ u v, l u ≤ l v → r v ≤ r u → l u = l v ∧ r u = r v

def GraphIntervals {V : Type} (G : SimpleGraph V) (l r : V → ℝ) : Prop :=
  ValidIntervals l r ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u)

def UnitGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ l : V → ℝ, GraphIntervals G l (fun v => l v + 1)

def ClawFreeIntervals {V : Type} (G : SimpleGraph V) : Prop :=
  (∃ l r, GraphIntervals G l r) ∧
    ¬ ∃ c a b d : V, G.Adj c a ∧ G.Adj c b ∧ G.Adj c d ∧
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

def ProperGraph {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ l r, GraphIntervals G l r ∧ ProperIntervals l r

def claim_1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V),
    (UnitGraph G ↔ ClawFreeIntervals G) ∧ (ClawFreeIntervals G ↔ ProperGraph G)

def OrderIntervals {V : Type} [PartialOrder V] (l r : V → ℝ) : Prop :=
  ValidIntervals l r ∧ ∀ u v, u < v ↔ r u < l v

def UnitOrder (V : Type) [PartialOrder V] : Prop :=
  ∃ l : V → ℝ, OrderIntervals l (fun v => l v + 1)

def SemiOrder (V : Type) [PartialOrder V] : Prop :=
  ∃ f : V → ℝ, ∀ u v, u < v ↔ f u + 1 < f v

def Incomparable {V : Type} [PartialOrder V] (u v : V) : Prop :=
  ¬ u ≤ v ∧ ¬ v ≤ u

def NoOnePlusThree (V : Type) [PartialOrder V] : Prop :=
  (∃ l r : V → ℝ, OrderIntervals l r) ∧
    ¬ ∃ a b c d : V, a < b ∧ b < c ∧
      Incomparable d a ∧ Incomparable d b ∧ Incomparable d c

def ProperOrder (V : Type) [PartialOrder V] : Prop :=
  ∃ l r : V → ℝ, OrderIntervals l r ∧ ProperIntervals l r

def claim_2 : Prop :=
  ∀ (V : Type) [PartialOrder V],
    (UnitOrder V ↔ SemiOrder V) ∧ (SemiOrder V ↔ NoOnePlusThree V) ∧
      (NoOnePlusThree V ↔ ProperOrder V)

theorem no_disjoint_unit_intervals (l : ℝ → ℝ)
    (h : ∀ u v, u ≠ v → l u + 1 < l v ∨ l v + 1 < l u) : False := by
  classical
  have ex (u : ℝ) : ∃ q : ℚ, l u < (q : ℝ) ∧ (q : ℝ) < l u + 1 :=
    exists_rat_btwn (by linarith)
  choose q hqlo hqhi using ex
  have inj : Function.Injective q := by
    intro u v eq
    by_contra ne
    have hv := hqlo v
    have hu := hqhi v
    rw [← eq] at hv hu
    rcases h u v ne with huv | hvu
    · exact (lt_asymm hv (lt_trans (hqhi u) huv))
    · exact (lt_asymm (hqlo u) (lt_trans hu hvu))
  exact (not_countable (α := ℝ)) (Function.Injective.countable inj)

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  let G : SimpleGraph ℝ := ⊥
  rcases h ℝ G with ⟨hab, hbc⟩
  have proper : ProperGraph G := by
    refine ⟨id, id, ⟨fun _ => le_rfl, ?_⟩, ?_⟩
    · intro u v ne
      change False ↔ u ≤ v ∧ v ≤ u
      exact ⟨False.elim, fun hv => ne (le_antisymm hv.1 hv.2)⟩
    · intro u v huv hvu
      exact ⟨le_antisymm huv hvu, le_antisymm huv hvu⟩
  obtain ⟨l, _, hadj⟩ := hab.mpr (hbc.mpr proper)
  refine no_disjoint_unit_intervals l ?_
  intro u v ne
  have no : ¬ (l u ≤ l v + 1 ∧ l v ≤ l u + 1) :=
    fun hh => show False from (hadj u v ne).mpr hh
  by_contra hh
  push Not at hh
  exact no ⟨hh.2, hh.1⟩

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  rcases h ℝ with ⟨_, hbc, hcd⟩
  have proper : ProperOrder ℝ := by
    refine ⟨id, id, ⟨fun _ => le_rfl, fun _ _ => Iff.rfl⟩, ?_⟩
    intro u v huv hvu
    exact ⟨le_antisymm huv hvu, le_antisymm huv hvu⟩
  obtain ⟨f, hf⟩ := hbc.mpr (hcd.mpr proper)
  refine no_disjoint_unit_intervals f ?_
  intro u v ne
  rcases lt_or_gt_of_ne ne with huv | hvu
  · exact Or.inl ((hf u v).mp huv)
  · exact Or.inr ((hf v u).mp hvu)

end Audit.A2564
