import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7951

open Finset Filter MeasureTheory

def avoids (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ v : Fin k → ℕ, Function.Injective v → (∀ i, v i ∈ A) → ¬ IsSquare (∏ i, v i)

def pool (k N : ℕ) : Set ℕ :=
  {a | ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ avoids k A ∧ A.card = a}

noncomputable def maxFree (k N : ℕ) := sSup (pool k N)
noncomputable def loss (k N : ℕ) : ℝ := 1 - (maxFree k N : ℝ) / N

def claim_1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    0 < liminf (loss k) atTop ∧ liminf (loss k) atTop ≤ limsup (loss k) atTop

-- Joint law of the k entries and the indicator of E.
abbrev Draw (k : ℕ) := (Fin k → ℕ) × Bool
def eventE (k : ℕ) : Set (Draw k) := {x | x.2 = true}
def hit {k : ℕ} (i : Fin k) (n : ℕ) : Set (Draw k) :=
  {x | x.1 i = n ∧ x.2 = true}
def sameAt {k : ℕ} (i j : Fin k) : Set (Draw k) := {x | x.1 i = x.1 j}

def drawBounds {k : ℕ} (N : ℕ) (μ : Measure (Draw k)) (c C ε : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ x ∂μ, (∀ i, 1 ≤ x.1 i) ∧ IsSquare (∏ i, x.1 i)) ∧
  (∀ᵐ x ∂μ, x ∈ eventE k → ∀ i, x.1 i ≤ N) ∧
  c / (Real.log N)^k ≤ μ.real (eventE k) ∧
  (∀ i j : Fin k, i < j → μ.real (sameAt i j) ≤ ε / (Real.log N)^k) ∧
  (∀ i : Fin k, ∀ n ∈ Icc 1 N, μ.real (hit i n) ≤ C / ((N:ℝ) * (Real.log N)^k))

def claim_2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (μ : ℕ → Measure (Draw k)) (c C : ℝ),
    0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, drawBounds N (μ N) c C ε

variable {k N : ℕ} {c C ε : ℝ} {μ : Measure (Draw k)}

theorem maximalSet (hk : 0 < k) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ avoids k A ∧ A.card = maxFree k N := by
  have ne : (pool k N).Nonempty := by
    refine ⟨0,∅,empty_subset _,?_,rfl⟩
    intro v _ mem
    exact (notMem_empty _ (mem ⟨0,hk⟩)).elim
  have bd : BddAbove (pool k N) := by
    refine ⟨N,?_⟩
    rintro _ ⟨A,h,_,rfl⟩
    simpa [Nat.card_Icc] using card_le_card h
  exact Nat.sSup_mem ne bd

theorem twoBadEvents {A : Finset ℕ} (no : avoids k A)
    (h : drawBounds N μ c C ε) (he : 0 < ε) (hn : 2 ≤ N) :
    μ.real (eventE k) ≤ (k:ℝ)^2 * (ε / (Real.log N)^k) +
      k * (((Icc 1 N \ A).card : ℝ) * (C / ((N:ℝ)*(Real.log N)^k))) := by
  obtain ⟨prob,asq,under,_,collision,atom⟩ := h
  let D := Icc 1 N \ A
  let repeats := fun i j : Fin k => if i < j then sameAt i j else ∅
  let R := ⋃ i, ⋃ j, repeats i j
  let O := ⋃ i : Fin k, ⋃ n ∈ D, hit i n
  have cover : eventE k ≤ᵐ[μ] R ∪ O := by
    filter_upwards [asq,under] with x good inside
    intro hx
    by_cases dup : x ∈ R
    · exact Or.inl dup
    have inj : Function.Injective x.1 := by
      intro i j eq
      rcases lt_trichotomy i j with a|a|a
      · exact (dup (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr
          ⟨j,by simpa [repeats,a,sameAt] using eq⟩⟩)).elim
      · exact a
      exact (dup (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
        ⟨i,by simpa [repeats,a,sameAt] using eq.symm⟩⟩)).elim
    obtain ⟨i,hi⟩ : ∃ i, x.1 i ∉ A := by
      by_contra! goodA
      exact no x.1 inj goodA good.2
    have hd : x.1 i ∈ D := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨good.1 i,inside hx i⟩,hi⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨x.1 i,hd,rfl,hx⟩⟩)
  have lp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have per (i j : Fin k) : μ.real (repeats i j) ≤ ε / (Real.log N)^k := by
    by_cases u : i < j
    · simpa [repeats,u] using collision i j u
    simpa [repeats,u] using (show (0:ℝ) ≤ ε / (Real.log N)^k by positivity)
  have rep : μ.real R ≤ (k:ℝ)^2 * (ε / (Real.log N)^k) := by
    have z : μ.real R ≤ ∑ _i : Fin k, ∑ _j : Fin k, ε / (Real.log N)^k := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      apply sum_le_sum
      intro i _
      refine (measureReal_iUnion_fintype_le _).trans ?_
      exact sum_le_sum fun j _ => per i j
    simpa [sq,mul_assoc] using z
  have out : μ.real O ≤ (k:ℝ) * (D.card * (C / ((N:ℝ)*(Real.log N)^k))) := by
    have z : μ.real O ≤ ∑ _i : Fin k, ∑ _n ∈ D, C / ((N:ℝ)*(Real.log N)^k) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      apply sum_le_sum
      intro i _
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      exact sum_le_sum fun n h => atom i n (Finset.mem_sdiff.mp h).1
    simpa using z
  have bound : μ.real (eventE k) ≤ μ.real (R ∪ O) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae cover)
  exact bound.trans ((measureReal_union_le _ _).trans (add_le_add rep out))

theorem densityGap (hk : 4 ≤ k) (hn : 2 ≤ N) (p : 0 < c) (q : 0 < C)
    (h : drawBounds N μ c C (c/(2*(k:ℝ)^2))) :
    c / (2*k*C) ≤ loss k N := by
  obtain ⟨A,sub,no,sz⟩ := maximalSet (by omega : 0 < k) N
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have np : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have lg : 0 < Real.log N := Real.log_pos (by exact_mod_cast hn)
  have num : ((Icc 1 N \ A).card:ℝ) = (N:ℝ) - maxFree k N := by
    have z := card_sdiff_add_card_eq_card sub
    rw [sz,Nat.card_Icc,Nat.add_sub_cancel] at z
    exact eq_sub_of_add_eq (by exact_mod_cast z)
  have b := h.2.2.2.1.trans (twoBadEvents no h (by positivity) hn)
  rw [num] at b
  unfold loss
  rw [show 1 - (maxFree k N:ℝ) / N = ((N:ℝ) - maxFree k N) / N by
    rw [sub_div,div_self np.ne']]
  field_simp at b ⊢
  linarith

-- The reduction from Proposition 2.1 to Theorem 1.2 uses the finite union bound.
theorem constructionImpliesTheorem (choice : claim_2) : claim_1 := by
  intro k hk
  obtain ⟨μ,c,C,cp,Cp,est⟩ := choice k hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lower : ∀ᶠ N : ℕ in atTop, c / (2*k*C) ≤ loss k N := by
    filter_upwards [est (c/(2*(k:ℝ)^2)) (by positivity),eventually_ge_atTop 2] with N h hn
    exact densityGap hk hn cp Cp h
  have upper : ∀ᶠ N : ℕ in atTop, loss k N ≤ 1 := by
    exact Eventually.of_forall fun _ => sub_le_self _ (by positivity)
  have bound := isBoundedUnder_of_eventually_le upper
  exact ⟨lt_of_lt_of_le (by positivity) (le_liminf_of_le bound.isCoboundedUnder_ge lower),
    liminf_le_limsup bound (isBoundedUnder_of_eventually_ge lower)⟩

end Audit.A7951
