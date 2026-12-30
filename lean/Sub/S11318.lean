import Audit.A11306
import Audit.A11306s1
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11318

open Audit.A11306 Audit.A11306s1 Module Finset
variable (K : Type) [Field K] [Fintype K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]

theorem iterF (x : E) (i : ℕ) : scFrob K E i x = x ^ (Fintype.card K ^ i) := by
  rw [scFrob, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, pow_iterate]

theorem value_match {k : ℕ} (hk : 0 < k) (η : E) (h : ℕ) (a : Fin k → E) (x : E) :
    scPoly K k (scCoeff K hk η h a) x = sheekeyValue (Fintype.card K) h hk η a x := by
  rw [scPoly, LinearMap.sum_apply, sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  simp [scCoeff,iterF,sheekeyValue]

omit [FiniteDimensional K E] in
theorem eta_match [Fintype E] (η : E) (k : ℕ) :
    Algebra.norm K η ≠ (-1 : K) ^ (finrank K E*k) ↔
    η ^ ((Fintype.card K ^ finrank K E-1)/(Fintype.card K-1)) ≠ (-1 : E) ^ (finrank K E*k) := by
  rw [← (algebraMap K E).injective.ne_iff, FiniteField.algebraMap_norm_eq_pow,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=K) (V:=E),
    map_pow,map_neg,map_one]


theorem pmatch {k : ℕ} (hk : 0 < k) (hle : k < finrank K E) (η : E) (h : ℕ) :
    scParameters K E k (scFamily K hk η h) ↔
    ∃ S : Submodule K (E →ₗ[K] E),
      (∀ a : Fin k → E, ∃ f ∈ S, ∀ x, f x = sheekeyValue (Fintype.card K) h hk η a x) ∧
      (∀ f ∈ S, ∃ a : Fin k → E, ∀ x, f x = sheekeyValue (Fintype.card K) h hk η a x) ∧
      finrank K S = finrank K E*k ∧ Nat.card S = Fintype.card K^(finrank K E*k) ∧
      IsLeast {d : ℕ | ∃ f ∈ S, ∃ g ∈ S, f ≠ g ∧
        finrank K (LinearMap.range (f-g)) = d} (finrank K E-k+1) := by
  have ht : finrank K E - (finrank K E - k + 1) + 1 = k := by omega
  unfold scParameters
  dsimp only
  rw [ht]
  constructor
  · rintro ⟨⟨U,hu,hd⟩,_,hl,hc⟩
    rw [← hu] at hl hc
    refine ⟨U, ?_, ?_, hd, hc, hl⟩
    · intro a
      refine ⟨scPoly K k (scCoeff K hk η h a), ?_,value_match K hk η h a⟩
      show _ ∈ (U : Set (Module.End K E))
      rw [hu]
      exact ⟨a,rfl⟩
    · intro f hf
      change f ∈ (U : Set (Module.End K E)) at hf
      rw [hu] at hf
      obtain ⟨a,rfl⟩ := hf
      exact ⟨a,value_match K hk η h a⟩
  · rintro ⟨U,ha,hf,hd,hc,hl⟩
    have hu : (U : Set (Module.End K E)) = scFamily K hk η h := by
      ext f
      constructor
      · intro hx
        obtain ⟨a,he⟩ := hf f hx
        exact ⟨a,LinearMap.ext fun x => (value_match K hk η h a x).trans (he x).symm⟩
      · rintro ⟨a,rfl⟩
        obtain ⟨f,hf',he⟩ := ha a
        have hmap : scPoly K k (scCoeff K hk η h a) = f :=
          LinearMap.ext fun x => (value_match K hk η h a x).trans (he x).symm
        change scPoly K k (scCoeff K hk η h a) ∈ U
        rw [hmap]
        exact hf'
    rw [← hu]
    exact ⟨⟨U,rfl,hd⟩,Module.finrank_linearMap K K E E,hl,hc⟩

theorem solution : Audit.A11306.claim_1 ↔ Audit.A11306s1.claim_1 := by
  classical
  constructor
  · intro H K E _ _ _ _ _ n k h hk hle hn
    subst n
    dsimp only
    intro η he
    exact (pmatch K hk hle η h).mp
      (H K E k hk hle η h ((eta_match K η k).mpr he)).1
  · intro H K E _ _ _ _ _ k hk hle η h he
    let : Finite E := Module.finite_of_finite K
    let : Fintype E := Fintype.ofFinite E
    have hall : ∀ (a : E) (t : ℕ), Algebra.norm K a ≠ (-1 : K)^(finrank K E*k) →
        scParameters K E k (scFamily K hk a t) := by
      intro a t ha
      exact (pmatch K hk hle a t).mpr
        (H K E (finrank K E) k t hk hle rfl a ((eta_match K a k).mp ha))
    refine ⟨hall η h he, hall 0 0 ?_⟩
    rw [Algebra.norm_eq_zero_iff.mpr (rfl : (0:E) = 0)]
    exact (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)).symm

end Sub.S11318
