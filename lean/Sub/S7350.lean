import Mathlib
import Audit.A3489

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7350

open Audit.A3489

def sPow (x : Equiv.Perm (Fin 4 → Bool)) (b : Bool) : Equiv.Perm (Fin 4 → Bool) :=
  if b then x else 1

def sElem (b c a : Bool) : Equiv.Perm (Fin 4 → Bool) :=
  sPow (permC 4) b * sPow (permA 4) c * sPow (permR 4) a

lemma sElem_mem (b c a : Bool) : sElem b c a ∈ symGroup 4 := by
  have hC : sPow (permC 4) b ∈ symGroup 4 := by
    cases b
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [sPow])
  have hA : sPow (permA 4) c ∈ symGroup 4 := by
    cases c
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [sPow])
  have hR : sPow (permR 4) a ∈ symGroup 4 := by
    cases a
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp [sPow])
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hC hA) hR

lemma sElem_inj : Function.Injective (fun p : Bool × Bool × Bool => sElem p.1 p.2.1 p.2.2) := by
  decide

lemma sElem_subtype_inj :
    Function.Injective (fun p : Bool × Bool × Bool =>
      (⟨sElem p.1 p.2.1 p.2.2, sElem_mem p.1 p.2.1 p.2.2⟩ : symGroup 4)) := by
  intro p q hpq
  apply sElem_inj
  exact congrArg (fun g : symGroup 4 => (g : Equiv.Perm (Fin 4 → Bool))) hpq

noncomputable def szEquiv : Bool × Bool × Bool ≃ symGroup 4 := by
  letI : Fintype (symGroup 4) := Fintype.ofFinite _
  refine Equiv.ofBijective
    (fun p => (⟨sElem p.1 p.2.1 p.2.2, sElem_mem p.1 p.2.1 p.2.2⟩ : symGroup 4)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨sElem_subtype_inj, ?_⟩
  have hcard : Fintype.card (symGroup 4) = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact (prove_claim_20.1 4 (by norm_num) ⟨2, by norm_num⟩).1
  rw [hcard]
  decide

lemma fixedCount_fff :
    Nat.card {s : Fin 4 → Bool // sElem false false false s = s} = 16 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_fft :
    Nat.card {s : Fin 4 → Bool // sElem false false true s = s} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_tft :
    Nat.card {s : Fin 4 → Bool // sElem true false true s = s} = 4 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_tff :
    Nat.card {s : Fin 4 → Bool // sElem true false false s = s} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_ftf :
    Nat.card {s : Fin 4 → Bool // sElem false true false s = s} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_ttf :
    Nat.card {s : Fin 4 → Bool // sElem true true false s = s} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_ftt :
    Nat.card {s : Fin 4 → Bool // sElem false true true s = s} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma fixedCount_ttt :
    Nat.card {s : Fin 4 → Bool // sElem true true true s = s} = 0 := by
  rw [Nat.card_eq_fintype_card]
  decide

lemma numSymClasses_four : numSymClasses 4 = 3 := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (symGroup 4) (Fin 4 → Bool)
  have hcardG : Fintype.card (symGroup 4) = 8 := by
    rw [← Nat.card_eq_fintype_card]
    exact (prove_claim_20.1 4 (by norm_num) ⟨2, by norm_num⟩).1
  have horb : Fintype.card (Quotient (MulAction.orbitRel (symGroup 4) (Fin 4 → Bool))) =
      numSymClasses 4 := (Nat.card_eq_fintype_card).symm
  have hsum : (∑ g : symGroup 4, Fintype.card (MulAction.fixedBy (Fin 4 → Bool) g)) = 24 := by
    have hstep : (∑ p : Bool × Bool × Bool,
        Nat.card {s : Fin 4 → Bool // sElem p.1 p.2.1 p.2.2 s = s}) =
        ∑ g : symGroup 4, Fintype.card (MulAction.fixedBy (Fin 4 → Bool) g) :=
      Fintype.sum_equiv szEquiv _ _ (fun p => by
        rw [← Nat.card_eq_fintype_card]
        rfl)
    rw [← hstep]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [fixedCount_fff, fixedCount_tff, fixedCount_ftf, fixedCount_ttf,
        fixedCount_fft, fixedCount_tft, fixedCount_ftt, fixedCount_ttt]
    norm_num
  rw [hsum, hcardG, horb] at hburn
  omega

theorem solution : ¬ Audit.A3489.claim_23 := by
  intro h
  have h4 := h 4 (by norm_num)
  rw [numSymClasses_four] at h4
  norm_num at h4
  have h2 : (2 : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by linarith
  have hlt : (2 : ℝ) ^ (-(1 / 2) : ℝ) < (2 : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [Real.rpow_zero] at hlt
  linarith

end Sub.S7350
