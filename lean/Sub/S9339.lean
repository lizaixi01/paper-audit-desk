import Mathlib
import Audit.A4247

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9339

open Finset
open Audit.A4247

theorem line_unique_aux {F : Type} [Field F]
    {l l' : AffineSubspace F (Fin 2 → F)}
    (hl : Module.finrank F l.direction = 1)
    (hl' : Module.finrank F l'.direction = 1)
    {x y : Fin 2 → F} (hxy : x ≠ y)
    (hx : x ∈ l) (hy : y ∈ l) (hx' : x ∈ l') (hy' : y ∈ l') :
    l = l' := by
  have hdir : ∀ m : AffineSubspace F (Fin 2 → F),
      Module.finrank F m.direction = 1 → x ∈ m → y ∈ m →
      m.direction = F ∙ (y - x) := by
    intro m hm hxm hym
    have hmem : y - x ∈ m.direction := by
      have h := AffineSubspace.vsub_mem_direction hym hxm
      rwa [vsub_eq_sub] at h
    have hle : F ∙ (y - x) ≤ m.direction :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    have hfin : Module.finrank F (F ∙ (y - x)) =
        Module.finrank F m.direction := by
      rw [finrank_span_singleton (sub_ne_zero.mpr (Ne.symm hxy)), hm]
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  exact (AffineSubspace.eq_iff_direction_eq_of_mem hx hx').mpr
    ((hdir l hl hx hy).trans (hdir l' hl' hx' hy').symm)

theorem prove_claim_13 : Audit.A4247.claim_13 := by
  refine ⟨2, by norm_num, ?_⟩
  intro F _ _ P L hL
  classical
  set d : (Fin 2 → F) → ℕ := fun x => (L.filter (fun l => x ∈ l)).card with hddef
  have hI : auditIncidences P L = ∑ x ∈ P, d x := by
    unfold auditIncidences
    rw [Finset.card_filter, show P.product L = P ×ˢ L from rfl, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.card_filter]
  have hpair : ∑ x ∈ P, d x * (d x - 1) ≤ L.card * (L.card - 1) := by
    have hsum_eq : ∑ x ∈ P, d x * (d x - 1) =
        (P.sigma (fun x => (L.filter (fun l => x ∈ l)).offDiag)).card := by
      rw [Finset.card_sigma]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.offDiag_card]
      show d x * (d x - 1) = d x * d x - d x
      rw [Nat.mul_sub, mul_one]
    rw [hsum_eq]
    have hle := Finset.card_le_card_of_injOn
      (f := fun p : (Σ x : Fin 2 → F,
          AffineSubspace F (Fin 2 → F) × AffineSubspace F (Fin 2 → F)) => p.2)
      (s := P.sigma (fun x => (L.filter (fun l => x ∈ l)).offDiag))
      (t := L.offDiag) ?_ ?_
    · calc
        _ ≤ L.offDiag.card := hle
        _ = L.card * (L.card - 1) := by
          rw [Finset.offDiag_card, Nat.mul_sub, mul_one]
    · intro p hp
      have hp2 := (Finset.mem_sigma.mp hp).2
      obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp2
      exact Finset.mem_offDiag.mpr
        ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, hne⟩
    · intro p hp q hq hpq
      obtain ⟨hpP, hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hqP, hq2⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hp1, hp2', hpne⟩ := Finset.mem_offDiag.mp hp2
      obtain ⟨hq1, hq2', hqne⟩ := Finset.mem_offDiag.mp hq2
      obtain ⟨hpl, hpx⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hpl', hpx'⟩ := Finset.mem_filter.mp hp2'
      obtain ⟨hql, hqx⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hql', hqx'⟩ := Finset.mem_filter.mp hq2'
      have hpair_eq : p.2 = q.2 := hpq
      have hfst : p.1 = q.1 := by
        by_contra hne
        have hll' : p.2.1 = p.2.2 := by
          apply line_unique_aux (hL p.2.1 hpl) (hL p.2.2 hpl') hne
          · exact hpx
          · have : q.1 ∈ q.2.1 := hqx
            rw [← hpair_eq] at this
            exact this
          · exact hpx'
          · have : q.1 ∈ q.2.2 := hqx'
            rw [← hpair_eq] at this
            exact this
        exact hpne hll'
      exact Sigma.ext hfst (heq_of_eq hpair_eq)
  set pR : ℝ := (P.card : ℝ) with hpRdef
  set mR : ℝ := (L.card : ℝ) with hmRdef
  set I2 : ℝ := ∑ x ∈ P.filter (fun x => 2 ≤ d x), (d x : ℝ) with hI2def
  have hpR : 0 ≤ pR := by positivity
  have hmR : 0 ≤ mR := by positivity
  have hI2_nonneg : 0 ≤ I2 := by
    apply Finset.sum_nonneg
    intro x _
    positivity
  have hI_le : (auditIncidences P L : ℝ) ≤ pR + I2 := by
    have hsplit : (∑ x ∈ P, (d x : ℝ)) =
        I2 + ∑ x ∈ P.filter (fun x => ¬ 2 ≤ d x), (d x : ℝ) := by
      rw [hI2def, ← Finset.sum_filter_add_sum_filter_not P
        (fun x => 2 ≤ d x) (fun x => (d x : ℝ))]
    have hsmall : (∑ x ∈ P.filter (fun x => ¬ 2 ≤ d x), (d x : ℝ)) ≤ pR := by
      calc
        _ ≤ ∑ _x ∈ P.filter (fun x => ¬ 2 ≤ d x), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hx2 : ¬ 2 ≤ d x := (Finset.mem_filter.mp hx).2
          have : d x ≤ 1 := by omega
          exact_mod_cast this
        _ = ((P.filter (fun x => ¬ 2 ≤ d x)).card : ℝ) := by simp
        _ ≤ pR := by
          have h := Finset.card_filter_le P (fun x => ¬ 2 ≤ d x)
          rw [hpRdef]
          exact_mod_cast h
    have hcast : (auditIncidences P L : ℝ) = ∑ x ∈ P, (d x : ℝ) := by
      rw [hI]
      exact_mod_cast (Finset.sum_congr rfl (fun x _ => rfl)).symm
    rw [hcast, hsplit]
    linarith
  have hsum_sq : (∑ x ∈ P.filter (fun x => 2 ≤ d x), (d x : ℝ) ^ 2) ≤
      mR ^ 2 + I2 := by
    have hterm : ∀ x : Fin 2 → F, (d x : ℝ) ^ 2 =
        ((d x * (d x - 1) : ℕ) : ℝ) + d x := by
      intro x
      cases hd : d x with
      | zero => simp [hd]
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    calc
      _ = (∑ x ∈ P.filter (fun x => 2 ≤ d x),
            ((d x * (d x - 1) : ℕ) : ℝ)) + I2 := by
        rw [hI2def, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        rw [hterm x]
      _ ≤ mR ^ 2 + I2 := by
        have h1 : (∑ x ∈ P.filter (fun x => 2 ≤ d x),
            ((d x * (d x - 1) : ℕ) : ℝ)) ≤ mR ^ 2 := by
          have hnat : ∑ x ∈ P.filter (fun x => 2 ≤ d x), d x * (d x - 1) ≤
              L.card * L.card :=
            le_trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _)
              (fun x _ _ => Nat.zero_le _))
              (le_trans hpair (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
          have hcast : ((∑ x ∈ P.filter (fun x => 2 ≤ d x),
              d x * (d x - 1) : ℕ) : ℝ) ≤ mR ^ 2 := by
            have h : ((∑ x ∈ P.filter (fun x => 2 ≤ d x),
                d x * (d x - 1) : ℕ) : ℝ) ≤ (L.card : ℝ) * (L.card : ℝ) := by
              exact_mod_cast hnat
            rw [hmRdef]
            calc
              _ ≤ (L.card : ℝ) * (L.card : ℝ) := h
              _ = (L.card : ℝ) ^ 2 := by ring
          rwa [Nat.cast_sum] at hcast
        linarith
  have hCauchy : I2 ^ 2 ≤ pR * (mR ^ 2 + I2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq
      (P.filter (fun x => 2 ≤ d x)) (fun _ => (1 : ℝ)) (fun x => (d x : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have hcardR : ((P.filter (fun x => 2 ≤ d x)).card : ℝ) ≤ pR := by
      rw [hpRdef]
      exact_mod_cast Finset.card_filter_le P (fun x => 2 ≤ d x)
    have hsum_nonneg : 0 ≤
        ∑ x ∈ P.filter (fun x => 2 ≤ d x), (d x : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun x _ => sq_nonneg _)
    exact le_trans h (mul_le_mul hcardR hsum_sq hsum_nonneg hpR)
  have hquad : I2 ≤ Real.sqrt pR * mR + pR := by
    by_contra hgt
    push_neg at hgt
    have hs : Real.sqrt pR ^ 2 = pR := Real.sq_sqrt hpR
    have hs_nonneg : 0 ≤ Real.sqrt pR := Real.sqrt_nonneg pR
    have hsm : 0 ≤ Real.sqrt pR * mR := mul_nonneg hs_nonneg hmR
    have hprod : 0 < (I2 - (Real.sqrt pR * mR + pR)) *
        (I2 + (Real.sqrt pR * mR + pR) - pR) :=
      mul_pos (sub_pos.mpr hgt) (by linarith [hgt, hsm, hpR])
    nlinarith only [hCauchy, hs, hprod,
      mul_nonneg hsm hpR, hpR, hmR]
  show (auditIncidences P L : ℝ) ≤ 2 * (Real.sqrt pR * mR + pR)
  calc
    (auditIncidences P L : ℝ) ≤ pR + I2 := hI_le
    _ ≤ pR + (Real.sqrt pR * mR + pR) := by linarith [hquad]
    _ ≤ 2 * (Real.sqrt pR * mR + pR) := by
      have hsqrt_mul : 0 ≤ Real.sqrt pR * mR :=
        mul_nonneg (Real.sqrt_nonneg pR) hmR
      linarith

end Sub.S9339
