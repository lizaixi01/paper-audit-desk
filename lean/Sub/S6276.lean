import Mathlib
import Audit.A4252

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6276

open Audit.A4252

theorem prove_claim_1 : Audit.A4252.claim_1 := by
  intro P
  classical
  by_cases hsmall : P.card < 2
  · have h01 : P.card = 0 ∨ P.card = 1 := by omega
    rcases h01 with h0 | h1
    · have hP : P = ∅ := Finset.card_eq_zero.mp h0
      rw [hP]
      simp [dset, qset]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hqempty : qset {a} = ∅ := by
        ext z
        rcases z with ⟨⟨u, v⟩, ⟨r, t⟩⟩
        simp [qset, Finset.mem_product]
        intro hu hv _ _ _
        exact hu.trans hv.symm
      rw [hqempty]
      simp [dset]
  · have hP2 : 2 ≤ P.card := by omega
    let s : Finset (Plane × Plane) := P.offDiag
    let f : Plane × Plane → ℝ := fun x => dist x.1 x.2
    have hd : dset P = s.image f := rfl
    have hq_eq : qset P = (s ×ˢ s).filter (fun z => f z.1 = f z.2) := by
      ext z
      rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [qset, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, s, f]
      constructor
      · intro h
        have hcd : c ≠ d := by
          intro hcd
          have hz : dist a b = 0 := by rw [h.2.1, hcd]; simp
          exact h.2.2 hz
        simp_all
      · intro h
        simp_all [dist_ne_zero]
    have hq_card_nat : (qset P).card =
        ∑ r ∈ dset P, (s.filter (fun x => f x = r)).card ^ 2 := by
      rw [hd, hq_eq, Finset.card_filter, Finset.sum_product]
      calc
        (∑ x ∈ s, ∑ y ∈ s, if f x = f y then (1 : ℕ) else 0) =
            ∑ x ∈ s, (s.filter (fun y => f y = f x)).card := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro y hy
          by_cases hxy : f x = f y <;> simp [hxy, eq_comm]
        _ = ∑ r ∈ s.image f,
              ∑ x ∈ s with f x = r, (s.filter (fun y => f y = r)).card := by
          exact (Finset.sum_fiberwise_of_maps_to' (s := s) (t := s.image f)
            (g := f) (fun x hx => Finset.mem_image_of_mem f hx)
            (fun r => (s.filter (fun y => f y = r)).card)).symm
        _ = ∑ r ∈ s.image f, (s.filter (fun x => f x = r)).card ^ 2 := by
          apply Finset.sum_congr rfl
          intro r hr
          simp [sq, mul_comm, mul_left_comm, mul_assoc]
    let fib : ℝ → ℝ := fun r => ((s.filter (fun x => f x = r)).card : ℝ)
    have hq_sum : ((qset P).card : ℝ) = ∑ r ∈ dset P, fib r ^ 2 := by
      rw [hq_card_nat]
      dsimp [fib]
      push_cast
      rfl
    have hsum_fib : ∑ r ∈ dset P, fib r = (s.card : ℝ) := by
      have hnat : ∑ r ∈ dset P, (s.filter (fun x => f x = r)).card = s.card := by
        rw [hd]
        exact (Finset.card_eq_sum_card_image f s).symm
      dsimp [fib]
      exact_mod_cast hnat
    have hs_card_real : (s.card : ℝ) =
        (P.card : ℝ) * ((P.card : ℝ) - 1) := by
      have hle : P.card ≤ P.card * P.card := by
        simpa using Nat.mul_le_mul_left P.card (show 1 ≤ P.card by omega)
      calc
        (s.card : ℝ) = ((P.card * P.card - P.card : ℕ) : ℝ) := by
          rw [show s = P.offDiag by rfl, Finset.offDiag_card]
        _ = (P.card : ℝ) * (P.card : ℝ) - (P.card : ℝ) := by
          rw [Nat.cast_sub hle, Nat.cast_mul]
        _ = (P.card : ℝ) * ((P.card : ℝ) - 1) := by ring
    have hC : (s.card : ℝ) ^ 2 ≤ ((dset P).card : ℝ) * ((qset P).card : ℝ) := by
      have h := sq_sum_le_card_mul_sum_sq (s := dset P) (f := fib)
      rw [hsum_fib, ← hq_sum] at h
      exact h
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
    let x : Plane × Plane := (a, b)
    have hx : x ∈ s := by
      simp [s, x, Finset.mem_offDiag, ha, hb, hab]
    have hxx : (x, x) ∈ qset P := by
      simp [qset, Finset.mem_product, x, ha, hb, hab, dist_ne_zero]
    have hq_pos : 0 < (qset P).card := Finset.card_pos.mpr ⟨(x, x), hxx⟩
    have hQpos : (0 : ℝ) < ((qset P).card : ℝ) := by exact_mod_cast hq_pos
    have hpoly : (P.card : ℝ) ^ 4 - 2 * (P.card : ℝ) ^ 3 ≤
        ((P.card : ℝ) * ((P.card : ℝ) - 1)) ^ 2 := by
      have hsq : ((P.card : ℝ) * ((P.card : ℝ) - 1)) ^ 2 =
          (P.card : ℝ) ^ 4 - 2 * (P.card : ℝ) ^ 3 + (P.card : ℝ) ^ 2 := by ring
      rw [hsq]
      nlinarith [sq_nonneg (P.card : ℝ)]
    have hC' : ((P.card : ℝ) * ((P.card : ℝ) - 1)) ^ 2 ≤
        ((dset P).card : ℝ) * ((qset P).card : ℝ) := by
      rw [← hs_card_real]
      exact hC
    rw [ge_iff_le, div_le_iff₀ hQpos]
    exact le_trans hpoly hC'

end Sub.S6276
