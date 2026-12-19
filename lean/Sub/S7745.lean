import Mathlib
import Audit.A6035

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7745

open Audit.A6035

theorem negativeKth (K : Type) [Field K] [Fintype K] (k : ℕ)
    (hq : Fintype.card K % (2*k) = 1) : ∃ a : K, a ≠ 0 ∧ a ^ k = -1 ∧ (-1 : K) ≠ 1 := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units] at hu
  have hd : 2*k ∣ Fintype.card K - 1 := by
    have hh := Nat.dvd_sub_mod (n := 2*k) (Fintype.card K)
    rwa [hq] at hh
  obtain ⟨m, hm⟩ := hd
  have he : orderOf u = m*k*2 := by rw [hu, hm]; ring
  have hmpos : 0 < m*k := by
    have hh : 0 < orderOf u := orderOf_pos u
    rw [he] at hh
    omega
  have hn : (u : K)^(m*k) ≠ 1 := by
    intro h
    have h' : u^(m*k) = 1 := Units.ext h
    have hh := Nat.le_of_dvd hmpos (orderOf_dvd_of_pow_eq_one h')
    rw [he] at hh
    omega
  have hs : ((u : K)^(m*k))^2 = 1 := by
    rw [← pow_mul, ← he, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hx := (sq_eq_one_iff.mp hs).resolve_left hn
  exact ⟨(u:K)^m, pow_ne_zero _ u.ne_zero, (pow_mul _ _ _).symm.trans hx,
    fun e => hn (hx.trans e)⟩

theorem prove_claim_1 : Audit.A6035.claim_1 := by
  intro K _ _ k t _ _ _ hq e
  classical
  obtain ⟨a, ha, hpow, hn⟩ := negativeKth K k hq
  let S := (Finset.univ.filter (fun x : K => x ≠ 0)).image (fun x => x^k)
  have h1 : (1 : K) ∈ S :=
    Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero⟩, one_pow _⟩
  have hneg : (-1 : K) ∈ S :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hpow⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨1,h1⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨-1,hneg⟩
  have hne : i ≠ j := by
    intro he
    have h := hj.symm.trans ((congrArg e he.symm).trans hi)
    exact hn (congrArg Subtype.val h)
  apply Matrix.det_zero_of_column_eq hne
  intro r
  let χ (x : K) : ℤ := if x = 0 then 0 else if IsSquare x then 1 else -1
  change t + χ ((e r).val + (e i).val) + χ ((e r).val - (e i).val) =
    t + χ ((e r).val + (e j).val) + χ ((e r).val - (e j).val)
  rw [hi, hj]
  change t + χ ((e r).val + 1) + χ ((e r).val - 1) =
    t + χ ((e r).val + -1) + χ ((e r).val - -1)
  rw [sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

theorem prove_claim_5 : Audit.A6035.claim_5 := by
  intro n M lam v hn he hi
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hc : Fintype.card (Fin n) = Module.finrank ℂ (Fin n → ℂ) := by simp
  let B := basisOfLinearIndependentOfCardEqFinrank hi hc
  have hb : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank hi hc
  have hd : LinearMap.toMatrix B B M.toLin' = Matrix.diagonal lam := by
    ext i j
    have hv : M.toLin' (B j) = lam j • B j := by
      rw [Matrix.toLin'_apply, hb]
      exact he j
    rw [LinearMap.toMatrix_apply, hv, map_smul, B.repr_self, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix M.toLin' B, hd,
    Matrix.charpoly_diagonal]

end Sub.S7745
