import Mathlib
import Audit.A1648

set_option autoImplicit false

namespace Sub.S2273

def W1m1648 : Matrix (Fin 13) (Fin 13) ℤ := !![0, -1, 0, -1, -1, 1, -1, 0, 1, 0, 1, 1, -1; 0, 1, -1, -1, -1, -1, 1, 1, 0, 1, 0, 1, 0; 1, 0, -1, -1, 1, 0, -1, -1, -1, 0, 0, 1, 1; 1, -1, 0, 0, 0, -1, -1, 1, 1, 1, 0, -1, 1; -1, -1, 0, 1, 1, 0, 0, 1, -1, 1, 1, 1, 0; -1, 1, 1, -1, 1, 1, 0, 0, 1, 1, 0, 0, 1; 1, 1, -1, 0, 1, 1, 0, 1, 0, 0, 1, -1, -1; -1, -1, -1, -1, 0, 0, 1, 0, 0, -1, 1, -1, 1; 1, 0, 0, 1, -1, 1, 1, -1, 0, 1, 1, 0, 1; 0, 0, -1, 1, 0, 1, 0, 1, 1, -1, -1, 1, 1; 1, -1, 1, -1, 0, 1, 1, 1, -1, 0, -1, 0, 0; 1, 0, 1, 0, 1, -1, 1, 0, 1, -1, 1, 1, 0; 0, 1, 1, 0, -1, 0, -1, 1, -1, -1, 1, 0, 1]

def W2m1648 : Matrix (Fin 13) (Fin 13) ℤ := !![0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 1, 0, 1; 1, 0, 0, 1, -1, 1, 0, 0, -1, -1, -1, -1, 1; 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1; 1, 1, -1, 0, -1, -1, -1, 0, 0, 1, 0, -1, -1; 1, 0, 1, 0, 0, 0, -1, -1, -1, -1, 1, 1, -1; 1, 0, -1, -1, 1, -1, 1, 1, -1, -1, 0, 0, 0; 1, 1, 0, -1, 0, 1, 1, -1, 0, 1, -1, 1, 0; 1, -1, 1, -1, -1, 0, 1, 0, 1, 0, 1, -1, 0; 1, -1, -1, 1, 0, -1, 0, -1, 1, 0, 0, 1, 1; 0, 1, 1, 0, -1, -1, 0, 1, 1, -1, -1, 1, 0; 1, -1, 0, 0, 1, 1, -1, 1, 1, 0, -1, 0, -1; 0, 0, 1, -1, 1, -1, -1, -1, 0, 0, -1, -1, 1; 0, 1, 0, 1, 1, 0, 1, -1, 1, -1, 0, -1, -1]

def Um1648 : Matrix (Fin 13) (Fin 13) ℤ := !![1, -1, -1, 0, 1, -1, 0, 1, 0, 0, 1, -1, -1; 0, -1, 0, 1, -1, 1, 1, 0, 0, 1, -1, -1, -1; 1, 0, 0, 0, 1, 1, 1, -1, 1, -1, 0, 1, -1; 0, 0, 1, 1, -1, 0, -1, 1, 1, 0, 1, 1, -1; -1, -1, 1, -1, 0, 0, -1, -1, 0, -1, 0, -1, -1; 1, -1, 1, -1, -1, -1, 1, 0, -1, 0, 0, 1, 0; 1, 0, 1, 1, 0, 1, 0, 0, -1, -1, 1, -1, 1; 1, 0, -1, -1, -1, 1, -1, 1, 0, -1, -1, 0, 0; 0, 1, 1, 0, 0, -1, 1, 1, 1, -1, -1, -1, 0; 1, 1, 0, -1, -1, 0, 0, -1, 1, 1, 1, -1, 0; -1, 1, 0, -1, 0, 1, 1, 1, -1, 0, 1, 0, -1; 0, -1, 1, -1, 1, 1, 0, 1, 1, 1, 0, 0, 1; 1, 1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 0, -1]

lemma c3_transpose_mul {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ)
    (h : W * Matrix.transpose W = (9 : ℤ) • 1) : Matrix.transpose W * W = (9 : ℤ) • 1 := by
  set Wq := W.map (Int.castRingHom ℚ) with hWq
  have hq : Wq * Matrix.transpose Wq = (9 : ℚ) • 1 := by
    ext i j
    have hh := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at hh ⊢
    have hcast : ((∑ k, W i k * W j k : ℤ) : ℚ) = (9 * (if i = j then (1 : ℚ) else 0)) := by
      exact_mod_cast hh
    rw [← hcast]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    simp [hWq, Matrix.map_apply]
  have hdet : Wq.det ≠ 0 := by
    have hd := congrArg Matrix.det hq
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at hd
    intro hz
    rw [hz] at hd
    simp only [Finset.card_univ, Fintype.card_fin, Matrix.det_one, mul_one, zero_mul] at hd
    exact (pow_ne_zero n (by norm_num : (9 : ℚ) ≠ 0)) hd.symm
  haveI : Invertible Wq := Matrix.invertibleOfIsUnitDet Wq (isUnit_iff_ne_zero.mpr hdet)
  have hT : Matrix.transpose Wq = (9 : ℚ) • Wq⁻¹ := by
    have hh := congrArg (fun M => Wq⁻¹ * M) hq
    rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one] at hh
    exact hh
  have hq2 : Matrix.transpose Wq * Wq = (9 : ℚ) • 1 := by
    rw [hT, Matrix.smul_mul, Matrix.inv_mul_of_invertible]
  ext i j
  have hh := congrFun (congrFun hq2 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul] at hh ⊢
  have hcast : ((∑ k, W k i * W k j : ℤ) : ℚ) = (9 * (if i = j then (1 : ℚ) else 0)) := by
    rw [← hh]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    simp [hWq, Matrix.map_apply]
  exact_mod_cast hcast


def c3zr {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun k => W i k = 0)

def c3zc {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => W i k = 0)

def c3alpha {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k l : Fin n) : ℕ :=
  (c3zc W k ∩ c3zc W l).card

def c3nbr {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase k).filter (fun l => c3alpha W k l = 2)

def c3cls {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) : Finset (Fin n) :=
  insert k (c3nbr W k)

lemma c3_sq01 {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hent : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) (i j : Fin n) :
    (W i j) ^ 2 = 0 ∨ (W i j) ^ 2 = 1 := by
  rcases hent i j with h | h | h <;> rw [h] <;> norm_num

lemma c3_row_weight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) (i : Fin n) : ∑ j, (W i j) ^ 2 = 9 := by
  obtain ⟨hent, hprod⟩ := h
  have hh := congrFun (congrFun hprod i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
  calc ∑ j, (W i j) ^ 2 = ∑ j, W i j * W i j := by
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = 9 := hh

lemma c3_col_weight {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) (k : Fin n) : ∑ i, (W i k) ^ 2 = 9 := by
  obtain ⟨hent, hprod⟩ := h
  have hT := c3_transpose_mul W hprod
  have hh := congrFun (congrFun hT k) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hh
  calc ∑ i, (W i k) ^ 2 = ∑ i, W i k * W i k := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = 9 := hh

lemma c3_sq_eq_ite {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (hent : ∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) (i j : Fin n) :
    (W i j) ^ 2 = (if W i j ≠ 0 then (1 : ℤ) else 0) := by
  rcases hent i j with h | h | h <;> rw [h] <;> norm_num

lemma c3_row_zero_add {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) (i : Fin n) : (c3zr W i).card + 9 = n := by
  obtain ⟨hent, hprod⟩ := h
  have hcard : (Finset.univ.filter (fun j => W i j ≠ 0)).card = 9 := by
    have hsum : ∑ j, (W i j) ^ 2 = ((Finset.univ.filter (fun j => W i j ≠ 0)).card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun j => if W i j ≠ 0 then (1 : ℤ) else 0)
        (fun j _ => c3_sq_eq_ite hent i j)]
      exact Finset.sum_boole _ _
    rw [c3_row_weight ⟨hent, hprod⟩ i] at hsum
    exact_mod_cast hsum.symm
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j => W i j ≠ 0)
  have hneg : Finset.univ.filter (fun j => ¬ W i j ≠ 0) = c3zr W i := by
    simp [c3zr]
  rw [hneg, hcard] at hpart
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

lemma c3_col_zero_add {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) (k : Fin n) : (c3zc W k).card + 9 = n := by
  obtain ⟨hent, hprod⟩ := h
  have hcard : (Finset.univ.filter (fun i => W i k ≠ 0)).card = 9 := by
    have hsum : ∑ i, (W i k) ^ 2 = ((Finset.univ.filter (fun i => W i k ≠ 0)).card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun i => if W i k ≠ 0 then (1 : ℤ) else 0)
        (fun i _ => c3_sq_eq_ite hent i k)]
      exact Finset.sum_boole _ _
    rw [c3_col_weight ⟨hent, hprod⟩ k] at hsum
    exact_mod_cast hsum.symm
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => W i k ≠ 0)
  have hneg : Finset.univ.filter (fun i => ¬ W i k ≠ 0) = c3zc W k := by
    simp [c3zc]
  rw [hneg, hcard] at hpart
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

lemma c3_cast_sq {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) :
    (x : ZMod 2) = (x : ZMod 2) ^ 2 := by
  rcases hx with h | h | h <;> rw [h] <;> decide

lemma c3_parity {n : ℕ} {x y : Fin n → ℤ}
    (hx : ∀ k, x k = -1 ∨ x k = 0 ∨ x k = 1)
    (hy : ∀ k, y k = -1 ∨ y k = 0 ∨ y k = 1) :
    (((Finset.univ.filter (fun k => x k = 0 ∧ y k = 0)).card : ℕ) : ZMod 2) =
      (n : ZMod 2) + ((∑ k, x k ^ 2 : ℤ) : ZMod 2) + ((∑ k, y k ^ 2 : ℤ) : ZMod 2) +
        ((∑ k, x k * y k : ℤ) : ZMod 2) := by
  have hpt : ∀ k, (if x k = 0 ∧ y k = 0 then (1 : ZMod 2) else 0) =
      1 + (x k : ZMod 2) + (y k : ZMod 2) + (x k : ZMod 2) * (y k : ZMod 2) := by
    intro k
    rcases hx k with h | h | h <;> rcases hy k with h' | h' | h' <;>
      rw [h, h'] <;> decide
  have hsumx : ∑ k, (x k : ZMod 2) = ((∑ k, x k ^ 2 : ℤ) : ZMod 2) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    exact c3_cast_sq (hx k)
  have hsumy : ∑ k, (y k : ZMod 2) = ((∑ k, y k ^ 2 : ℤ) : ZMod 2) := by
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    exact c3_cast_sq (hy k)
  have hsumxy : ∑ k, (x k : ZMod 2) * (y k : ZMod 2) = ((∑ k, x k * y k : ℤ) : ZMod 2) := by
    push_cast
    rfl
  have h : (∑ k, if x k = 0 ∧ y k = 0 then (1 : ZMod 2) else 0) =
      ∑ k, (1 + (x k : ZMod 2) + (y k : ZMod 2) + (x k : ZMod 2) * (y k : ZMod 2)) :=
    Finset.sum_congr rfl (fun k _ => hpt k)
  rw [Finset.sum_boole] at h
  simp only [Finset.sum_add_distrib] at h
  rw [hsumx, hsumy, hsumxy] at h
  have hconst : (∑ _k : Fin n, (1 : ZMod 2)) = (n : ZMod 2) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst] at h
  exact h


lemma c3_dot_eq {n : ℕ} {A B U : Matrix (Fin n) (Fin n) ℤ}
    (h : A * Matrix.transpose B = (3 : ℤ) • U) (i j : Fin n) :
    ∑ k, A i k * B j k = 3 * U i j := by
  have hh := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using hh

lemma c3_col_dot_ne {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) {k l : Fin n} (hkl : k ≠ l) :
    ∑ i, W i k * W i l = 0 := by
  obtain ⟨hent, hprod⟩ := h
  have hT := c3_transpose_mul W hprod
  have hh := congrFun (congrFun hT k) l
  simpa [Matrix.mul_apply, Matrix.transpose_apply, hkl] using hh

lemma c3_parity_pair {n : ℕ} {A B U : Matrix (Fin n) (Fin n) ℤ}
    (hA : Audit.A1648.IsW9 n A) (hB : Audit.A1648.IsW9 n B)
    (hprod : A * Matrix.transpose B = (3 : ℤ) • U)
    (hn : (n : ZMod 2) = 0) (i j : Fin n) :
    (((c3zr A i ∩ c3zr B j).card : ℕ) : ZMod 2) = (U i j : ZMod 2) := by
  have hAent := hA.1
  have hBent := hB.1
  have hrowA := c3_row_weight hA i
  have hrowB := c3_row_weight hB j
  have hpar := c3_parity (x := fun k => A i k) (y := fun k => B j k)
    (fun k => hAent i k) (fun k => hBent j k)
  have hfilter : Finset.univ.filter (fun k => A i k = 0 ∧ B j k = 0) =
      c3zr A i ∩ c3zr B j := by
    ext k
    simp [c3zr]
  rw [hfilter, hn, hrowA, hrowB, c3_dot_eq hprod i j] at hpar
  rw [hpar]
  push_cast
  have h9 : (9 : ZMod 2) = 1 := by decide
  have h3 : (3 : ZMod 2) = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h9, h3]
  simp only [zero_add, one_mul]
  rw [h11]
  simp

lemma c3_inter_pos_of_ne {n : ℕ} {A B U : Matrix (Fin n) (Fin n) ℤ}
    (hA : Audit.A1648.IsW9 n A) (hB : Audit.A1648.IsW9 n B)
    (hU : Audit.A1648.IsW9 n U)
    (hprod : A * Matrix.transpose B = (3 : ℤ) • U)
    (hn : (n : ZMod 2) = 0) {i j : Fin n} (hUij : U i j ≠ 0) :
    0 < (c3zr A i ∩ c3zr B j).card := by
  obtain ⟨hUent, -⟩ := hU
  have hpar := c3_parity_pair hA hB hprod hn i j
  have hUcast : (U i j : ZMod 2) = 1 := by
    rcases hUent i j with h | h | h
    · rw [h]; decide
    · exact absurd h hUij
    · rw [h]; decide
  rw [hUcast] at hpar
  by_contra hcon
  have h0 : (c3zr A i ∩ c3zr B j).card = 0 := by omega
  rw [h0] at hpar
  simp at hpar

lemma c3_alpha_mem12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) {k l : Fin 12} (hkl : k ≠ l) :
    c3alpha W k l = 0 ∨ c3alpha W k l = 2 := by
  have hent := h.1
  have hpar := c3_parity (x := fun i => W i k) (y := fun i => W i l)
    (fun i => hent i k) (fun i => hent i l)
  have hfilter : Finset.univ.filter (fun i => W i k = 0 ∧ W i l = 0) =
      c3zc W k ∩ c3zc W l := by
    ext i
    simp [c3zc]
  have hn : ((12 : ℕ) : ZMod 2) = 0 := by decide
  rw [hfilter, hn, c3_col_weight h k, c3_col_weight h l, c3_col_dot_ne h hkl] at hpar
  have hcast : ((c3alpha W k l : ℕ) : ZMod 2) = 0 := by
    unfold c3alpha
    rw [hpar]
    decide
  have hdvd : 2 ∣ c3alpha W k l := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hle : c3alpha W k l ≤ 3 := by
    have hcard : (c3zc W k).card = 3 := by
      have hh := c3_col_zero_add h k
      omega
    calc c3alpha W k l ≤ (c3zc W k).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = 3 := hcard
  obtain ⟨t, ht⟩ := hdvd
  omega

lemma c3_row_support_card {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) (i : Fin n) :
    (Finset.univ.filter (fun j => W i j ≠ 0)).card = 9 := by
  have h1 := c3_row_zero_add h i
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j => W i j ≠ 0)
  have hneg : Finset.univ.filter (fun j => ¬ W i j ≠ 0) = c3zr W i := by
    simp [c3zr]
  rw [hneg] at hpart
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

lemma c3_total_support {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ}
    (h : Audit.A1648.IsW9 n W) :
    ∑ i, ∑ j, (if W i j ≠ 0 then (1 : ℕ) else 0) = n * 9 := by
  have hrow : ∀ i, ∑ j, (if W i j ≠ 0 then (1 : ℕ) else 0) = 9 := by
    intro i
    have hh := c3_row_support_card h i
    have hs : (∑ j, if W i j ≠ 0 then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun j => W i j ≠ 0)).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    rw [hs, hh]
  simp_rw [hrow]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma c3_moment {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} :
    ∑ i, ∑ j, (c3zr A i ∩ c3zr B j).card =
      ∑ k, (c3zc A k).card * (c3zc B k).card := by
  have hcard : ∀ i j, (c3zr A i ∩ c3zr B j).card =
      ∑ k, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0) := by
    intro i j
    have hset : c3zr A i ∩ c3zr B j =
        Finset.univ.filter (fun k => A i k = 0 ∧ B j k = 0) := by
      ext k
      simp [c3zr]
    rw [hset]
    simp [Finset.sum_boole]
  have hinner : ∀ k, (∑ i, ∑ j, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0)) =
      (c3zc A k).card * (c3zc B k).card := by
    intro k
    have hfact : ∀ i j, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0) =
        (if A i k = 0 then (1 : ℕ) else 0) * (if B j k = 0 then (1 : ℕ) else 0) := by
      intro i j
      by_cases ha : A i k = 0 <;> by_cases hb : B j k = 0 <;> simp [ha, hb]
    calc (∑ i, ∑ j, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0))
        = ∑ i, ∑ j, (if A i k = 0 then (1 : ℕ) else 0) *
            (if B j k = 0 then (1 : ℕ) else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hfact i j
      _ = (∑ i, if A i k = 0 then (1 : ℕ) else 0) *
            (∑ j, if B j k = 0 then (1 : ℕ) else 0) := by
          rw [Fintype.sum_mul_sum]
      _ = (c3zc A k).card * (c3zc B k).card := by
          have ha : (∑ i, if A i k = 0 then (1 : ℕ) else 0) = (c3zc A k).card := by
            simp [c3zc, Finset.sum_boole]
          have hb : (∑ j, if B j k = 0 then (1 : ℕ) else 0) = (c3zc B k).card := by
            simp [c3zc, Finset.sum_boole]
          rw [ha, hb]
  calc ∑ i, ∑ j, (c3zr A i ∩ c3zr B j).card
      = ∑ i, ∑ j, ∑ k, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hcard i j
    _ = ∑ i, ∑ k, ∑ j, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (if A i k = 0 ∧ B j k = 0 then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ k, (c3zc A k).card * (c3zc B k).card := by
        apply Finset.sum_congr rfl
        intro k _
        exact hinner k

lemma c3_sum_ne {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : Audit.A1648.IsW9 n U) :
    ∑ i, ∑ j, (if U i j ≠ 0 then (1 : ℕ) else 0) = n * 9 := by
  have hrow : ∀ i, ∑ j, (if U i j ≠ 0 then (1 : ℕ) else 0) = 9 := by
    intro i
    have hh := c3_row_support_card hU i
    have hs : (∑ j, if U i j ≠ 0 then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun j => U i j ≠ 0)).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    rw [hs, hh]
  simp_rw [hrow]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma c3_moment10 {A B : Matrix (Fin 10) (Fin 10) ℤ}
    (hA : Audit.A1648.IsW9 10 A) (hB : Audit.A1648.IsW9 10 B) :
    ∑ i, ∑ j, (c3zr A i ∩ c3zr B j).card = 10 := by
  rw [c3_moment]
  have hcA : ∀ k, (c3zc A k).card = 1 := fun k => by
    have hh := c3_col_zero_add hA k
    omega
  have hcB : ∀ k, (c3zc B k).card = 1 := fun k => by
    have hh := c3_col_zero_add hB k
    omega
  simp_rw [hcA, hcB]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma c3_no_pair10 : ¬ Audit.A1648.Pair9 10 := by
  rintro ⟨A, B, hA, hB, U, hU, hprod⟩
  have hn : ((10 : ℕ) : ZMod 2) = 0 := by decide
  have hpoint : ∀ i j, (if U i j ≠ 0 then (1 : ℕ) else 0) ≤
      (c3zr A i ∩ c3zr B j).card := by
    intro i j
    by_cases hij : U i j ≠ 0
    · rw [if_pos hij]
      exact c3_inter_pos_of_ne hA hB hU hprod hn hij
    · rw [if_neg hij]
      exact Nat.zero_le _
  have hle : ∑ i, ∑ j, (if U i j ≠ 0 then (1 : ℕ) else 0) ≤
      ∑ i, ∑ j, (c3zr A i ∩ c3zr B j).card :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
  rw [c3_sum_ne hU, c3_moment10 hA hB] at hle
  norm_num at hle

lemma c3_moment12 {A B : Matrix (Fin 12) (Fin 12) ℤ}
    (hA : Audit.A1648.IsW9 12 A) (hB : Audit.A1648.IsW9 12 B) :
    ∑ i, ∑ j, (c3zr A i ∩ c3zr B j).card = 108 := by
  rw [c3_moment]
  have hcA : ∀ k, (c3zc A k).card = 3 := fun k => by
    have hh := c3_col_zero_add hA k
    omega
  have hcB : ∀ k, (c3zc B k).card = 3 := fun k => by
    have hh := c3_col_zero_add hB k
    omega
  simp_rw [hcA, hcB]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma c3_inter_le_one_12 {A B U : Matrix (Fin 12) (Fin 12) ℤ}
    (hA : Audit.A1648.IsW9 12 A) (hB : Audit.A1648.IsW9 12 B)
    (hU : Audit.A1648.IsW9 12 U)
    (hprod : A * Matrix.transpose B = (3 : ℤ) • U) (i j : Fin 12) :
    (c3zr A i ∩ c3zr B j).card ≤ 1 := by
  by_contra hcon
  push_neg at hcon
  have hn : ((12 : ℕ) : ZMod 2) = 0 := by decide
  have hpoint : ∀ a b, (if U a b ≠ 0 then (1 : ℕ) else 0) ≤
      (c3zr A a ∩ c3zr B b).card := by
    intro a b
    by_cases hab : U a b ≠ 0
    · rw [if_pos hab]
      exact c3_inter_pos_of_ne hA hB hU hprod hn hab
    · rw [if_neg hab]
      exact Nat.zero_le _
  have hstrict : (if U i j ≠ 0 then (1 : ℕ) else 0) <
      (c3zr A i ∩ c3zr B j).card := by
    by_cases hij : U i j ≠ 0
    · rw [if_pos hij]
      exact hcon
    · rw [if_neg hij]
      omega
  have hinner_lt : ∑ b, (if U i b ≠ 0 then (1 : ℕ) else 0) <
      ∑ b, (c3zr A i ∩ c3zr B b).card :=
    Finset.sum_lt_sum (fun b _ => hpoint i b) ⟨j, Finset.mem_univ j, hstrict⟩
  have htotal_lt : ∑ a, ∑ b, (if U a b ≠ 0 then (1 : ℕ) else 0) <
      ∑ a, ∑ b, (c3zr A a ∩ c3zr B b).card :=
    Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => hpoint a b)
      ⟨i, Finset.mem_univ i, hinner_lt⟩
  rw [c3_sum_ne hU, c3_moment12 hA hB] at htotal_lt
  norm_num at htotal_lt

lemma c3_col_card12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) (k : Fin 12) : (c3zc W k).card = 3 := by
  have hh := c3_col_zero_add h k
  omega

lemma c3_row_card12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) (i : Fin 12) : (c3zr W i).card = 3 := by
  have hh := c3_row_zero_add h i
  omega

lemma c3_alpha_eq_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} (k l : Fin n) :
    c3alpha W k l = ∑ i, (if W i k = 0 ∧ W i l = 0 then (1 : ℕ) else 0) := by
  have hset : c3zc W k ∩ c3zc W l =
      Finset.univ.filter (fun i => W i k = 0 ∧ W i l = 0) := by
    ext i
    simp [c3zc]
  unfold c3alpha
  rw [hset]
  simp [Finset.sum_boole]

lemma c3_alpha_total12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) (k : Fin 12) :
    ∑ l, c3alpha W k l = 9 := by
  have hinner : ∀ i, (∑ l, (if W i k = 0 ∧ W i l = 0 then (1 : ℕ) else 0)) =
      (if W i k = 0 then (3 : ℕ) else 0) := by
    intro i
    by_cases hi : W i k = 0
    · rw [if_pos hi]
      have hterm : (∑ l, (if W i k = 0 ∧ W i l = 0 then (1 : ℕ) else 0)) =
          ∑ l, (if W i l = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : W i l = 0 <;> simp [hi, hl]
      rw [hterm]
      have hs : (∑ l, (if W i l = 0 then (1 : ℕ) else 0)) = (c3zr W i).card := by
        simp [c3zr, Finset.sum_boole]
      rw [hs, c3_row_card12 h i]
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro l _
      simp [hi]
  have hlast : (∑ i, (if W i k = 0 then (3 : ℕ) else 0)) = 9 := by
    have hfilter : (∑ i, (if W i k = 0 then (3 : ℕ) else 0)) =
        ∑ i ∈ c3zc W k, (3 : ℕ) := by
      exact (Finset.sum_filter (fun i => W i k = 0) (fun _ => (3 : ℕ))).symm
    rw [hfilter, Finset.sum_const, c3_col_card12 h k]
    norm_num
  calc ∑ l, c3alpha W k l
      = ∑ l, ∑ i, (if W i k = 0 ∧ W i l = 0 then (1 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        exact c3_alpha_eq_sum k l
    _ = ∑ i, ∑ l, (if W i k = 0 ∧ W i l = 0 then (1 : ℕ) else 0) := Finset.sum_comm
    _ = ∑ i, (if W i k = 0 then (3 : ℕ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hinner i
    _ = 9 := hlast

lemma c3_alpha_erase_sum12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) (k : Fin 12) :
    ∑ l ∈ Finset.univ.erase k, c3alpha W k l = 6 := by
  have hdiag : c3alpha W k k = 3 := by
    unfold c3alpha
    rw [Finset.inter_self, c3_col_card12 h k]
  have hpart := Finset.add_sum_erase Finset.univ (fun l => c3alpha W k l)
    (Finset.mem_univ k)
  rw [hdiag, c3_alpha_total12 h k] at hpart
  omega

lemma c3_mem_nbr {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} {k l : Fin n} :
    l ∈ c3nbr W k ↔ l ≠ k ∧ c3alpha W k l = 2 := by
  simp only [c3nbr, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]

lemma c3_mem_cls {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} {k l : Fin n} :
    l ∈ c3cls W k ↔ l = k ∨ (l ≠ k ∧ c3alpha W k l = 2) := by
  simp only [c3cls, Finset.mem_insert, c3_mem_nbr]

lemma c3_alpha_symm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} {k l : Fin n} :
    c3alpha W k l = c3alpha W l k := by
  unfold c3alpha
  rw [Finset.inter_comm]

lemma c3_nbr_symm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} {k l : Fin n}
    (hl : l ∈ c3nbr W k) : k ∈ c3nbr W l := by
  rw [c3_mem_nbr] at hl ⊢
  obtain ⟨hne, hal⟩ := hl
  refine ⟨hne.symm, ?_⟩
  rw [c3_alpha_symm]
  exact hal

lemma c3_nbr_card12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) (k : Fin 12) : (c3nbr W k).card = 3 := by
  have hsum := c3_alpha_erase_sum12 h k
  have hsum2 : ∑ l ∈ Finset.univ.erase k, c3alpha W k l =
      ∑ l ∈ Finset.univ.erase k, (if c3alpha W k l = 2 then (2 : ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
    rcases c3_alpha_mem12 h (Ne.symm hlk) with h0 | h2
    · simp [h0]
    · simp [h2]
  have hcard2 : ∑ l ∈ Finset.univ.erase k,
        (if c3alpha W k l = 2 then (2 : ℕ) else 0) = (c3nbr W k).card * 2 := by
    rw [← Finset.sum_filter]
    simp [c3nbr, Finset.sum_const, mul_comm]
  rw [hsum2, hcard2] at hsum
  omega

lemma c3_cls_card12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) (k : Fin 12) : (c3cls W k).card = 4 := by
  have hk : k ∉ c3nbr W k := by simp [c3nbr]
  unfold c3cls
  rw [Finset.card_insert_of_notMem hk, c3_nbr_card12 h k]

lemma c3_nbr_subset_cls12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) {k l : Fin 12} (hl : l ∈ c3nbr W k) :
    c3nbr W l ⊆ c3cls W k := by
  intro m hm
  rw [c3_mem_nbr] at hl hm
  obtain ⟨hlk, hal⟩ := hl
  obtain ⟨hml, ham⟩ := hm
  rw [c3_mem_cls]
  by_cases hmk : m = k
  · exact Or.inl hmk
  · refine Or.inr ⟨hmk, ?_⟩
    rcases c3_alpha_mem12 h (Ne.symm hmk) with h0 | h2
    · exfalso
      have hXcard : (c3zc W k ∩ c3zc W l).card = 2 := hal
      have hYcard : (c3zc W l ∩ c3zc W m).card = 2 := ham
      have hunion_le : ((c3zc W k ∩ c3zc W l) ∪ (c3zc W l ∩ c3zc W m)).card ≤ 3 := by
        calc ((c3zc W k ∩ c3zc W l) ∪ (c3zc W l ∩ c3zc W m)).card
            ≤ (c3zc W l).card :=
              Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
                Finset.inter_subset_left)
          _ = 3 := c3_col_card12 h l
      have hcard := Finset.card_inter_add_card_union (c3zc W k ∩ c3zc W l)
        (c3zc W l ∩ c3zc W m)
      rw [hXcard, hYcard] at hcard
      have hpos : 0 < ((c3zc W k ∩ c3zc W l) ∩ (c3zc W l ∩ c3zc W m)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hik : i ∈ c3zc W k ∩ c3zc W m := by
        have hiX := (Finset.mem_inter.mp hi).1
        have hiY := (Finset.mem_inter.mp hi).2
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hiX).1,
          (Finset.mem_inter.mp hiY).2⟩
      have hposalpha : 0 < c3alpha W k m :=
        Finset.card_pos.mpr ⟨i, hik⟩
      omega
    · exact h2

lemma c3_cls_eq_of_mem_nbr12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) {k l : Fin 12} (hl : l ∈ c3nbr W k) :
    c3cls W l = c3cls W k := by
  ext x
  constructor
  · intro hx
    rw [c3_mem_cls] at hx
    rw [c3_mem_cls]
    rcases hx with rfl | hx2
    · exact Or.inr (c3_mem_nbr.mp hl)
    · exact c3_mem_cls.mp (c3_nbr_subset_cls12 h hl (c3_mem_nbr.mpr hx2))
  · intro hx
    rw [c3_mem_cls] at hx
    rw [c3_mem_cls]
    rcases hx with rfl | hx2
    · exact Or.inr (c3_mem_nbr.mp (c3_nbr_symm hl))
    · exact c3_mem_cls.mp (c3_nbr_subset_cls12 h (c3_nbr_symm hl) (c3_mem_nbr.mpr hx2))

lemma c3_cls_eq_of_mem_cls12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) {k x : Fin 12} (hx : x ∈ c3cls W k) :
    c3cls W x = c3cls W k := by
  rw [c3_mem_cls] at hx
  rcases hx with rfl | hx
  · rfl
  · exact c3_cls_eq_of_mem_nbr12 h (c3_mem_nbr.mpr hx)

lemma c3_mem_cls_self {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} (x : Fin n) :
    x ∈ c3cls W x := by
  simp [c3cls]

lemma c3_alpha_of_mem_cls {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} {x y : Fin n}
    (hy : y ∈ c3cls W x) (hxy : x ≠ y) : c3alpha W x y = 2 := by
  rw [c3_mem_cls] at hy
  rcases hy with h | h
  · exfalso
    apply hxy
    exact h.symm
  · exact h.2

lemma c3_alpha_of_cls_pair12 {W : Matrix (Fin 12) (Fin 12) ℤ}
    (h : Audit.A1648.IsW9 12 W) {b k l : Fin 12}
    (hk : k ∈ c3cls W b) (hl : l ∈ c3cls W b) (hkl : k ≠ l) :
    c3alpha W k l = 2 := by
  have hcls : c3cls W k = c3cls W b := c3_cls_eq_of_mem_cls12 h hk
  have hl2 : l ∈ c3cls W k := by
    rw [hcls]
    exact hl
  exact c3_alpha_of_mem_cls hl2 hkl

lemma c3_alphaA_ne_two12 {A B U : Matrix (Fin 12) (Fin 12) ℤ}
    (hA : Audit.A1648.IsW9 12 A) (hB : Audit.A1648.IsW9 12 B)
    (hU : Audit.A1648.IsW9 12 U)
    (hprod : A * Matrix.transpose B = (3 : ℤ) • U) {b k l : Fin 12}
    (hk : k ∈ c3cls B b) (hl : l ∈ c3cls B b) (hkl : k ≠ l) :
    c3alpha A k l ≠ 2 := by
  intro h2A
  have h2B : c3alpha B k l = 2 := c3_alpha_of_cls_pair12 hB hk hl hkl
  have hcardA : (c3zc A k ∩ c3zc A l).card = 2 := h2A
  have hcardB : (c3zc B k ∩ c3zc B l).card = 2 := h2B
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (c3zc A k ∩ c3zc A l).card by omega)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (c3zc B k ∩ c3zc B l).card by omega)
  have hiA := Finset.mem_inter.mp hi
  have hjB := Finset.mem_inter.mp hj
  have hAik : A i k = 0 := by simpa [c3zc] using hiA.1
  have hAil : A i l = 0 := by simpa [c3zc] using hiA.2
  have hBjk : B j k = 0 := by simpa [c3zc] using hjB.1
  have hBjl : B j l = 0 := by simpa [c3zc] using hjB.2
  have hkmem : k ∈ c3zr A i ∩ c3zr B j := by
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩ <;> simp [c3zr, hAik, hBjk]
  have hlmem : l ∈ c3zr A i ∩ c3zr B j := by
    refine Finset.mem_inter.mpr ⟨?_, ?_⟩ <;> simp [c3zr, hAil, hBjl]
  have hsub : ({k, l} : Finset (Fin 12)) ⊆ c3zr A i ∩ c3zr B j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hkmem
    · exact hlmem
  have hle_pair : ({k, l} : Finset (Fin 12)).card ≤ (c3zr A i ∩ c3zr B j).card :=
    Finset.card_le_card hsub
  have hpaircard : ({k, l} : Finset (Fin 12)).card = 2 := Finset.card_pair hkl
  have hle1 := c3_inter_le_one_12 hA hB hU hprod i j
  omega

lemma c3_clsA_disjoint_of_Bcls12 {A B U : Matrix (Fin 12) (Fin 12) ℤ}
    (hA : Audit.A1648.IsW9 12 A) (hB : Audit.A1648.IsW9 12 B)
    (hU : Audit.A1648.IsW9 12 U)
    (hprod : A * Matrix.transpose B = (3 : ℤ) • U) {b k l : Fin 12}
    (hk : k ∈ c3cls B b) (hl : l ∈ c3cls B b) (hkl : k ≠ l) :
    Disjoint (c3cls A k) (c3cls A l) := by
  rw [Finset.disjoint_left]
  intro x hx hx2
  have e1 : c3cls A x = c3cls A k := c3_cls_eq_of_mem_cls12 hA hx
  have e2 : c3cls A x = c3cls A l := c3_cls_eq_of_mem_cls12 hA hx2
  have heq : c3cls A l = c3cls A k := e2.symm.trans e1
  have hlmem : l ∈ c3cls A k := by
    rw [← heq]
    exact c3_mem_cls_self l
  have h2 : c3alpha A k l = 2 := c3_alpha_of_mem_cls hlmem hkl
  exact c3_alphaA_ne_two12 hA hB hU hprod hk hl hkl h2

lemma c3_no_pair12 : ¬ Audit.A1648.Pair9 12 := by
  rintro ⟨A, B, hA, hB, U, hU, hprod⟩
  let b0 : Fin 12 := ⟨0, by norm_num⟩
  have hdisj : ((c3cls B b0 : Finset (Fin 12)) : Set (Fin 12)).PairwiseDisjoint
      (fun k => c3cls A k) := by
    intro k hk l hl hkl
    have hk' : k ∈ c3cls B b0 := Finset.mem_coe.mp hk
    have hl' : l ∈ c3cls B b0 := Finset.mem_coe.mp hl
    exact c3_clsA_disjoint_of_Bcls12 hA hB hU hprod hk' hl' hkl
  have hsum : ∑ u ∈ c3cls B b0, (c3cls A u).card = 16 := by
    have h4 : ∀ u, (c3cls A u).card = 4 := fun u => c3_cls_card12 hA u
    simp [h4, Finset.sum_const, c3_cls_card12 hB b0]
  have hle : ((c3cls B b0).biUnion (fun k => c3cls A k)).card ≤ 12 := by
    calc ((c3cls B b0).biUnion (fun k => c3cls A k)).card ≤ Finset.univ.card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 12 := by simp
  rw [Finset.card_biUnion hdisj, hsum] at hle
  norm_num at hle

lemma c3_no_weighing_small {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 9 ∨ n = 11) :
    ¬ ∃ W : Matrix (Fin n) (Fin n) ℤ, Audit.A1648.IsW9 n W := by
  rintro ⟨W, hW⟩
  obtain ⟨hent, hprod⟩ := hW
  have hsq01 : ∀ i j, (W i j)^2 = 0 ∨ (W i j)^2 = 1 := by
    intro i j
    rcases hent i j with h | h | h <;> rw [h] <;> norm_num
  have hsqle : ∀ i j, (W i j)^2 ≤ 1 := by
    intro i j
    rcases hsq01 i j with h | h <;> rw [h] <;> norm_num
  have hrow : ∀ i, ∑ j, (W i j)^2 = 9 := by
    intro i
    have h := congrFun (congrFun hprod i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    calc ∑ j, (W i j)^2 = ∑ j, W i j * W i j := by
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = 9 := h
  have hinner : ∀ i k, i ≠ k → ∑ j, W i j * W k j = 0 := by
    intro i k hik
    have h := congrFun (congrFun hprod i) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, hik] using h
  rcases hn with hnle | hn11
  · by_cases hn9 : n = 9
    · subst hn9
      have hall : ∀ i j, (W i j)^2 = 1 := by
        intro i j0
        rcases hsq01 i j0 with h0 | h1
        · exfalso
          have hsplit := Finset.add_sum_erase Finset.univ (fun j => (W i j)^2)
            (Finset.mem_univ j0)
          rw [hrow i, h0, zero_add] at hsplit
          have hle : ∑ j ∈ Finset.univ.erase j0, (W i j)^2 ≤ 8 := by
            calc ∑ j ∈ Finset.univ.erase j0, (W i j)^2
                ≤ ∑ _j ∈ Finset.univ.erase j0, (1 : ℤ) :=
                  Finset.sum_le_sum fun j _ => hsqle i j
              _ = 8 := by simp
          omega
        · exact h1
      have hpm : ∀ i j, W i j = 1 ∨ W i j = -1 := by
        intro i j
        rcases hent i j with h | h | h
        · exact Or.inr h
        · exfalso
          have hh := hall i j
          rw [h] at hh
          norm_num at hh
        · exact Or.inl h
      let ha : Fin 9 := ⟨0, by norm_num⟩
      let hb : Fin 9 := ⟨1, by norm_num⟩
      have hab : ha ≠ hb := by decide
      have hsum0 := hinner ha hb hab
      have hcast : ((∑ j, W ha j * W hb j : ℤ) : ZMod 2) = 0 := by
        rw [hsum0]; simp
      push_cast at hcast
      have hterm2 : ∀ j, (W ha j : ZMod 2) * (W hb j : ZMod 2) = 1 := by
        intro j
        rcases hpm ha j with h | h <;> rcases hpm hb j with h' | h' <;> rw [h, h'] <;> decide
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) fun j _ => hterm2 j] at hcast
      have h9 : (∑ _j : Fin 9, (1 : ZMod 2)) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        decide
      rw [h9] at hcast
      exact one_ne_zero hcast
    · have hn8 : n ≤ 8 := by omega
      have hi : Fin n := ⟨0, by omega⟩
      have hle : ∑ j, (W hi j)^2 ≤ ∑ _j : Fin n, (1 : ℤ) :=
        Finset.sum_le_sum fun j _ => hsqle hi j
      rw [hrow hi] at hle
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hle
      omega
  · subst hn11
    have hS : ∀ i k, i ≠ k → ∑ j, (W i j)^2 * (W k j)^2 = 8 := by
      intro i k hik
      have hupper : ∑ j, (W i j)^2 * (W k j)^2 ≤ 9 := by
        calc ∑ j, (W i j)^2 * (W k j)^2 ≤ ∑ j, (W i j)^2 := by
                apply Finset.sum_le_sum
                intro j _
                rcases hsq01 i j with hi | hi <;> rcases hsq01 k j with hk | hk <;>
                  rw [hi, hk] <;> norm_num
          _ = 9 := hrow i
      have hlower : 7 ≤ ∑ j, (W i j)^2 * (W k j)^2 := by
        have hterm : ∀ j, (W i j)^2 + (W k j)^2 - 1 ≤ (W i j)^2 * (W k j)^2 := by
          intro j
          rcases hsq01 i j with hi | hi <;> rcases hsq01 k j with hk | hk <;>
            rw [hi, hk] <;> norm_num
        have hle2 := Finset.sum_le_sum (s := Finset.univ)
          (f := fun j => (W i j)^2 + (W k j)^2 - 1)
          (g := fun j => (W i j)^2 * (W k j)^2) fun j _ => hterm j
        have hsumlow : ∑ j, ((W i j)^2 + (W k j)^2 - 1) = 7 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow i, hrow k,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] <;> norm_num
        rw [hsumlow] at hle2
        exact hle2
      have hpar : ((∑ j, (W i j)^2 * (W k j)^2 : ℤ) : ZMod 2) = 0 := by
        have h0 := hinner i k hik
        have hc0 : ((∑ j, W i j * W k j : ℤ) : ZMod 2) = 0 := by rw [h0]; simp
        have hceq : ((∑ j, (W i j)^2 * (W k j)^2 : ℤ) : ZMod 2) =
            ((∑ j, W i j * W k j : ℤ) : ZMod 2) := by
          push_cast
          apply Finset.sum_congr rfl
          intro j _
          rcases hent i j with h | h | h <;> rcases hent k j with h' | h' | h' <;>
            rw [h, h'] <;> decide
        rw [hceq]; exact hc0
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpar
      omega
    let B : Matrix (Fin 11) (Fin 11) ℤ := Matrix.of fun i j => 1 - (W i j)^2
    have hBapply : ∀ i j, B i j = 1 - (W i j)^2 := fun i j => rfl
    have hBB : B * Matrix.transpose B = 1 + Matrix.of (fun _ _ => (1 : ℤ)) := by
      ext i k
      have hexp : (B * Matrix.transpose B) i k =
          ∑ j, (1 - (W i j)^2 - (W k j)^2 + (W i j)^2 * (W k j)^2) := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.transpose_apply, hBapply i j, hBapply k j]
        ring
      rw [hexp]
      have hsum : ∑ j, (1 - (W i j)^2 - (W k j)^2 + (W i j)^2 * (W k j)^2) =
          11 - 9 - 9 + ∑ j, (W i j)^2 * (W k j)^2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow i, hrow k,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] <;> ring
      rw [hsum]
      by_cases hik : i = k
      · subst hik
        have hdiagS : ∑ j, (W i j)^2 * (W i j)^2 = 9 := by
          calc ∑ j, (W i j)^2 * (W i j)^2 = ∑ j, (W i j)^2 := by
                    apply Finset.sum_congr rfl
                    intro j _
                    rcases hsq01 i j with h | h <;> rw [h] <;> norm_num
            _ = 9 := hrow i
        rw [hdiagS]
        norm_num [Matrix.add_apply]
      · rw [hS i k hik]
        norm_num [Matrix.add_apply, Matrix.one_apply_ne hik]
    have hdet12 : (B.det)^2 = 12 := by
      have hJdet : ((1 : Matrix (Fin 11) (Fin 11) ℤ) + Matrix.of (fun _ _ => (1 : ℤ))).det = 12 := by
        have hJ : (Matrix.of (fun _ _ => (1 : ℤ)) : Matrix (Fin 11) (Fin 11) ℤ) =
            Matrix.replicateCol Unit (fun _ : Fin 11 => (1 : ℤ)) *
              Matrix.replicateRow Unit (fun _ : Fin 11 => (1 : ℤ)) := by
          ext i k
          simp [Matrix.mul_apply, Matrix.of_apply, Matrix.replicateCol_apply,
            Matrix.replicateRow_apply]
        rw [hJ, Matrix.det_one_add_replicateCol_mul_replicateRow]
        norm_num [dotProduct, Finset.sum_const]
      have h := congrArg Matrix.det hBB
      rw [Matrix.det_mul, Matrix.det_transpose, hJdet] at h
      calc (B.det)^2 = B.det * B.det := by ring
        _ = 12 := h
    have h3dvd : (3 : ℤ) ∣ B.det := by
      have hp : Prime (3 : ℤ) := by norm_num
      apply hp.dvd_of_dvd_pow
      rw [hdet12]
      norm_num
    obtain ⟨t, ht⟩ := h3dvd
    rw [ht] at hdet12
    ring_nf at hdet12
    omega

theorem solution : Audit.A1648.claim_3 := by
  refine ⟨?_, ?_⟩
  · refine ⟨W1m1648, W2m1648, ⟨?_, by decide⟩, ⟨?_, by decide⟩, ⟨Um1648, ⟨?_, by decide⟩, by decide⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
  · intro n hn1 hn13 hpair
    obtain ⟨A, B, hA, hB, U, hU, hprod⟩ := hpair
    by_cases h10 : n = 10
    · subst h10
      exact c3_no_pair10 ⟨A, B, hA, hB, U, hU, hprod⟩
    · by_cases h12 : n = 12
      · subst h12
        exact c3_no_pair12 ⟨A, B, hA, hB, U, hU, hprod⟩
      · have hsmall : n ≤ 9 ∨ n = 11 := by omega
        exact c3_no_weighing_small hn1 hsmall ⟨A, hA⟩

end Sub.S2273
