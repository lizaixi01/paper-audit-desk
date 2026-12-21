import Mathlib
import Audit.A2606

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9318

def w117_ttA {n : ℕ} (x : Fin n → ℝ) (i j k l : Fin n) : ℝ := x i * x j * x k * x l

def w117_ttB {n : ℕ} (x : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  (if i = j then (1:ℝ) else 0) * x k * x l + (if i = k then (1:ℝ) else 0) * x j * x l + (if i = l then (1:ℝ) else 0) * x j * x k + (if j = k then (1:ℝ) else 0) * x i * x l + (if j = l then (1:ℝ) else 0) * x i * x k + (if k = l then (1:ℝ) else 0) * x i * x j

def w117_ttC {n : ℕ} (i j k l : Fin n) : ℝ :=
  (if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0) + (if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0) + (if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)

noncomputable def w117_tt {n : ℕ} (x : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  w117_ttA x i j k l - (1 / ((n : ℝ) + 4)) * w117_ttB x i j k l + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * w117_ttC i j k l


theorem w117_fac_first {n : ℕ} (u v w : Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, u a * (v b * w c)) = (∑ a, u a) * (∑ b, ∑ c, v b * w c) := by
  calc (∑ a, ∑ b, ∑ c, u a * (v b * w c))
      = ∑ a, u a * (∑ b, ∑ c, v b * w c) := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [Finset.mul_sum]
    _ = (∑ a, u a) * (∑ b, ∑ c, v b * w c) := by
        simp only [← Finset.sum_mul]

theorem w117_fac_mid {n : ℕ} (u v w : Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, v a * (u b * w c)) = (∑ b, u b) * (∑ a, ∑ c, v a * w c) := by
  have e : (∑ a, ∑ b, ∑ c, v a * (u b * w c)) = ∑ b, ∑ a, ∑ c, v a * (u b * w c) :=
    Finset.sum_comm
  rw [e]
  calc (∑ b, ∑ a, ∑ c, v a * (u b * w c))
      = ∑ b, u b * (∑ a, ∑ c, v a * w c) := by
        apply Finset.sum_congr rfl
        intro b _
        have e2 : (∑ a, ∑ c, v a * (u b * w c)) = ∑ a, ∑ c, u b * (v a * w c) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro c _
          ring
        rw [e2]
        simp only [Finset.mul_sum]
    _ = (∑ b, u b) * (∑ a, ∑ c, v a * w c) := by
        simp only [← Finset.sum_mul]

theorem w117_fac_last {n : ℕ} (u v w : Fin n → ℝ) :
    (∑ a, ∑ b, ∑ c, v a * (w b * u c)) = (∑ c, u c) * (∑ a, ∑ b, v a * w b) := by
  have e1 : (∑ a, ∑ b, ∑ c, v a * (w b * u c)) = ∑ a, ∑ c, ∑ b, v a * (w b * u c) := by
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have e2 : (∑ a, ∑ c, ∑ b, v a * (w b * u c)) = ∑ c, ∑ a, ∑ b, v a * (w b * u c) :=
    Finset.sum_comm
  rw [e1, e2]
  calc (∑ c, ∑ a, ∑ b, v a * (w b * u c))
      = ∑ c, u c * (∑ a, ∑ b, v a * w b) := by
        apply Finset.sum_congr rfl
        intro c _
        have e3 : (∑ a, ∑ b, v a * (w b * u c)) = ∑ a, ∑ b, u c * (v a * w b) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
        rw [e3]
        simp only [Finset.mul_sum]
    _ = (∑ c, u c) * (∑ a, ∑ b, v a * w b) := by
        simp only [← Finset.sum_mul]

theorem w117_gegen_two {n : ℕ} (t : ℝ) :
    Audit.A2606.gegen n 2 t = ((n : ℝ) * t ^ 2 - 1) / ((n : ℝ) - 1) := by
  simp only [Audit.A2606.gegen]
  ring_nf

theorem w117_gegen_three {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Audit.A2606.gegen n 3 t = (((n : ℝ) + 2) * t ^ 3 - 3 * t) / ((n : ℝ) - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : Audit.A2606.gegen n 2 t = ((n : ℝ) * t ^ 2 - 1) / ((n : ℝ) - 1) := w117_gegen_two t
  have h3 : Audit.A2606.gegen n 3 t = (((n : ℝ) + 2) * t * Audit.A2606.gegen n 2 t - 2 * t) / (n : ℝ) := by
    simp only [Audit.A2606.gegen]
    ring_nf
  rw [h3, h2]
  field_simp
  ring

theorem w117_gegen_four {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Audit.A2606.gegen n 4 t = ((((n : ℝ) + 2) * ((n : ℝ) + 4) * t ^ 4 - 6 * ((n : ℝ) + 2) * t ^ 2 + 3)
      / ((n : ℝ) ^ 2 - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h2 : Audit.A2606.gegen n 2 t = ((n : ℝ) * t ^ 2 - 1) / ((n : ℝ) - 1) := w117_gegen_two t
  have h3 : Audit.A2606.gegen n 3 t = (((n : ℝ) + 2) * t ^ 3 - 3 * t) / ((n : ℝ) - 1) :=
    w117_gegen_three hn t
  have h4 : Audit.A2606.gegen n 4 t
      = (((n : ℝ) + 4) * t * Audit.A2606.gegen n 3 t - 3 * Audit.A2606.gegen n 2 t) / ((n : ℝ) + 1) := by
    simp only [Audit.A2606.gegen]
    ring_nf
  rw [h4, h3, h2]
  have hfac : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
  rw [hfac]
  field_simp
  ring

theorem w117_AA {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttA y i j k l)
      = (∑ i, x i * y i) ^ 4 := by
  simp only [w117_ttA]
  have h2 : (∑ i, x i * y i) ^ 2 = ∑ i, ∑ j, (x i * y i) * (x j * y j) := by
    rw [sq, Finset.sum_mul_sum]
  have h4 : (∑ i, x i * y i) ^ 4
      = ∑ i, ∑ j, ∑ k, ∑ l, ((x i * y i) * (x j * y j)) * ((x k * y k) * (x l * y l)) := by
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, h2]
    simp_rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h4]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem w117_AB_0 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  have key : ∀ a b c : Fin n, x a * x a * x b * x c * (y b * y c) = (x a * x a) * ((x b * y b) * (x c * y c)) := fun a b c => by ring
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, w117_fac_first]
  simp only [← pow_two]
  rw [hx, one_mul]

theorem w117_AB_1 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  have key : ∀ a b c : Fin n, x a * x b * x a * x c * (y b * y c) = (x a * x a) * ((x b * y b) * (x c * y c)) := fun a b c => by ring
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, w117_fac_first]
  simp only [← pow_two]
  rw [hx, one_mul]

theorem w117_AB_2 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  have key : ∀ a b c : Fin n, x a * x b * x c * x a * (y b * y c) = (x a * x a) * ((x b * y b) * (x c * y c)) := fun a b c => by ring
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, w117_fac_first]
  simp only [← pow_two]
  rw [hx, one_mul]

theorem w117_AB_3 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  have key : ∀ a b c : Fin n, x a * x b * x b * x c * (y a * y c) = (x a * y a) * ((x b * x b) * (x c * y c)) := fun a b c => by ring
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, w117_fac_mid]
  simp only [← pow_two]
  rw [hx, one_mul]

theorem w117_AB_4 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  have key : ∀ a b c : Fin n, x a * x b * x c * x b * (y a * y c) = (x a * y a) * ((x b * x b) * (x c * y c)) := fun a b c => by ring
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, w117_fac_mid]
  simp only [← pow_two]
  rw [hx, one_mul]

theorem w117_AB_5 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  have key : ∀ a b c : Fin n, x a * x b * x c * x c * (y a * y b) = (x a * y a) * ((x b * y b) * (x c * x c)) := fun a b c => by ring
  simp_rw [key]
  rw [sq, Finset.sum_mul_sum, w117_fac_last]
  simp only [← pow_two]
  rw [hx, one_mul]

theorem w117_AB {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttB y i j k l) = 6 * (∑ i, x i * y i) ^ 2 := by
  have hexp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttB y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((x i * x j * x k * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l) + (x i * x j * x k * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l) + (x i * x j * x k * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k) + (x i * x j * x k * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l) + (x i * x j * x k * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k) + (x i * x j * x k * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [w117_ttA, w117_ttB]
    ring
  rw [hexp]
  simp only [Finset.sum_add_distrib]
  rw [w117_AB_0 x y hx, w117_AB_1 x y hx, w117_AB_2 x y hx, w117_AB_3 x y hx, w117_AB_4 x y hx, w117_AB_5 x y hx]
  ring

theorem w117_AC_0 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x a * x a * x b * x b) = (∑ i, (x i)^2) * (∑ i, (x i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hx]
  norm_num

theorem w117_AC_1 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x a * x b * x a * x b) = (∑ i, (x i)^2) * (∑ i, (x i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hx]
  norm_num

theorem w117_AC_2 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (x i * x j * x k * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x a * x b * x b * x a) = (∑ i, (x i)^2) * (∑ i, (x i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hx]
  norm_num

theorem w117_AC {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttC i j k l) = 3 := by
  have hexp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttC i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((x i * x j * x k * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + (x i * x j * x k * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + (x i * x j * x k * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [w117_ttA, w117_ttC]
    ring
  rw [hexp]
  simp only [Finset.sum_add_distrib]
  rw [w117_AC_0 x y hx hy, w117_AC_1 x y hx hy, w117_AC_2 x y hx hy]
  ring

theorem w117_BB_00 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = (n : ℝ) * (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  left
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_01 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_02 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_03 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_04 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_05 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x b * x b * (y a * y a)) = (∑ i, (y i)^2) * (∑ i, (x i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hy, hx]
  norm_num

theorem w117_BB_10 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_11 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = (n : ℝ) * (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  left
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_12 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_13 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_14 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x b * x b * (y a * y a)) = (∑ i, (y i)^2) * (∑ i, (x i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hy, hx]
  norm_num

theorem w117_BB_15 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_20 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_21 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_22 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = (n : ℝ) * (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  left
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_23 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x b * x b * (y a * y a)) = (∑ i, (y i)^2) * (∑ i, (x i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hy, hx]
  norm_num

theorem w117_BB_24 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_25 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_30 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_31 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_32 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x a * x a * (y b * y b)) = (∑ i, (x i)^2) * (∑ i, (y i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hx, hy]
  norm_num

theorem w117_BB_33 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = (n : ℝ) * (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [← Finset.mul_sum, sq, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_34 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_35 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_40 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_41 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x a * x a * (y b * y b)) = (∑ i, (x i)^2) * (∑ i, (y i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hx, hy]
  norm_num

theorem w117_BB_42 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_43 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_44 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = (n : ℝ) * (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [← Finset.mul_sum, sq, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_45 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_50 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = j then (1:ℝ) else 0) * y k * y l)) = 1 := by
  simp [Finset.sum_ite_eq]
  have hfin : (∑ a : Fin n, ∑ b : Fin n, x a * x a * (y b * y b)) = (∑ i, (x i)^2) * (∑ i, (y i)^2) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hfin, hx, hy]
  norm_num

theorem w117_BB_51 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = k then (1:ℝ) else 0) * y j * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_52 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = l then (1:ℝ) else 0) * y j * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_53 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if j = k then (1:ℝ) else 0) * y i * y l)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_54 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if j = l then (1:ℝ) else 0) * y i * y k)) = (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [sq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB_55 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if k = l then (1:ℝ) else 0) * y i * y j)) = (n : ℝ) * (∑ i, x i * y i) ^ 2 := by
  simp [Finset.sum_ite_eq]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ↑n * (x a * x b * (y a * y b))) = ↑n * (∑ a, ∑ b, (x a * x b * (y a * y b))) from by simp only [Finset.mul_sum]]
  rw [sq, Finset.sum_mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem w117_BB {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttB y i j k l) = 6 * ((n : ℝ) + 4) * (∑ i, x i * y i) ^ 2 + 6 := by
  have hexp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttB y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = j then (1:ℝ) else 0) * y k * y l) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = k then (1:ℝ) else 0) * y j * y l) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = l then (1:ℝ) else 0) * y j * y k) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if j = k then (1:ℝ) else 0) * y i * y l) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if j = l then (1:ℝ) else 0) * y i * y k) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if k = l then (1:ℝ) else 0) * y i * y j) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = j then (1:ℝ) else 0) * y k * y l) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = k then (1:ℝ) else 0) * y j * y l) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = l then (1:ℝ) else 0) * y j * y k) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if j = k then (1:ℝ) else 0) * y i * y l) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if j = l then (1:ℝ) else 0) * y i * y k) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if k = l then (1:ℝ) else 0) * y i * y j) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = j then (1:ℝ) else 0) * y k * y l) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = k then (1:ℝ) else 0) * y j * y l) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = l then (1:ℝ) else 0) * y j * y k) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if j = k then (1:ℝ) else 0) * y i * y l) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if j = l then (1:ℝ) else 0) * y i * y k) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if k = l then (1:ℝ) else 0) * y i * y j) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = j then (1:ℝ) else 0) * y k * y l) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = k then (1:ℝ) else 0) * y j * y l) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = l then (1:ℝ) else 0) * y j * y k) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if j = k then (1:ℝ) else 0) * y i * y l) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if j = l then (1:ℝ) else 0) * y i * y k) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if k = l then (1:ℝ) else 0) * y i * y j)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [w117_ttB]
    ring
  rw [hexp]
  conv_lhs => arg 2; ext i; arg 2; ext j; arg 2; ext k; simp only [Finset.sum_add_distrib]
  conv_lhs => arg 2; ext i; arg 2; ext j; simp only [Finset.sum_add_distrib]
  conv_lhs => arg 2; ext i; simp only [Finset.sum_add_distrib]
  repeat rw [Finset.sum_add_distrib]
  rw [w117_BB_00 x y, w117_BB_01 x y, w117_BB_02 x y, w117_BB_03 x y, w117_BB_04 x y, w117_BB_05 x y hx hy, w117_BB_10 x y, w117_BB_11 x y, w117_BB_12 x y, w117_BB_13 x y, w117_BB_14 x y hx hy, w117_BB_15 x y, w117_BB_20 x y, w117_BB_21 x y, w117_BB_22 x y, w117_BB_23 x y hx hy, w117_BB_24 x y, w117_BB_25 x y, w117_BB_30 x y, w117_BB_31 x y, w117_BB_32 x y hx hy, w117_BB_33 x y, w117_BB_34 x y, w117_BB_35 x y, w117_BB_40 x y, w117_BB_41 x y hx hy, w117_BB_42 x y, w117_BB_43 x y, w117_BB_44 x y, w117_BB_45 x y, w117_BB_50 x y hx hy, w117_BB_51 x y, w117_BB_52 x y, w117_BB_53 x y, w117_BB_54 x y, w117_BB_55 x y]
  ring

theorem w117_BC_00 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_01 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_02 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_10 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_11 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_12 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_20 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_21 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_22 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_30 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_31 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_32 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_40 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_41 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_42 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_50 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_51 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC_52 {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = 1 := by
  simp [Finset.sum_ite_eq, ← pow_two, ← Finset.mul_sum, hx]

theorem w117_BC {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttC i j k l) = 6 * ((n : ℝ) + 2) := by
  have hexp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttC i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if i = j then (1:ℝ) else 0) * x k * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if i = k then (1:ℝ) else 0) * x j * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if i = l then (1:ℝ) else 0) * x j * x k) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if j = k then (1:ℝ) else 0) * x i * x l) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if j = l then (1:ℝ) else 0) * x i * x k) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if k = l then (1:ℝ) else 0) * x i * x j) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [w117_ttB, w117_ttC]
    ring
  rw [hexp]
  simp only [Finset.sum_add_distrib]
  rw [w117_BC_00 x y hx, w117_BC_01 x y hx, w117_BC_02 x y hx, w117_BC_10 x y hx, w117_BC_11 x y hx, w117_BC_12 x y hx, w117_BC_20 x y hx, w117_BC_21 x y hx, w117_BC_22 x y hx, w117_BC_30 x y hx, w117_BC_31 x y hx, w117_BC_32 x y hx, w117_BC_40 x y hx, w117_BC_41 x y hx, w117_BC_42 x y hx, w117_BC_50 x y hx, w117_BC_51 x y hx, w117_BC_52 x y hx]
  ring

theorem w117_CC_00 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = (n : ℝ) ^ 2 := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_01 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_02 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_10 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_11 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = (n : ℝ) ^ 2 := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_12 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_20 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_21 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0))) = (n : ℝ) := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC_22 {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) = (n : ℝ) ^ 2 := by
  simp [Finset.sum_ite_eq, pow_two]

theorem w117_CC {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttC i j k l) = 3 * (n : ℝ) * ((n : ℝ) + 2) := by
  have hexp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttC i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) + ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) * ((if i = j then (1:ℝ) else 0) * (if k = l then (1:ℝ) else 0)) + ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) * ((if i = k then (1:ℝ) else 0) * (if j = l then (1:ℝ) else 0)) + ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0)) * ((if i = l then (1:ℝ) else 0) * (if j = k then (1:ℝ) else 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp only [w117_ttC]
    ring
  rw [hexp]
  simp only [Finset.sum_add_distrib]
  rw [w117_CC_00 x y, w117_CC_01 x y, w117_CC_02 x y, w117_CC_10 x y, w117_CC_11 x y, w117_CC_12 x y, w117_CC_20 x y, w117_CC_21 x y, w117_CC_22 x y]
  ring

theorem w117_BA {n : ℕ} (x y : Fin n → ℝ) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttA y i j k l) = 6 * (∑ i, x i * y i) ^ 2 := by
  have h : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttA y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA y i j k l * w117_ttB x i j k l := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h, w117_AB y x hy]
  have hs : (∑ i, y i * x i) = ∑ i, x i * y i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]

theorem w117_CA {n : ℕ} (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttA y i j k l) = 3 := by
  have h : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttA y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA y i j k l * w117_ttC i j k l := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h, w117_AC y x hy hx]

theorem w117_CB {n : ℕ} (x y : Fin n → ℝ) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttB y i j k l) = 6 * ((n : ℝ) + 2) := by
  have h : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttB y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB y i j k l * w117_ttC i j k l := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [h, w117_BC y x hy]

theorem w117_tt_inner {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℝ) (hx : ∑ i, (x i)^2 = 1) (hy : ∑ i, (y i)^2 = 1) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l)
      = (∑ i, x i * y i) ^ 4 - (6 / ((n : ℝ) + 4)) * (∑ i, x i * y i) ^ 2 + 3 / (((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hn4 : ((n : ℝ) + 4) ≠ 0 := by positivity
  have hpt : ∀ i j k l : Fin n, w117_tt x i j k l * w117_tt y i j k l
      = w117_ttA x i j k l * w117_ttA y i j k l
        - (1 / ((n : ℝ) + 4)) * (w117_ttA x i j k l * w117_ttB y i j k l)
        - (1 / ((n : ℝ) + 4)) * (w117_ttB x i j k l * w117_ttA y i j k l)
        + (1 / ((n : ℝ) + 4)) ^ 2 * (w117_ttB x i j k l * w117_ttB y i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttA x i j k l * w117_ttC i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttC i j k l * w117_ttA y i j k l)
        - (1 / ((n : ℝ) + 4)) * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttB x i j k l * w117_ttC i j k l)
        - (1 / ((n : ℝ) + 4)) * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttC i j k l * w117_ttB y i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) ^ 2 * (w117_ttC i j k l * w117_ttC i j k l) := by
    intro i j k l
    simp only [w117_tt]
    ring
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (w117_ttA x i j k l * w117_ttA y i j k l
        - (1 / ((n : ℝ) + 4)) * (w117_ttA x i j k l * w117_ttB y i j k l)
        - (1 / ((n : ℝ) + 4)) * (w117_ttB x i j k l * w117_ttA y i j k l)
        + (1 / ((n : ℝ) + 4)) ^ 2 * (w117_ttB x i j k l * w117_ttB y i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttA x i j k l * w117_ttC i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttC i j k l * w117_ttA y i j k l)
        - (1 / ((n : ℝ) + 4)) * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttB x i j k l * w117_ttC i j k l)
        - (1 / ((n : ℝ) + 4)) * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (w117_ttC i j k l * w117_ttB y i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) ^ 2 * (w117_ttC i j k l * w117_ttC i j k l)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        exact hpt i j k l
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttA y i j k l
        - (1 / ((n : ℝ) + 4)) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttB y i j k l)
        - (1 / ((n : ℝ) + 4)) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttA y i j k l)
        + (1 / ((n : ℝ) + 4)) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttB y i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttA x i j k l * w117_ttC i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttA y i j k l)
        - (1 / ((n : ℝ) + 4)) * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttB x i j k l * w117_ttC i j k l)
        - (1 / ((n : ℝ) + 4)) * (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttB y i j k l)
        + (1 / (((n : ℝ) + 2) * ((n : ℝ) + 4))) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_ttC i j k l * w117_ttC i j k l) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ i, x i * y i) ^ 4 - (6 / ((n : ℝ) + 4)) * (∑ i, x i * y i) ^ 2 + 3 / (((n : ℝ) + 2) * ((n : ℝ) + 4)) := by
        rw [w117_AA x y, w117_AB x y hx, w117_BA x y hy, w117_BB x y hx hy, w117_AC x y hx hy, w117_CA x y hx hy, w117_BC x y hx, w117_CB x y hy, w117_CC x y]
        field_simp
        ring

theorem w117_inner_sq_sum4 {n : ℕ} (X : Finset (Fin n → ℝ)) :
    (∑ x ∈ X, ∑ y ∈ X, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l)
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (∑ x ∈ X, w117_tt x i j k l) ^ 2 := by
  have h2 : ∀ i j k l : Fin n, (∑ x ∈ X, w117_tt x i j k l) ^ 2
      = ∑ x ∈ X, ∑ y ∈ X, w117_tt x i j k l * w117_tt y i j k l := by
    intro i j k l
    rw [sq, Finset.sum_mul_sum]
  calc (∑ x ∈ X, ∑ y ∈ X, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l)
      = (∑ x ∈ X, ∑ i : Fin n, ∑ y ∈ X, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = (∑ x ∈ X, ∑ i : Fin n, ∑ j : Fin n, ∑ y ∈ X, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = (∑ x ∈ X, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ y ∈ X, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = (∑ x ∈ X, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ y ∈ X, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = (∑ i : Fin n, ∑ x ∈ X, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ y ∈ X, w117_tt x i j k l * w117_tt y i j k l) := by
        exact Finset.sum_comm
      _ = (∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ X, ∑ k : Fin n, ∑ l : Fin n, ∑ y ∈ X, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ x ∈ X, ∑ l : Fin n, ∑ y ∈ X, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ x ∈ X, ∑ y ∈ X, w117_tt x i j k l * w117_tt y i j k l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (∑ x ∈ X, w117_tt x i j k l) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        exact (h2 i j k l).symm

theorem w117_s4 {n : ℕ} (hn : 2 ≤ n) (X : Finset (Fin n → ℝ))
    (hX : ∀ x ∈ X, ∑ i, (x i) ^ 2 = 1) :
    0 ≤ ∑ x ∈ X, ∑ y ∈ X, Audit.A2606.gegen n 4 (∑ i, x i * y i) := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hn4 : ((n : ℝ) + 4) ≠ 0 := by positivity
  have h21 : (0:ℝ) < (n : ℝ) - 1 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h22 : (0:ℝ) < (n : ℝ) + 1 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpos2 : (0:ℝ) < (n : ℝ) ^ 2 - 1 := by
    have hfac : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
    rw [hfac]
    exact mul_pos h21 h22
  have hne : (n : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hpos2
  have hA4 : (0:ℝ) < ((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 - 1) :=
    div_pos (by positivity) hpos2
  have hpt : ∀ x ∈ X, ∀ y ∈ X, Audit.A2606.gegen n 4 (∑ i, x i * y i)
      = (((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 - 1))
        * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l) := by
    intro x hx y hy
    rw [w117_gegen_four hn, w117_tt_inner hn x y (hX x hx) (hX y hy)]
    field_simp
  have hsum : (∑ x ∈ X, ∑ y ∈ X, Audit.A2606.gegen n 4 (∑ i, x i * y i))
      = (((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 - 1))
        * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (∑ x ∈ X, w117_tt x i j k l) ^ 2) := by
    calc (∑ x ∈ X, ∑ y ∈ X, Audit.A2606.gegen n 4 (∑ i, x i * y i))
        = ∑ x ∈ X, ∑ y ∈ X, (((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 - 1))
            * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l) := by
          apply Finset.sum_congr rfl
          intro x hx
          apply Finset.sum_congr rfl
          intro y hy
          exact hpt x hx y hy
      _ = (((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 - 1))
            * (∑ x ∈ X, ∑ y ∈ X, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, w117_tt x i j k l * w117_tt y i j k l) := by
          simp only [← Finset.mul_sum]
      _ = (((n : ℝ) + 2) * ((n : ℝ) + 4) / ((n : ℝ) ^ 2 - 1))
            * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, (∑ x ∈ X, w117_tt x i j k l) ^ 2) := by
          rw [w117_inner_sq_sum4]
  rw [hsum]
  apply mul_nonneg (le_of_lt hA4)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  apply Finset.sum_nonneg
  intro l _
  exact sq_nonneg _

theorem w71_gegen_two {n : ℕ} (t : ℝ) :
    Audit.A2606.gegen n 2 t = ((n : ℝ) * t ^ 2 - 1) / ((n : ℝ) - 1) := by
  simp only [Audit.A2606.gegen]
  ring_nf

theorem w71_gegen_three {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Audit.A2606.gegen n 3 t = (((n : ℝ) + 2) * t ^ 3 - 3 * t) / ((n : ℝ) - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : Audit.A2606.gegen n 2 t = ((n : ℝ) * t ^ 2 - 1) / ((n : ℝ) - 1) := w71_gegen_two t
  have h3 : Audit.A2606.gegen n 3 t = (((n : ℝ) + 2) * t * Audit.A2606.gegen n 2 t - 2 * t) / (n : ℝ) := by
    simp only [Audit.A2606.gegen]
    ring_nf
  rw [h3, h2]
  field_simp
  ring

theorem w71_gegen_four {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Audit.A2606.gegen n 4 t = ((((n : ℝ) + 2) * ((n : ℝ) + 4) * t ^ 4 - 6 * ((n : ℝ) + 2) * t ^ 2 + 3)
      / ((n : ℝ) ^ 2 - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) + 1 ≠ 0 := by
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have h2 : Audit.A2606.gegen n 2 t = ((n : ℝ) * t ^ 2 - 1) / ((n : ℝ) - 1) := w71_gegen_two t
  have h3 : Audit.A2606.gegen n 3 t = (((n : ℝ) + 2) * t ^ 3 - 3 * t) / ((n : ℝ) - 1) :=
    w71_gegen_three hn t
  have h4 : Audit.A2606.gegen n 4 t
      = (((n : ℝ) + 4) * t * Audit.A2606.gegen n 3 t - 3 * Audit.A2606.gegen n 2 t) / ((n : ℝ) + 1) := by
    simp only [Audit.A2606.gegen]
    ring_nf
  rw [h4, h3, h2]
  have hfac : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
  rw [hfac]
  field_simp
  ring

theorem w71_inner_sq_sum {n : ℕ} (X : Finset (Fin n → ℝ)) :
    (∑ x ∈ X, ∑ y ∈ X, (∑ i, x i * y i) ^ 2)
      = ∑ i, ∑ j, (∑ x ∈ X, x i * x j) ^ 2 := by
  have h1 : ∀ x y : Fin n → ℝ, (∑ i, x i * y i) ^ 2
      = ∑ i, ∑ j, (x i * y i) * (x j * y j) := by
    intro x y
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ i j : Fin n, (∑ x ∈ X, x i * x j) ^ 2
      = ∑ x ∈ X, ∑ y ∈ X, (x i * x j) * (y i * y j) := by
    intro i j
    rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y)),
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h2 i j))]
  calc ∑ x ∈ X, ∑ y ∈ X, ∑ i, ∑ j, (x i * y i) * (x j * y j)
      = ∑ x ∈ X, ∑ i, ∑ y ∈ X, ∑ j, (x i * y i) * (x j * y j) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ i, ∑ x ∈ X, ∑ y ∈ X, ∑ j, (x i * y i) * (x j * y j) := Finset.sum_comm
    _ = ∑ i, ∑ x ∈ X, ∑ j, ∑ y ∈ X, (x i * y i) * (x j * y j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x ∈ X, ∑ y ∈ X, (x i * y i) * (x j * y j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ x ∈ X, ∑ y ∈ X, (x i * x j) * (y i * y j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring

theorem w71_s2 {n : ℕ} (hn : 2 ≤ n) (X : Finset (Fin n → ℝ))
    (hX : ∀ x ∈ X, ∑ i, (x i) ^ 2 = 1) :
    0 ≤ ∑ x ∈ X, ∑ y ∈ X, Audit.A2606.gegen n 2 (∑ i, x i * y i) := by
  have hn1 : (0:ℝ) < (n : ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0:ℝ) < (n : ℝ) := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set N : ℝ := (X.card : ℝ) with hN
  have hP2 : (∑ x ∈ X, ∑ y ∈ X, (∑ i, x i * y i) ^ 2)
      = ∑ i, ∑ j, (∑ x ∈ X, x i * x j) ^ 2 := w71_inner_sq_sum X
  have hdiag : (∑ i, (∑ x ∈ X, x i * x i) ^ 2) ≤
      ∑ i, ∑ j, (∑ x ∈ X, x i * x j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (f := fun j => (∑ x ∈ X, x i * x j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsumdiag : (∑ i, ∑ x ∈ X, x i * x i) = N := by
    rw [Finset.sum_comm]
    simp_rw [← pow_two]
    rw [Finset.sum_congr rfl (fun x hx => hX x hx)]
    simp [hN]
  have hcs : (∑ i, ∑ x ∈ X, x i * x i) ^ 2 ≤ (n : ℝ) * ∑ i, (∑ x ∈ X, x i * x i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ∑ x ∈ X, x i * x i)
    simpa using h
  have hP2ge : N ^ 2 / (n : ℝ) ≤ ∑ x ∈ X, ∑ y ∈ X, (∑ i, x i * y i) ^ 2 := by
    rw [hP2]
    rw [div_le_iff₀ hn0]
    calc N ^ 2 = (∑ i, ∑ x ∈ X, x i * x i) ^ 2 := by rw [hsumdiag]
      _ ≤ (n : ℝ) * ∑ i, (∑ x ∈ X, x i * x i) ^ 2 := hcs
      _ ≤ (∑ i, ∑ j, (∑ x ∈ X, x i * x j) ^ 2) * (n : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hdiag (le_of_lt hn0)
          rwa [mul_comm (n : ℝ) (∑ i, ∑ j, (∑ x ∈ X, x i * x j) ^ 2)] at h
  have hsum : (∑ x ∈ X, ∑ y ∈ X, Audit.A2606.gegen n 2 (∑ i, x i * y i))
      = ((n : ℝ) * (∑ x ∈ X, ∑ y ∈ X, (∑ i, x i * y i) ^ 2) - N ^ 2) / ((n : ℝ) - 1) := by
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => w71_gegen_two _))]
    have hdiv : ∀ x : Fin n → ℝ, (∑ y ∈ X, ((n : ℝ) * (∑ i, x i * y i) ^ 2 - 1) / ((n : ℝ) - 1))
        = (∑ y ∈ X, ((n : ℝ) * (∑ i, x i * y i) ^ 2 - 1)) / ((n : ℝ) - 1) :=
      fun x => (Finset.sum_div _ _ _).symm
    rw [Finset.sum_congr rfl (fun x _ => hdiv x), ← Finset.sum_div]
    congr 1
    have hsub : ∀ x : Fin n → ℝ, (∑ y ∈ X, ((n : ℝ) * (∑ i, x i * y i) ^ 2 - 1))
        = (∑ y ∈ X, (n : ℝ) * (∑ i, x i * y i) ^ 2) - (X.card : ℝ) := by
      intro x
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun x _ => hsub x)]
    rw [Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.mul_sum]
    · simp [Finset.sum_const, hN]
      ring
  rw [hsum]
  apply div_nonneg _ (le_of_lt hn1)
  have hle : (n : ℝ) * (N ^ 2 / (n : ℝ)) ≤ (n : ℝ) * (∑ x ∈ X, ∑ y ∈ X, (∑ i, x i * y i) ^ 2) :=
    mul_le_mul_of_nonneg_left hP2ge (le_of_lt hn0)
  rw [mul_div_cancel₀ _ (ne_of_gt hn0)] at hle
  linarith

def w71_e : Fin 5 × Fin 4 ≃ Fin 20 := finProdFinEquiv

noncomputable def w71_rdx (W : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ) :
    Matrix (Fin 20) (Fin 20) ℤ :=
  Matrix.of fun i j => W (w71_e.symm i) (w71_e.symm j)

theorem w71_rdx_apply (W : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ) (i j : Fin 20) :
    w71_rdx W i j = W (w71_e.symm i) (w71_e.symm j) := rfl

theorem w71_rdx_weigh {W : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ}
    (hW : Audit.A2606.weighIs (Fin 5 × Fin 4) 9 W) : Audit.A2606.IsW9 20 (w71_rdx W) := by
  constructor
  · intro i j
    rw [w71_rdx_apply]
    exact hW.1 _ _
  · ext i j
    have hprod : (w71_rdx W * (w71_rdx W).transpose) i j
        = (W * W.transpose) (w71_e.symm i) (w71_e.symm j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, w71_rdx_apply]
      exact Equiv.sum_comp w71_e.symm
        (fun p => W (w71_e.symm i) p * W (w71_e.symm j) p)
    rw [hprod, hW.2]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : w71_e.symm i ≠ w71_e.symm j := by
        intro hh
        exact hij ((Equiv.apply_eq_iff_eq w71_e.symm).mp hh)
      simp [hij, hne]

theorem w71_rdx_unb {W₁ W₂ : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ}
    (h : Audit.A2606.weighUnb (Fin 5 × Fin 4) 9 W₁ W₂) : Audit.A2606.Unb9 20 (w71_rdx W₁) (w71_rdx W₂) := by
  obtain ⟨m, U, hkm, hU, hprod⟩ := h
  have hm : m = 3 := by
    have h9 : m * m = 9 := by rw [← hkm]
    rcases Nat.lt_or_ge m 3 with hlt | hge
    · have hlt2 : m * m < 9 := by nlinarith [hlt]
      omega
    · rcases Nat.lt_or_ge 3 m with hgt | heq
      · have hgt2 : 9 < m * m := by nlinarith [hgt]
        omega
      · exact le_antisymm heq hge
  subst hm
  refine ⟨w71_rdx U, w71_rdx_weigh hU, ?_⟩
  ext i j
  have hprod2 : (w71_rdx W₁ * (w71_rdx W₂).transpose) i j
      = (W₁ * W₂.transpose) (w71_e.symm i) (w71_e.symm j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, w71_rdx_apply]
    exact Equiv.sum_comp w71_e.symm
      (fun p => W₁ (w71_e.symm i) p * W₂ (w71_e.symm j) p)
  rw [hprod2, hprod]
  simp [w71_rdx_apply]

theorem w71_rdx_inj : Function.Injective (w71_rdx : Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ → Matrix (Fin 20) (Fin 20) ℤ) := by
  intro A B h
  ext p q
  have hh := congrFun (congrFun h (w71_e p)) (w71_e q)
  simpa [w71_rdx_apply] using hh

theorem w71_transport {S : Finset (Matrix (Fin 5 × Fin 4) (Fin 5 × Fin 4) ℤ)}
    (hcard : S.card = 4) (hmut : Audit.A2606.mutUnb (Fin 5 × Fin 4) 9 S) :
    Audit.A2606.HasSet9 20 4 := by
  refine ⟨S.image w71_rdx, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ w71_rdx_inj, hcard]
  · constructor
    · intro W hW
      obtain ⟨W0, hW0, rfl⟩ := Finset.mem_image.mp hW
      exact w71_rdx_weigh (hmut.1 W0 hW0)
    · intro W₁ h1 W₂ h2 hne
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h2
      have hne2 : A ≠ B := fun hh => hne (by rw [hh])
      exact w71_rdx_unb (hmut.2 A hA B hB hne2)

theorem w71_lower20 : Audit.A2606.HasSet9 20 4 := by
  obtain ⟨S, hcard, hmut⟩ := Audit.A2606.prove_claim_8 4 5 Audit.A2606.exW (by norm_num) Audit.A2606.a16_weigh_exW
    (by exact ⟨5, 1, Nat.prime_iff.mp (by norm_num), by norm_num, by norm_num⟩)
    (by norm_num)
  exact w71_transport hcard hmut

def w129_eb (i : Fin 20) : Fin 20 → ℝ := fun k => if k = i then 1 else 0

noncomputable def w129_row (W : Matrix (Fin 20) (Fin 20) ℤ) (i : Fin 20) : Fin 20 → ℝ :=
  fun k => (W i k : ℝ) / 3

noncomputable def w129_phi (S : Finset (Matrix (Fin 20) (Fin 20) ℤ)) :
    Fin 20 ⊕ (↥S × Fin 20) → (Fin 20 → ℝ)
  | Sum.inl i => w129_eb i
  | Sum.inr ⟨⟨W, _⟩, j⟩ => w129_row W j

theorem w129_row_inner {W W' : Matrix (Fin 20) (Fin 20) ℤ} (i j : Fin 20) :
    (∑ k, w129_row W i k * w129_row W' j k) = ((W * W'.transpose) i j : ℝ) / 9 := by
  have h1 : ∀ k : Fin 20, w129_row W i k * w129_row W' j k
      = ((W i k : ℝ) * (W' j k : ℝ)) / 9 := by
    intro k
    simp only [w129_row]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_div]
  congr 1
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]

theorem w129_row_self {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) {W : Matrix (Fin 20) (Fin 20) ℤ}
    (hW : W ∈ S) (i : Fin 20) :
    (∑ k, w129_row W i k * w129_row W i k) = 1 := by
  rw [w129_row_inner i i]
  have hWW : W * W.transpose = (9 : ℤ) • 1 := (hS.1 W hW).2
  have hd : (W * W.transpose) i i = 9 := by
    rw [hWW]
    simp
  rw [hd]
  norm_num

theorem w129_row_offdiag {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) {W : Matrix (Fin 20) (Fin 20) ℤ}
    (hW : W ∈ S) {i j : Fin 20} (hij : i ≠ j) :
    (∑ k, w129_row W i k * w129_row W j k) = 0 := by
  rw [w129_row_inner i j]
  have hWW : W * W.transpose = (9 : ℤ) • 1 := (hS.1 W hW).2
  have hd : (W * W.transpose) i j = 0 := by
    rw [hWW]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero]
  rw [hd]
  norm_num

theorem w129_row_cross {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) {W W' : Matrix (Fin 20) (Fin 20) ℤ}
    (hW : W ∈ S) (hW' : W' ∈ S) (hne : W ≠ W') (i j : Fin 20) :
    (∑ k, w129_row W i k * w129_row W' j k) = 0 ∨
    (∑ k, w129_row W i k * w129_row W' j k) = 1 / 3 ∨
    (∑ k, w129_row W i k * w129_row W' j k) = -1 / 3 := by
  obtain ⟨m, U, hkm, hU, hprod⟩ := hS.2 W hW W' hW' hne
  have hm : m = 3 := by
    have h9 : m * m = 9 := hkm.symm
    rcases Nat.lt_or_ge m 3 with hlt | hge
    · have hlt2 : m * m < 9 := by nlinarith [hlt]
      omega
    · rcases Nat.lt_or_ge 3 m with hgt | heq
      · have hgt2 : 9 < m * m := by nlinarith [hgt]
        omega
      · exact le_antisymm heq hge
  subst hm
  have hval : (∑ k, w129_row W i k * w129_row W' j k) = (U i j : ℝ) / 3 := by
    rw [w129_row_inner i j, hprod]
    simp only [Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hval]
  rcases hU.1 i j with h | h | h
  · rw [h]
    right
    right
    norm_num
  · rw [h]
    left
    norm_num
  · rw [h]
    right
    left
    norm_num

theorem w129_eb_eb_ne {i j : Fin 20} (hij : i ≠ j) :
    (∑ k, w129_eb i k * w129_eb j k) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k = i
  · subst hki
    simp [w129_eb, hij]
  · simp [w129_eb, hki]

theorem w129_eb_eb {i : Fin 20} :
    (∑ k, w129_eb i k * w129_eb i k) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp [w129_eb]
  · intro k _ hki
    simp [w129_eb, hki]
  · simp

theorem w129_eb_row {W : Matrix (Fin 20) (Fin 20) ℤ} (i j : Fin 20) :
    (∑ k, w129_eb i k * w129_row W j k) = (W j i : ℝ) / 3 := by
  rw [Finset.sum_eq_single i]
  · simp [w129_eb, w129_row]
  · intro k _ hki
    simp [w129_eb, hki]
  · simp

theorem w129_phi_unit {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) (p : Fin 20 ⊕ (↥S × Fin 20)) :
    (∑ i, (w129_phi S p) i * (w129_phi S p) i) = 1 := by
  cases p with
  | inl i => exact w129_eb_eb
  | inr q =>
    obtain ⟨⟨W, hW⟩, j⟩ := q
    exact w129_row_self hS hW j

theorem w129_phi_offdiag {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S)
    {p q : Fin 20 ⊕ (↥S × Fin 20)} (hpq : p ≠ q) :
    (∑ k, (w129_phi S p) k * (w129_phi S q) k) = 0 ∨
    (∑ k, (w129_phi S p) k * (w129_phi S q) k) = 1 / 3 ∨
    (∑ k, (w129_phi S p) k * (w129_phi S q) k) = -1 / 3 := by
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      have hij : i ≠ j := fun h => hpq (by rw [h])
      simp only [w129_phi]
      left
      exact w129_eb_eb_ne hij
    | inr r =>
      obtain ⟨⟨W, hW⟩, j⟩ := r
      simp only [w129_phi]
      have hval : (∑ k, w129_eb i k * w129_row W j k) = (W j i : ℝ) / 3 :=
        w129_eb_row i j
      rw [hval]
      rcases (hS.1 W hW).1 j i with h | h | h
      · rw [h]
        right
        right
        norm_num
      · rw [h]
        left
        norm_num
      · rw [h]
        right
        left
        norm_num
  | inr r =>
    obtain ⟨⟨W, hW⟩, i⟩ := r
    cases q with
    | inl j =>
      simp only [w129_phi]
      have hval : (∑ k, w129_row W i k * w129_eb j k) = (W i j : ℝ) / 3 := by
        have hswap : (∑ k, w129_row W i k * w129_eb j k)
            = ∑ k, w129_eb j k * w129_row W i k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_comm]
        rw [hswap]
        exact w129_eb_row j i
      rw [hval]
      rcases (hS.1 W hW).1 i j with h | h | h
      · rw [h]
        right
        right
        norm_num
      · rw [h]
        left
        norm_num
      · rw [h]
        right
        left
        norm_num
    | inr r' =>
      obtain ⟨⟨W', hW'⟩, j⟩ := r'
      simp only [w129_phi]
      by_cases hWW : W = W'
      · subst hWW
        have hij : i ≠ j := by
          intro h
          exact hpq (by rw [h])
        left
        exact w129_row_offdiag hS hW' hij
      · exact w129_row_cross hS hW hW' hWW i j

theorem w129_phi_inj {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    Function.Injective (w129_phi S) := by
  intro p q hpq
  by_contra hne
  have h1 : (∑ k, (w129_phi S p) k * (w129_phi S p) k) = 1 := w129_phi_unit hS p
  have h2 : (∑ k, (w129_phi S p) k * (w129_phi S q) k) = 1 := by
    rw [← hpq]
    exact h1
  rcases w129_phi_offdiag hS hne with h | h | h <;> rw [h] at h2 <;> norm_num at h2

noncomputable def w129_emb (S : Finset (Matrix (Fin 20) (Fin 20) ℤ))
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    (Fin 20 ⊕ (↥S × Fin 20)) ↪ (Fin 20 → ℝ) :=
  ⟨w129_phi S, w129_phi_inj hS⟩

noncomputable def w129_X (S : Finset (Matrix (Fin 20) (Fin 20) ℤ))
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) : Finset (Fin 20 → ℝ) :=
  Finset.univ.map (w129_emb S hS)

theorem w129_X_card {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    (w129_X S hS).card = 20 * (S.card + 1) := by
  rw [w129_X, Finset.card_map, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

theorem w129_X_unit {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) {x : Fin 20 → ℝ} (hx : x ∈ w129_X S hS) :
    (∑ i, (x i) ^ 2) = 1 := by
  rw [w129_X, Finset.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  have h := w129_phi_unit hS p
  have h2 : (∑ i, ((w129_phi S p) i) ^ 2) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl (fun i _ => by rw [pow_two])
  exact h2

theorem w129_F_one :
    1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 1
      + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 1 = 704 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 20)]
  norm_num

theorem w129_F_zero :
    1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 0
      + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 0 = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 20)]
  norm_num

theorem w129_F_third :
    1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (1 / 3)
      + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 20)]
  norm_num

theorem w129_F_negthird :
    1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (-1 / 3)
      + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (-1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 20)]
  norm_num

theorem w129_sumF {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
      (1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (∑ i, x i * y i)
        + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (∑ i, x i * y i)))
      = ((w129_X S hS).card : ℝ) * 704 := by
  have hinner : ∀ p : Fin 20 ⊕ (↥S × Fin 20),
      (∑ q, (1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (∑ i, (w129_phi S p) i * (w129_phi S q) i)
        + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (∑ i, (w129_phi S p) i * (w129_phi S q) i))) = 704 := by
    intro p
    rw [Finset.sum_eq_single p]
    · have hu : (∑ i, (w129_phi S p) i * (w129_phi S p) i) = 1 := w129_phi_unit hS p
      rw [hu]
      exact w129_F_one
    · intro q _ hpq
      rcases w129_phi_offdiag hS hpq.symm with h | h | h
      · rw [h]
        exact w129_F_zero
      · rw [h]
        exact w129_F_third
      · rw [h]
        exact w129_F_negthird
    · simp
  have hcard : ((Finset.univ : Finset (Fin 20 ⊕ (↥S × Fin 20))).card : ℝ)
      = ((w129_X S hS).card : ℝ) := by
    rw [Finset.card_univ, w129_X_card hS]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast
    ring
  calc (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
        (1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (∑ i, x i * y i)
          + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (∑ i, x i * y i)))
      = ∑ p, ∑ q, (1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (∑ i, (w129_phi S p) i * (w129_phi S q) i)
          + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (∑ i, (w129_phi S p) i * (w129_phi S q) i)) := by
        simp only [w129_X, Finset.sum_map, w129_emb, Function.Embedding.coeFn_mk]
    _ = ∑ p, (704 : ℝ) := Finset.sum_congr rfl (fun p _ => hinner p)
    _ = ((Finset.univ : Finset (Fin 20 ⊕ (↥S × Fin 20))).card : ℝ) * 704 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((w129_X S hS).card : ℝ) * 704 := by rw [hcard]

theorem w129_sumF_expand {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
      (1 + (209 / 2 : ℝ) * Audit.A2606.gegen 20 2 (∑ i, x i * y i)
        + (1197 / 2 : ℝ) * Audit.A2606.gegen 20 4 (∑ i, x i * y i)))
    = ((w129_X S hS).card : ℝ) ^ 2
      + (209 / 2 : ℝ) * (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
          Audit.A2606.gegen 20 2 (∑ i, x i * y i))
      + (1197 / 2 : ℝ) * (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
          Audit.A2606.gegen 20 4 (∑ i, x i * y i)) := by
  have hone : (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS, (1 : ℝ))
      = ((w129_X S hS).card : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hone]

theorem w129_key {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    ((w129_X S hS).card : ℝ) ^ 2
      + (209 / 2 : ℝ) * (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
          Audit.A2606.gegen 20 2 (∑ i, x i * y i))
      + (1197 / 2 : ℝ) * (∑ x ∈ w129_X S hS, ∑ y ∈ w129_X S hS,
          Audit.A2606.gegen 20 4 (∑ i, x i * y i))
      = ((w129_X S hS).card : ℝ) * 704 := by
  rw [← w129_sumF_expand hS]
  exact w129_sumF hS

theorem w129_card_bound {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin 20) 9 S) :
    S.card ≤ 34 := by
  have hS2 := w71_s2 (n := 20) (by norm_num) (w129_X S hS)
    (fun x hx => w129_X_unit hS hx)
  have hS4 := w117_s4 (n := 20) (by norm_num) (w129_X S hS)
    (fun x hx => w129_X_unit hS hx)
  have hkey := w129_key hS
  have hNpos : (0 : ℝ) < ((w129_X S hS).card : ℝ) := by
    rw [w129_X_card hS]
    have hpos : 0 < 20 * (S.card + 1) := by positivity
    exact_mod_cast hpos
  have hle : ((w129_X S hS).card : ℝ) ^ 2 ≤ ((w129_X S hS).card : ℝ) * 704 := by
    linarith [hkey, hS2, hS4]
  have hle2 : ((w129_X S hS).card : ℝ) ≤ 704 := by
    by_contra hcon
    push_neg at hcon
    have hmul := mul_lt_mul_of_pos_left hcon hNpos
    rw [pow_two] at hle
    linarith
  rw [w129_X_card hS] at hle2
  have hle3 : 20 * (S.card + 1) ≤ 704 := by exact_mod_cast hle2
  omega

theorem w129_mut_of_mut9 {S : Finset (Matrix (Fin 20) (Fin 20) ℤ)}
    (hS : Audit.A2606.MutUnb9 20 S) : Audit.A2606.mutUnb (Fin 20) 9 S := by
  constructor
  · intro W hW
    refine ⟨(hS.1 W hW).1, ?_⟩
    have h9 : ((9 : ℕ) : ℤ) = 9 := by norm_num
    rw [h9]
    exact (hS.1 W hW).2
  · intro W₁ h1 W₂ h2 hne
    obtain ⟨U, hU, hprod⟩ := hS.2 W₁ h1 W₂ h2 hne
    refine ⟨3, U, by norm_num, ⟨hU.1, ?_⟩, ?_⟩
    · have h9 : ((9 : ℕ) : ℤ) = 9 := by norm_num
      rw [h9]
      exact hU.2
    · have h3 : ((3 : ℕ) : ℤ) = 3 := by norm_num
      rw [h3]
      exact hprod

theorem w129_upper20 : ¬ Audit.A2606.HasSet9 20 35 := by
  intro h
  obtain ⟨S, hcard, hmut⟩ := h
  have hb := w129_card_bound (w129_mut_of_mut9 hmut)
  omega

theorem prove_claim_23 : Audit.A2606.claim_23 := by
  exact ⟨w71_lower20, w129_upper20⟩

end Sub.S9318
