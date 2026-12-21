import Mathlib
import Audit.A2606

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9315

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

def w132_eb {n : ℕ} (i : Fin n) : Fin n → ℝ := fun k => if k = i then 1 else 0

noncomputable def w132_row {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ℝ :=
  fun k => (W i k : ℝ) / 3

noncomputable def w132_phi {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) ℤ)) :
    Fin n ⊕ (↥S × Fin n) → (Fin n → ℝ)
  | Sum.inl i => w132_eb i
  | Sum.inr ⟨⟨W, _⟩, j⟩ => w132_row W j

theorem w132_row_inner {n : ℕ} {W W' : Matrix (Fin n) (Fin n) ℤ} (i j : Fin n) :
    (∑ k, w132_row W i k * w132_row W' j k) = ((W * W'.transpose) i j : ℝ) / 9 := by
  have h1 : ∀ k : Fin n, w132_row W i k * w132_row W' j k
      = ((W i k : ℝ) * (W' j k : ℝ)) / 9 := by
    intro k
    simp only [w132_row]
    ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.sum_div]
  congr 1
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]

theorem w132_row_self {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : W ∈ S) (i : Fin n) :
    (∑ k, w132_row W i k * w132_row W i k) = 1 := by
  rw [w132_row_inner i i]
  have hWW : W * W.transpose = (9 : ℤ) • 1 := (hS.1 W hW).2
  have hd : (W * W.transpose) i i = 9 := by
    rw [hWW]
    simp
  rw [hd]
  norm_num

theorem w132_row_offdiag {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) {W : Matrix (Fin n) (Fin n) ℤ}
    (hW : W ∈ S) {i j : Fin n} (hij : i ≠ j) :
    (∑ k, w132_row W i k * w132_row W j k) = 0 := by
  rw [w132_row_inner i j]
  have hWW : W * W.transpose = (9 : ℤ) • 1 := (hS.1 W hW).2
  have hd : (W * W.transpose) i j = 0 := by
    rw [hWW]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero]
  rw [hd]
  norm_num

theorem w132_row_cross {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) {W W' : Matrix (Fin n) (Fin n) ℤ}
    (hW : W ∈ S) (hW' : W' ∈ S) (hne : W ≠ W') (i j : Fin n) :
    (∑ k, w132_row W i k * w132_row W' j k) = 0 ∨
    (∑ k, w132_row W i k * w132_row W' j k) = 1 / 3 ∨
    (∑ k, w132_row W i k * w132_row W' j k) = -1 / 3 := by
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
  have hval : (∑ k, w132_row W i k * w132_row W' j k) = (U i j : ℝ) / 3 := by
    rw [w132_row_inner i j, hprod]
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

theorem w132_eb_eb_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (∑ k, w132_eb i k * w132_eb j k) = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases hki : k = i
  · subst hki
    simp [w132_eb, hij]
  · simp [w132_eb, hki]

theorem w132_eb_eb {n : ℕ} {i : Fin n} :
    (∑ k, w132_eb i k * w132_eb i k) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp [w132_eb]
  · intro k _ hki
    simp [w132_eb, hki]
  · simp

theorem w132_eb_row {n : ℕ} {W : Matrix (Fin n) (Fin n) ℤ} (i j : Fin n) :
    (∑ k, w132_eb i k * w132_row W j k) = (W j i : ℝ) / 3 := by
  rw [Finset.sum_eq_single i]
  · simp [w132_eb, w132_row]
  · intro k _ hki
    simp [w132_eb, hki]
  · simp

theorem w132_phi_unit {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) (p : Fin n ⊕ (↥S × Fin n)) :
    (∑ i, (w132_phi S p) i * (w132_phi S p) i) = 1 := by
  cases p with
  | inl i => exact w132_eb_eb
  | inr q =>
    obtain ⟨⟨W, hW⟩, j⟩ := q
    exact w132_row_self hS hW j

theorem w132_phi_offdiag {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S)
    {p q : Fin n ⊕ (↥S × Fin n)} (hpq : p ≠ q) :
    (∑ k, (w132_phi S p) k * (w132_phi S q) k) = 0 ∨
    (∑ k, (w132_phi S p) k * (w132_phi S q) k) = 1 / 3 ∨
    (∑ k, (w132_phi S p) k * (w132_phi S q) k) = -1 / 3 := by
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      have hij : i ≠ j := fun h => hpq (by rw [h])
      simp only [w132_phi]
      left
      exact w132_eb_eb_ne hij
    | inr r =>
      obtain ⟨⟨W, hW⟩, j⟩ := r
      simp only [w132_phi]
      have hval : (∑ k, w132_eb i k * w132_row W j k) = (W j i : ℝ) / 3 :=
        w132_eb_row i j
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
      simp only [w132_phi]
      have hval : (∑ k, w132_row W i k * w132_eb j k) = (W i j : ℝ) / 3 := by
        have hswap : (∑ k, w132_row W i k * w132_eb j k)
            = ∑ k, w132_eb j k * w132_row W i k := by
          apply Finset.sum_congr rfl
          intro k _
          rw [mul_comm]
        rw [hswap]
        exact w132_eb_row j i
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
      simp only [w132_phi]
      by_cases hWW : W = W'
      · subst hWW
        have hij : i ≠ j := by
          intro h
          exact hpq (by rw [h])
        left
        exact w132_row_offdiag hS hW' hij
      · exact w132_row_cross hS hW hW' hWW i j

theorem w132_phi_inj {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    Function.Injective (w132_phi S) := by
  intro p q hpq
  by_contra hne
  have h1 : (∑ k, (w132_phi S p) k * (w132_phi S p) k) = 1 := w132_phi_unit hS p
  have h2 : (∑ k, (w132_phi S p) k * (w132_phi S q) k) = 1 := by
    rw [← hpq]
    exact h1
  rcases w132_phi_offdiag hS hne with h | h | h <;> rw [h] at h2 <;> norm_num at h2

noncomputable def w132_emb {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    (Fin n ⊕ (↥S × Fin n)) ↪ (Fin n → ℝ) :=
  ⟨w132_phi S, w132_phi_inj hS⟩

noncomputable def w132_X {n : ℕ} (S : Finset (Matrix (Fin n) (Fin n) ℤ))
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) : Finset (Fin n → ℝ) :=
  Finset.univ.map (w132_emb S hS)

theorem w132_X_card {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    (w132_X S hS).card = n * (S.card + 1) := by
  rw [w132_X, Finset.card_map, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  ring

theorem w132_X_unit {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) {x : Fin n → ℝ} (hx : x ∈ w132_X S hS) :
    (∑ i, (x i) ^ 2) = 1 := by
  rw [w132_X, Finset.mem_map] at hx
  obtain ⟨p, _, rfl⟩ := hx
  have h := w132_phi_unit hS p
  have h2 : (∑ i, ((w132_phi S p) i) ^ 2) = 1 := by
    rw [← h]
    exact Finset.sum_congr rfl (fun i _ => by rw [pow_two])
  exact h2

theorem w132_sumF {n : ℕ} {f2 f4 F1 : ℝ}
    (hF1 : 1 + f2 * Audit.A2606.gegen n 2 1 + f4 * Audit.A2606.gegen n 4 1 = F1)
    (hF0 : 1 + f2 * Audit.A2606.gegen n 2 0 + f4 * Audit.A2606.gegen n 4 0 = 0)
    (hFthird : 1 + f2 * Audit.A2606.gegen n 2 (1 / 3)
      + f4 * Audit.A2606.gegen n 4 (1 / 3) = 0)
    (hFnegthird : 1 + f2 * Audit.A2606.gegen n 2 (-1 / 3)
      + f4 * Audit.A2606.gegen n 4 (-1 / 3) = 0)
    {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
      (1 + f2 * Audit.A2606.gegen n 2 (∑ i, x i * y i)
        + f4 * Audit.A2606.gegen n 4 (∑ i, x i * y i)))
      = ((w132_X S hS).card : ℝ) * F1 := by
  have hinner : ∀ p : Fin n ⊕ (↥S × Fin n),
      (∑ q, (1 + f2 * Audit.A2606.gegen n 2 (∑ i, (w132_phi S p) i * (w132_phi S q) i)
        + f4 * Audit.A2606.gegen n 4 (∑ i, (w132_phi S p) i * (w132_phi S q) i))) = F1 := by
    intro p
    rw [Finset.sum_eq_single p]
    · have hu : (∑ i, (w132_phi S p) i * (w132_phi S p) i) = 1 := w132_phi_unit hS p
      rw [hu]
      exact hF1
    · intro q _ hpq
      rcases w132_phi_offdiag hS hpq.symm with h | h | h
      · rw [h]
        exact hF0
      · rw [h]
        exact hFthird
      · rw [h]
        exact hFnegthird
    · simp
  have hcard : ((Finset.univ : Finset (Fin n ⊕ (↥S × Fin n))).card : ℝ)
      = ((w132_X S hS).card : ℝ) := by
    rw [Finset.card_univ, w132_X_card hS]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    push_cast
    ring
  calc (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
        (1 + f2 * Audit.A2606.gegen n 2 (∑ i, x i * y i)
          + f4 * Audit.A2606.gegen n 4 (∑ i, x i * y i)))
      = ∑ p, ∑ q, (1 + f2 * Audit.A2606.gegen n 2 (∑ i, (w132_phi S p) i * (w132_phi S q) i)
          + f4 * Audit.A2606.gegen n 4 (∑ i, (w132_phi S p) i * (w132_phi S q) i)) := by
        simp only [w132_X, Finset.sum_map, w132_emb, Function.Embedding.coeFn_mk]
    _ = ∑ p, F1 := Finset.sum_congr rfl (fun p _ => hinner p)
    _ = ((Finset.univ : Finset (Fin n ⊕ (↥S × Fin n))).card : ℝ) * F1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((w132_X S hS).card : ℝ) * F1 := by rw [hcard]

theorem w132_sumF_expand {n : ℕ} {f2 f4 : ℝ}
    {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
      (1 + f2 * Audit.A2606.gegen n 2 (∑ i, x i * y i)
        + f4 * Audit.A2606.gegen n 4 (∑ i, x i * y i)))
    = ((w132_X S hS).card : ℝ) ^ 2
      + f2 * (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
          Audit.A2606.gegen n 2 (∑ i, x i * y i))
      + f4 * (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
          Audit.A2606.gegen n 4 (∑ i, x i * y i)) := by
  have hone : (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS, (1 : ℝ))
      = ((w132_X S hS).card : ℝ) ^ 2 := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hone]

theorem w132_key {n : ℕ} {f2 f4 F1 : ℝ}
    (hF1 : 1 + f2 * Audit.A2606.gegen n 2 1 + f4 * Audit.A2606.gegen n 4 1 = F1)
    (hF0 : 1 + f2 * Audit.A2606.gegen n 2 0 + f4 * Audit.A2606.gegen n 4 0 = 0)
    (hFthird : 1 + f2 * Audit.A2606.gegen n 2 (1 / 3)
      + f4 * Audit.A2606.gegen n 4 (1 / 3) = 0)
    (hFnegthird : 1 + f2 * Audit.A2606.gegen n 2 (-1 / 3)
      + f4 * Audit.A2606.gegen n 4 (-1 / 3) = 0)
    {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    ((w132_X S hS).card : ℝ) ^ 2
      + f2 * (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
          Audit.A2606.gegen n 2 (∑ i, x i * y i))
      + f4 * (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
          Audit.A2606.gegen n 4 (∑ i, x i * y i))
      = ((w132_X S hS).card : ℝ) * F1 := by
  rw [← w132_sumF_expand hS]
  exact w132_sumF hF1 hF0 hFthird hFnegthird hS

theorem w132_card_bound {n : ℕ} (hn : 2 ≤ n) {f2 f4 F1 : ℝ}
    (hf2 : 0 ≤ f2) (hf4 : 0 ≤ f4)
    (hF1 : 1 + f2 * Audit.A2606.gegen n 2 1 + f4 * Audit.A2606.gegen n 4 1 = F1)
    (hF0 : 1 + f2 * Audit.A2606.gegen n 2 0 + f4 * Audit.A2606.gegen n 4 0 = 0)
    (hFthird : 1 + f2 * Audit.A2606.gegen n 2 (1 / 3)
      + f4 * Audit.A2606.gegen n 4 (1 / 3) = 0)
    (hFnegthird : 1 + f2 * Audit.A2606.gegen n 2 (-1 / 3)
      + f4 * Audit.A2606.gegen n 4 (-1 / 3) = 0)
    {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.mutUnb (Fin n) 9 S) :
    ((w132_X S hS).card : ℝ) ≤ F1 := by
  have hS2 := w71_s2 (n := n) hn (w132_X S hS)
    (fun x hx => w132_X_unit hS hx)
  have hS4 := w117_s4 (n := n) hn (w132_X S hS)
    (fun x hx => w132_X_unit hS hx)
  have hkey := w132_key hF1 hF0 hFthird hFnegthird hS
  have hNpos : (0 : ℝ) < ((w132_X S hS).card : ℝ) := by
    rw [w132_X_card hS]
    have hpos : 0 < n * (S.card + 1) := by positivity
    exact_mod_cast hpos
  have hle : ((w132_X S hS).card : ℝ) ^ 2 ≤ ((w132_X S hS).card : ℝ) * F1 := by
    have hm2 : 0 ≤ f2 * (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
        Audit.A2606.gegen n 2 (∑ i, x i * y i)) := mul_nonneg hf2 hS2
    have hm4 : 0 ≤ f4 * (∑ x ∈ w132_X S hS, ∑ y ∈ w132_X S hS,
        Audit.A2606.gegen n 4 (∑ i, x i * y i)) := mul_nonneg hf4 hS4
    linarith [hkey, hm2, hm4]
  by_contra hcon
  push_neg at hcon
  have hmul := mul_lt_mul_of_pos_left hcon hNpos
  rw [pow_two] at hle
  linarith

theorem w132_mut_of_mut9 {n : ℕ} {S : Finset (Matrix (Fin n) (Fin n) ℤ)}
    (hS : Audit.A2606.MutUnb9 n S) : Audit.A2606.mutUnb (Fin n) 9 S := by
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

theorem w132_F16_one :
    1 + (51 : ℝ) * Audit.A2606.gegen 16 2 1
      + (204 : ℝ) * Audit.A2606.gegen 16 4 1 = 256 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 16)]
  norm_num

theorem w132_F16_zero :
    1 + (51 : ℝ) * Audit.A2606.gegen 16 2 0
      + (204 : ℝ) * Audit.A2606.gegen 16 4 0 = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 16)]
  norm_num

theorem w132_F16_third :
    1 + (51 : ℝ) * Audit.A2606.gegen 16 2 (1 / 3)
      + (204 : ℝ) * Audit.A2606.gegen 16 4 (1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 16)]
  norm_num

theorem w132_F16_negthird :
    1 + (51 : ℝ) * Audit.A2606.gegen 16 2 (-1 / 3)
      + (204 : ℝ) * Audit.A2606.gegen 16 4 (-1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 16)]
  norm_num

theorem w132_F17_one :
    1 + (418 / 7 : ℝ) * Audit.A2606.gegen 17 2 1
      + (1836 / 7 : ℝ) * Audit.A2606.gegen 17 4 1 = 323 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 17)]
  norm_num

theorem w132_F17_zero :
    1 + (418 / 7 : ℝ) * Audit.A2606.gegen 17 2 0
      + (1836 / 7 : ℝ) * Audit.A2606.gegen 17 4 0 = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 17)]
  norm_num

theorem w132_F17_third :
    1 + (418 / 7 : ℝ) * Audit.A2606.gegen 17 2 (1 / 3)
      + (1836 / 7 : ℝ) * Audit.A2606.gegen 17 4 (1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 17)]
  norm_num

theorem w132_F17_negthird :
    1 + (418 / 7 : ℝ) * Audit.A2606.gegen 17 2 (-1 / 3)
      + (1836 / 7 : ℝ) * Audit.A2606.gegen 17 4 (-1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 17)]
  norm_num

theorem w132_F18_one :
    1 + (5440 / 77 : ℝ) * Audit.A2606.gegen 18 2 1
      + (26163 / 77 : ℝ) * Audit.A2606.gegen 18 4 1 = 2880 / 7 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 18)]
  norm_num

theorem w132_F18_zero :
    1 + (5440 / 77 : ℝ) * Audit.A2606.gegen 18 2 0
      + (26163 / 77 : ℝ) * Audit.A2606.gegen 18 4 0 = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 18)]
  norm_num

theorem w132_F18_third :
    1 + (5440 / 77 : ℝ) * Audit.A2606.gegen 18 2 (1 / 3)
      + (26163 / 77 : ℝ) * Audit.A2606.gegen 18 4 (1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 18)]
  norm_num

theorem w132_F18_negthird :
    1 + (5440 / 77 : ℝ) * Audit.A2606.gegen 18 2 (-1 / 3)
      + (26163 / 77 : ℝ) * Audit.A2606.gegen 18 4 (-1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 18)]
  norm_num

theorem w132_F19_one :
    1 + (1953 / 23 : ℝ) * Audit.A2606.gegen 19 2 1
      + (10260 / 23 : ℝ) * Audit.A2606.gegen 19 4 1 = 532 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 19)]
  norm_num

theorem w132_F19_zero :
    1 + (1953 / 23 : ℝ) * Audit.A2606.gegen 19 2 0
      + (10260 / 23 : ℝ) * Audit.A2606.gegen 19 4 0 = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 19)]
  norm_num

theorem w132_F19_third :
    1 + (1953 / 23 : ℝ) * Audit.A2606.gegen 19 2 (1 / 3)
      + (10260 / 23 : ℝ) * Audit.A2606.gegen 19 4 (1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 19)]
  norm_num

theorem w132_F19_negthird :
    1 + (1953 / 23 : ℝ) * Audit.A2606.gegen 19 2 (-1 / 3)
      + (10260 / 23 : ℝ) * Audit.A2606.gegen 19 4 (-1 / 3) = 0 := by
  rw [w117_gegen_two, w117_gegen_four (by norm_num : 2 ≤ 19)]
  norm_num

theorem w132_upper16 : ¬ Audit.A2606.HasSet9 16 16 := by
  intro h
  obtain ⟨S, hcard, hmut⟩ := h
  have hmut' := w132_mut_of_mut9 hmut
  have hb := w132_card_bound (n := 16) (by norm_num) (by norm_num) (by norm_num)
    w132_F16_one w132_F16_zero w132_F16_third w132_F16_negthird hmut'
  rw [w132_X_card hmut'] at hb
  push_cast at hb
  have hle : S.card + 1 ≤ 16 := by
    by_contra hc
    push_neg at hc
    have h17 : (17 : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast (by omega : 17 ≤ S.card + 1)
    linarith
  omega

theorem w132_upper17 : ¬ Audit.A2606.HasSet9 17 19 := by
  intro h
  obtain ⟨S, hcard, hmut⟩ := h
  have hmut' := w132_mut_of_mut9 hmut
  have hb := w132_card_bound (n := 17) (by norm_num) (by norm_num) (by norm_num)
    w132_F17_one w132_F17_zero w132_F17_third w132_F17_negthird hmut'
  rw [w132_X_card hmut'] at hb
  push_cast at hb
  have hle : S.card + 1 ≤ 19 := by
    by_contra hc
    push_neg at hc
    have h20 : (20 : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast (by omega : 20 ≤ S.card + 1)
    linarith
  omega

theorem w132_upper18 : ¬ Audit.A2606.HasSet9 18 22 := by
  intro h
  obtain ⟨S, hcard, hmut⟩ := h
  have hmut' := w132_mut_of_mut9 hmut
  have hb := w132_card_bound (n := 18) (by norm_num) (by norm_num) (by norm_num)
    w132_F18_one w132_F18_zero w132_F18_third w132_F18_negthird hmut'
  rw [w132_X_card hmut'] at hb
  push_cast at hb
  have hle : S.card + 1 ≤ 22 := by
    by_contra hc
    push_neg at hc
    have h23 : (23 : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast (by omega : 23 ≤ S.card + 1)
    linarith
  omega

theorem w132_upper19 : ¬ Audit.A2606.HasSet9 19 28 := by
  intro h
  obtain ⟨S, hcard, hmut⟩ := h
  have hmut' := w132_mut_of_mut9 hmut
  have hb := w132_card_bound (n := 19) (by norm_num) (by norm_num) (by norm_num)
    w132_F19_one w132_F19_zero w132_F19_third w132_F19_negthird hmut'
  rw [w132_X_card hmut'] at hb
  push_cast at hb
  have hle : S.card + 1 ≤ 28 := by
    by_contra hc
    push_neg at hc
    have h29 : (29 : ℝ) ≤ (S.card : ℝ) + 1 := by exact_mod_cast (by omega : 29 ≤ S.card + 1)
    linarith
  omega

def w136_c00 : Fin 16 → ℕ := fun i => (if i = 0 then 41189959 else (if i = 1 then 9572144 else (if i = 2 then 14352187 else (if i = 3 then 27963144 else (if i = 4 then 360598 else (if i = 5 then 18620 else (if i = 6 then 26506926 else (if i = 7 then 3195088 else (if i = 8 then 44926 else (if i = 9 then 21524454 else (if i = 10 then 23829570 else (if i = 11 then 27070692 else (if i = 12 then 36111771 else (if i = 13 then 22138272 else (if i = 14 then 123844 else (if i = 15 then 535489 else 0))))))))))))))))
def w136_m00 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c00 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c01 : Fin 16 → ℕ := fun i => (if i = 0 then 2005101 else (if i = 1 then 1980075 else (if i = 2 then 1981987 else (if i = 3 then 1825186 else (if i = 4 then 6955692 else (if i = 5 then 7580315 else (if i = 6 then 9429405 else (if i = 7 then 19725062 else (if i = 8 then 19787437 else (if i = 9 then 24564968 else (if i = 10 then 20259783 else (if i = 11 then 26615972 else (if i = 12 then 15715882 else (if i = 13 then 24337108 else (if i = 14 then 18024096 else (if i = 15 then 14618913 else 0))))))))))))))))
def w136_m01 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c01 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c02 : Fin 16 → ℕ := fun i => (if i = 0 then 790402 else (if i = 1 then 970830 else (if i = 2 then 985208 else (if i = 3 then 851103 else (if i = 4 then 2608767 else (if i = 5 then 3049812 else (if i = 6 then 7623932 else (if i = 7 then 16665020 else (if i = 8 then 25060428 else (if i = 9 then 20824657 else (if i = 10 then 22331773 else (if i = 11 then 22335278 else (if i = 12 then 19627434 else (if i = 13 then 25520655 else (if i = 14 then 27110978 else (if i = 15 then 24085480 else 0))))))))))))))))
def w136_m02 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c02 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c03 : Fin 16 → ℕ := fun i => (if i = 0 then 5066326 else (if i = 1 then 6759784 else (if i = 2 then 5368877 else (if i = 3 then 5351826 else (if i = 4 then 5343842 else (if i = 5 then 6058131 else (if i = 6 then 5893697 else (if i = 7 then 16634460 else (if i = 8 then 18306901 else (if i = 9 then 23505987 else (if i = 10 then 17080662 else (if i = 11 then 24120200 else (if i = 12 then 16361295 else (if i = 13 then 16243755 else (if i = 14 then 17952176 else (if i = 15 then 18012319 else 0))))))))))))))))
def w136_m03 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c03 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c04 : Fin 16 → ℕ := fun i => (if i = 0 then 6458338 else (if i = 1 then 6521208 else (if i = 2 then 8132971 else (if i = 3 then 8110091 else (if i = 4 then 1057155 else (if i = 5 then 2826118 else (if i = 6 then 5962034 else (if i = 7 then 21612837 else (if i = 8 then 15077019 else (if i = 9 then 14986968 else (if i = 10 then 15603022 else (if i = 11 then 15783351 else (if i = 12 then 15772802 else (if i = 13 then 22505055 else (if i = 14 then 25806872 else (if i = 15 then 27482113 else 0))))))))))))))))
def w136_m04 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c04 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c05 : Fin 16 → ℕ := fun i => (if i = 0 then 1916678 else (if i = 1 then 6893688 else (if i = 2 then 2259153 else (if i = 3 then 2402246 else (if i = 4 then 2727412 else (if i = 5 then 2731421 else (if i = 6 then 2791375 else (if i = 7 then 19736353 else (if i = 8 then 26048737 else (if i = 9 then 20243370 else (if i = 10 then 25172625 else (if i = 11 then 19510271 else (if i = 12 then 19332774 else (if i = 13 then 24310997 else (if i = 14 then 24290220 else (if i = 15 then 17877048 else 0))))))))))))))))
def w136_m05 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c05 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c06 : Fin 16 → ℕ := fun i => (if i = 0 then 6482190 else (if i = 1 then 6535604 else (if i = 2 then 8070191 else (if i = 3 then 8055705 else (if i = 4 then 883846 else (if i = 5 then 2219172 else (if i = 6 then 5460312 else (if i = 7 then 15066470 else (if i = 8 then 15246799 else (if i = 9 then 15248216 else (if i = 10 then 22145860 else (if i = 11 then 15567608 else (if i = 12 then 15601605 else (if i = 13 then 22513492 else (if i = 14 then 25746195 else (if i = 15 then 27498702 else 0))))))))))))))))
def w136_m06 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c06 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c07 : Fin 16 → ℕ := fun i => (if i = 0 then 5126523 else (if i = 1 then 8354559 else (if i = 2 then 5525588 else (if i = 3 then 5364805 else (if i = 4 then 5877060 else (if i = 5 then 5880394 else (if i = 6 then 5901357 else (if i = 7 then 16613443 else (if i = 8 then 18484638 else (if i = 9 then 28285696 else (if i = 10 then 17072705 else (if i = 11 then 19543254 else (if i = 12 then 16183612 else (if i = 13 then 16417598 else (if i = 14 then 17778333 else (if i = 15 then 17834636 else 0))))))))))))))))
def w136_m07 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c07 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c08 : Fin 16 → ℕ := fun i => (if i = 0 then 6806681 else (if i = 1 then 8142831 else (if i = 2 then 7089564 else (if i = 3 then 8858128 else (if i = 4 then 8684990 else (if i = 5 then 7622749 else (if i = 6 then 9103759 else (if i = 7 then 24665722 else (if i = 8 then 15261273 else (if i = 9 then 18800186 else (if i = 10 then 15923988 else (if i = 11 then 20851578 else (if i = 12 then 14501400 else (if i = 13 then 14445793 else (if i = 14 then 14462220 else (if i = 15 then 14458853 else 0))))))))))))))))
def w136_m08 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c08 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c09 : Fin 16 → ℕ := fun i => (if i = 0 then 6627078 else (if i = 1 then 8127628 else (if i = 2 then 7268024 else (if i = 3 then 8569350 else (if i = 4 then 7796139 else (if i = 5 then 9391313 else (if i = 6 then 9213663 else (if i = 7 then 19880199 else (if i = 8 then 15271096 else (if i = 9 then 17203545 else (if i = 10 then 15869605 else (if i = 11 then 27181502 else (if i = 12 then 14498033 else (if i = 13 then 14514460 else (if i = 14 then 14523059 else (if i = 15 then 14437194 else 0))))))))))))))))
def w136_m09 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c09 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c10 : Fin 16 → ℕ := fun i => (if i = 0 then 1925067 else (if i = 1 then 8229062 else (if i = 2 then 2254850 else (if i = 3 then 2194866 else (if i = 4 then 2202583 else (if i = 5 then 2935221 else (if i = 6 then 2783658 else (if i = 7 then 19796982 else (if i = 8 then 27643944 else (if i = 9 then 20221921 else (if i = 10 then 25345982 else (if i = 11 then 19527580 else (if i = 12 then 19353551 else (if i = 13 then 24133500 else (if i = 14 then 24116191 else (if i = 15 then 16377932 else 0))))))))))))))))
def w136_m10 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c10 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c11 : Fin 16 → ℕ := fun i => (if i = 0 then 5038144 else (if i = 1 then 5208158 else (if i = 2 then 5091104 else (if i = 3 then 5262280 else (if i = 4 then 5770827 else (if i = 5 then 8801289 else (if i = 6 then 6332017 else (if i = 7 then 24924582 else (if i = 8 then 16497222 else (if i = 9 then 18126621 else (if i = 10 then 17046834 else (if i = 11 then 18620592 else (if i = 12 then 18643493 else (if i = 13 then 20759333 else (if i = 14 then 16166713 else (if i = 15 then 17623417 else 0))))))))))))))))
def w136_m11 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c11 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c12 : Fin 16 → ℕ := fun i => (if i = 0 then 1995209 else (if i = 1 then 1823382 else (if i = 2 then 1800160 else (if i = 3 then 1810298 else (if i = 4 then 6963589 else (if i = 5 then 7520178 else (if i = 6 then 9255556 else (if i = 7 then 22873650 else (if i = 8 then 24510897 else (if i = 9 then 15183399 else (if i = 10 then 20313854 else (if i = 11 then 25037314 else (if i = 12 then 25099689 else (if i = 13 then 19553511 else (if i = 14 then 16433209 else (if i = 15 then 14639870 else 0))))))))))))))))
def w136_m12 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c12 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c13 : Fin 16 → ℕ := fun i => (if i = 0 then 811932 else (if i = 1 then 867695 else (if i = 2 then 1024469 else (if i = 3 then 1045909 else (if i = 4 then 2545744 else (if i = 5 then 8876628 else (if i = 6 then 3064055 else (if i = 7 then 24525059 else (if i = 8 then 18967770 else (if i = 9 then 20744955 else (if i = 10 then 20736494 else (if i = 11 then 22422258 else (if i = 12 then 19446871 else (if i = 13 then 25524160 else (if i = 14 then 27119439 else (if i = 15 then 24084297 else 0))))))))))))))))
def w136_m13 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c13 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)

def w136_c14 : Fin 16 → ℕ := fun i => (if i = 0 then 5028294 else (if i = 1 then 5210040 else (if i = 2 then 5092500 else (if i = 3 then 5272202 else (if i = 4 then 5747848 else (if i = 5 then 7204552 else (if i = 6 then 6329970 else (if i = 7 then 16520123 else (if i = 8 then 18109066 else (if i = 9 then 18093881 else (if i = 10 then 20431610 else (if i = 11 then 17031649 else (if i = 12 then 18653254 else (if i = 13 then 25544952 else (if i = 14 then 16346412 else (if i = 15 then 17685576 else 0))))))))))))))))
def w136_m14 : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j =>
  let d := (w136_c14 i / 3 ^ (15 - j.val)) % 3
  if d = 2 then -1 else (d : ℤ)


theorem w136_entries_of {M : Matrix (Fin 16) (Fin 16) ℤ}
    (h : (∑ i, ∑ j, if M i j = -1 ∨ M i j = 0 ∨ M i j = 1 then (0 : ℕ) else 1) = 0) :
    ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := by
  intro i j
  have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin 16)),
      0 ≤ ∑ j, if M x j = -1 ∨ M x j = 0 ∨ M x j = 1 then (0 : ℕ) else 1 :=
    fun x _ => Finset.sum_nonneg (fun y _ => Nat.zero_le _)
  have houter := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
  have hinner := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Nat.zero_le _)).mp houter j
    (Finset.mem_univ j)
  by_cases hc : M i j = -1 ∨ M i j = 0 ∨ M i j = 1
  · exact hc
  · simp [hc] at hinner

theorem w136_isw00 : Audit.A2606.IsW9 16 w136_m00 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT00 : w136_m00.transpose * w136_m00 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw01 : Audit.A2606.IsW9 16 w136_m01 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT01 : w136_m01.transpose * w136_m01 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw02 : Audit.A2606.IsW9 16 w136_m02 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT02 : w136_m02.transpose * w136_m02 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw03 : Audit.A2606.IsW9 16 w136_m03 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT03 : w136_m03.transpose * w136_m03 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw04 : Audit.A2606.IsW9 16 w136_m04 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT04 : w136_m04.transpose * w136_m04 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw05 : Audit.A2606.IsW9 16 w136_m05 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT05 : w136_m05.transpose * w136_m05 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw06 : Audit.A2606.IsW9 16 w136_m06 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT06 : w136_m06.transpose * w136_m06 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw07 : Audit.A2606.IsW9 16 w136_m07 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT07 : w136_m07.transpose * w136_m07 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw08 : Audit.A2606.IsW9 16 w136_m08 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT08 : w136_m08.transpose * w136_m08 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw09 : Audit.A2606.IsW9 16 w136_m09 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT09 : w136_m09.transpose * w136_m09 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw10 : Audit.A2606.IsW9 16 w136_m10 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT10 : w136_m10.transpose * w136_m10 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw11 : Audit.A2606.IsW9 16 w136_m11 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT11 : w136_m11.transpose * w136_m11 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw12 : Audit.A2606.IsW9 16 w136_m12 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT12 : w136_m12.transpose * w136_m12 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw13 : Audit.A2606.IsW9 16 w136_m13 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT13 : w136_m13.transpose * w136_m13 = (9 : ℤ) • 1 := by decide +kernel

theorem w136_isw14 : Audit.A2606.IsW9 16 w136_m14 := ⟨w136_entries_of (by decide +kernel), by decide +kernel⟩

theorem w136_iswT14 : w136_m14.transpose * w136_m14 = (9 : ℤ) • 1 := by decide +kernel


theorem w136_unb_of {A B : Matrix (Fin 16) (Fin 16) ℤ} (hA : Audit.A2606.IsW9 16 A)
    (hBt : B.transpose * B = (9 : ℤ) • 1)
    (hP : ∀ i j, (A * B.transpose) i j = -3 ∨ (A * B.transpose) i j = 0 ∨ (A * B.transpose) i j = 3) :
    Audit.A2606.Unb9 16 A B := by
  refine ⟨Matrix.of fun i j => (A * B.transpose) i j / 3, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rcases hP i j with h | h | h <;> simp only [Matrix.of_apply, h] <;> decide
  · have hPP : (A * B.transpose) * (A * B.transpose).transpose = (81 : ℤ) • 1 := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc A, Matrix.mul_assoc A, hBt, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, hA.2, smul_smul]
      norm_num
    ext i j
    have h9 : ((A * B.transpose) * (A * B.transpose).transpose) i j
        = 9 * ((Matrix.of fun i j => (A * B.transpose) i j / 3)
          * (Matrix.of fun i j => (A * B.transpose) i j / 3).transpose) i j := by
      conv_lhs => rw [Matrix.mul_apply]
      conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro k _
      rcases hP i k with h1 | h1 | h1 <;> rcases hP j k with h2 | h2 | h2 <;>
        simp_rw [h1, h2] <;> norm_num
    rw [hPP] at h9
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h9 ⊢
    by_cases hij : i = j <;> simp [hij] at h9 ⊢ <;> omega
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rcases hP i j with h | h | h <;> rw [h] <;> norm_num


theorem w136_unb_symm {A B : Matrix (Fin 16) (Fin 16) ℤ} (hA : Audit.A2606.IsW9 16 A)
    (hB : Audit.A2606.IsW9 16 B) (hAt : A.transpose * A = (9 : ℤ) • 1)
    (hP : ∀ i j, (A * B.transpose) i j = -3 ∨ (A * B.transpose) i j = 0 ∨ (A * B.transpose) i j = 3) :
    Audit.A2606.Unb9 16 B A := by
  apply w136_unb_of hB hAt
  intro i j
  have e : (B * A.transpose) i j = (A * B.transpose) j i := by
    have htr : B * A.transpose = (A * B.transpose).transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr, Matrix.transpose_apply]
  rw [e]
  exact hP j i

theorem w136_hp0001 : ∀ i j, (w136_m00 * w136_m01.transpose) i j = -3 ∨ (w136_m00 * w136_m01.transpose) i j = 0 ∨ (w136_m00 * w136_m01.transpose) i j = 3 := by decide +kernel

theorem w136_u0001 : Audit.A2606.Unb9 16 w136_m00 w136_m01 := w136_unb_of w136_isw00 w136_iswT01 w136_hp0001

theorem w136_u0100 : Audit.A2606.Unb9 16 w136_m01 w136_m00 := w136_unb_symm w136_isw00 w136_isw01 w136_iswT00 w136_hp0001

theorem w136_hp0002 : ∀ i j, (w136_m00 * w136_m02.transpose) i j = -3 ∨ (w136_m00 * w136_m02.transpose) i j = 0 ∨ (w136_m00 * w136_m02.transpose) i j = 3 := by decide +kernel

theorem w136_u0002 : Audit.A2606.Unb9 16 w136_m00 w136_m02 := w136_unb_of w136_isw00 w136_iswT02 w136_hp0002

theorem w136_u0200 : Audit.A2606.Unb9 16 w136_m02 w136_m00 := w136_unb_symm w136_isw00 w136_isw02 w136_iswT00 w136_hp0002

theorem w136_hp0003 : ∀ i j, (w136_m00 * w136_m03.transpose) i j = -3 ∨ (w136_m00 * w136_m03.transpose) i j = 0 ∨ (w136_m00 * w136_m03.transpose) i j = 3 := by decide +kernel

theorem w136_u0003 : Audit.A2606.Unb9 16 w136_m00 w136_m03 := w136_unb_of w136_isw00 w136_iswT03 w136_hp0003

theorem w136_u0300 : Audit.A2606.Unb9 16 w136_m03 w136_m00 := w136_unb_symm w136_isw00 w136_isw03 w136_iswT00 w136_hp0003

theorem w136_hp0004 : ∀ i j, (w136_m00 * w136_m04.transpose) i j = -3 ∨ (w136_m00 * w136_m04.transpose) i j = 0 ∨ (w136_m00 * w136_m04.transpose) i j = 3 := by decide +kernel

theorem w136_u0004 : Audit.A2606.Unb9 16 w136_m00 w136_m04 := w136_unb_of w136_isw00 w136_iswT04 w136_hp0004

theorem w136_u0400 : Audit.A2606.Unb9 16 w136_m04 w136_m00 := w136_unb_symm w136_isw00 w136_isw04 w136_iswT00 w136_hp0004

theorem w136_hp0005 : ∀ i j, (w136_m00 * w136_m05.transpose) i j = -3 ∨ (w136_m00 * w136_m05.transpose) i j = 0 ∨ (w136_m00 * w136_m05.transpose) i j = 3 := by decide +kernel

theorem w136_u0005 : Audit.A2606.Unb9 16 w136_m00 w136_m05 := w136_unb_of w136_isw00 w136_iswT05 w136_hp0005

theorem w136_u0500 : Audit.A2606.Unb9 16 w136_m05 w136_m00 := w136_unb_symm w136_isw00 w136_isw05 w136_iswT00 w136_hp0005

theorem w136_hp0006 : ∀ i j, (w136_m00 * w136_m06.transpose) i j = -3 ∨ (w136_m00 * w136_m06.transpose) i j = 0 ∨ (w136_m00 * w136_m06.transpose) i j = 3 := by decide +kernel

theorem w136_u0006 : Audit.A2606.Unb9 16 w136_m00 w136_m06 := w136_unb_of w136_isw00 w136_iswT06 w136_hp0006

theorem w136_u0600 : Audit.A2606.Unb9 16 w136_m06 w136_m00 := w136_unb_symm w136_isw00 w136_isw06 w136_iswT00 w136_hp0006

theorem w136_hp0007 : ∀ i j, (w136_m00 * w136_m07.transpose) i j = -3 ∨ (w136_m00 * w136_m07.transpose) i j = 0 ∨ (w136_m00 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0007 : Audit.A2606.Unb9 16 w136_m00 w136_m07 := w136_unb_of w136_isw00 w136_iswT07 w136_hp0007

theorem w136_u0700 : Audit.A2606.Unb9 16 w136_m07 w136_m00 := w136_unb_symm w136_isw00 w136_isw07 w136_iswT00 w136_hp0007

theorem w136_hp0008 : ∀ i j, (w136_m00 * w136_m08.transpose) i j = -3 ∨ (w136_m00 * w136_m08.transpose) i j = 0 ∨ (w136_m00 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0008 : Audit.A2606.Unb9 16 w136_m00 w136_m08 := w136_unb_of w136_isw00 w136_iswT08 w136_hp0008

theorem w136_u0800 : Audit.A2606.Unb9 16 w136_m08 w136_m00 := w136_unb_symm w136_isw00 w136_isw08 w136_iswT00 w136_hp0008

theorem w136_hp0009 : ∀ i j, (w136_m00 * w136_m09.transpose) i j = -3 ∨ (w136_m00 * w136_m09.transpose) i j = 0 ∨ (w136_m00 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0009 : Audit.A2606.Unb9 16 w136_m00 w136_m09 := w136_unb_of w136_isw00 w136_iswT09 w136_hp0009

theorem w136_u0900 : Audit.A2606.Unb9 16 w136_m09 w136_m00 := w136_unb_symm w136_isw00 w136_isw09 w136_iswT00 w136_hp0009

theorem w136_hp0010 : ∀ i j, (w136_m00 * w136_m10.transpose) i j = -3 ∨ (w136_m00 * w136_m10.transpose) i j = 0 ∨ (w136_m00 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0010 : Audit.A2606.Unb9 16 w136_m00 w136_m10 := w136_unb_of w136_isw00 w136_iswT10 w136_hp0010

theorem w136_u1000 : Audit.A2606.Unb9 16 w136_m10 w136_m00 := w136_unb_symm w136_isw00 w136_isw10 w136_iswT00 w136_hp0010

theorem w136_hp0011 : ∀ i j, (w136_m00 * w136_m11.transpose) i j = -3 ∨ (w136_m00 * w136_m11.transpose) i j = 0 ∨ (w136_m00 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0011 : Audit.A2606.Unb9 16 w136_m00 w136_m11 := w136_unb_of w136_isw00 w136_iswT11 w136_hp0011

theorem w136_u1100 : Audit.A2606.Unb9 16 w136_m11 w136_m00 := w136_unb_symm w136_isw00 w136_isw11 w136_iswT00 w136_hp0011

theorem w136_hp0012 : ∀ i j, (w136_m00 * w136_m12.transpose) i j = -3 ∨ (w136_m00 * w136_m12.transpose) i j = 0 ∨ (w136_m00 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0012 : Audit.A2606.Unb9 16 w136_m00 w136_m12 := w136_unb_of w136_isw00 w136_iswT12 w136_hp0012

theorem w136_u1200 : Audit.A2606.Unb9 16 w136_m12 w136_m00 := w136_unb_symm w136_isw00 w136_isw12 w136_iswT00 w136_hp0012

theorem w136_hp0013 : ∀ i j, (w136_m00 * w136_m13.transpose) i j = -3 ∨ (w136_m00 * w136_m13.transpose) i j = 0 ∨ (w136_m00 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0013 : Audit.A2606.Unb9 16 w136_m00 w136_m13 := w136_unb_of w136_isw00 w136_iswT13 w136_hp0013

theorem w136_u1300 : Audit.A2606.Unb9 16 w136_m13 w136_m00 := w136_unb_symm w136_isw00 w136_isw13 w136_iswT00 w136_hp0013

theorem w136_hp0014 : ∀ i j, (w136_m00 * w136_m14.transpose) i j = -3 ∨ (w136_m00 * w136_m14.transpose) i j = 0 ∨ (w136_m00 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0014 : Audit.A2606.Unb9 16 w136_m00 w136_m14 := w136_unb_of w136_isw00 w136_iswT14 w136_hp0014

theorem w136_u1400 : Audit.A2606.Unb9 16 w136_m14 w136_m00 := w136_unb_symm w136_isw00 w136_isw14 w136_iswT00 w136_hp0014

theorem w136_hp0102 : ∀ i j, (w136_m01 * w136_m02.transpose) i j = -3 ∨ (w136_m01 * w136_m02.transpose) i j = 0 ∨ (w136_m01 * w136_m02.transpose) i j = 3 := by decide +kernel

theorem w136_u0102 : Audit.A2606.Unb9 16 w136_m01 w136_m02 := w136_unb_of w136_isw01 w136_iswT02 w136_hp0102

theorem w136_u0201 : Audit.A2606.Unb9 16 w136_m02 w136_m01 := w136_unb_symm w136_isw01 w136_isw02 w136_iswT01 w136_hp0102

theorem w136_hp0103 : ∀ i j, (w136_m01 * w136_m03.transpose) i j = -3 ∨ (w136_m01 * w136_m03.transpose) i j = 0 ∨ (w136_m01 * w136_m03.transpose) i j = 3 := by decide +kernel

theorem w136_u0103 : Audit.A2606.Unb9 16 w136_m01 w136_m03 := w136_unb_of w136_isw01 w136_iswT03 w136_hp0103

theorem w136_u0301 : Audit.A2606.Unb9 16 w136_m03 w136_m01 := w136_unb_symm w136_isw01 w136_isw03 w136_iswT01 w136_hp0103

theorem w136_hp0104 : ∀ i j, (w136_m01 * w136_m04.transpose) i j = -3 ∨ (w136_m01 * w136_m04.transpose) i j = 0 ∨ (w136_m01 * w136_m04.transpose) i j = 3 := by decide +kernel

theorem w136_u0104 : Audit.A2606.Unb9 16 w136_m01 w136_m04 := w136_unb_of w136_isw01 w136_iswT04 w136_hp0104

theorem w136_u0401 : Audit.A2606.Unb9 16 w136_m04 w136_m01 := w136_unb_symm w136_isw01 w136_isw04 w136_iswT01 w136_hp0104

theorem w136_hp0105 : ∀ i j, (w136_m01 * w136_m05.transpose) i j = -3 ∨ (w136_m01 * w136_m05.transpose) i j = 0 ∨ (w136_m01 * w136_m05.transpose) i j = 3 := by decide +kernel

theorem w136_u0105 : Audit.A2606.Unb9 16 w136_m01 w136_m05 := w136_unb_of w136_isw01 w136_iswT05 w136_hp0105

theorem w136_u0501 : Audit.A2606.Unb9 16 w136_m05 w136_m01 := w136_unb_symm w136_isw01 w136_isw05 w136_iswT01 w136_hp0105

theorem w136_hp0106 : ∀ i j, (w136_m01 * w136_m06.transpose) i j = -3 ∨ (w136_m01 * w136_m06.transpose) i j = 0 ∨ (w136_m01 * w136_m06.transpose) i j = 3 := by decide +kernel

theorem w136_u0106 : Audit.A2606.Unb9 16 w136_m01 w136_m06 := w136_unb_of w136_isw01 w136_iswT06 w136_hp0106

theorem w136_u0601 : Audit.A2606.Unb9 16 w136_m06 w136_m01 := w136_unb_symm w136_isw01 w136_isw06 w136_iswT01 w136_hp0106

theorem w136_hp0107 : ∀ i j, (w136_m01 * w136_m07.transpose) i j = -3 ∨ (w136_m01 * w136_m07.transpose) i j = 0 ∨ (w136_m01 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0107 : Audit.A2606.Unb9 16 w136_m01 w136_m07 := w136_unb_of w136_isw01 w136_iswT07 w136_hp0107

theorem w136_u0701 : Audit.A2606.Unb9 16 w136_m07 w136_m01 := w136_unb_symm w136_isw01 w136_isw07 w136_iswT01 w136_hp0107

theorem w136_hp0108 : ∀ i j, (w136_m01 * w136_m08.transpose) i j = -3 ∨ (w136_m01 * w136_m08.transpose) i j = 0 ∨ (w136_m01 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0108 : Audit.A2606.Unb9 16 w136_m01 w136_m08 := w136_unb_of w136_isw01 w136_iswT08 w136_hp0108

theorem w136_u0801 : Audit.A2606.Unb9 16 w136_m08 w136_m01 := w136_unb_symm w136_isw01 w136_isw08 w136_iswT01 w136_hp0108

theorem w136_hp0109 : ∀ i j, (w136_m01 * w136_m09.transpose) i j = -3 ∨ (w136_m01 * w136_m09.transpose) i j = 0 ∨ (w136_m01 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0109 : Audit.A2606.Unb9 16 w136_m01 w136_m09 := w136_unb_of w136_isw01 w136_iswT09 w136_hp0109

theorem w136_u0901 : Audit.A2606.Unb9 16 w136_m09 w136_m01 := w136_unb_symm w136_isw01 w136_isw09 w136_iswT01 w136_hp0109

theorem w136_hp0110 : ∀ i j, (w136_m01 * w136_m10.transpose) i j = -3 ∨ (w136_m01 * w136_m10.transpose) i j = 0 ∨ (w136_m01 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0110 : Audit.A2606.Unb9 16 w136_m01 w136_m10 := w136_unb_of w136_isw01 w136_iswT10 w136_hp0110

theorem w136_u1001 : Audit.A2606.Unb9 16 w136_m10 w136_m01 := w136_unb_symm w136_isw01 w136_isw10 w136_iswT01 w136_hp0110

theorem w136_hp0111 : ∀ i j, (w136_m01 * w136_m11.transpose) i j = -3 ∨ (w136_m01 * w136_m11.transpose) i j = 0 ∨ (w136_m01 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0111 : Audit.A2606.Unb9 16 w136_m01 w136_m11 := w136_unb_of w136_isw01 w136_iswT11 w136_hp0111

theorem w136_u1101 : Audit.A2606.Unb9 16 w136_m11 w136_m01 := w136_unb_symm w136_isw01 w136_isw11 w136_iswT01 w136_hp0111

theorem w136_hp0112 : ∀ i j, (w136_m01 * w136_m12.transpose) i j = -3 ∨ (w136_m01 * w136_m12.transpose) i j = 0 ∨ (w136_m01 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0112 : Audit.A2606.Unb9 16 w136_m01 w136_m12 := w136_unb_of w136_isw01 w136_iswT12 w136_hp0112

theorem w136_u1201 : Audit.A2606.Unb9 16 w136_m12 w136_m01 := w136_unb_symm w136_isw01 w136_isw12 w136_iswT01 w136_hp0112

theorem w136_hp0113 : ∀ i j, (w136_m01 * w136_m13.transpose) i j = -3 ∨ (w136_m01 * w136_m13.transpose) i j = 0 ∨ (w136_m01 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0113 : Audit.A2606.Unb9 16 w136_m01 w136_m13 := w136_unb_of w136_isw01 w136_iswT13 w136_hp0113

theorem w136_u1301 : Audit.A2606.Unb9 16 w136_m13 w136_m01 := w136_unb_symm w136_isw01 w136_isw13 w136_iswT01 w136_hp0113

theorem w136_hp0114 : ∀ i j, (w136_m01 * w136_m14.transpose) i j = -3 ∨ (w136_m01 * w136_m14.transpose) i j = 0 ∨ (w136_m01 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0114 : Audit.A2606.Unb9 16 w136_m01 w136_m14 := w136_unb_of w136_isw01 w136_iswT14 w136_hp0114

theorem w136_u1401 : Audit.A2606.Unb9 16 w136_m14 w136_m01 := w136_unb_symm w136_isw01 w136_isw14 w136_iswT01 w136_hp0114

theorem w136_hp0203 : ∀ i j, (w136_m02 * w136_m03.transpose) i j = -3 ∨ (w136_m02 * w136_m03.transpose) i j = 0 ∨ (w136_m02 * w136_m03.transpose) i j = 3 := by decide +kernel

theorem w136_u0203 : Audit.A2606.Unb9 16 w136_m02 w136_m03 := w136_unb_of w136_isw02 w136_iswT03 w136_hp0203

theorem w136_u0302 : Audit.A2606.Unb9 16 w136_m03 w136_m02 := w136_unb_symm w136_isw02 w136_isw03 w136_iswT02 w136_hp0203

theorem w136_hp0204 : ∀ i j, (w136_m02 * w136_m04.transpose) i j = -3 ∨ (w136_m02 * w136_m04.transpose) i j = 0 ∨ (w136_m02 * w136_m04.transpose) i j = 3 := by decide +kernel

theorem w136_u0204 : Audit.A2606.Unb9 16 w136_m02 w136_m04 := w136_unb_of w136_isw02 w136_iswT04 w136_hp0204

theorem w136_u0402 : Audit.A2606.Unb9 16 w136_m04 w136_m02 := w136_unb_symm w136_isw02 w136_isw04 w136_iswT02 w136_hp0204

theorem w136_hp0205 : ∀ i j, (w136_m02 * w136_m05.transpose) i j = -3 ∨ (w136_m02 * w136_m05.transpose) i j = 0 ∨ (w136_m02 * w136_m05.transpose) i j = 3 := by decide +kernel

theorem w136_u0205 : Audit.A2606.Unb9 16 w136_m02 w136_m05 := w136_unb_of w136_isw02 w136_iswT05 w136_hp0205

theorem w136_u0502 : Audit.A2606.Unb9 16 w136_m05 w136_m02 := w136_unb_symm w136_isw02 w136_isw05 w136_iswT02 w136_hp0205

theorem w136_hp0206 : ∀ i j, (w136_m02 * w136_m06.transpose) i j = -3 ∨ (w136_m02 * w136_m06.transpose) i j = 0 ∨ (w136_m02 * w136_m06.transpose) i j = 3 := by decide +kernel

theorem w136_u0206 : Audit.A2606.Unb9 16 w136_m02 w136_m06 := w136_unb_of w136_isw02 w136_iswT06 w136_hp0206

theorem w136_u0602 : Audit.A2606.Unb9 16 w136_m06 w136_m02 := w136_unb_symm w136_isw02 w136_isw06 w136_iswT02 w136_hp0206

theorem w136_hp0207 : ∀ i j, (w136_m02 * w136_m07.transpose) i j = -3 ∨ (w136_m02 * w136_m07.transpose) i j = 0 ∨ (w136_m02 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0207 : Audit.A2606.Unb9 16 w136_m02 w136_m07 := w136_unb_of w136_isw02 w136_iswT07 w136_hp0207

theorem w136_u0702 : Audit.A2606.Unb9 16 w136_m07 w136_m02 := w136_unb_symm w136_isw02 w136_isw07 w136_iswT02 w136_hp0207

theorem w136_hp0208 : ∀ i j, (w136_m02 * w136_m08.transpose) i j = -3 ∨ (w136_m02 * w136_m08.transpose) i j = 0 ∨ (w136_m02 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0208 : Audit.A2606.Unb9 16 w136_m02 w136_m08 := w136_unb_of w136_isw02 w136_iswT08 w136_hp0208

theorem w136_u0802 : Audit.A2606.Unb9 16 w136_m08 w136_m02 := w136_unb_symm w136_isw02 w136_isw08 w136_iswT02 w136_hp0208

theorem w136_hp0209 : ∀ i j, (w136_m02 * w136_m09.transpose) i j = -3 ∨ (w136_m02 * w136_m09.transpose) i j = 0 ∨ (w136_m02 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0209 : Audit.A2606.Unb9 16 w136_m02 w136_m09 := w136_unb_of w136_isw02 w136_iswT09 w136_hp0209

theorem w136_u0902 : Audit.A2606.Unb9 16 w136_m09 w136_m02 := w136_unb_symm w136_isw02 w136_isw09 w136_iswT02 w136_hp0209

theorem w136_hp0210 : ∀ i j, (w136_m02 * w136_m10.transpose) i j = -3 ∨ (w136_m02 * w136_m10.transpose) i j = 0 ∨ (w136_m02 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0210 : Audit.A2606.Unb9 16 w136_m02 w136_m10 := w136_unb_of w136_isw02 w136_iswT10 w136_hp0210

theorem w136_u1002 : Audit.A2606.Unb9 16 w136_m10 w136_m02 := w136_unb_symm w136_isw02 w136_isw10 w136_iswT02 w136_hp0210

theorem w136_hp0211 : ∀ i j, (w136_m02 * w136_m11.transpose) i j = -3 ∨ (w136_m02 * w136_m11.transpose) i j = 0 ∨ (w136_m02 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0211 : Audit.A2606.Unb9 16 w136_m02 w136_m11 := w136_unb_of w136_isw02 w136_iswT11 w136_hp0211

theorem w136_u1102 : Audit.A2606.Unb9 16 w136_m11 w136_m02 := w136_unb_symm w136_isw02 w136_isw11 w136_iswT02 w136_hp0211

theorem w136_hp0212 : ∀ i j, (w136_m02 * w136_m12.transpose) i j = -3 ∨ (w136_m02 * w136_m12.transpose) i j = 0 ∨ (w136_m02 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0212 : Audit.A2606.Unb9 16 w136_m02 w136_m12 := w136_unb_of w136_isw02 w136_iswT12 w136_hp0212

theorem w136_u1202 : Audit.A2606.Unb9 16 w136_m12 w136_m02 := w136_unb_symm w136_isw02 w136_isw12 w136_iswT02 w136_hp0212

theorem w136_hp0213 : ∀ i j, (w136_m02 * w136_m13.transpose) i j = -3 ∨ (w136_m02 * w136_m13.transpose) i j = 0 ∨ (w136_m02 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0213 : Audit.A2606.Unb9 16 w136_m02 w136_m13 := w136_unb_of w136_isw02 w136_iswT13 w136_hp0213

theorem w136_u1302 : Audit.A2606.Unb9 16 w136_m13 w136_m02 := w136_unb_symm w136_isw02 w136_isw13 w136_iswT02 w136_hp0213

theorem w136_hp0214 : ∀ i j, (w136_m02 * w136_m14.transpose) i j = -3 ∨ (w136_m02 * w136_m14.transpose) i j = 0 ∨ (w136_m02 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0214 : Audit.A2606.Unb9 16 w136_m02 w136_m14 := w136_unb_of w136_isw02 w136_iswT14 w136_hp0214

theorem w136_u1402 : Audit.A2606.Unb9 16 w136_m14 w136_m02 := w136_unb_symm w136_isw02 w136_isw14 w136_iswT02 w136_hp0214

theorem w136_hp0304 : ∀ i j, (w136_m03 * w136_m04.transpose) i j = -3 ∨ (w136_m03 * w136_m04.transpose) i j = 0 ∨ (w136_m03 * w136_m04.transpose) i j = 3 := by decide +kernel

theorem w136_u0304 : Audit.A2606.Unb9 16 w136_m03 w136_m04 := w136_unb_of w136_isw03 w136_iswT04 w136_hp0304

theorem w136_u0403 : Audit.A2606.Unb9 16 w136_m04 w136_m03 := w136_unb_symm w136_isw03 w136_isw04 w136_iswT03 w136_hp0304

theorem w136_hp0305 : ∀ i j, (w136_m03 * w136_m05.transpose) i j = -3 ∨ (w136_m03 * w136_m05.transpose) i j = 0 ∨ (w136_m03 * w136_m05.transpose) i j = 3 := by decide +kernel

theorem w136_u0305 : Audit.A2606.Unb9 16 w136_m03 w136_m05 := w136_unb_of w136_isw03 w136_iswT05 w136_hp0305

theorem w136_u0503 : Audit.A2606.Unb9 16 w136_m05 w136_m03 := w136_unb_symm w136_isw03 w136_isw05 w136_iswT03 w136_hp0305

theorem w136_hp0306 : ∀ i j, (w136_m03 * w136_m06.transpose) i j = -3 ∨ (w136_m03 * w136_m06.transpose) i j = 0 ∨ (w136_m03 * w136_m06.transpose) i j = 3 := by decide +kernel

theorem w136_u0306 : Audit.A2606.Unb9 16 w136_m03 w136_m06 := w136_unb_of w136_isw03 w136_iswT06 w136_hp0306

theorem w136_u0603 : Audit.A2606.Unb9 16 w136_m06 w136_m03 := w136_unb_symm w136_isw03 w136_isw06 w136_iswT03 w136_hp0306

theorem w136_hp0307 : ∀ i j, (w136_m03 * w136_m07.transpose) i j = -3 ∨ (w136_m03 * w136_m07.transpose) i j = 0 ∨ (w136_m03 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0307 : Audit.A2606.Unb9 16 w136_m03 w136_m07 := w136_unb_of w136_isw03 w136_iswT07 w136_hp0307

theorem w136_u0703 : Audit.A2606.Unb9 16 w136_m07 w136_m03 := w136_unb_symm w136_isw03 w136_isw07 w136_iswT03 w136_hp0307

theorem w136_hp0308 : ∀ i j, (w136_m03 * w136_m08.transpose) i j = -3 ∨ (w136_m03 * w136_m08.transpose) i j = 0 ∨ (w136_m03 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0308 : Audit.A2606.Unb9 16 w136_m03 w136_m08 := w136_unb_of w136_isw03 w136_iswT08 w136_hp0308

theorem w136_u0803 : Audit.A2606.Unb9 16 w136_m08 w136_m03 := w136_unb_symm w136_isw03 w136_isw08 w136_iswT03 w136_hp0308

theorem w136_hp0309 : ∀ i j, (w136_m03 * w136_m09.transpose) i j = -3 ∨ (w136_m03 * w136_m09.transpose) i j = 0 ∨ (w136_m03 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0309 : Audit.A2606.Unb9 16 w136_m03 w136_m09 := w136_unb_of w136_isw03 w136_iswT09 w136_hp0309

theorem w136_u0903 : Audit.A2606.Unb9 16 w136_m09 w136_m03 := w136_unb_symm w136_isw03 w136_isw09 w136_iswT03 w136_hp0309

theorem w136_hp0310 : ∀ i j, (w136_m03 * w136_m10.transpose) i j = -3 ∨ (w136_m03 * w136_m10.transpose) i j = 0 ∨ (w136_m03 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0310 : Audit.A2606.Unb9 16 w136_m03 w136_m10 := w136_unb_of w136_isw03 w136_iswT10 w136_hp0310

theorem w136_u1003 : Audit.A2606.Unb9 16 w136_m10 w136_m03 := w136_unb_symm w136_isw03 w136_isw10 w136_iswT03 w136_hp0310

theorem w136_hp0311 : ∀ i j, (w136_m03 * w136_m11.transpose) i j = -3 ∨ (w136_m03 * w136_m11.transpose) i j = 0 ∨ (w136_m03 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0311 : Audit.A2606.Unb9 16 w136_m03 w136_m11 := w136_unb_of w136_isw03 w136_iswT11 w136_hp0311

theorem w136_u1103 : Audit.A2606.Unb9 16 w136_m11 w136_m03 := w136_unb_symm w136_isw03 w136_isw11 w136_iswT03 w136_hp0311

theorem w136_hp0312 : ∀ i j, (w136_m03 * w136_m12.transpose) i j = -3 ∨ (w136_m03 * w136_m12.transpose) i j = 0 ∨ (w136_m03 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0312 : Audit.A2606.Unb9 16 w136_m03 w136_m12 := w136_unb_of w136_isw03 w136_iswT12 w136_hp0312

theorem w136_u1203 : Audit.A2606.Unb9 16 w136_m12 w136_m03 := w136_unb_symm w136_isw03 w136_isw12 w136_iswT03 w136_hp0312

theorem w136_hp0313 : ∀ i j, (w136_m03 * w136_m13.transpose) i j = -3 ∨ (w136_m03 * w136_m13.transpose) i j = 0 ∨ (w136_m03 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0313 : Audit.A2606.Unb9 16 w136_m03 w136_m13 := w136_unb_of w136_isw03 w136_iswT13 w136_hp0313

theorem w136_u1303 : Audit.A2606.Unb9 16 w136_m13 w136_m03 := w136_unb_symm w136_isw03 w136_isw13 w136_iswT03 w136_hp0313

theorem w136_hp0314 : ∀ i j, (w136_m03 * w136_m14.transpose) i j = -3 ∨ (w136_m03 * w136_m14.transpose) i j = 0 ∨ (w136_m03 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0314 : Audit.A2606.Unb9 16 w136_m03 w136_m14 := w136_unb_of w136_isw03 w136_iswT14 w136_hp0314

theorem w136_u1403 : Audit.A2606.Unb9 16 w136_m14 w136_m03 := w136_unb_symm w136_isw03 w136_isw14 w136_iswT03 w136_hp0314

theorem w136_hp0405 : ∀ i j, (w136_m04 * w136_m05.transpose) i j = -3 ∨ (w136_m04 * w136_m05.transpose) i j = 0 ∨ (w136_m04 * w136_m05.transpose) i j = 3 := by decide +kernel

theorem w136_u0405 : Audit.A2606.Unb9 16 w136_m04 w136_m05 := w136_unb_of w136_isw04 w136_iswT05 w136_hp0405

theorem w136_u0504 : Audit.A2606.Unb9 16 w136_m05 w136_m04 := w136_unb_symm w136_isw04 w136_isw05 w136_iswT04 w136_hp0405

theorem w136_hp0406 : ∀ i j, (w136_m04 * w136_m06.transpose) i j = -3 ∨ (w136_m04 * w136_m06.transpose) i j = 0 ∨ (w136_m04 * w136_m06.transpose) i j = 3 := by decide +kernel

theorem w136_u0406 : Audit.A2606.Unb9 16 w136_m04 w136_m06 := w136_unb_of w136_isw04 w136_iswT06 w136_hp0406

theorem w136_u0604 : Audit.A2606.Unb9 16 w136_m06 w136_m04 := w136_unb_symm w136_isw04 w136_isw06 w136_iswT04 w136_hp0406

theorem w136_hp0407 : ∀ i j, (w136_m04 * w136_m07.transpose) i j = -3 ∨ (w136_m04 * w136_m07.transpose) i j = 0 ∨ (w136_m04 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0407 : Audit.A2606.Unb9 16 w136_m04 w136_m07 := w136_unb_of w136_isw04 w136_iswT07 w136_hp0407

theorem w136_u0704 : Audit.A2606.Unb9 16 w136_m07 w136_m04 := w136_unb_symm w136_isw04 w136_isw07 w136_iswT04 w136_hp0407

theorem w136_hp0408 : ∀ i j, (w136_m04 * w136_m08.transpose) i j = -3 ∨ (w136_m04 * w136_m08.transpose) i j = 0 ∨ (w136_m04 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0408 : Audit.A2606.Unb9 16 w136_m04 w136_m08 := w136_unb_of w136_isw04 w136_iswT08 w136_hp0408

theorem w136_u0804 : Audit.A2606.Unb9 16 w136_m08 w136_m04 := w136_unb_symm w136_isw04 w136_isw08 w136_iswT04 w136_hp0408

theorem w136_hp0409 : ∀ i j, (w136_m04 * w136_m09.transpose) i j = -3 ∨ (w136_m04 * w136_m09.transpose) i j = 0 ∨ (w136_m04 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0409 : Audit.A2606.Unb9 16 w136_m04 w136_m09 := w136_unb_of w136_isw04 w136_iswT09 w136_hp0409

theorem w136_u0904 : Audit.A2606.Unb9 16 w136_m09 w136_m04 := w136_unb_symm w136_isw04 w136_isw09 w136_iswT04 w136_hp0409

theorem w136_hp0410 : ∀ i j, (w136_m04 * w136_m10.transpose) i j = -3 ∨ (w136_m04 * w136_m10.transpose) i j = 0 ∨ (w136_m04 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0410 : Audit.A2606.Unb9 16 w136_m04 w136_m10 := w136_unb_of w136_isw04 w136_iswT10 w136_hp0410

theorem w136_u1004 : Audit.A2606.Unb9 16 w136_m10 w136_m04 := w136_unb_symm w136_isw04 w136_isw10 w136_iswT04 w136_hp0410

theorem w136_hp0411 : ∀ i j, (w136_m04 * w136_m11.transpose) i j = -3 ∨ (w136_m04 * w136_m11.transpose) i j = 0 ∨ (w136_m04 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0411 : Audit.A2606.Unb9 16 w136_m04 w136_m11 := w136_unb_of w136_isw04 w136_iswT11 w136_hp0411

theorem w136_u1104 : Audit.A2606.Unb9 16 w136_m11 w136_m04 := w136_unb_symm w136_isw04 w136_isw11 w136_iswT04 w136_hp0411

theorem w136_hp0412 : ∀ i j, (w136_m04 * w136_m12.transpose) i j = -3 ∨ (w136_m04 * w136_m12.transpose) i j = 0 ∨ (w136_m04 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0412 : Audit.A2606.Unb9 16 w136_m04 w136_m12 := w136_unb_of w136_isw04 w136_iswT12 w136_hp0412

theorem w136_u1204 : Audit.A2606.Unb9 16 w136_m12 w136_m04 := w136_unb_symm w136_isw04 w136_isw12 w136_iswT04 w136_hp0412

theorem w136_hp0413 : ∀ i j, (w136_m04 * w136_m13.transpose) i j = -3 ∨ (w136_m04 * w136_m13.transpose) i j = 0 ∨ (w136_m04 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0413 : Audit.A2606.Unb9 16 w136_m04 w136_m13 := w136_unb_of w136_isw04 w136_iswT13 w136_hp0413

theorem w136_u1304 : Audit.A2606.Unb9 16 w136_m13 w136_m04 := w136_unb_symm w136_isw04 w136_isw13 w136_iswT04 w136_hp0413

theorem w136_hp0414 : ∀ i j, (w136_m04 * w136_m14.transpose) i j = -3 ∨ (w136_m04 * w136_m14.transpose) i j = 0 ∨ (w136_m04 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0414 : Audit.A2606.Unb9 16 w136_m04 w136_m14 := w136_unb_of w136_isw04 w136_iswT14 w136_hp0414

theorem w136_u1404 : Audit.A2606.Unb9 16 w136_m14 w136_m04 := w136_unb_symm w136_isw04 w136_isw14 w136_iswT04 w136_hp0414

theorem w136_hp0506 : ∀ i j, (w136_m05 * w136_m06.transpose) i j = -3 ∨ (w136_m05 * w136_m06.transpose) i j = 0 ∨ (w136_m05 * w136_m06.transpose) i j = 3 := by decide +kernel

theorem w136_u0506 : Audit.A2606.Unb9 16 w136_m05 w136_m06 := w136_unb_of w136_isw05 w136_iswT06 w136_hp0506

theorem w136_u0605 : Audit.A2606.Unb9 16 w136_m06 w136_m05 := w136_unb_symm w136_isw05 w136_isw06 w136_iswT05 w136_hp0506

theorem w136_hp0507 : ∀ i j, (w136_m05 * w136_m07.transpose) i j = -3 ∨ (w136_m05 * w136_m07.transpose) i j = 0 ∨ (w136_m05 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0507 : Audit.A2606.Unb9 16 w136_m05 w136_m07 := w136_unb_of w136_isw05 w136_iswT07 w136_hp0507

theorem w136_u0705 : Audit.A2606.Unb9 16 w136_m07 w136_m05 := w136_unb_symm w136_isw05 w136_isw07 w136_iswT05 w136_hp0507

theorem w136_hp0508 : ∀ i j, (w136_m05 * w136_m08.transpose) i j = -3 ∨ (w136_m05 * w136_m08.transpose) i j = 0 ∨ (w136_m05 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0508 : Audit.A2606.Unb9 16 w136_m05 w136_m08 := w136_unb_of w136_isw05 w136_iswT08 w136_hp0508

theorem w136_u0805 : Audit.A2606.Unb9 16 w136_m08 w136_m05 := w136_unb_symm w136_isw05 w136_isw08 w136_iswT05 w136_hp0508

theorem w136_hp0509 : ∀ i j, (w136_m05 * w136_m09.transpose) i j = -3 ∨ (w136_m05 * w136_m09.transpose) i j = 0 ∨ (w136_m05 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0509 : Audit.A2606.Unb9 16 w136_m05 w136_m09 := w136_unb_of w136_isw05 w136_iswT09 w136_hp0509

theorem w136_u0905 : Audit.A2606.Unb9 16 w136_m09 w136_m05 := w136_unb_symm w136_isw05 w136_isw09 w136_iswT05 w136_hp0509

theorem w136_hp0510 : ∀ i j, (w136_m05 * w136_m10.transpose) i j = -3 ∨ (w136_m05 * w136_m10.transpose) i j = 0 ∨ (w136_m05 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0510 : Audit.A2606.Unb9 16 w136_m05 w136_m10 := w136_unb_of w136_isw05 w136_iswT10 w136_hp0510

theorem w136_u1005 : Audit.A2606.Unb9 16 w136_m10 w136_m05 := w136_unb_symm w136_isw05 w136_isw10 w136_iswT05 w136_hp0510

theorem w136_hp0511 : ∀ i j, (w136_m05 * w136_m11.transpose) i j = -3 ∨ (w136_m05 * w136_m11.transpose) i j = 0 ∨ (w136_m05 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0511 : Audit.A2606.Unb9 16 w136_m05 w136_m11 := w136_unb_of w136_isw05 w136_iswT11 w136_hp0511

theorem w136_u1105 : Audit.A2606.Unb9 16 w136_m11 w136_m05 := w136_unb_symm w136_isw05 w136_isw11 w136_iswT05 w136_hp0511

theorem w136_hp0512 : ∀ i j, (w136_m05 * w136_m12.transpose) i j = -3 ∨ (w136_m05 * w136_m12.transpose) i j = 0 ∨ (w136_m05 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0512 : Audit.A2606.Unb9 16 w136_m05 w136_m12 := w136_unb_of w136_isw05 w136_iswT12 w136_hp0512

theorem w136_u1205 : Audit.A2606.Unb9 16 w136_m12 w136_m05 := w136_unb_symm w136_isw05 w136_isw12 w136_iswT05 w136_hp0512

theorem w136_hp0513 : ∀ i j, (w136_m05 * w136_m13.transpose) i j = -3 ∨ (w136_m05 * w136_m13.transpose) i j = 0 ∨ (w136_m05 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0513 : Audit.A2606.Unb9 16 w136_m05 w136_m13 := w136_unb_of w136_isw05 w136_iswT13 w136_hp0513

theorem w136_u1305 : Audit.A2606.Unb9 16 w136_m13 w136_m05 := w136_unb_symm w136_isw05 w136_isw13 w136_iswT05 w136_hp0513

theorem w136_hp0514 : ∀ i j, (w136_m05 * w136_m14.transpose) i j = -3 ∨ (w136_m05 * w136_m14.transpose) i j = 0 ∨ (w136_m05 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0514 : Audit.A2606.Unb9 16 w136_m05 w136_m14 := w136_unb_of w136_isw05 w136_iswT14 w136_hp0514

theorem w136_u1405 : Audit.A2606.Unb9 16 w136_m14 w136_m05 := w136_unb_symm w136_isw05 w136_isw14 w136_iswT05 w136_hp0514

theorem w136_hp0607 : ∀ i j, (w136_m06 * w136_m07.transpose) i j = -3 ∨ (w136_m06 * w136_m07.transpose) i j = 0 ∨ (w136_m06 * w136_m07.transpose) i j = 3 := by decide +kernel

theorem w136_u0607 : Audit.A2606.Unb9 16 w136_m06 w136_m07 := w136_unb_of w136_isw06 w136_iswT07 w136_hp0607

theorem w136_u0706 : Audit.A2606.Unb9 16 w136_m07 w136_m06 := w136_unb_symm w136_isw06 w136_isw07 w136_iswT06 w136_hp0607

theorem w136_hp0608 : ∀ i j, (w136_m06 * w136_m08.transpose) i j = -3 ∨ (w136_m06 * w136_m08.transpose) i j = 0 ∨ (w136_m06 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0608 : Audit.A2606.Unb9 16 w136_m06 w136_m08 := w136_unb_of w136_isw06 w136_iswT08 w136_hp0608

theorem w136_u0806 : Audit.A2606.Unb9 16 w136_m08 w136_m06 := w136_unb_symm w136_isw06 w136_isw08 w136_iswT06 w136_hp0608

theorem w136_hp0609 : ∀ i j, (w136_m06 * w136_m09.transpose) i j = -3 ∨ (w136_m06 * w136_m09.transpose) i j = 0 ∨ (w136_m06 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0609 : Audit.A2606.Unb9 16 w136_m06 w136_m09 := w136_unb_of w136_isw06 w136_iswT09 w136_hp0609

theorem w136_u0906 : Audit.A2606.Unb9 16 w136_m09 w136_m06 := w136_unb_symm w136_isw06 w136_isw09 w136_iswT06 w136_hp0609

theorem w136_hp0610 : ∀ i j, (w136_m06 * w136_m10.transpose) i j = -3 ∨ (w136_m06 * w136_m10.transpose) i j = 0 ∨ (w136_m06 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0610 : Audit.A2606.Unb9 16 w136_m06 w136_m10 := w136_unb_of w136_isw06 w136_iswT10 w136_hp0610

theorem w136_u1006 : Audit.A2606.Unb9 16 w136_m10 w136_m06 := w136_unb_symm w136_isw06 w136_isw10 w136_iswT06 w136_hp0610

theorem w136_hp0611 : ∀ i j, (w136_m06 * w136_m11.transpose) i j = -3 ∨ (w136_m06 * w136_m11.transpose) i j = 0 ∨ (w136_m06 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0611 : Audit.A2606.Unb9 16 w136_m06 w136_m11 := w136_unb_of w136_isw06 w136_iswT11 w136_hp0611

theorem w136_u1106 : Audit.A2606.Unb9 16 w136_m11 w136_m06 := w136_unb_symm w136_isw06 w136_isw11 w136_iswT06 w136_hp0611

theorem w136_hp0612 : ∀ i j, (w136_m06 * w136_m12.transpose) i j = -3 ∨ (w136_m06 * w136_m12.transpose) i j = 0 ∨ (w136_m06 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0612 : Audit.A2606.Unb9 16 w136_m06 w136_m12 := w136_unb_of w136_isw06 w136_iswT12 w136_hp0612

theorem w136_u1206 : Audit.A2606.Unb9 16 w136_m12 w136_m06 := w136_unb_symm w136_isw06 w136_isw12 w136_iswT06 w136_hp0612

theorem w136_hp0613 : ∀ i j, (w136_m06 * w136_m13.transpose) i j = -3 ∨ (w136_m06 * w136_m13.transpose) i j = 0 ∨ (w136_m06 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0613 : Audit.A2606.Unb9 16 w136_m06 w136_m13 := w136_unb_of w136_isw06 w136_iswT13 w136_hp0613

theorem w136_u1306 : Audit.A2606.Unb9 16 w136_m13 w136_m06 := w136_unb_symm w136_isw06 w136_isw13 w136_iswT06 w136_hp0613

theorem w136_hp0614 : ∀ i j, (w136_m06 * w136_m14.transpose) i j = -3 ∨ (w136_m06 * w136_m14.transpose) i j = 0 ∨ (w136_m06 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0614 : Audit.A2606.Unb9 16 w136_m06 w136_m14 := w136_unb_of w136_isw06 w136_iswT14 w136_hp0614

theorem w136_u1406 : Audit.A2606.Unb9 16 w136_m14 w136_m06 := w136_unb_symm w136_isw06 w136_isw14 w136_iswT06 w136_hp0614

theorem w136_hp0708 : ∀ i j, (w136_m07 * w136_m08.transpose) i j = -3 ∨ (w136_m07 * w136_m08.transpose) i j = 0 ∨ (w136_m07 * w136_m08.transpose) i j = 3 := by decide +kernel

theorem w136_u0708 : Audit.A2606.Unb9 16 w136_m07 w136_m08 := w136_unb_of w136_isw07 w136_iswT08 w136_hp0708

theorem w136_u0807 : Audit.A2606.Unb9 16 w136_m08 w136_m07 := w136_unb_symm w136_isw07 w136_isw08 w136_iswT07 w136_hp0708

theorem w136_hp0709 : ∀ i j, (w136_m07 * w136_m09.transpose) i j = -3 ∨ (w136_m07 * w136_m09.transpose) i j = 0 ∨ (w136_m07 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0709 : Audit.A2606.Unb9 16 w136_m07 w136_m09 := w136_unb_of w136_isw07 w136_iswT09 w136_hp0709

theorem w136_u0907 : Audit.A2606.Unb9 16 w136_m09 w136_m07 := w136_unb_symm w136_isw07 w136_isw09 w136_iswT07 w136_hp0709

theorem w136_hp0710 : ∀ i j, (w136_m07 * w136_m10.transpose) i j = -3 ∨ (w136_m07 * w136_m10.transpose) i j = 0 ∨ (w136_m07 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0710 : Audit.A2606.Unb9 16 w136_m07 w136_m10 := w136_unb_of w136_isw07 w136_iswT10 w136_hp0710

theorem w136_u1007 : Audit.A2606.Unb9 16 w136_m10 w136_m07 := w136_unb_symm w136_isw07 w136_isw10 w136_iswT07 w136_hp0710

theorem w136_hp0711 : ∀ i j, (w136_m07 * w136_m11.transpose) i j = -3 ∨ (w136_m07 * w136_m11.transpose) i j = 0 ∨ (w136_m07 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0711 : Audit.A2606.Unb9 16 w136_m07 w136_m11 := w136_unb_of w136_isw07 w136_iswT11 w136_hp0711

theorem w136_u1107 : Audit.A2606.Unb9 16 w136_m11 w136_m07 := w136_unb_symm w136_isw07 w136_isw11 w136_iswT07 w136_hp0711

theorem w136_hp0712 : ∀ i j, (w136_m07 * w136_m12.transpose) i j = -3 ∨ (w136_m07 * w136_m12.transpose) i j = 0 ∨ (w136_m07 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0712 : Audit.A2606.Unb9 16 w136_m07 w136_m12 := w136_unb_of w136_isw07 w136_iswT12 w136_hp0712

theorem w136_u1207 : Audit.A2606.Unb9 16 w136_m12 w136_m07 := w136_unb_symm w136_isw07 w136_isw12 w136_iswT07 w136_hp0712

theorem w136_hp0713 : ∀ i j, (w136_m07 * w136_m13.transpose) i j = -3 ∨ (w136_m07 * w136_m13.transpose) i j = 0 ∨ (w136_m07 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0713 : Audit.A2606.Unb9 16 w136_m07 w136_m13 := w136_unb_of w136_isw07 w136_iswT13 w136_hp0713

theorem w136_u1307 : Audit.A2606.Unb9 16 w136_m13 w136_m07 := w136_unb_symm w136_isw07 w136_isw13 w136_iswT07 w136_hp0713

theorem w136_hp0714 : ∀ i j, (w136_m07 * w136_m14.transpose) i j = -3 ∨ (w136_m07 * w136_m14.transpose) i j = 0 ∨ (w136_m07 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0714 : Audit.A2606.Unb9 16 w136_m07 w136_m14 := w136_unb_of w136_isw07 w136_iswT14 w136_hp0714

theorem w136_u1407 : Audit.A2606.Unb9 16 w136_m14 w136_m07 := w136_unb_symm w136_isw07 w136_isw14 w136_iswT07 w136_hp0714

theorem w136_hp0809 : ∀ i j, (w136_m08 * w136_m09.transpose) i j = -3 ∨ (w136_m08 * w136_m09.transpose) i j = 0 ∨ (w136_m08 * w136_m09.transpose) i j = 3 := by decide +kernel

theorem w136_u0809 : Audit.A2606.Unb9 16 w136_m08 w136_m09 := w136_unb_of w136_isw08 w136_iswT09 w136_hp0809

theorem w136_u0908 : Audit.A2606.Unb9 16 w136_m09 w136_m08 := w136_unb_symm w136_isw08 w136_isw09 w136_iswT08 w136_hp0809

theorem w136_hp0810 : ∀ i j, (w136_m08 * w136_m10.transpose) i j = -3 ∨ (w136_m08 * w136_m10.transpose) i j = 0 ∨ (w136_m08 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0810 : Audit.A2606.Unb9 16 w136_m08 w136_m10 := w136_unb_of w136_isw08 w136_iswT10 w136_hp0810

theorem w136_u1008 : Audit.A2606.Unb9 16 w136_m10 w136_m08 := w136_unb_symm w136_isw08 w136_isw10 w136_iswT08 w136_hp0810

theorem w136_hp0811 : ∀ i j, (w136_m08 * w136_m11.transpose) i j = -3 ∨ (w136_m08 * w136_m11.transpose) i j = 0 ∨ (w136_m08 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0811 : Audit.A2606.Unb9 16 w136_m08 w136_m11 := w136_unb_of w136_isw08 w136_iswT11 w136_hp0811

theorem w136_u1108 : Audit.A2606.Unb9 16 w136_m11 w136_m08 := w136_unb_symm w136_isw08 w136_isw11 w136_iswT08 w136_hp0811

theorem w136_hp0812 : ∀ i j, (w136_m08 * w136_m12.transpose) i j = -3 ∨ (w136_m08 * w136_m12.transpose) i j = 0 ∨ (w136_m08 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0812 : Audit.A2606.Unb9 16 w136_m08 w136_m12 := w136_unb_of w136_isw08 w136_iswT12 w136_hp0812

theorem w136_u1208 : Audit.A2606.Unb9 16 w136_m12 w136_m08 := w136_unb_symm w136_isw08 w136_isw12 w136_iswT08 w136_hp0812

theorem w136_hp0813 : ∀ i j, (w136_m08 * w136_m13.transpose) i j = -3 ∨ (w136_m08 * w136_m13.transpose) i j = 0 ∨ (w136_m08 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0813 : Audit.A2606.Unb9 16 w136_m08 w136_m13 := w136_unb_of w136_isw08 w136_iswT13 w136_hp0813

theorem w136_u1308 : Audit.A2606.Unb9 16 w136_m13 w136_m08 := w136_unb_symm w136_isw08 w136_isw13 w136_iswT08 w136_hp0813

theorem w136_hp0814 : ∀ i j, (w136_m08 * w136_m14.transpose) i j = -3 ∨ (w136_m08 * w136_m14.transpose) i j = 0 ∨ (w136_m08 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0814 : Audit.A2606.Unb9 16 w136_m08 w136_m14 := w136_unb_of w136_isw08 w136_iswT14 w136_hp0814

theorem w136_u1408 : Audit.A2606.Unb9 16 w136_m14 w136_m08 := w136_unb_symm w136_isw08 w136_isw14 w136_iswT08 w136_hp0814

theorem w136_hp0910 : ∀ i j, (w136_m09 * w136_m10.transpose) i j = -3 ∨ (w136_m09 * w136_m10.transpose) i j = 0 ∨ (w136_m09 * w136_m10.transpose) i j = 3 := by decide +kernel

theorem w136_u0910 : Audit.A2606.Unb9 16 w136_m09 w136_m10 := w136_unb_of w136_isw09 w136_iswT10 w136_hp0910

theorem w136_u1009 : Audit.A2606.Unb9 16 w136_m10 w136_m09 := w136_unb_symm w136_isw09 w136_isw10 w136_iswT09 w136_hp0910

theorem w136_hp0911 : ∀ i j, (w136_m09 * w136_m11.transpose) i j = -3 ∨ (w136_m09 * w136_m11.transpose) i j = 0 ∨ (w136_m09 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u0911 : Audit.A2606.Unb9 16 w136_m09 w136_m11 := w136_unb_of w136_isw09 w136_iswT11 w136_hp0911

theorem w136_u1109 : Audit.A2606.Unb9 16 w136_m11 w136_m09 := w136_unb_symm w136_isw09 w136_isw11 w136_iswT09 w136_hp0911

theorem w136_hp0912 : ∀ i j, (w136_m09 * w136_m12.transpose) i j = -3 ∨ (w136_m09 * w136_m12.transpose) i j = 0 ∨ (w136_m09 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u0912 : Audit.A2606.Unb9 16 w136_m09 w136_m12 := w136_unb_of w136_isw09 w136_iswT12 w136_hp0912

theorem w136_u1209 : Audit.A2606.Unb9 16 w136_m12 w136_m09 := w136_unb_symm w136_isw09 w136_isw12 w136_iswT09 w136_hp0912

theorem w136_hp0913 : ∀ i j, (w136_m09 * w136_m13.transpose) i j = -3 ∨ (w136_m09 * w136_m13.transpose) i j = 0 ∨ (w136_m09 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u0913 : Audit.A2606.Unb9 16 w136_m09 w136_m13 := w136_unb_of w136_isw09 w136_iswT13 w136_hp0913

theorem w136_u1309 : Audit.A2606.Unb9 16 w136_m13 w136_m09 := w136_unb_symm w136_isw09 w136_isw13 w136_iswT09 w136_hp0913

theorem w136_hp0914 : ∀ i j, (w136_m09 * w136_m14.transpose) i j = -3 ∨ (w136_m09 * w136_m14.transpose) i j = 0 ∨ (w136_m09 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u0914 : Audit.A2606.Unb9 16 w136_m09 w136_m14 := w136_unb_of w136_isw09 w136_iswT14 w136_hp0914

theorem w136_u1409 : Audit.A2606.Unb9 16 w136_m14 w136_m09 := w136_unb_symm w136_isw09 w136_isw14 w136_iswT09 w136_hp0914

theorem w136_hp1011 : ∀ i j, (w136_m10 * w136_m11.transpose) i j = -3 ∨ (w136_m10 * w136_m11.transpose) i j = 0 ∨ (w136_m10 * w136_m11.transpose) i j = 3 := by decide +kernel

theorem w136_u1011 : Audit.A2606.Unb9 16 w136_m10 w136_m11 := w136_unb_of w136_isw10 w136_iswT11 w136_hp1011

theorem w136_u1110 : Audit.A2606.Unb9 16 w136_m11 w136_m10 := w136_unb_symm w136_isw10 w136_isw11 w136_iswT10 w136_hp1011

theorem w136_hp1012 : ∀ i j, (w136_m10 * w136_m12.transpose) i j = -3 ∨ (w136_m10 * w136_m12.transpose) i j = 0 ∨ (w136_m10 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u1012 : Audit.A2606.Unb9 16 w136_m10 w136_m12 := w136_unb_of w136_isw10 w136_iswT12 w136_hp1012

theorem w136_u1210 : Audit.A2606.Unb9 16 w136_m12 w136_m10 := w136_unb_symm w136_isw10 w136_isw12 w136_iswT10 w136_hp1012

theorem w136_hp1013 : ∀ i j, (w136_m10 * w136_m13.transpose) i j = -3 ∨ (w136_m10 * w136_m13.transpose) i j = 0 ∨ (w136_m10 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u1013 : Audit.A2606.Unb9 16 w136_m10 w136_m13 := w136_unb_of w136_isw10 w136_iswT13 w136_hp1013

theorem w136_u1310 : Audit.A2606.Unb9 16 w136_m13 w136_m10 := w136_unb_symm w136_isw10 w136_isw13 w136_iswT10 w136_hp1013

theorem w136_hp1014 : ∀ i j, (w136_m10 * w136_m14.transpose) i j = -3 ∨ (w136_m10 * w136_m14.transpose) i j = 0 ∨ (w136_m10 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u1014 : Audit.A2606.Unb9 16 w136_m10 w136_m14 := w136_unb_of w136_isw10 w136_iswT14 w136_hp1014

theorem w136_u1410 : Audit.A2606.Unb9 16 w136_m14 w136_m10 := w136_unb_symm w136_isw10 w136_isw14 w136_iswT10 w136_hp1014

theorem w136_hp1112 : ∀ i j, (w136_m11 * w136_m12.transpose) i j = -3 ∨ (w136_m11 * w136_m12.transpose) i j = 0 ∨ (w136_m11 * w136_m12.transpose) i j = 3 := by decide +kernel

theorem w136_u1112 : Audit.A2606.Unb9 16 w136_m11 w136_m12 := w136_unb_of w136_isw11 w136_iswT12 w136_hp1112

theorem w136_u1211 : Audit.A2606.Unb9 16 w136_m12 w136_m11 := w136_unb_symm w136_isw11 w136_isw12 w136_iswT11 w136_hp1112

theorem w136_hp1113 : ∀ i j, (w136_m11 * w136_m13.transpose) i j = -3 ∨ (w136_m11 * w136_m13.transpose) i j = 0 ∨ (w136_m11 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u1113 : Audit.A2606.Unb9 16 w136_m11 w136_m13 := w136_unb_of w136_isw11 w136_iswT13 w136_hp1113

theorem w136_u1311 : Audit.A2606.Unb9 16 w136_m13 w136_m11 := w136_unb_symm w136_isw11 w136_isw13 w136_iswT11 w136_hp1113

theorem w136_hp1114 : ∀ i j, (w136_m11 * w136_m14.transpose) i j = -3 ∨ (w136_m11 * w136_m14.transpose) i j = 0 ∨ (w136_m11 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u1114 : Audit.A2606.Unb9 16 w136_m11 w136_m14 := w136_unb_of w136_isw11 w136_iswT14 w136_hp1114

theorem w136_u1411 : Audit.A2606.Unb9 16 w136_m14 w136_m11 := w136_unb_symm w136_isw11 w136_isw14 w136_iswT11 w136_hp1114

theorem w136_hp1213 : ∀ i j, (w136_m12 * w136_m13.transpose) i j = -3 ∨ (w136_m12 * w136_m13.transpose) i j = 0 ∨ (w136_m12 * w136_m13.transpose) i j = 3 := by decide +kernel

theorem w136_u1213 : Audit.A2606.Unb9 16 w136_m12 w136_m13 := w136_unb_of w136_isw12 w136_iswT13 w136_hp1213

theorem w136_u1312 : Audit.A2606.Unb9 16 w136_m13 w136_m12 := w136_unb_symm w136_isw12 w136_isw13 w136_iswT12 w136_hp1213

theorem w136_hp1214 : ∀ i j, (w136_m12 * w136_m14.transpose) i j = -3 ∨ (w136_m12 * w136_m14.transpose) i j = 0 ∨ (w136_m12 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u1214 : Audit.A2606.Unb9 16 w136_m12 w136_m14 := w136_unb_of w136_isw12 w136_iswT14 w136_hp1214

theorem w136_u1412 : Audit.A2606.Unb9 16 w136_m14 w136_m12 := w136_unb_symm w136_isw12 w136_isw14 w136_iswT12 w136_hp1214

theorem w136_hp1314 : ∀ i j, (w136_m13 * w136_m14.transpose) i j = -3 ∨ (w136_m13 * w136_m14.transpose) i j = 0 ∨ (w136_m13 * w136_m14.transpose) i j = 3 := by decide +kernel

theorem w136_u1314 : Audit.A2606.Unb9 16 w136_m13 w136_m14 := w136_unb_of w136_isw13 w136_iswT14 w136_hp1314

theorem w136_u1413 : Audit.A2606.Unb9 16 w136_m14 w136_m13 := w136_unb_symm w136_isw13 w136_isw14 w136_iswT13 w136_hp1314

def w136_arr : Fin 15 → Matrix (Fin 16) (Fin 16) ℤ := ![w136_m00, w136_m01, w136_m02, w136_m03, w136_m04, w136_m05, w136_m06, w136_m07, w136_m08, w136_m09, w136_m10, w136_m11, w136_m12, w136_m13, w136_m14]

theorem w136_inj : Function.Injective w136_arr := by decide +kernel


theorem w136_lower20 : Audit.A2606.HasSet9 16 15 := by
  refine ⟨Finset.univ.image w136_arr, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ w136_inj, Finset.card_univ, Fintype.card_fin]
  · constructor
    · intro W hW
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hW
      match i with
      | 0 => exact w136_isw00
      | 1 => exact w136_isw01
      | 2 => exact w136_isw02
      | 3 => exact w136_isw03
      | 4 => exact w136_isw04
      | 5 => exact w136_isw05
      | 6 => exact w136_isw06
      | 7 => exact w136_isw07
      | 8 => exact w136_isw08
      | 9 => exact w136_isw09
      | 10 => exact w136_isw10
      | 11 => exact w136_isw11
      | 12 => exact w136_isw12
      | 13 => exact w136_isw13
      | 14 => exact w136_isw14
    · intro W1 h1 W2 h2 hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2
      match i, j with
      | 0, 0 => exact absurd rfl hne
      | 0, 1 => exact w136_u0001
      | 0, 2 => exact w136_u0002
      | 0, 3 => exact w136_u0003
      | 0, 4 => exact w136_u0004
      | 0, 5 => exact w136_u0005
      | 0, 6 => exact w136_u0006
      | 0, 7 => exact w136_u0007
      | 0, 8 => exact w136_u0008
      | 0, 9 => exact w136_u0009
      | 0, 10 => exact w136_u0010
      | 0, 11 => exact w136_u0011
      | 0, 12 => exact w136_u0012
      | 0, 13 => exact w136_u0013
      | 0, 14 => exact w136_u0014
      | 1, 0 => exact w136_u0100
      | 1, 1 => exact absurd rfl hne
      | 1, 2 => exact w136_u0102
      | 1, 3 => exact w136_u0103
      | 1, 4 => exact w136_u0104
      | 1, 5 => exact w136_u0105
      | 1, 6 => exact w136_u0106
      | 1, 7 => exact w136_u0107
      | 1, 8 => exact w136_u0108
      | 1, 9 => exact w136_u0109
      | 1, 10 => exact w136_u0110
      | 1, 11 => exact w136_u0111
      | 1, 12 => exact w136_u0112
      | 1, 13 => exact w136_u0113
      | 1, 14 => exact w136_u0114
      | 2, 0 => exact w136_u0200
      | 2, 1 => exact w136_u0201
      | 2, 2 => exact absurd rfl hne
      | 2, 3 => exact w136_u0203
      | 2, 4 => exact w136_u0204
      | 2, 5 => exact w136_u0205
      | 2, 6 => exact w136_u0206
      | 2, 7 => exact w136_u0207
      | 2, 8 => exact w136_u0208
      | 2, 9 => exact w136_u0209
      | 2, 10 => exact w136_u0210
      | 2, 11 => exact w136_u0211
      | 2, 12 => exact w136_u0212
      | 2, 13 => exact w136_u0213
      | 2, 14 => exact w136_u0214
      | 3, 0 => exact w136_u0300
      | 3, 1 => exact w136_u0301
      | 3, 2 => exact w136_u0302
      | 3, 3 => exact absurd rfl hne
      | 3, 4 => exact w136_u0304
      | 3, 5 => exact w136_u0305
      | 3, 6 => exact w136_u0306
      | 3, 7 => exact w136_u0307
      | 3, 8 => exact w136_u0308
      | 3, 9 => exact w136_u0309
      | 3, 10 => exact w136_u0310
      | 3, 11 => exact w136_u0311
      | 3, 12 => exact w136_u0312
      | 3, 13 => exact w136_u0313
      | 3, 14 => exact w136_u0314
      | 4, 0 => exact w136_u0400
      | 4, 1 => exact w136_u0401
      | 4, 2 => exact w136_u0402
      | 4, 3 => exact w136_u0403
      | 4, 4 => exact absurd rfl hne
      | 4, 5 => exact w136_u0405
      | 4, 6 => exact w136_u0406
      | 4, 7 => exact w136_u0407
      | 4, 8 => exact w136_u0408
      | 4, 9 => exact w136_u0409
      | 4, 10 => exact w136_u0410
      | 4, 11 => exact w136_u0411
      | 4, 12 => exact w136_u0412
      | 4, 13 => exact w136_u0413
      | 4, 14 => exact w136_u0414
      | 5, 0 => exact w136_u0500
      | 5, 1 => exact w136_u0501
      | 5, 2 => exact w136_u0502
      | 5, 3 => exact w136_u0503
      | 5, 4 => exact w136_u0504
      | 5, 5 => exact absurd rfl hne
      | 5, 6 => exact w136_u0506
      | 5, 7 => exact w136_u0507
      | 5, 8 => exact w136_u0508
      | 5, 9 => exact w136_u0509
      | 5, 10 => exact w136_u0510
      | 5, 11 => exact w136_u0511
      | 5, 12 => exact w136_u0512
      | 5, 13 => exact w136_u0513
      | 5, 14 => exact w136_u0514
      | 6, 0 => exact w136_u0600
      | 6, 1 => exact w136_u0601
      | 6, 2 => exact w136_u0602
      | 6, 3 => exact w136_u0603
      | 6, 4 => exact w136_u0604
      | 6, 5 => exact w136_u0605
      | 6, 6 => exact absurd rfl hne
      | 6, 7 => exact w136_u0607
      | 6, 8 => exact w136_u0608
      | 6, 9 => exact w136_u0609
      | 6, 10 => exact w136_u0610
      | 6, 11 => exact w136_u0611
      | 6, 12 => exact w136_u0612
      | 6, 13 => exact w136_u0613
      | 6, 14 => exact w136_u0614
      | 7, 0 => exact w136_u0700
      | 7, 1 => exact w136_u0701
      | 7, 2 => exact w136_u0702
      | 7, 3 => exact w136_u0703
      | 7, 4 => exact w136_u0704
      | 7, 5 => exact w136_u0705
      | 7, 6 => exact w136_u0706
      | 7, 7 => exact absurd rfl hne
      | 7, 8 => exact w136_u0708
      | 7, 9 => exact w136_u0709
      | 7, 10 => exact w136_u0710
      | 7, 11 => exact w136_u0711
      | 7, 12 => exact w136_u0712
      | 7, 13 => exact w136_u0713
      | 7, 14 => exact w136_u0714
      | 8, 0 => exact w136_u0800
      | 8, 1 => exact w136_u0801
      | 8, 2 => exact w136_u0802
      | 8, 3 => exact w136_u0803
      | 8, 4 => exact w136_u0804
      | 8, 5 => exact w136_u0805
      | 8, 6 => exact w136_u0806
      | 8, 7 => exact w136_u0807
      | 8, 8 => exact absurd rfl hne
      | 8, 9 => exact w136_u0809
      | 8, 10 => exact w136_u0810
      | 8, 11 => exact w136_u0811
      | 8, 12 => exact w136_u0812
      | 8, 13 => exact w136_u0813
      | 8, 14 => exact w136_u0814
      | 9, 0 => exact w136_u0900
      | 9, 1 => exact w136_u0901
      | 9, 2 => exact w136_u0902
      | 9, 3 => exact w136_u0903
      | 9, 4 => exact w136_u0904
      | 9, 5 => exact w136_u0905
      | 9, 6 => exact w136_u0906
      | 9, 7 => exact w136_u0907
      | 9, 8 => exact w136_u0908
      | 9, 9 => exact absurd rfl hne
      | 9, 10 => exact w136_u0910
      | 9, 11 => exact w136_u0911
      | 9, 12 => exact w136_u0912
      | 9, 13 => exact w136_u0913
      | 9, 14 => exact w136_u0914
      | 10, 0 => exact w136_u1000
      | 10, 1 => exact w136_u1001
      | 10, 2 => exact w136_u1002
      | 10, 3 => exact w136_u1003
      | 10, 4 => exact w136_u1004
      | 10, 5 => exact w136_u1005
      | 10, 6 => exact w136_u1006
      | 10, 7 => exact w136_u1007
      | 10, 8 => exact w136_u1008
      | 10, 9 => exact w136_u1009
      | 10, 10 => exact absurd rfl hne
      | 10, 11 => exact w136_u1011
      | 10, 12 => exact w136_u1012
      | 10, 13 => exact w136_u1013
      | 10, 14 => exact w136_u1014
      | 11, 0 => exact w136_u1100
      | 11, 1 => exact w136_u1101
      | 11, 2 => exact w136_u1102
      | 11, 3 => exact w136_u1103
      | 11, 4 => exact w136_u1104
      | 11, 5 => exact w136_u1105
      | 11, 6 => exact w136_u1106
      | 11, 7 => exact w136_u1107
      | 11, 8 => exact w136_u1108
      | 11, 9 => exact w136_u1109
      | 11, 10 => exact w136_u1110
      | 11, 11 => exact absurd rfl hne
      | 11, 12 => exact w136_u1112
      | 11, 13 => exact w136_u1113
      | 11, 14 => exact w136_u1114
      | 12, 0 => exact w136_u1200
      | 12, 1 => exact w136_u1201
      | 12, 2 => exact w136_u1202
      | 12, 3 => exact w136_u1203
      | 12, 4 => exact w136_u1204
      | 12, 5 => exact w136_u1205
      | 12, 6 => exact w136_u1206
      | 12, 7 => exact w136_u1207
      | 12, 8 => exact w136_u1208
      | 12, 9 => exact w136_u1209
      | 12, 10 => exact w136_u1210
      | 12, 11 => exact w136_u1211
      | 12, 12 => exact absurd rfl hne
      | 12, 13 => exact w136_u1213
      | 12, 14 => exact w136_u1214
      | 13, 0 => exact w136_u1300
      | 13, 1 => exact w136_u1301
      | 13, 2 => exact w136_u1302
      | 13, 3 => exact w136_u1303
      | 13, 4 => exact w136_u1304
      | 13, 5 => exact w136_u1305
      | 13, 6 => exact w136_u1306
      | 13, 7 => exact w136_u1307
      | 13, 8 => exact w136_u1308
      | 13, 9 => exact w136_u1309
      | 13, 10 => exact w136_u1310
      | 13, 11 => exact w136_u1311
      | 13, 12 => exact w136_u1312
      | 13, 13 => exact absurd rfl hne
      | 13, 14 => exact w136_u1314
      | 14, 0 => exact w136_u1400
      | 14, 1 => exact w136_u1401
      | 14, 2 => exact w136_u1402
      | 14, 3 => exact w136_u1403
      | 14, 4 => exact w136_u1404
      | 14, 5 => exact w136_u1405
      | 14, 6 => exact w136_u1406
      | 14, 7 => exact w136_u1407
      | 14, 8 => exact w136_u1408
      | 14, 9 => exact w136_u1409
      | 14, 10 => exact w136_u1410
      | 14, 11 => exact w136_u1411
      | 14, 12 => exact w136_u1412
      | 14, 13 => exact w136_u1413
      | 14, 14 => exact absurd rfl hne

theorem prove_claim_20 : Audit.A2606.claim_20 := ⟨w136_lower20, w132_upper16⟩

end Sub.S9315
