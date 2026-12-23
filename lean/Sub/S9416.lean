import Mathlib
import Audit.A8889
import Audit.A8889s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9416

open Polynomial

set_option maxHeartbeats 1000000 in
lemma w495_quad (b d c : ℝ) (hd : d = b ^ 2 - 4 * c) (hd0 : 0 ≤ d) :
    X ^ 2 - C b * X + C c
      = (X - C ((b + Real.sqrt d) / 2)) * (X - C ((b - Real.sqrt d) / 2)) := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
  have hsum : (b + Real.sqrt d) / 2 + (b - Real.sqrt d) / 2 = b := by ring
  have hprod : (b + Real.sqrt d) / 2 * ((b - Real.sqrt d) / 2) = c := by
    have h1 : (b + Real.sqrt d) / 2 * ((b - Real.sqrt d) / 2)
        = (b ^ 2 - Real.sqrt d ^ 2) / 4 := by ring
    rw [h1, hs, hd]
    ring
  have hexp : (X - C ((b + Real.sqrt d) / 2)) * (X - C ((b - Real.sqrt d) / 2))
      = X ^ 2 - C ((b + Real.sqrt d) / 2 + (b - Real.sqrt d) / 2) * X
        + C ((b + Real.sqrt d) / 2 * ((b - Real.sqrt d) / 2)) := by
    simp only [C_add, C_mul]
    ring
  rw [hexp, hsum, hprod]

set_option maxHeartbeats 1000000 in
lemma w495_d_nonneg (n s : ℕ) (hs : 1 ≤ s) (hsn : s < n) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ ((n : ℝ) * a + s - 1) ^ 2 - 4 * s * a * ((s : ℝ) - 1)
      + 4 * s * ((n : ℝ) - s) * (1 - 2 * a) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsnR : (s : ℝ) + 1 ≤ n := by exact_mod_cast hsn
  have hsq : (0 : ℝ) ≤ ((n : ℝ) ^ 2 * a
      - (3 * n * s + n - 2 * (s : ℝ) ^ 2 - 2 * s)) ^ 2 := sq_nonneg _
  have hns : (0 : ℝ) ≤ (n : ℝ) - s := by linarith
  have hterm : (0 : ℝ) ≤ 4 * s * (n - s) * ((n : ℝ) - s - 1) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hns)
      (sq_nonneg _)
  have key : (n : ℝ) ^ 2 * (((n : ℝ) * a + s - 1) ^ 2
        - 4 * s * a * ((s : ℝ) - 1) + 4 * s * ((n : ℝ) - s) * (1 - 2 * a))
      = ((n : ℝ) ^ 2 * a - (3 * n * s + n - 2 * (s : ℝ) ^ 2 - 2 * s)) ^ 2
        + 4 * s * (n - s) * ((n : ℝ) - s - 1) ^ 2 := by ring
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
  have := add_nonneg hsq hterm
  rw [← key] at this
  exact (mul_nonneg_iff_of_pos_left hpos).mp this

set_option maxHeartbeats 1000000 in
theorem solution : Audit.A8889.claim_5 ↔ Audit.A8889s5.claim_1 := by
  constructor
  · intro h n s α hs hsn hα0 hα1
    obtain ⟨hd0, hpoly⟩ := h n s hs hsn α hα0 hα1
    have hmat : (fun i j : Fin n => if i = j then
          α * (if i.val < s then ((n - 1 : ℕ) : ℝ) else (s : ℝ))
        else if i.val < s ∨ j.val < s then 1 - α else 0)
        = (fun i j : Fin n => if i = j then
          α * (if i.val < s then (n : ℝ) - 1 else (s : ℝ))
        else if i.val < s ∨ j.val < s then 1 - α else 0) := by
      funext i j
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      by_cases hij : i = j <;> simp [hij, hcast]
    have hcast2 : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by
      rw [Nat.cast_sub (le_of_lt hsn)]
    show Matrix.charpoly _ = _
    rw [hmat, hpoly, mul_assoc]
    congr 1
    symm
    apply w495_quad _ _ _ _ hd0
    rw [hcast2]
    ring
  · intro h n s hs hsn α hα0 hα1
    have hpoly := h n s α hs hsn hα0 hα1
    have hmat : (fun i j : Fin n => if i = j then
          α * (if i.val < s then (n : ℝ) - 1 else (s : ℝ))
        else if i.val < s ∨ j.val < s then 1 - α else 0)
        = (fun i j : Fin n => if i = j then
          α * (if i.val < s then ((n - 1 : ℕ) : ℝ) else (s : ℝ))
        else if i.val < s ∨ j.val < s then 1 - α else 0) := by
      funext i j
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      by_cases hij : i = j <;> simp [hij, hcast]
    have hcast2 : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by
      rw [Nat.cast_sub (le_of_lt hsn)]
    refine ⟨w495_d_nonneg n s hs hsn α hα0 hα1, ?_⟩
    have hq := w495_quad ((n : ℝ) * α + s - 1)
      (((n : ℝ) * α + s - 1) ^ 2 - 4 * s * α * ((s : ℝ) - 1)
        + 4 * s * ((n : ℝ) - s) * (1 - 2 * α))
      ((s : ℝ) * α * ((s : ℝ) - 1) - (s : ℝ) * ((n - s : ℕ) : ℝ) * (1 - 2 * α))
      (by rw [hcast2]; ring) (w495_d_nonneg n s hs hsn α hα0 hα1)
    show Matrix.charpoly _ = _
    rw [hmat, hpoly, hq]
    exact (mul_assoc _ _ _).symm

end Sub.S9416
