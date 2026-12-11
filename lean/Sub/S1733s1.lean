import Mathlib
import Audit.A1733
import Audit.A1733s1

set_option autoImplicit false

namespace Sub.S1733s1

theorem solution : Audit.A1733.claim_1 ↔ Audit.A1733s1.claim_1 := by
  have hpoch : ∀ (q : ℂ) (n : ℕ), Audit.A1733.qPochhammer q n = Audit.A1733s1.qPochhammer q q n := by
    intro q n
    induction n with
    | zero => simp [Audit.A1733.qPochhammer, Audit.A1733s1.qPochhammer]
    | succ n ih =>
      have e1 : Audit.A1733.qPochhammer q (n + 1) = Audit.A1733.qPochhammer q n * (1 - q ^ (n + 1)) := by
        simp [Audit.A1733.qPochhammer, List.range_succ]
      have e2 : Audit.A1733s1.qPochhammer q q (n + 1) = Audit.A1733s1.qPochhammer q q n * (1 - q * q ^ n) := by
        simp [Audit.A1733s1.qPochhammer, Finset.prod_range_succ]
      rw [e1, e2, ih, pow_succ]
      ring
  have hlist : ∀ (f : ℕ → ℂ) (n : ℕ), ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have hgauss : ∀ (q : ℂ) (N K : ℕ), Audit.A1733.gaussian q N K = Audit.A1733s1.qBinom q (N : ℤ) (K : ℤ) := by
    intro q N K
    by_cases h : K ≤ N
    · have hcond : (0 : ℤ) ≤ (K : ℤ) ∧ 0 ≤ (N : ℤ) - (K : ℤ) := by omega
      have ht : ((N : ℤ) - (K : ℤ)).toNat = N - K := by omega
      have hN : (N : ℤ).toNat = N := by omega
      have hK : (K : ℤ).toNat = K := by omega
      unfold Audit.A1733.gaussian Audit.A1733s1.qBinom
      rw [if_pos h, if_pos hcond, ht, hN, hK, hpoch q N, hpoch q K, hpoch q (N - K), mul_comm (Audit.A1733s1.qPochhammer q q (N - K)) (Audit.A1733s1.qPochhammer q q K)]
    · have hcond : ¬ ((0 : ℤ) ≤ (K : ℤ) ∧ 0 ≤ (N : ℤ) - (K : ℤ)) := by omega
      unfold Audit.A1733.gaussian Audit.A1733s1.qBinom
      rw [if_neg h, if_neg hcond]
  have hL : ∀ (m n : ℕ) (q : ℂ), 1 ≤ m →
      (∑ r ∈ Finset.range (n + 1), q ^ (Nat.choose (r + 1) 2) * Audit.A1733s1.qBinom q (2 * (m : ℤ) + (r : ℤ) - 1) (r : ℤ) * Audit.A1733s1.qBinom q (2 * (m : ℤ) + 2 * (n : ℤ)) ((n : ℤ) - (r : ℤ)) * Audit.A1733s1.qBinom (q ^ 2) ((m : ℤ) + (n : ℤ)) (n : ℤ)) =
      ((List.range (n + 1)).map (fun r => q ^ ((r + 1).choose 2) * Audit.A1733.gaussian q (2 * m + r - 1) r * Audit.A1733.gaussian q (2 * m + 2 * n) (n - r) * Audit.A1733.gaussian (q ^ 2) (m + n) n)).sum := by
    intro m n q hm
    rw [hlist]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have hrle : r ≤ n := by omega
    have e1 : Audit.A1733s1.qBinom q (2 * (m : ℤ) + (r : ℤ) - 1) (r : ℤ) = Audit.A1733.gaussian q (2 * m + r - 1) r := by
      have hg := hgauss q (2 * m + r - 1) r
      have eN : ((2 * m + r - 1 : ℕ) : ℤ) = 2 * (m : ℤ) + (r : ℤ) - 1 := by omega
      rw [eN] at hg
      exact hg.symm
    have e2 : Audit.A1733s1.qBinom q (2 * (m : ℤ) + 2 * (n : ℤ)) ((n : ℤ) - (r : ℤ)) = Audit.A1733.gaussian q (2 * m + 2 * n) (n - r) := by
      have hg := hgauss q (2 * m + 2 * n) (n - r)
      have eN : ((2 * m + 2 * n : ℕ) : ℤ) = 2 * (m : ℤ) + 2 * (n : ℤ) := by omega
      have eK : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := by omega
      rw [eN, eK] at hg
      exact hg.symm
    have e3 : Audit.A1733s1.qBinom (q ^ 2) ((m : ℤ) + (n : ℤ)) (n : ℤ) = Audit.A1733.gaussian (q ^ 2) (m + n) n := by
      have hg := hgauss (q ^ 2) (m + n) n
      have eN : ((m + n : ℕ) : ℤ) = (m : ℤ) + (n : ℤ) := by omega
      rw [eN] at hg
      exact hg.symm
    rw [e1, e2, e3]
  have hR : ∀ (m n : ℕ) (q : ℂ),
      (1 - q ^ (n + 1)) * Audit.A1733s1.qBinom q (2 * (m : ℤ) + 2 * (n : ℤ)) (2 * (n : ℤ) + 1) * Audit.A1733s1.qBinom q (2 * (n : ℤ) + 1) (n : ℤ) =
      (1 - q ^ (n + 1)) * Audit.A1733.gaussian q (2 * m + 2 * n) (2 * n + 1) * Audit.A1733.gaussian q (2 * n + 1) n := by
    intro m n q
    have e4 : Audit.A1733s1.qBinom q (2 * (m : ℤ) + 2 * (n : ℤ)) (2 * (n : ℤ) + 1) = Audit.A1733.gaussian q (2 * m + 2 * n) (2 * n + 1) := by
      have hg := hgauss q (2 * m + 2 * n) (2 * n + 1)
      have eN : ((2 * m + 2 * n : ℕ) : ℤ) = 2 * (m : ℤ) + 2 * (n : ℤ) := by omega
      have eK : ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by omega
      rw [eN, eK] at hg
      exact hg.symm
    have e5 : Audit.A1733s1.qBinom q (2 * (n : ℤ) + 1) (n : ℤ) = Audit.A1733.gaussian q (2 * n + 1) n := by
      have hg := hgauss q (2 * n + 1) n
      have eN : ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by omega
      rw [eN] at hg
      exact hg.symm
    rw [e4, e5]
  constructor
  · intro h
    intro q m n hq hm hn
    have h1 := h m n q hm hn hq
    unfold Audit.A1733.printedQLeft Audit.A1733.printedQRight at h1
    rw [hL m n q hm, hR m n q]
    exact h1
  · intro h
    intro m n q hm hn hq
    have h1 := h q m n hq hm hn
    unfold Audit.A1733.printedQLeft Audit.A1733.printedQRight
    rw [← hL m n q hm, ← hR m n q]
    exact h1

end Sub.S1733s1
