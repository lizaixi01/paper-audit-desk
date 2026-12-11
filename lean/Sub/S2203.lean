import Mathlib
import Audit.A1704

set_option autoImplicit false

namespace Sub.S2203

open Finset

lemma inner_eq_sum1704 {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  simp [mul_comm]

lemma key_identity1704 {ι : Type*} [DecidableEq ι] {n : ℕ} (s : Finset ι) (g : ι → ℝ)
    (x : ι → Fin n → ℝ) (t : Fin n → ℝ) :
    ∑ i ∈ s, g i * (∑ j, x i j * t j) ^ 2
      = ∑ j, ∑ k, (∑ i ∈ s, g i * (x i j * x i k)) * (t j * t k) := by
  have h1 : ∀ i ∈ s, g i * (∑ j, x i j * t j) ^ 2
      = ∑ j, ∑ k, (g i * (x i j * x i k)) * (t j * t k) := by
    intro i _
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]

lemma sum_range_1704 (n : ℕ) :
    (∑ i ∈ Finset.range n, (n - i)) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hterm : (∑ i ∈ Finset.range n, ((n + 1) - (i + 1)))
        = ∑ i ∈ Finset.range n, (n - i) := by
      apply Finset.sum_congr rfl
      intro i _
      omega
    rw [hterm, ih]
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

lemma card_pairs1704 (n : ℕ) :
    Fintype.card (Σ i : Fin n, Fin (n - i.val)) = n * (n + 1) / 2 := by
  calc Fintype.card (Σ i : Fin n, Fin (n - i.val))
      = ∑ i : Fin n, (n - i.val) := by
        rw [Fintype.card_sigma]
        apply Finset.sum_congr rfl
        intro i _
        exact Fintype.card_fin (n - i.val)
    _ = ∑ i ∈ Finset.range n, (n - i) :=
        Fin.sum_univ_eq_sum_range (fun i => n - i) n
    _ = n * (n + 1) / 2 := sum_range_1704 n

noncomputable def outerCode1704 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (Σ i : Fin n, Fin (n - i.val)) → ℝ :=
  fun p => x p.1 * x ⟨p.1.val + p.2.val, by have h := p.2.isLt; omega⟩

lemma outerCode1704_apply_of_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {j k : Fin n} (h : j.val ≤ k.val) :
    outerCode1704 x ⟨j, ⟨k.val - j.val, by have hk := k.isLt; omega⟩⟩ = x j * x k := by
  have hidx : (⟨j.val + (k.val - j.val), by have hk := k.isLt; omega⟩ : Fin n) = k := by
    apply Fin.ext
    dsimp only
    omega
  unfold outerCode1704
  rw [hidx]

theorem solution : Audit.A1704.claim_1 := by
  intro n X α hα0 hα1 hnorm hpair
  classical
  have hLI : LinearIndependent ℝ (fun x : ↥X => outerCode1704 x.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hle : ∀ {j k : Fin n}, j.val ≤ k.val →
        (∑ x : ↥X, g x * (x.val j * x.val k)) = 0 := by
      intro j k hjk
      have h := congr_fun hg ⟨j, ⟨k.val - j.val, by have hk := k.isLt; omega⟩⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      exact (outerCode1704_apply_of_le x.val hjk).symm
    have hcoeff : ∀ j k : Fin n, (∑ x : ↥X, g x * (x.val j * x.val k)) = 0 := by
      intro j k
      rcases le_total j.val k.val with hjk | hjk
      · exact hle hjk
      · rw [← hle hjk]
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        ring
    have hB : ∀ w : ↥X, ∑ x : ↥X, g x * (inner ℝ x.val w.val) ^ 2 = 0 := by
      intro w
      calc ∑ x : ↥X, g x * (inner ℝ x.val w.val) ^ 2
          = ∑ x : ↥X, g x * (∑ j, x.val j * w.val j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x _
            rw [inner_eq_sum1704]
        _ = ∑ j, ∑ k, (∑ x : ↥X, g x * (x.val j * x.val k)) * (w.val j * w.val k) :=
            key_identity1704 Finset.univ g (fun x j => x.val j) (fun j => w.val j)
        _ = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            apply Finset.sum_eq_zero
            intro k _
            rw [hcoeff j k, zero_mul]
    have hstar : ∀ w : ↥X, g w + α ^ 2 * ((∑ x : ↥X, g x) - g w) = 0 := by
      intro w
      have hw := hB w
      rw [← Finset.add_sum_erase Finset.univ
        (fun x : ↥X => g x * (inner ℝ x.val w.val) ^ 2) (Finset.mem_univ w)] at hw
      have hww : inner ℝ w.val w.val = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm w.val w.property]
        norm_num
      rw [hww] at hw
      have herase : ∑ x ∈ Finset.univ.erase w, g x * (inner ℝ x.val w.val) ^ 2
          = α ^ 2 * ∑ x ∈ Finset.univ.erase w, g x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
        have hvalne : x.val ≠ w.val := fun h => hxw (Subtype.ext h)
        have hsq : (inner ℝ x.val w.val) ^ 2 = α ^ 2 := by
          rcases hpair x.val x.property w.val w.property hvalne with h | h <;>
            rw [h] <;> ring
        rw [hsq]
        ring
      rw [herase] at hw
      have hsplit : (∑ x : ↥X, g x) = g w + ∑ x ∈ Finset.univ.erase w, g x :=
        (Finset.add_sum_erase Finset.univ g (Finset.mem_univ w)).symm
      rw [hsplit]
      linear_combination hw
    intro w
    by_cases hαz : α = 0
    · have h := hstar w
      rw [hαz] at h
      simp at h
      exact h
    · have hα2lt : α ^ 2 < 1 := by
        have hprod : (0 : ℝ) < (1 - α) * (1 + α) :=
          mul_pos (by linarith) (by linarith)
        nlinarith [hprod]
      have hcoeff_ne : (1 - α ^ 2) ≠ 0 := ne_of_gt (by linarith)
      have heq : ∀ v : ↥X, (1 - α ^ 2) * (g v) = -α ^ 2 * (∑ x : ↥X, g x) := by
        intro v
        linear_combination (hstar v)
      have hall : ∀ v : ↥X, g v = g w := by
        intro v
        have htmp : (1 - α ^ 2) * (g v) = (1 - α ^ 2) * (g w) := by
          rw [heq v, heq w]
        exact mul_left_cancel₀ hcoeff_ne htmp
      have hS : (∑ x : ↥X, g x) = (X.card : ℝ) * (g w) := by
        calc (∑ x : ↥X, g x) = ∑ _x : ↥X, g w :=
              Finset.sum_congr rfl (fun v _ => hall v)
          _ = (X.card : ℝ) * (g w) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hcoeff2_ne : ((1 - α ^ 2) + (X.card : ℝ) * α ^ 2) ≠ 0 := by
        have hcard : (0 : ℝ) ≤ (X.card : ℝ) * α ^ 2 := by positivity
        exact ne_of_gt (by linarith)
      have hzero : ((1 - α ^ 2) + (X.card : ℝ) * α ^ 2) * (g w) = 0 := by
        have h := heq w
        rw [hS] at h
        linear_combination h
      exact (mul_eq_zero.mp hzero).resolve_left hcoeff2_ne
  have hcard := hLI.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, card_pairs1704, Fintype.card_coe] at hcard
  exact hcard

end Sub.S2203
