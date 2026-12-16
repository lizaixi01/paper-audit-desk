import Mathlib
import Audit.A3647
import Audit.A3647s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3647s20

private lemma expect_adjT_eq (n : ℕ) (i j : Fin n) (hij : i < j) (k : ℕ) :
    Finset.univ.expect (fun w : Audit.A3647.Toss n => Audit.A3647.adjT w i j ^ (2 * k)) =
      (0 : ℝ) ^ (2 * k) * (1 / 2) + (1 : ℝ) ^ (2 * k) * (1 / 2) := by
  let e : Audit.A3647.Up n := ⟨(i, j), hij⟩
  have hadj : ∀ w : Audit.A3647.Toss n,
      Audit.A3647.adjT w i j = if w e = true then (1 : ℝ) else 0 := by
    intro w
    unfold Audit.A3647.adjT Audit.A3647.adjacency
    rw [SimpleGraph.adjMatrix_apply]
    simp [Audit.A3647.graphOf, Audit.A3647.linked, hij, e]
  simp_rw [hadj]
  let flipFn : Audit.A3647.Toss n → Audit.A3647.Toss n :=
    fun w x => if x = e then !(w x) else w x
  have hflip_inv : Function.Involutive flipFn := by
    intro w
    funext x
    dsimp [flipFn]
    split_ifs <;> simp
  let flipEquiv : Audit.A3647.Toss n ≃ Audit.A3647.Toss n :=
    hflip_inv.toPerm
  have hsum_eq :
      (∑ w : Audit.A3647.Toss n, (if flipFn w e = true then (1 : ℝ) else 0) ^ (2 * k)) =
        ∑ w : Audit.A3647.Toss n, (if w e = true then (1 : ℝ) else 0) ^ (2 * k) :=
    Equiv.sum_comp flipEquiv (fun w => (if w e = true then (1 : ℝ) else 0) ^ (2 * k))
  have hpair : ∀ w : Audit.A3647.Toss n,
      (if w e = true then (1 : ℝ) else 0) ^ (2 * k) +
        (if flipFn w e = true then (1 : ℝ) else 0) ^ (2 * k) =
        (0 : ℝ) ^ (2 * k) + (1 : ℝ) ^ (2 * k) := by
    intro w
    dsimp [flipFn]
    by_cases hw : w e = true <;> simp [hw, add_comm]
  have hexp_add :
      Finset.univ.expect (fun w : Audit.A3647.Toss n => (if w e = true then (1 : ℝ) else 0) ^ (2 * k)) +
        Finset.univ.expect (fun w : Audit.A3647.Toss n => (if w e = true then (1 : ℝ) else 0) ^ (2 * k)) =
        (0 : ℝ) ^ (2 * k) + (1 : ℝ) ^ (2 * k) := by
    rw [Finset.expect_eq_sum_div_card]
    conv_lhs =>
      rhs
      rw [← hsum_eq]
    have h1 :
        (∑ w : Audit.A3647.Toss n, (if w e = true then (1 : ℝ) else 0) ^ (2 * k)) /
            ((Finset.univ : Finset (Audit.A3647.Toss n)).card : ℝ) +
          (∑ w : Audit.A3647.Toss n, (if flipFn w e = true then (1 : ℝ) else 0) ^ (2 * k)) /
            ((Finset.univ : Finset (Audit.A3647.Toss n)).card : ℝ) =
          (∑ w : Audit.A3647.Toss n,
            ((if w e = true then (1 : ℝ) else 0) ^ (2 * k) +
              (if flipFn w e = true then (1 : ℝ) else 0) ^ (2 * k))) /
            ((Finset.univ : Finset (Audit.A3647.Toss n)).card : ℝ) := by
      rw [← add_div, ← Finset.sum_add_distrib]
    rw [h1]
    rw [Finset.sum_congr rfl (fun w _ => hpair w)]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Audit.A3647.Toss n)).card : ℝ) ≠ 0 := by
      rw [Finset.card_univ]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_div_cancel_left₀ _ hcard
  linarith

theorem solution : Audit.A3647.claim_20 ↔ Audit.A3647s20.claim_1 := by
  unfold Audit.A3647.claim_20 Audit.A3647s20.claim_1
  constructor
  · intro h n i j k hi hij hj hk
    have h1 : i - 1 < n := by omega
    have h2 : j - 1 < n := by omega
    have hij' : (⟨i - 1, h1⟩ : Fin n) < ⟨j - 1, h2⟩ := by
      rw [Fin.lt_def]
      dsimp
      omega
    have hclaim := h n ⟨i - 1, h1⟩ ⟨j - 1, h2⟩ hij' k hk
    rw [expect_adjT_eq n ⟨i - 1, h1⟩ ⟨j - 1, h2⟩ hij' k] at hclaim
    rw [hclaim]
    rw [div_pow, one_pow, one_div]
  · intro h n i j hij k hk
    have hi1 : 1 ≤ (i : ℕ) + 1 := by omega
    have hij1 : (i : ℕ) + 1 < (j : ℕ) + 1 := by
      rw [Fin.lt_def] at hij
      omega
    have hj1 : (j : ℕ) + 1 ≤ n := by omega
    have hclaim := h n ((i : ℕ) + 1) ((j : ℕ) + 1) k hi1 hij1 hj1 hk
    rw [expect_adjT_eq n i j hij k]
    rw [hclaim]
    rw [div_pow, one_pow, one_div]

end Sub.S3647s20
