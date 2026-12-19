import Audit.A6594
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Equiv.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7456

open Audit.A6594

private noncomputable def game (n : ℕ) (S : Finset (Fin (n+1))) : ℝ :=
  if (0 : Fin (n+1)) ∈ S then
    if (⟨n,Nat.lt_succ_self n⟩ : Fin (n+1)) ∈ S then 1 + (n : ℝ) else 1 - (n : ℝ)
  else 0

private noncomputable def draw (n : ℕ) := marginal (game n) 0

private theorem vals (n : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    draw n σ = if σ (Fin.last n) < σ 0 then 1 + (n : ℝ) else 1 - (n : ℝ) := by
  cases n with
  | zero => simp [draw, marginal, game]
  | succ n =>
    simp [draw, marginal, game, Fin.last]

private theorem meanEq (n : ℕ) (hn : 0 < n) : shapleyMean (draw n) = 1 := by
  let τ : Equiv.Perm (Fin (n+1)) := Equiv.swap (Fin.last n) 0
  have h : ∀ σ : Equiv.Perm (Fin (n+1)), draw n σ + draw n (σ * τ) = 2 := by
    intro σ
    have hne : σ (Fin.last n) ≠ σ 0 := σ.injective.ne (by
      intro he; have e := congrArg Fin.val he; simp at e; omega)
    simp only [vals, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rcases lt_or_gt_of_ne hne with hl | hl <;> simp [hl, not_lt.mpr hl.le] <;> ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun σ _ => h σ)
  have he : (∑ σ, draw n (σ * τ)) = ∑ σ, draw n σ := Equiv.sum_comp (Equiv.mulRight τ) (draw n)
  rw [Finset.sum_add_distrib, he] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold shapleyMean
  apply (div_eq_iff (by positivity : (Fintype.card (Equiv.Perm (Fin (n+1))) : ℝ) ≠ 0)).mpr
  linarith

private theorem rangeLower (n : ℕ) (hn : 0 < n) : 2 * (n : ℝ) ≤ spanMC (draw n) := by
  let τ := Equiv.swap (Fin.last n) (0 : Fin (n+1))
  have hi := Finset.le_sup' (draw n) (Finset.mem_univ τ)
  have lo := Finset.inf'_le (draw n) (Finset.mem_univ (1 : Equiv.Perm (Fin (n+1))))
  have lt : (0 : Fin (n+1)) < Fin.last n := hn
  rw [vals] at hi lo
  simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.Perm.one_apply,
    lt, ↓reduceIte] at hi lo
  have low : draw n 1 = 1 - (n:ℝ) := by
    rw [vals]
    split
    · rename_i h; exact (lt_asymm lt h).elim
    · rfl
  have low' := Finset.inf'_le (draw n) (Finset.mem_univ (1 : Equiv.Perm (Fin (n+1))))
  rw [low] at low'
  unfold spanMC
  linarith

private theorem tailOne (n : ℕ) (hn : 0 < n) : tailMC (draw n) 1 n = 1 := by
  have hall : ∀ ω : Fin 1 → Equiv.Perm (Fin (n+1)),
      (n : ℝ) ≤ |(∑ j, draw n (ω j)) / (↑(1:ℕ) : ℝ) - shapleyMean (draw n)| := by
    intro ω
    rw [meanEq n hn, Fin.sum_univ_one, Nat.cast_one, div_one, vals]
    split <;> simp [sub_eq_add_neg, add_assoc, add_comm]
  unfold tailMC
  dsimp only
  rw [Finset.filter_true_of_mem (fun ω _ => hall ω), Finset.card_univ, div_self (by positivity)]

theorem refute_claim_1 : ¬ Audit.A6594.claim_1 := by
  intro h
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have growth : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      |shapleyMean (draw n)| ≤ C * (spanMC (draw n) * (1/2) * Real.log ((n : ℝ)+1)) := by
    refine ⟨(Real.log 2)⁻¹, by positivity, 1, ?_⟩
    intro n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [meanEq n hn, abs_one, ← div_eq_inv_mul, le_div_iff₀ hlog, one_mul]
    have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ (n:ℝ)+1 by linarith)
    exact h2.trans (le_mul_of_one_le_left (hlog.le.trans h2) (by linarith [rangeLower n hn]))
  obtain ⟨c,d,hc,hd,hbound⟩ := h game (fun _ => 0) (fun _ => 1/2) (by intros; norm_num) growth
  obtain ⟨n,hn⟩ := exists_nat_gt (d / c)
  have hpos : 0 < n := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < d/c) hn)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have bound := hbound n (by change shapleyMean (draw n) ≠ 0; rw [meanEq n hpos]; norm_num)
    1 (by decide) n (by positivity)
  change tailMC (draw n) 1 n ≤ d * Real.exp (-c * (↑(1:ℕ) : ℝ) * (n:ℝ)^2 / shapleyMean (draw n)) at bound
  rw [tailOne n hpos, meanEq n hpos, Nat.cast_one, mul_one, div_one, neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at bound
  have hsq := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hc.le
  linarith [(div_lt_iff₀ hc).mp hn, Real.add_one_le_exp (c * (n:ℝ)^2)]

end Sub.S7456
