import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11446

-- [REPAIR] SAFE_GENERALIZATION: Allow arbitrary fibers, gradients, sizes and retractions. Require A2 only on active steps, allow any padding after exit and prove first exit and stepwise monotonicity.
-- Specialize M to the manifold, T p to its tangent space, grad p to grad f(p),
-- size p to the metric norm, dom p to the whole space or the allowed ball,
-- and retr p to the given retraction on that domain. The starting point is x 0.
-- Only steps reached by the while loop must satisfy the update and decrease.
def claim_1 : Prop :=
  ∀ (M : Type) (T : M → Type) (f : M → ℝ) (grad : ∀ p, T p)
    (size : ∀ p, T p → ℝ) (dom : ∀ p, T p → Prop)
    (retr : ∀ p, {v : T p // dom p v} → M)
    (x : ℕ → M) (fstar c c' ε : ℝ),
    let g := fun p => size p (grad p)
    let step := fun k : ℕ =>
      (∃ η : {v : T (x k) // dom (x k) v}, x (k + 1) = retr (x k) η) ∧
      min (c * g (x k)) c' * g (x k) ≤ f (x k) - f (x (k + 1))
    0 < ε → 0 < c → 0 < c' → (∀ p, fstar ≤ f p) →
    (∀ k, (∀ j ≤ k, ε < g (x j)) → step k) →
    ∃ (n : ℕ) (y : M), y = x n ∧ g y ≤ ε ∧ f y ≤ f (x 0) ∧
      (∀ j < n, ε < g (x j) ∧ step j ∧ f (x (j + 1)) ≤ f (x j)) ∧
      (ε ≤ c' / c → n ≤ ⌈(f (x 0) - fstar) / c * (1 / ε ^ 2)⌉₊) ∧
      (c' / c < ε → n ≤ ⌈(f (x 0) - fstar) / c' * (1 / ε)⌉₊)

theorem prove_claim_1 : claim_1 := by
  classical
  intro M T f grad size dom retr x fstar c c' ε g step hε hc hc' lower run
  let d := min (c * ε) c' * ε
  have hm : 0 < min (c * ε) c' := lt_min (mul_pos hc hε) hc'
  have hd : 0 < d := mul_pos hm hε
  have drop (k : ℕ) (active : ∀ j ≤ k, ε < g (x j)) :
      d ≤ f (x k) - f (x (k + 1)) := by
    have hk := (active k le_rfl).le
    have hmin : min (c * ε) c' ≤ min (c * g (x k)) c' :=
      min_le_min (mul_le_mul_of_nonneg_left hk hc.le) le_rfl
    exact (mul_le_mul hmin hk hε.le (hm.le.trans hmin)).trans (run k active).2
  -- Telescope only through executed iterations.
  have spent (k : ℕ) (before : ∀ j < k, ε < g (x j)) :
      (k : ℝ) * d ≤ f (x 0) - f (x k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have prev := ih (fun j hj => before j (Nat.lt_succ_of_lt hj))
      have last := drop k (fun j hj => before j (Nat.lt_succ_of_le hj))
      exact (add_le_add prev last).trans_eq (sub_add_sub_cancel _ _ _)
  let budget := (f (x 0) - fstar) / d
  have bound (k : ℕ) (before : ∀ j < k, ε < g (x j)) : (k : ℝ) ≤ budget :=
    (le_div_iff₀ hd).mpr ((spent k before).trans (sub_le_sub_left (lower (x k)) _))
  have exits : ∃ k, g (x k) ≤ ε := by
    by_contra never
    have impossible := bound (⌈budget⌉₊ + 1)
      (fun j _ => lt_of_not_ge (fun hj => never ⟨j, hj⟩))
    rw [Nat.cast_add, Nat.cast_one] at impossible
    exact (not_lt_of_ge impossible) ((Nat.le_ceil budget).trans_lt (lt_add_one _))
  let n := Nat.find exits
  have before (j : ℕ) (hj : j < n) : ε < g (x j) := lt_of_not_ge (Nat.find_min exits hj)
  have hn : n ≤ ⌈budget⌉₊ := Nat.cast_le.mp ((bound n before).trans (Nat.le_ceil budget))
  refine ⟨n, x n, rfl, Nat.find_spec exits, ?_, ?_, ?_, ?_⟩
  · exact sub_nonneg.mp ((mul_nonneg (Nat.cast_nonneg n) hd.le).trans (spent n before))
  · intro j hj
    have active : ∀ i ≤ j, ε < g (x i) := fun i hi => before i (hi.trans_lt hj)
    exact ⟨before j hj, run j active, sub_nonneg.mp (hd.le.trans (drop j active))⟩
  · intro small
    have h : c * ε ≤ c' := by
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp small
    dsimp [budget, d] at hn
    rw [min_eq_left h, mul_assoc, ← pow_two] at hn
    rw [div_mul_div_comm, mul_one]
    exact hn
  · intro large
    have h : c' ≤ c * ε := by
      rw [mul_comm]
      exact ((div_lt_iff₀ hc).mp large).le
    dsimp [budget, d] at hn
    rw [min_eq_right h] at hn
    rw [div_mul_div_comm, mul_one]
    exact hn

end Audit.A11446
