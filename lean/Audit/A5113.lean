import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5113

open scoped BigOperators

noncomputable def dft (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  ∑ t, f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
    (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def bernoulliProbabilityGeneric {G : Type*} [Fintype G]
    (τ : ℝ) (E : Finset G → Prop) : ℝ := by
  classical
  exact ∑ Ω : Finset G,
    if E Ω then τ ^ Ω.card * (1 - τ) ^ (Fintype.card G - Ω.card) else 0

noncomputable def periodicDifference {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (t : ZMod N) : ℂ := f t - f (t - 1)

noncomputable def tvNorm {N : ℕ} [NeZero N] (f : ZMod N → ℂ) : ℝ :=
  ∑ t, ‖periodicDifference f t‖

noncomputable def isUniqueTVMinimizer (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (f : ZMod N → ℂ) : Prop :=
  ∀ g : ZMod N → ℂ, (∀ k ∈ Ω, dft N g k = dft N f k) →
    tvNorm f ≤ tvNorm g ∧ (tvNorm g = tvNorm f → g = f)

noncomputable def bernoulliProb (N : ℕ) [NeZero N] (τ : ℝ)
    (E : Finset (ZMod N) → Prop) : ℝ := bernoulliProbabilityGeneric τ E

noncomputable def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M →
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ τ : ℝ, 0 < τ → τ < 1 →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
            (∑ t : ZMod N, f t = dft N f 0) →
            ((Finset.univ.filter (fun t : ZMod N => f t ≠ f (t - 1))).card : ℝ) ≤
              (1 / (29.6 * (M + 1))) * (1 + o N) * (Real.log (N : ℝ))⁻¹ * τ * (N : ℝ) →
            1 - C * (N : ℝ) ^ (-M) ≤
              bernoulliProb N τ (fun Ω => isUniqueTVMinimizer N Ω f)

theorem dft_constant_nonzero (N : ℕ) [NeZero N] (k : ZMod N) (hk : k ≠ 0) :
    dft N (fun _ => 1) k = 0 := by
  classical
  let z : ℂ := Complex.exp (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))
  have hz : IsPrimitiveRoot z N := by
    have h := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).inv
    rw [← Complex.exp_neg] at h
    dsimp [z]
    convert h using 1
    congr 1
    ring
  have hkval : k.val ≠ 0 := by
    intro h
    apply hk
    exact (ZMod.val_eq_zero k).mp h
  have hne : z ^ k.val ≠ 1 := hz.pow_ne_one_of_pos_of_lt hkval k.val_lt
  have hpow : (z ^ k.val) ^ N = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hsum : (∑ j ∈ Finset.range N, (z ^ k.val) ^ j) = 0 := by
    have h := geom_sum_mul (z ^ k.val) N
    rw [hpow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hterm (j : ℕ) :
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (j : ℂ) / (N : ℂ)) =
        (z ^ k.val) ^ j := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [dft, one_mul, hterm]
  have hs : (∑ t : ZMod N, (z ^ k.val) ^ t.val) =
      ∑ j ∈ Finset.range N, (z ^ k.val) ^ j := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact Fin.sum_univ_eq_sum_range _ _
  rw [hs, hsum]

theorem tv_event_requires_zero (N : ℕ) [NeZero N] (Ω : Finset (ZMod N))
    (h : isUniqueTVMinimizer N Ω (fun _ => 0)) : (0 : ZMod N) ∈ Ω := by
  classical
  by_contra hn
  have hg := h (fun _ => 1) (by
    intro k hk
    rw [dft_constant_nonzero N k (by intro he; subst k; exact hn hk)]
    simp [dft])
  have he := hg.2 (by simp [tvNorm, periodicDifference])
  have hh := congrFun he 0
  norm_num at hh

theorem bernoulli_contains {G : Type*} [Fintype G] [DecidableEq G] (a : G) (τ : ℝ) :
    bernoulliProbabilityGeneric τ (fun Ω => a ∈ Ω) = τ := by
  classical
  let s : Finset G := Finset.univ.erase a
  have ha : a ∉ s := Finset.notMem_erase a _
  have hu : insert a s = Finset.univ := Finset.insert_erase (Finset.mem_univ a)
  have hc : Fintype.card G = s.card + 1 := by
    rw [← Finset.card_univ, ← hu, Finset.card_insert_of_notMem ha]
  unfold bernoulliProbabilityGeneric
  rw [← Finset.powerset_univ]
  rw [← hu, Finset.sum_powerset_insert ha]
  have hn (Ω : Finset G) (hΩ : Ω ∈ s.powerset) : a ∉ Ω :=
    fun h => ha (Finset.mem_powerset.mp hΩ h)
  conv_lhs =>
    arg 1
    equals 0 =>
      apply Finset.sum_eq_zero
      intro Ω hΩ
      exact ite_eq_right (hn Ω hΩ)
  rw [zero_add]
  calc
    _ = τ * ∑ Ω ∈ s.powerset, τ ^ Ω.card * (1 - τ) ^ (s.card - Ω.card) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Ω hΩ
      have hn : a ∉ Ω := fun h => ha (Finset.mem_powerset.mp hΩ h)
      simp only [Finset.mem_insert_self, ite_true, Finset.card_insert_of_notMem hn, hc,
        Nat.add_sub_add_right, pow_succ]
      ring
    _ = τ := by rw [Finset.sum_pow_mul_eq_add_pow]; simp

theorem tv_probability_bound (N : ℕ) [NeZero N] (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    bernoulliProbabilityGeneric τ (fun Ω => isUniqueTVMinimizer N Ω (fun _ => 0)) ≤ τ := by
  classical
  calc
    _ ≤ bernoulliProbabilityGeneric τ (fun Ω => (0 : ZMod N) ∈ Ω) := by
      unfold bernoulliProbabilityGeneric
      apply Finset.sum_le_sum
      intro Ω hΩ
      by_cases he : isUniqueTVMinimizer N Ω (fun _ => 0)
      · simp [he, tv_event_requires_zero N Ω he]
      · simp only [he, ite_false]
        split_ifs <;> positivity
    _ = τ := bernoulli_contains (0 : ZMod N) τ

theorem refute_claim_1 : ¬ claim_1 := by
  classical
  intro h
  obtain ⟨o, ho, hτ⟩ := h 1 (by norm_num)
  obtain ⟨C, hC, hmain⟩ := hτ (1 / 2) (by norm_num) (by norm_num)
  have he : ∀ᶠ n in Filter.atTop, o n ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
    ho.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp he
  let N : ℕ := max n₀ (max 2 (Nat.ceil (2 * C) + 1))
  have hbase : max 2 (Nat.ceil (2 * C) + 1) ≤ N := le_max_right _ _
  have hN : 2 ≤ N := le_trans (le_max_left _ _) hbase
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hoN : 0 ≤ 1 + o N := by
    have hh := (hn₀ N (le_max_left _ _)).1
    linarith
  have hCN : 2 * C < (N : ℝ) := by
    have hc : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil _
    have hn : Nat.ceil (2 * C) + 1 ≤ N := le_trans (le_max_right _ _) hbase
    have hn' : (Nat.ceil (2 * C) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
    linarith
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hs : ((Finset.univ.filter (fun t : ZMod N => (0 : ℂ) ≠ 0)).card : ℝ) ≤
      (1 / (29.6 * ((1 : ℝ) + 1))) * (1 + o N) * (Real.log (N : ℝ))⁻¹ * (1 / 2) * (N : ℝ) := by
    have hz : (Finset.univ.filter (fun t : ZMod N => (0 : ℂ) ≠ 0)) = ∅ := by
      ext t
      simp
    rw [hz, Finset.card_empty, Nat.cast_zero]
    positivity
  have hh := hmain N (fun _ => 0) (by simp [dft]) hs
  have hb := tv_probability_bound N (1 / 2) (by norm_num) (by norm_num)
  change 1 - C * (N : ℝ) ^ (-(1 : ℝ)) ≤
    bernoulliProbabilityGeneric (1 / 2) (fun Ω => isUniqueTVMinimizer N Ω (fun _ => 0)) at hh
  rw [Real.rpow_neg_one] at hh
  have hhalf : C * (N : ℝ)⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ hNr).mpr
    linarith
  linarith

end Audit.A5113
