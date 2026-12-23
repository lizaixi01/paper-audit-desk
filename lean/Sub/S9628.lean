import Mathlib
import Audit.A7500

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9628

lemma aux7500_union_card (c : ℕ) : ∀ (t : ℕ) (S : ℕ → Set (ℝ × ℝ)),
    (∀ r, r < t → (S r).Finite) →
    (∀ r, r < t → (S r).ncard = c) →
    (∀ r r', r < t → r' < t → r ≠ r' → Disjoint (S r) (S r')) →
    (⋃ r ∈ Finset.range t, S r).ncard = t * c := by
  intro t
  induction t with
  | zero => intro S _ _ _; simp
  | succ t ih =>
    intro S hfin hcard hdisj
    have hsplit : (⋃ r ∈ Finset.range (t + 1), S r) =
        S t ∪ ⋃ r ∈ Finset.range t, S r := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨r, hr, hx⟩
        by_cases h : r = t
        · exact Or.inl (h ▸ hx)
        · exact Or.inr ⟨r, by omega, hx⟩
      · rintro (hx | ⟨r, hr, hx⟩)
        · exact ⟨t, by omega, hx⟩
        · exact ⟨r, by omega, hx⟩
    have hdisj' : Disjoint (S t) (⋃ r ∈ Finset.range t, S r) := by
      rw [Set.disjoint_iUnion₂_right]
      intro r hr
      have hr' : r < t := Finset.mem_range.mp (Finset.mem_coe.mp hr)
      exact hdisj t r (by omega) (by omega) (fun h => by omega)
    have hfinU : (⋃ r ∈ Finset.range t, S r).Finite := by
      apply Set.Finite.biUnion (Finset.finite_toSet (Finset.range t))
      intro r hr
      exact hfin r (by have hr' : r < t := Finset.mem_range.mp (Finset.mem_coe.mp hr); omega)
    rw [hsplit, Set.ncard_union_eq hdisj' (hfin t (by omega)) hfinU,
      hcard t (by omega),
      ih S (fun r hr => hfin r (by omega)) (fun r hr => hcard r (by omega))
        (fun r r' hr hr' h => hdisj r r' (by omega) (by omega) h)]
    ring

theorem prove_claim_8 : Audit.A7500.claim_8 := by
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn t S ht hfin hcard hdisj
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hunion : (⋃ r ∈ Finset.range t, S r).ncard =
      t * ⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ :=
    aux7500_union_card _ t S hfin hcard hdisj
  have htge : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ t := by
    rw [ht]
    exact Nat.le_ceil _
  have hcge : 2 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
      (⌈2 * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hprod : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) = n := by
    have h : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = n := by
      rw [← Real.rpow_add hnR]
      norm_num
    linarith [h]
  refine ⟨?_, hprod⟩
  rw [hunion]
  push_cast
  exact mul_le_mul htge hcge (by positivity) (by positivity)

end Sub.S9628
