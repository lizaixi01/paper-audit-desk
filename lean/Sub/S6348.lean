import Mathlib
import Audit.A4123
import Audit.A4123s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6348

lemma crossX_iff_isCrossIntersecting (A B : Finset (Finset ℕ)) :
    Audit.A4123.crossX A B ↔ Audit.A4123s7.isCrossIntersecting A B := by
  unfold Audit.A4123.crossX Audit.A4123s7.isCrossIntersecting
  constructor
  · intro h X hX Y hY
    exact Finset.not_disjoint_iff_nonempty_inter.mp (h X hX Y hY)
  · intro h X hX Y hY
    exact Finset.not_disjoint_iff_nonempty_inter.mpr (h X hX Y hY)

lemma hitX_eq (n k r : ℕ) :
    Audit.A4123.hitX n k r =
      (Audit.A4123s7.kSubsets n k).filter (fun S => (Finset.Icc 1 r ∩ S).Nonempty) := by
  unfold Audit.A4123.hitX Audit.A4123.layer Audit.A4123.initialN Audit.A4123s7.kSubsets
  ext S
  simp only [Finset.mem_filter, Finset.not_disjoint_iff_nonempty_inter, Finset.inter_comm]

lemma equalityList5_iff (n k l r : ℕ) (c : ℝ) (A B : Finset (Finset ℕ)) :
    Audit.A4123.equalityList5 n k l r c A B ↔
      let m1 : ℝ := (n.choose k : ℝ) - ((n - r).choose k : ℝ) + c * ((n - r).choose (l - r) : ℝ)
      let m2 : ℝ := ((n - 1).choose (k - 1) : ℝ) + c * ((n - 1).choose (l - 1) : ℝ)
      (m1 ≥ m2 ∧ k + l < n ∧
        A = (Audit.A4123s7.kSubsets n k).filter (fun S => (Finset.Icc 1 r ∩ S).Nonempty) ∧
        B = (Audit.A4123s7.kSubsets n l).filter (fun S => Finset.Icc 1 r ⊆ S)) ∨
      (m1 ≤ m2 ∧ k + l < n ∧
        A = (Audit.A4123s7.kSubsets n k).filter (fun S => 1 ∈ S) ∧
        B = (Audit.A4123s7.kSubsets n l).filter (fun S => 1 ∈ S)) ∨
      (n = k + l ∧ c < 1 ∧ B.card = (n - r).choose (l - r) ∧
        A = Audit.A4123s7.kSubsets n k \ Audit.A4123s7.compFam n B) ∨
      (n = k + l ∧ c = 1 ∧ (n - r).choose (l - r) ≤ B.card ∧ B.card ≤ (n - 1).choose (l - 1) ∧
        A = Audit.A4123s7.kSubsets n k \ Audit.A4123s7.compFam n B) ∨
      (n = k + l ∧ c > 1 ∧ B.card = (n - 1).choose (l - 1) ∧
        A = Audit.A4123s7.kSubsets n k \ Audit.A4123s7.compFam n B) := by
  unfold Audit.A4123.equalityList5 Audit.A4123.part5 Audit.A4123.starPart5
    Audit.A4123.coreX Audit.A4123.fullStar Audit.A4123.complementPair5
    Audit.A4123.layer Audit.A4123.initialN Audit.A4123s7.kSubsets Audit.A4123s7.compFam
  rw [hitX_eq]
  rfl

lemma upper_bound_aux {n k l r : ℕ} {c : ℝ} {A B : Finset (Finset ℕ)}
    (hk : 1 ≤ k) (hr : 1 ≤ r) (hl : r ≤ l) (hn : k + l ≤ n) (hc : 0 < c)
    (hA : Audit.A4123.uniformFam n k A) (hB : Audit.A4123.uniformFam n l B)
    (hcr : Audit.A4123.crossX A B)
    (hlo : (n - r).choose (l - r) ≤ B.card) (hhi : B.card ≤ (n - 1).choose (l - 1)) :
    (A.card : ℝ) + c * (B.card : ℝ) ≤ Audit.A4123.opt5 n k l r c := by
  rw [Audit.A4123.opt5, Audit.A4123.part_rewrite5 hl (by omega), Audit.A4123.starPart5,
    ← Audit.A4123.star5 hk (by omega : k ≤ n),
    ← Audit.A4123.tail_eq5 (hr.trans hl) (by omega : l ≤ n)]
  apply Audit.A4123.weighted5 hn hk hr hl hc hA hB hcr
  · rwa [Audit.A4123.tail_eq5 hl (by omega)]
  · rwa [Audit.A4123.tail_eq5 (hr.trans hl) (by omega)]

theorem solution : Audit.A4123.claim_7 ↔ Audit.A4123s7.claim_1 := by
  constructor
  · intro h n k l r hk hr hl hn c hc A B hA hB hcr hlo hhi
    have hcr' : Audit.A4123.crossX A B := (crossX_iff_isCrossIntersecting A B).mpr hcr
    have hle := upper_bound_aux hk hr hl hn hc hA hB hcr' hlo hhi
    have heq := h n k l r c hk hn hr hl hc A B hA hB hcr' hlo hhi
    rw [equalityList5_iff] at heq
    exact ⟨hle, heq⟩
  · intro h n k l r c hk hn hr hl hc F G hF hG hcr hlo hhi
    have hcr' : Audit.A4123s7.isCrossIntersecting F G := (crossX_iff_isCrossIntersecting F G).mp hcr
    have heq := (h n k l r hk hr hl hn c hc F G hF hG hcr' hlo hhi).2
    rw [← equalityList5_iff] at heq
    exact heq

end Sub.S6348
