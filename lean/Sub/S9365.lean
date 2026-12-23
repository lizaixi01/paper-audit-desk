import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9365

open Audit.A7572

theorem prove_claim_12 : Audit.A7572.claim_12 := by
  classical
  intro n k ι _inst X Z _hconv hbdd _hcard hcommon
  obtain ⟨i0, hi0⟩ := hbdd
  obtain ⟨r, hr⟩ := hi0.subset_closedBall (0 : Vect n)
  -- integer points of the bounded set X i0 lie in a finite box
  set box : Finset (ZPoint n) :=
    Fintype.piFinset
      (fun _ : Fin n => Finset.Icc (-(⌈r⌉₊ : ℤ)) (⌈r⌉₊ : ℤ)) with hbox
  set T : Finset (ZPoint n) := box.filter (fun z => realPt z ∈ X i0) with hT
  have hmemT : ∀ z : ZPoint n, realPt z ∈ X i0 → z ∈ T := by
    intro z hz
    rw [hT, Finset.mem_filter]
    refine ⟨?_, hz⟩
    rw [hbox, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hdist : dist (realPt z) (0 : Vect n) ≤ r := hr hz
    have hnorm : ‖realPt z‖ ≤ r := by
      simpa [dist_eq_norm] using hdist
    have hcoord : |(z i : ℝ)| ≤ r := by
      have h1 : ‖realPt z i‖ ≤ ‖realPt z‖ := norm_le_pi_norm (realPt z) i
      have h2 : ‖realPt z i‖ = |(z i : ℝ)| := by
        simp [realPt, Real.norm_eq_abs]
      linarith
    have hceil : |(z i : ℝ)| ≤ (⌈r⌉₊ : ℝ) :=
      le_trans hcoord (Nat.le_ceil r)
    have habs : |z i| ≤ (⌈r⌉₊ : ℤ) := by
      have h3 : ((|z i| : ℤ) : ℝ) ≤ ((⌈r⌉₊ : ℤ) : ℝ) := by
        push_cast
        exact hceil
      exact_mod_cast h3
    exact abs_le.mp habs
  -- every point of T outside Z is excluded by some member of the family
  have hex : ∀ z : ZPoint n, ∃ i : ι, z ∈ T → z ∉ Z → realPt z ∉ X i := by
    intro z
    by_cases hz : z ∈ T ∧ z ∉ Z
    · have hznot : z ∉ common X Set.univ := by
        rw [hcommon]
        simp only [Finset.mem_coe]
        exact hz.2
      simp only [common, Set.mem_setOf_eq, Set.mem_univ, forall_const] at hznot
      push_neg at hznot
      obtain ⟨i, hi⟩ := hznot
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨i0, fun hTz hZz => absurd ⟨hTz, hZz⟩ hz⟩
  choose f hf using hex
  refine ⟨insert i0 (T.image f), ?_⟩
  ext z
  constructor
  · intro hz
    have hzi0 : realPt z ∈ X i0 := by
      have h := hz i0 (by simp)
      exact h
    have hzT : z ∈ T := hmemT z hzi0
    by_contra hzZ
    simp only [Finset.mem_coe] at hzZ
    have hfz : realPt z ∉ X (f z) := hf z hzT hzZ
    apply hfz
    apply hz (f z)
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe]
    exact Or.inr ⟨z, hzT, rfl⟩
  · intro hz
    simp only [Finset.mem_coe] at hz
    have hzcommon : z ∈ common X Set.univ := by
      rw [hcommon]
      exact Finset.mem_coe.mpr hz
    intro i _hi
    exact hzcommon i (Set.mem_univ i)

end Sub.S9365
