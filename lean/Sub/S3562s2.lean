import Mathlib
import Audit.A3562
import Audit.A3562s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3562s2

open Audit.A3562 Audit.A3562s2

private theorem bits2 {p n : ℕ} (hp : 2 < p) :
    Function.Injective (@cubeSign p n) := by
  have d : (1 : ZMod p) ≠ -1 := by
    intro h
    have h0 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_two, one_add_one_eq_two.symm]
      exact eq_neg_iff_add_eq_zero.mp h
    have hv := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega
  intro x y e
  funext i
  have h := congrFun e i
  cases hx : x i <;> cases hy : y i <;> simp [cubeSign, hx, hy, d, Ne.symm d] at h ⊢

private theorem image2 {p n : ℕ} [Fact p.Prime] (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    cubeSign '' (↑(cubeInside W) : Set (Fin n → Bool)) =
      {x : Fin n → ZMod p | x ∈ W ∧ x ∈ pmCube n p} := by
  classical
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩
    refine ⟨by simpa [cubeInside] using h,?_⟩
    simp only [pmCube, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    cases hu : u i <;> simp [cubeSign, hu]
  · rintro ⟨hx,ht⟩
    simp only [pmCube, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    let u := fun i => decide (x i = 1)
    have h : cubeSign u = x := by
      funext i
      rcases ht i with a | a
      · simp [u, cubeSign, a]
      · by_cases e : x i = 1
        · simp [u, cubeSign, e]
        · simp [u, cubeSign, e, ← a]
    exact ⟨u, by simp [cubeInside,h,hx],h⟩

open Classical in
private theorem count2 {p n : ℕ} [Fact p.Prime] (hp : 2 < p)
    (W : Submodule (ZMod p) (Fin n → ZMod p)) :
    ((pmCube n p).filter (· ∈ W)).card = (cubeInside W).card := by
  classical
  have e : (pmCube n p).filter (· ∈ W) = (cubeInside W).image (@cubeSign p n) := by
    apply Finset.coe_injective
    rw [Finset.coe_image, image2]
    ext x
    simp [and_comm]
  rw [e, Finset.card_image_of_injective _ (bits2 hp)]

open Classical in
private theorem slice2 {n p : ℕ} [Fact p.Prime] (hp : 2 < p) (j : ℕ)
    [Fintype (Submodule (ZMod p) (Fin n → ZMod p))] :
    (∑ W ∈ combGrassmannian n p j, probAV n p W) =
      ∑ W : Submodule (ZMod p) (Fin n → ZMod p),
        if Module.finrank (ZMod p) W = n - 1 ∧
          Submodule.span (ZMod p) (cubeSign '' (↑(cubeInside W) : Set (Fin n → Bool))) = W ∧
          (2 : ℝ) ^ ((j : ℝ) / n - 1 / n) < (cubeInside W).card ∧
          ((cubeInside W).card : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / n)
        then randomSpanProbability W else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext W
    simp only [combGrassmannian, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, isNonTrivialHyperplane,
      Finset.mem_filter, Finset.mem_univ, true_and, image2, count2 hp, and_assoc]
  · intro W _
    rfl

open Classical in
private theorem cast2 (s : Finset ℕ) :
    (s >>= fun j => pure (j : ℝ) : Finset ℝ) = s.image Nat.cast := by
  change s.sup (fun j => {(j : ℝ)}) = _
  rw [Finset.sup_eq_biUnion]
  exact Finset.biUnion_singleton

theorem solution : Audit.A3562.claim_2 ↔ Audit.A3562s2.claim_1 := by
  classical
  constructor
  · intro h n p inst hn hp hnp a ha hb
    let _ : Fintype (Submodule (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
    have e := h n hn p hnp a ha hb
    simp_rw [slice2 hp] at e
    dsimp only
    rw [cast2, Finset.filter_image, Finset.sum_image (Nat.cast_injective (R := ℝ)).injOn]
    exact e
  · intro h n hn p inst hnp a ha hb
    by_cases hp : 2 < p
    · let _ : Fintype (Submodule (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
      simp_rw [slice2 hp]
      have e := h n p hn hp hnp a ha hb
      dsimp only at e
      rw [cast2, Finset.filter_image, Finset.sum_image (Nat.cast_injective (R := ℝ)).injOn] at e
      exact e
    have hn1 : n = 1 := by
      by_contra hne
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have hp2 : (p : ℝ) ≤ 2 := by exact_mod_cast (not_lt.mp hp)
      have hi : (n : ℝ) ≤ (n : ℝ)^((n : ℝ)/2) :=
        Real.self_le_rpow_of_one_le (by linarith) (by linarith)
      linarith
    subst n
    simp [Finset.filter_singleton, not_le.mpr hb, ha.le]

end Sub.S3562s2
