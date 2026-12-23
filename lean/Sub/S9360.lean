import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9360

open Audit.A7572

theorem prove_claim_3 : Audit.A7572.claim_3 := by
  intro n X hcard hsupp
  -- two points of X with the same parity vector
  have hlt : (Finset.univ : Finset (Fin n → ZMod 2)).card < X.card := by
    have h1 : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by simp
    omega
  obtain ⟨x, hxX, y, hyX, hxy, hpar⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun z : ZPoint n => fun i => (z i : ZMod 2))
      (fun z _ => Finset.mem_univ _)
  have heven : ∀ i, ∃ t : ℤ, x i + y i = 2 * t := by
    intro i
    have hi : (x i : ZMod 2) = (y i : ZMod 2) := congrFun hpar i
    have hmod : x i ≡ y i [ZMOD 2] :=
      (ZMod.intCast_eq_intCast_iff (x i) (y i) 2).mp hi
    have : Even (x i + y i) := by
      rw [Int.even_iff]
      have h1 : (x i + y i) % 2 = (y i + y i) % 2 := by
        exact Int.ModEq.add_right (y i) hmod
      rw [h1]
      have : y i + y i = 2 * y i := by ring
      rw [this]
      omega
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by omega⟩
  choose z hz using heven
  refine ⟨z, ?_, ?_⟩
  · -- midpoint lies in the convex hull
    have hmid : realPt z = (1 / 2 : ℝ) • realPt x + (1 / 2 : ℝ) • realPt y := by
      funext i
      simp only [realPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hi := hz i
      have hiR : (x i : ℝ) + (y i : ℝ) = 2 * (z i : ℝ) := by
        exact_mod_cast hi
      linarith
    unfold inHull
    rw [hmid]
    apply convex_convexHull ℝ _
    · exact subset_convexHull ℝ _ ⟨x, hxX, rfl⟩
    · exact subset_convexHull ℝ _ ⟨y, hyX, rfl⟩
    · norm_num
    · norm_num
    · norm_num
  · -- midpoint cannot lie in X, by supportedness
    intro hzX
    obtain ⟨f, hf⟩ := hsupp z hzX
    have hxz : x ≠ z := by
      intro h
      apply hxy
      funext i
      have hi := hz i
      rw [← h] at hi
      omega
    have hyz : y ≠ z := by
      intro h
      apply hxy
      funext i
      have hi := hz i
      rw [← h] at hi
      omega
    have hfx : f (realPt x) < f (realPt z) := hf x hxX hxz
    have hfy : f (realPt y) < f (realPt z) := hf y hyX hyz
    have hmid : realPt z = (1 / 2 : ℝ) • realPt x + (1 / 2 : ℝ) • realPt y := by
      funext i
      simp only [realPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hi := hz i
      have hiR : (x i : ℝ) + (y i : ℝ) = 2 * (z i : ℝ) := by
        exact_mod_cast hi
      linarith
    have hfmid : f (realPt z) =
        (1 / 2 : ℝ) * f (realPt x) + (1 / 2 : ℝ) * f (realPt y) := by
      rw [hmid, map_add, map_smul, map_smul]
      simp [smul_eq_mul]
    linarith

end Sub.S9360
