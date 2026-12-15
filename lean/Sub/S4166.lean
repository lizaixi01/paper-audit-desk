import Audit.A4128
import Audit.A4128s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4166

open Audit.A4128 Audit.A4128s1
open scoped Classical
open Finset SimpleGraph Matrix

theorem avoid_zero {n : ℕ} (S : Finset (Fin n → ℝ)) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ v ∈ S, f v = 0 → v = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert v S _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases hv : v = 0
    · exact ⟨f,fun w hw h => (mem_insert.mp hw).elim (fun t => t.trans hv) (fun t => hf w t h)⟩
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! he
      exact hv (funext he)
    let g : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset <|
      (insert v S).image (fun w => - f w / g w)
    refine ⟨f + r • g,?_⟩
    intro w hw h
    change f w + r * g w = 0 at h
    by_cases h0 : g w = 0
    · have hne : w ≠ v := by rintro rfl; exact hi h0
      exact hf w (mem_of_mem_insert_of_ne hw hne) (by simpa [h0] using h)
    exfalso
    apply hr
    exact mem_image.mpr ⟨w,hw,((eq_div_iff h0).mpr (by linarith)).symm⟩

theorem separating_form {n : ℕ} (S : Finset (Fin n → ℝ)) :
    ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, Set.InjOn f (S : Set (Fin n → ℝ)) := by
  obtain ⟨f,hf⟩ := avoid_zero ((S ×ˢ S).image (fun t => t.1 - t.2))
  refine ⟨f,?_⟩
  intro x hx y hy e
  exact sub_eq_zero.mp (hf _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    (by simp [map_sub,e]))

theorem solution : Audit.A4128.claim_1 ↔ Audit.A4128s1.claim_1 := by
  constructor
  · rintro ⟨n,_,X,Y,ne,bal⟩
    let S := (X+Y).toFinset
    obtain ⟨f,hf⟩ := separating_form S
    refine ⟨X.map f,Y.map f,?_,?_⟩
    · intro bad
      let g := Function.invFunOn f (S : Set (Fin n → ℝ))
      have inv (U : Multiset (Fin n → ℝ)) (h : ∀ u ∈ U, u ∈ S) :
          (U.map f).map g = U := by
        rw [Multiset.map_map]
        exact (Multiset.map_congr (rfl : U = U) (g := id)
          (fun u hu => hf.leftInvOn_invFunOn (h u hu))).trans (Multiset.map_id _)
      apply ne
      calc
        X = (X.map f).map g := (inv _ (by intro u hu; simp [S,hu])).symm
        _ = (Y.map f).map g := by rw [bad]
        _ = Y := inv _ (by intro u hu; simp [S,hu])
    · intro m W
      unfold pool
      rw [Multiset.map_map, Multiset.map_map]
      exact bal m (W.comp f)
  · rintro ⟨X,Y,ne,bal⟩
    let g : ℝ →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.pi fun _ => LinearMap.id
    have hin : Function.Injective g := fun _ _ e => congrFun e 0
    refine ⟨1,by decide,X.map g,Y.map g,fun he => ne (Multiset.map_injective hin he),?_⟩
    intro m W
    rw [Multiset.map_map, Multiset.map_map]
    exact bal m (W.comp g)

end Sub.S4166
