import Mathlib
import Audit.A2739
import Audit.A2739s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2739s1

open Audit.A2739
open Audit.A2739s1

theorem changeReal {K E : Type} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
    (x y : E) : RCLike.re (auditInner K x y) = RCLike.re (inner K x y) := by
  exact inner_re_symm (𝕜 := K) y x

theorem changeGap {K : Type} [RCLike K] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace K E] (x y : E) :
    auditGap K x y = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖inner K x y‖ ^ 2 := by
  unfold auditGap auditInner
  rw [norm_inner_symm (𝕜 := K) y x]

theorem solution : Audit.A2739.claim_1 ↔ Audit.A2739s1.claim_1 := by
  constructor
  · intro h
    constructor
    · intro K iK E iE ip A a x y
      have p := (h K).1 E a A x y
      rw [changeReal (K := K), changeGap (K := K)] at p
      exact ⟨p.1, fun z => p.2 (z.elim id p.1.mpr)⟩
    · intro C _ hb
      apply (h ℝ).2 C
      intro E iE ip a A x y hr
      rw [changeReal (K := ℝ)] at hr
      rw [changeGap (K := ℝ)]
      exact hb ℝ E A a x y hr
  · intro h K iK
    constructor
    · intro E iE ip a A x y
      have p := h.1 K E A a x y
      rw [changeReal (K := K), changeGap (K := K)]
      exact ⟨p.1, fun z => p.2 (Or.inl z)⟩
    · intro C hb
      let u : EuclideanSpace K (Fin 2) := EuclideanSpace.single 0 1
      let v : EuclideanSpace K (Fin 2) := EuclideanSpace.single 1 1
      have hu : ‖u‖ = 1 := by simp [u]
      have hv : ‖v‖ = 1 := by simp [v]
      have hi : inner K u v = 0 := by
        simp [u, v, EuclideanSpace.inner_single_left, PiLp.single_apply]
      have hd : ‖(1 : K) - (-1)‖ = 2 := by
        rw [sub_neg_eq_add, ← one_add_one_eq_two]
        norm_num
      have hm := (h.1 K (EuclideanSpace K (Fin 2)) 1 (-1) u v).1.mpr (by
        rw [hd]
        norm_num [hu, hv])
      have z := hb (EuclideanSpace K (Fin 2)) (-1) 1 u v (by
        rw [changeReal (K := K)]
        exact hm)
      rw [changeGap (K := K), hu, hv, hi, hd] at z
      norm_num at z
      linarith

end Sub.S2739s1
