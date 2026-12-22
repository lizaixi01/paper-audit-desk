import Mathlib
import Audit.A3222

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9402

open Audit.A3222

theorem srIncAux {V E : Type} [Fintype V] [Fintype E] {A : SgM V}
    {l r : E → V} {H : Matrix V E ℝ} (g : rdGraph A) (h : rdInc A l r H) : sgInc A H := by
  classical
  refine ⟨⟨g.diag,g.sym,fun x y => ?_⟩,fun x e => ?_,fun e => ?_,fun x y hn => ⟨?_,?_⟩⟩
  · by_cases t : A x y = 0
    · exact Or.inl t
    · exact Or.inr (g.sign _ _ t)
  · by_cases a : x = l e
    · rw [a]; exact Or.inr (h.lh e)
    by_cases b : x = r e
    · rw [b]; exact Or.inr (h.rh e)
    exact Or.inl (h.away x e a b)
  · have col (x : V) : |H x e| =
        (if x = l e then 1 else 0) + (if x = r e then 1 else 0) := by
      by_cases a : x = l e
      · simp [a,h.ne g e,(h.lh e).abs]
      by_cases b : x = r e
      · simp [b,(h.ne g e).symm,(h.rh e).abs]
      simp [h.away _ _ a b,a,b]
    simp_rw [col]
    rw [Finset.sum_add_distrib]
    norm_num
  · simpa only [abs_mul,abs_neg] using h.offdiag g hn (fun t => |t|) abs_zero
  · intro e hx hy
    by_cases hed : rdEnds l r e x y
    · exact (h.onEdge g e hed).2
    exact (mul_ne_zero hx hy (h.off e hn hed)).elim

theorem refute_claim_32 : ¬ claim_32 := by
  classical
  intro h
  have g : rdGraph (sgCartesian (sgK 3) (sgK 3)) := by
    constructor
    · intro x; simp [sgCartesian,sgK]
    · rintro ⟨i,j⟩ ⟨k,l⟩
      by_cases a : i = k <;> by_cases b : j = l <;>
        simp [sgCartesian,sgK,a,b,eq_comm]
    · rintro ⟨i,j⟩ ⟨k,l⟩
      by_cases a : i = k <;> by_cases b : j = l <;> simp [sgCartesian,sgK,a,b,rdPM]
  obtain ⟨E,inst,l,r,H,hi⟩ := rdFiniteInc g
  letI : Fintype E := inst
  have eq := (h 3 3 0 0 _ _ sgK3Ring sgK3Ring).2 E H (srIncAux g hi)
  have energy := eq.2.2.1.trans eq.2.2.2
  rw [sgEnergy, eq.1, sgValues,Multiset.map_add,Multiset.sum_add,Multiset.map_map,
    Multiset.map_replicate,Multiset.sum_replicate] at energy
  let x := fun p : Fin 3 × Fin 3 => sgRC 0 p.1 + sgRC 0 p.2
  change (∑ p, |2 * (x p - 1)|) + (3*3 : ℕ) • |(2:ℝ)| =
    4 * (3:ℕ) * (3:ℕ) + 2 * ∑ i, ∑ j, |x (i,j)-1| at energy
  rw [Fintype.sum_prod_type, Finset.mul_sum] at energy
  simp_rw [Finset.mul_sum,abs_mul, show |(2:ℝ)| = 2 by norm_num] at energy
  norm_num at energy
  linarith

end Sub.S9402
