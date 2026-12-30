import Audit.A11133
import Audit.A11133s1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11147

open Audit.A11133 Audit.A11133s1
def int3 (u : Vec3) := ∀ i, ∃ z : ℤ, u i = (z : ℝ)

theorem stepInt {u v w : Vec3} (a : int3 u) (b : int3 v) (c : int3 w) :
    int3 (newVec u v w) := by
  intro i
  obtain ⟨r,hr⟩ := a i
  obtain ⟨s,hs⟩ := b i
  obtain ⟨t,ht⟩ := c i
  exact ⟨2*(r+s)-t,by simp [newVec,hr,hs,ht]⟩

theorem forget154 {u v w : Vec3} (h : fTriple u v w) : meTriple u v w :=
  ⟨h.1.2,h.2.1.2,h.2.2.1.2,h.2.2.2⟩

theorem lift154 {u v w : Vec3} (a : int3 u) (b : int3 v) (c : int3 w)
    (h : meTriple u v w) : fTriple u v w :=
  ⟨⟨a,h.1⟩,⟨b,h.2.1⟩,⟨c,h.2.2.1⟩,h.2.2.2⟩

theorem integral154 (h : Audit.A11133.claim_1) : Audit.A11133s1.claim_1 := by
  intro u v w ht
  have a : int3 u := ht.1.1
  have b : int3 v := ht.2.1.1
  have c : int3 w := ht.2.2.1.1
  obtain ⟨⟨p,q,r⟩,s⟩ := h u v w (forget154 ht)
  exact ⟨⟨lift154 a b (stepInt a b c) p, lift154 a c (stepInt c a b) q,
    lift154 b c (stepInt c b a) r⟩,s⟩

noncomputable def axis (u : meVec) : meVec := fun i => if i=0 then meN u else 0

theorem axisN (u : meVec) : meN (axis u) = meN u := by
  have hu : 0 ≤ meN u := Real.sqrt_nonneg _
  unfold meN at *
  norm_num [axis, meN, Real.sqrt_sq hu]

theorem axisS (u : meVec) : meSum (axis u) = meN u := by
  norm_num [meSum, axis]

theorem axisDot (u v : meVec) : meDot (axis u) (axis v) = meN u * meN v := by
  norm_num [meDot, axis]

theorem axisValid (u : meVec) (h : meSquare u) : validVector (axis u) := by
  obtain ⟨k,hk,he⟩ := h.2
  refine ⟨?_, (axisN u).trans (axisS u).symm, k,hk,(axisN u).trans he⟩
  intro i
  by_cases h : i = 0
  · exact ⟨(k:ℤ)^2,by simp [axis,h,he]⟩
  · exact ⟨0,by simp [axis,h]⟩

theorem axisTriple {u v w : meVec} (a : meSquare u) (b : meSquare v) (c : meSquare w) :
    fTriple (axis u) (axis v) (axis w) := by
  apply lift154 (axisValid u a).1 (axisValid v b).1 (axisValid w c).1
  refine ⟨(axisValid u a).2,(axisValid v b).2,(axisValid w c).2,?_,?_,?_⟩ <;>
    simp only [axisN,axisDot] <;> ring

theorem sumStep (u v w : meVec) :
    meSum (meStep u v w) = 2 * meSum u + 2 * meSum v - meSum w := by
  unfold meSum meStep
  ring

theorem transfer154 {u v w : meVec}
    (au : meSquare u) (av : meSquare v) (aw : meSquare w)
    (haxis : meSquare (meStep (axis u) (axis v) (axis w)))
    (sq : meN (meStep u v w)^2 = (2 * meN u + 2 * meN v - meN w)^2) :
    meSquare (meStep u v w) := by
  have hn := haxis.1
  rw [sumStep, axisS, axisS, axisS] at hn
  have hnon : 0 ≤ meN (meStep (axis u) (axis v) (axis w)) := Real.sqrt_nonneg _
  rw [← hn] at sq
  have e : meN (meStep u v w) = meN (meStep (axis u) (axis v) (axis w)) := by
    have hnx : 0 ≤ meN (meStep u v w) := Real.sqrt_nonneg _
    nlinarith only [hnx,hnon,sq]
  refine ⟨?_,?_⟩
  · rw [e,hn,sumStep,au.1,av.1,aw.1]
  · rw [e]; exact haxis.2

theorem squareStep154 (u v w : meVec)
    (h : 2 * meDot u v - meDot v w - meDot w u =
      2 * meN u * meN v - meN v * meN w - meN w * meN u) :
    meN (meStep u v w)^2 = (2 * meN u + 2 * meN v - meN w)^2 := by
  have normsq (x : meVec) : meN x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [normsq]
  unfold meDot at h
  unfold meStep
  linear_combination 4*h - 4*normsq u - 4*normsq v - normsq w

theorem oneStep154 (h : Audit.A11133s1.claim_1) (u v w : meVec)
    (q : meTriple u v w) :
    meTriple u v (meStep u v w) ∧
    meN (meStep u v w)^2 = (2 * meN u + 2 * meN v - meN w)^2 := by
  obtain ⟨au,av,aw,a,b,c⟩ := q
  have sq := squareStep154 u v w a
  have hs : meSquare (meStep (axis u) (axis v) (axis w)) :=
    (h _ _ _ (axisTriple au av aw)).1.1.2.2.1.2
  have f := transfer154 au av aw hs sq
  have hx : meN (meStep u v w) = 2 * meN u + 2 * meN v - meN w := by
    rw [f.1, sumStep, au.1,av.1,aw.1]
  refine ⟨⟨au,av,f,?_,?_,?_⟩,sq⟩
  all_goals
    rw [hx]
    unfold meDot at a b c ⊢
    unfold meStep
    have nu : meN u ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
    have nv : meN v ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  · linear_combination -a + 2*nu + 2*nv
  · linear_combination -b - 4*nu + 2*nv
  · linear_combination -c + 2*nu - 4*nv

theorem flip154 {u v w : meVec} (q : meTriple u v w) : meTriple v u w := by
  obtain ⟨au,av,aw,a,b,c⟩ := q
  refine ⟨av,au,aw,?_,?_,?_⟩ <;> unfold meDot at a b c ⊢
  · linear_combination a
  · linear_combination c
  · linear_combination b

theorem rotate154 {u v w : meVec} (q : meTriple u v w) : meTriple w u v := by
  obtain ⟨au,av,aw,a,b,c⟩ := q
  refine ⟨aw,au,av,?_,?_,?_⟩ <;> unfold meDot at a b c ⊢
  · linear_combination b
  · linear_combination c
  · linear_combination a

theorem solution : Audit.A11133.claim_1 ↔ Audit.A11133s1.claim_1 := by
  refine ⟨integral154, ?_⟩
  intro h u v w q
  obtain ⟨x,sx⟩ := oneStep154 h _ _ _ q
  obtain ⟨y,sy⟩ := oneStep154 h _ _ _ (rotate154 (flip154 q))
  obtain ⟨z,sz⟩ := oneStep154 h _ _ _ (rotate154 q)
  exact ⟨⟨x,flip154 z,flip154 y⟩,sx,sy,sz⟩

end Sub.S11147
