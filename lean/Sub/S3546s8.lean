import Mathlib
import Audit.A3546
import Audit.A3546s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3546s8

open Audit.A3546
open Audit.A3546s8 (Tri triIdx tAt rowSum convexComb)
open Finset
variable {N : ℕ}

-- Shift both coordinates together so that the row lengths remain unchanged.
def readTri (t : Tri N) : TriArray N := fun k l => tAt t (k.val+1) (l.val+1)

def putTri (x : TriArray N) : Tri N :=
  fun i => triGet x (i.val.1 - 1) (i.val.2 - 1)
    (by have := i.property; omega) (by have := i.property; omega)

theorem read_put (x : TriArray N) : readTri (putTri x) = x := by
  funext k l
  unfold readTri tAt
  rw [dif_pos (by omega)]
  rfl

theorem put_read (t : Tri N) : putTri (readTri t) = t := by
  funext i
  obtain ⟨⟨k,l⟩,hi⟩ := i
  change 1 ≤ l ∧ l ≤ k ∧ k ≤ N at hi
  change tAt t (k-1+1) (l-1+1) = _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.sub_add_cancel hi.1]
  unfold tAt
  rw [dif_pos hi]

theorem read_inj : Function.Injective (@readTri N) :=
  Function.LeftInverse.injective put_read

theorem read_surj : Function.Surjective (@readTri N) :=
  Function.RightInverse.surjective read_put

theorem read_convex (a b : ℝ) (t s : Tri N) :
    readTri (convexComb a b t s) = a • readTri t + b • readTri s := by
  funext k l
  simp only [readTri,Pi.add_apply,Pi.smul_apply,tAt,dif_pos (show
    1 ≤ l.val + 1 ∧ l.val+1 ≤ k.val+1 ∧ k.val+1 ≤ N by omega)]
  rfl

theorem read_top (hn : 1 ≤ N) (t : Tri N) :
    readTri t ∈ W0 N ↔ Audit.A3546s8.W0 N t := by
  constructor
  · intro h i hi hi'
    have hv := h hn ⟨i-1,by omega⟩
    change tAt t (N-1+1) (i-1+1) = 0 at hv
    rwa [Nat.sub_add_cancel hn,Nat.sub_add_cancel hi] at hv
  · intro h _ i
    change tAt t (N-1+1) (i.val+1) = 0
    rw [Nat.sub_add_cancel hn]
    exact h _ (by omega) (by omega)

theorem shift_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i : Fin n, f (i.val+1) := by
  symm
  refine sum_bij (fun i _ => i.val+1) (fun i _ => mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun i _ j _ h => Fin.ext (by omega)) ?_ (fun _ _ => rfl)
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact ⟨⟨j-1,by omega⟩,mem_univ _,Nat.sub_add_cancel h₁⟩

theorem read_sum (t : Tri N) (k : Fin N) :
    (∑ l, readTri t k l) = rowSum t (k.val+1) := (shift_sum _ _).symm

theorem read_obj (t : Tri N) : F0 N (readTri t) = Audit.A3546s8.F0 N t := by
  unfold F0 Audit.A3546s8.F0
  simp only [shift_sum]
  rfl

theorem boundary_convex (n : ℕ) : Convex ℝ (W0 n) := by
  intro t ht s hs a b _ _ _ hn i
  change a * triGet t _ _ _ _ + b * triGet s _ _ _ _ = 0
  rw [ht hn i,hs hn i,mul_zero,mul_zero,add_zero]

theorem solution : Audit.A3546.claim_8 ↔ Audit.A3546s8.claim_1 := by
  constructor
  · intro h N hn
    obtain ⟨hc,⟨x,⟨hx,hm⟩,hu⟩,hr⟩ := h N hn
    refine ⟨?_,?_⟩
    · intro t s ht hs hne a b ha hb hab
      have hlt := hc.2 ((read_top hn t).mpr ht) ((read_top hn s).mpr hs)
        (read_inj.ne hne) ha hb hab
      rw [← read_convex,read_obj,read_obj,read_obj] at hlt
      exact hlt
    · obtain ⟨t,rfl⟩ := read_surj x
      have hmax : ∀ s, Audit.A3546s8.W0 N s →
          Audit.A3546s8.F0 N s ≤ Audit.A3546s8.F0 N t := by
        intro s hs
        simpa only [read_obj] using (isMaxOn_iff.mp hm _ ((read_top hn s).mpr hs))
      refine ⟨t,(read_top hn t).mp hx,?_,hmax,?_⟩
      · intro k hk hk'
        have hrow := hr _ hx hm ⟨k-1,by omega⟩
        rw [read_sum] at hrow
        change rowSum t (k-1+1) = 0 at hrow
        rwa [Nat.sub_add_cancel hk] at hrow
      · intro s hs he
        apply read_inj
        apply hu
        refine ⟨(read_top hn s).mpr hs,isMaxOn_iff.mpr ?_⟩
        intro y hy
        have he' : F0 N (readTri s) = F0 N (readTri t) := by rwa [read_obj,read_obj]
        exact (isMaxOn_iff.mp hm _ hy).trans he'.symm.le
  · intro h N hn
    obtain ⟨hc,t,ht,hr,hm,hu⟩ := h N hn
    have h0 := (read_top hn t).mpr ht
    have hmax : IsMaxOn (F0 N) (W0 N) (readTri t) := by
      refine isMaxOn_iff.mpr ?_
      intro y hy
      obtain ⟨s,rfl⟩ := read_surj y
      rw [read_obj,read_obj]
      exact hm s ((read_top hn s).mp hy)
    have huniq : ∀ y, y ∈ W0 N → IsMaxOn (F0 N) (W0 N) y → y = readTri t := by
      intro y hy hm'
      obtain ⟨s,rfl⟩ := read_surj y
      have hv := (read_top hn s).mp hy
      have hle := isMaxOn_iff.mp hm' _ h0
      rw [read_obj,read_obj] at hle
      exact congrArg readTri (hu s hv ((hm s hv).antisymm hle))
    refine ⟨⟨boundary_convex _,?_⟩,⟨_,⟨h0,hmax⟩,fun y h => huniq y h.1 h.2⟩,?_⟩
    · intro x hx y hy hne a b ha hb hab
      obtain ⟨p,rfl⟩ := read_surj x
      obtain ⟨q,rfl⟩ := read_surj y
      rw [← read_convex,read_obj,read_obj,read_obj]
      exact hc p q ((read_top hn p).mp hx) ((read_top hn q).mp hy)
        (fun h => hne (congrArg readTri h)) a b ha hb hab
    · intro y hy hm' k
      rw [huniq y hy hm',read_sum]
      exact hr _ (by omega) (by omega)

end Sub.S3546s8
