import Audit.A5570
import Audit.A5570s50
import Mathlib.Algebra.Group.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8754

open Audit.A5570 Audit.A5570s50 Audit.A5570.DQ

private theorem join50 {T : Type} [CompleteLattice T] (f g : T → T)
    (h : ∀ x y, f x ≤ y ↔ x ≤ g y) (s : Set T) : f (sSup s) = sSup (f '' s) := by
  apply le_antisymm
  · exact (h _ _).mpr (sSup_le fun x hx => (h _ _).mp (le_sSup ⟨x,hx,rfl⟩))
  · apply sSup_le
    rintro _ ⟨x,hx,rfl⟩
    exact (h _ _).mpr ((le_sSup hx).trans ((h _ _).mp le_rfl))

private theorem adj50 {T : Type} [CompleteLattice T] (f : T → T)
    (h : ∀ s : Set T, f (sSup s) = sSup (f '' s)) (x y : T) :
    f x ≤ y ↔ x ≤ sSup {z | f z ≤ y} := by
  constructor
  · exact fun a => le_sSup a
  · intro a
    let s := {z | f z ≤ y}
    have b : sSup (insert x s) = sSup s := by
      apply le_antisymm
      · exact sSup_le fun z hz => (Set.mem_insert_iff.mp hz).elim (fun e => e.symm ▸ a) (fun hz => le_sSup hz)
      · exact sSup_le fun z hz => le_sSup (Set.mem_insert_of_mem x hz)
    calc
      f x ≤ sSup (f '' insert x s) := le_sSup ⟨x,Set.mem_insert x s,rfl⟩
      _ = sSup (f '' s) := by rw [← h,b,h]
      _ ≤ y := by apply sSup_le; rintro _ ⟨z,hz,rfl⟩; exact hz

private def twin {T : Type} [DQ T] (a b : T × T) : T × T := (a.1*b.1,b.2*a.2)
private def left50 {T : Type} [DQ T] (c b : T × T) : T × T := (ql c.1 b.1,qr b.2 c.2)
private def right50 {T : Type} [DQ T] (a c : T × T) : T × T := (qr a.1 c.1,ql c.2 a.2)

private theorem twinIQ {T : Type} [DQ T] :
    iq50 (@twin T _) (1,1) Prod.swap := by
  refine ⟨?_,?_,?_,?_,?_,rfl,fun _ => rfl,fun _ _ => rfl,?_⟩
  · intro x y z; simp [twin,mul_assoc]
  · intro x; simp [twin]
  · intro x; simp [twin]
  · intro a
    exact join50 _ (right50 a) fun b c => and_congr (ra _ _ _) (la _ _ _)
  · intro b
    exact join50 (fun a => twin a b) (fun c => left50 c b) fun a c => and_congr (la _ _ _) (ra _ _ _)
  · exact join50 _ Prod.swap fun x y => and_comm

private theorem residual50 {T : Type} [CompleteLattice T] (f : T → Prop) (r : T)
    (h : ∀ z, f z ↔ z ≤ r) : sSup {z | f z} = r := by
  exact le_antisymm (sSup_le fun z hz => (h z).mp hz) (le_sSup ((h r).mpr le_rfl))

theorem solution : Audit.A5570.claim_50 ↔ Audit.A5570s50.claim_1 := by
  constructor
  · intro h Q i m k j hm X a d t
    obtain ⟨ass,l,r,s,u,_⟩ := hm
    let _ : DQ Q := { i with
      mul := m
      one := k
      mul_assoc := ass
      one_mul := l
      mul_one := r
      ql := div50 m
      qr := res50 m
      la := fun x y z => adj50 (fun b => m b y) (u y) x z
      ra := fun x y z => adj50 (m x) (s x) y z }
    exact fun x y => ((h Q X a ⟨fun w z => (d w z).symm,t⟩).1 x y).2.symm
  · intro h T X i f p
    have dl (a b : T × T) : div50 twin a b = left50 a b :=
      residual50 (fun z => twin z b ≤ a) _ fun z => and_congr (la _ _ _) (ra _ _ _)
    have dr (a b : T × T) : res50 twin a b = right50 a b :=
      residual50 (fun z => twin a z ≤ b) _ fun z => and_congr (ra _ _ _) (la _ _ _)
    have rr : qr (1 : T) 1 = 1 := by
      apply le_antisymm
      · simpa using (ra (1:T) (qr 1 1) 1).mpr le_rfl
      · exact (ra _ _ _).mp (by simp)
    let a := fun x y => (f x y,(1:T))
    have d (x y) : a x y = twin (div50 twin (a x y) (a x x)) (a x x) := by
      rw [dl]; exact Prod.ext (p.1 x y).symm (by simp [a,twin,left50,rr])
    have t (x y z) : twin (div50 twin (a y z) (a y y)) (a x y) ≤ a x z := by
      rw [dl]; exact ⟨p.2 x y z,by simp [a,twin,left50,rr]⟩
    refine ⟨?_,fun _ => le_rfl,p.2⟩
    intro x y
    have v := h _ twin (1,1) Prod.swap twinIQ X a d t x y
    rw [dr] at v
    exact ⟨p.1 x y,congrArg Prod.fst v.symm⟩

end Sub.S8754
