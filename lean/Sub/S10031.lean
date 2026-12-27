import Audit.A9800
import Audit.A9800s2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.CompleteLattice.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10031

open Audit.A9800 Audit.A9800s2

def perm5 : Fin 5 ≃ Fin 5 where
  toFun := ![0,1,2,3,4]
  invFun := ![0,1,2,3,4]
  left_inv := by intro i; revert i; decide +kernel
  right_inv := by intro i; revert i; decide +kernel

theorem read5 :
    perm5 fig2small.peak = 4 ∧
    (∀ i j, perm5 (fig2small.m i j) = fig5meet (perm5 i) (perm5 j)) ∧
    (∀ i j, perm5 (fig2small.j i j) = fig5join (perm5 i) (perm5 j)) := by
  decide +kernel

def perm7 : Fin 7 ≃ Fin 7 where
  toFun := ![0,1,2,3,5,4,6]
  invFun := ![0,1,2,3,5,4,6]
  left_inv := by intro i; revert i; decide +kernel
  right_inv := by intro i; revert i; decide +kernel

theorem read7 :
    perm7 fig2mid.peak = 6 ∧
    (∀ i j, perm7 (fig2mid.m i j) = fig7meet (perm7 i) (perm7 j)) ∧
    (∀ i j, perm7 (fig2mid.j i j) = fig7join (perm7 i) (perm7 j)) := by
  decide +kernel

def perm10 : Fin 10 ≃ Fin 10 where
  toFun := ![0,1,3,2,5,4,7,6,8,9]
  invFun := ![0,1,3,2,5,4,7,6,8,9]
  left_inv := by intro i; revert i; decide +kernel
  right_inv := by intro i; revert i; decide +kernel

theorem read10 :
    perm10 fig2large.peak = 9 ∧
    (∀ i j, perm10 (fig2large.m i j) = fig10meet (perm10 i) (perm10 j)) ∧
    (∀ i j, perm10 (fig2large.j i j) = fig10join (perm10 i) (perm10 j)) := by
  decide +kernel

theorem copyChart {N : ℕ} (C : Chart N) (m j : Fin N → Fin N → Fin N) (t : Fin N)
    (p : Fin N ≃ Fin N)
    (ok : p C.peak = t ∧ (∀ i k, p (C.m i k) = m (p i) (p k)) ∧
      (∀ i k, p (C.j i k) = j (p i) (p k)))
    (L : Type) [Lattice L] [OrderTop L] :
    Copy C L ↔ topCopy m j t L := by
  let e : Dot C ≃ Fin N :=
    { toFun := fun s => p s.id
      invFun := fun a => ⟨p.symm a⟩
      left_inv := fun s => dot_inj (p.symm_apply_apply s.id)
      right_inv := p.apply_symm_apply }
  have pt : e ⊤ = t := ok.1
  have pm : ∀ i k, e (i ⊓ k) = m (e i) (e k) := fun i k => ok.2.1 i.id k.id
  have pj : ∀ i k, e (i ⊔ k) = j (e i) (e k) := fun i k => ok.2.2 i.id k.id
  constructor
  · rintro ⟨f,hf,ft,fm,fj⟩
    refine ⟨f ∘ e.symm, hf.comp e.symm.injective, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, ← pt, e.symm_apply_apply, ft]
    · intro i k
      obtain ⟨a,rfl⟩ := e.surjective i
      obtain ⟨b,rfl⟩ := e.surjective k
      simp only [Function.comp_apply, ← pm, e.symm_apply_apply, fm]
    · intro i k
      obtain ⟨a,rfl⟩ := e.surjective i
      obtain ⟨b,rfl⟩ := e.surjective k
      simp only [Function.comp_apply, ← pj, e.symm_apply_apply, fj]
  · rintro ⟨f,hf,ft,fm,fj⟩
    refine ⟨f ∘ e, hf.comp e.injective, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, pt, ft]
    · intro a b
      simp only [Function.comp_apply, pm, fm]
    · intro a b
      simp only [Function.comp_apply, pj, fj]

theorem noCopy (L : Type) [Lattice L] [OrderTop L] : ¬ hasFigure L ↔ excludesThree L := by
  unfold hasFigure excludesThree
  rw [not_or, not_or,
    copyChart fig2small _ _ _ perm5 read5 L, copyChart fig2mid _ _ _ perm7 read7 L,
    copyChart fig2large _ _ _ perm10 read10 L]

theorem pseudoMap (L : Type) [Lattice L] [BoundedOrder L] :
    hasJoinP L ↔ ∃ T : L → L → L, pseudoJoin T := by
  constructor
  · rintro ⟨T,⟨unit,zero,mono,comm⟩,jd⟩
    exact ⟨T,⟨unit,fun a _ _ h => mono a h,comm,jd⟩,zero⟩
  · rintro ⟨T,⟨unit,mono,comm,jd⟩,zero⟩
    exact ⟨T,⟨unit,zero,fun a _ _ h => mono a _ _ h,comm⟩,jd⟩

theorem tMap (L : Type) [Lattice L] [BoundedOrder L] :
    (∃ T : Bin L, tnorm T ∧ joins T) ↔ ∃ T : L → L → L, tJoin T := by
  constructor
  · rintro ⟨T,⟨unit,mono,comm,assoc⟩,jd⟩
    exact ⟨T,⟨unit,fun a _ _ h => mono a h,comm,jd⟩,assoc⟩
  · rintro ⟨T,⟨unit,mono,comm,jd⟩,assoc⟩
    exact ⟨T,⟨unit,fun a _ _ h => mono a _ _ h,comm,assoc⟩,jd⟩

theorem solution : Audit.A9800.claim_2 ↔ Audit.A9800s2.claim_1 := by
  constructor
  · intro h L lat bnd fin ntr hm
    exact ⟨fun hp => (noCopy L).mp (h L hm (Or.inl ((pseudoMap L).mpr hp))),
      fun ht => (noCopy L).mp (h L hm (Or.inr ((tMap L).mpr ht)))⟩
  · intro h L lat bnd ntr fin hm ha
    apply (noCopy L).mpr
    rcases ha with hp|ht
    · exact (h L hm).1 ((pseudoMap L).mp hp)
    · exact (h L hm).2 ((tMap L).mp ht)

end Sub.S10031
