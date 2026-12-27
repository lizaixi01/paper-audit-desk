import Audit.A9800
import Audit.A9800s3
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10034

open Audit.A9800 Audit.A9800s3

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

theorem chartFact {N : ℕ} (C : Chart N) (m j : Fin N → Fin N → Fin N) (t : Fin N)
    (p : Fin N ≃ Fin N)
    (ok : p C.peak = t ∧ (∀ i k, p (C.m i k) = m (p i) (p k)) ∧
      (∀ i k, p (C.j i k) = j (p i) (p k))) :
    (modularLaw (Dot C) ∧ ¬ oneDist (Dot C)) ↔ diagramClaim m j t := by
  let e : Dot C ≃ Fin N :=
    { toFun := fun s => p s.id
      invFun := fun a => ⟨p.symm a⟩
      left_inv := fun s => dot_inj (p.symm_apply_apply s.id)
      right_inv := p.apply_symm_apply }
  have pt : e ⊤ = t := ok.1
  have pm : ∀ i k, e (i ⊓ k) = m (e i) (e k) := fun i k => ok.2.1 i.id k.id
  have pj : ∀ i k, e (i ⊔ k) = j (e i) (e k) := fun i k => ok.2.2 i.id k.id
  unfold diagramClaim
  simp only [e.surjective.forall, e.surjective.exists, ← pt, ← pm, ← pj,
    ne_eq, e.injective.eq_iff, inf_eq_left]
  constructor
  · rintro ⟨modu,hn⟩
    refine ⟨fun x y => ⟨inf_comm x y,sup_comm x y⟩,?_,?_,?_,modu,?_⟩
    · intro x
      simp
    · intro x y z
      exact ⟨inf_assoc x y z, sup_assoc x y z⟩
    · intro x y
      exact ⟨le_sup_left, sup_inf_self⟩
    · unfold oneDist at hn
      push Not at hn
      obtain ⟨x,y,ht,c,hc⟩ := hn
      exact ⟨x,y,c,ht,by rwa [ht, inf_top_eq]⟩
  · rintro ⟨_,_,_,_,hm,a,b,c,hab,hc⟩
    refine ⟨hm, fun hd => hc ?_⟩
    rw [hab, inf_top_eq]
    exact hd a b hab c

theorem solution : Audit.A9800.claim_3 ↔ Audit.A9800s3.claim_1 := by
  unfold Audit.A9800.claim_3 Audit.A9800s3.claim_1
  rw [chartFact fig2small _ _ _ perm5 read5, chartFact fig2mid _ _ _ perm7 read7,
    chartFact fig2large _ _ _ perm10 read10]

end Sub.S10034
