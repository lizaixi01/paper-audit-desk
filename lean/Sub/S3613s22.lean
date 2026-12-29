import Mathlib
import Audit.A3613
import Audit.A3613s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3613s22

open Audit.A3613 Audit.A3613s22 Finset
open scoped Classical

private def levels : (Fin 3 × Fin 2) ≃ (Fin 3 ⊕ Fin 3) where
  toFun := fun v => if v.2 = 0 then .inl v.1 else .inr v.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨a,b⟩; fin_cases b <;> rfl
  right_inv := by rintro (x|x) <;> rfl

private abbrev Bal {V : Type} [Fintype V] (G : SimpleGraph V) :=
  {f : Coloring G // ∀ c, mult f.val c = 2}

private theorem count {V : Type} [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph (Fin 3 × Fin 2)) (e : (Fin 3 × Fin 2) ≃ V)
    (h : ∀ x y, H.Adj x y ↔ G.Adj (e x) (e y)) :
    Nat.card (Bal G) =
    (@Finset.filter _ (fun f => isHom H K3 f ∧ hasBalancedWeight f) (fun _ => Classical.propDecidable _) univ).card := by
  let s := @Finset.filter _ (fun f => isHom H K3 f ∧ hasBalancedWeight f) (fun _ => Classical.propDecidable _) univ
  have E := Equiv.subtypeSubtypeEquivSubtypeInter (IsHom G (fun (i j : Hue) => i ≠ j))
    (fun f => ∀ c, mult f c = 2)
  let t : (V → Hue) ≃ ((Fin 3 × Fin 2) → Fin 3) := e.symm.arrowCongr (Equiv.refl _)
  have fwd (f : V → Hue) :
      (IsHom G (fun (i j : Hue) => i ≠ j) f ∧ ∀ c, mult f c = 2) ↔ t f ∈ s := by
    have equal (c : Hue) : (univ.filter (fun v => t f v = c)).card = mult f c := by
      rw [card_filter]
      exact Fintype.sum_equiv e _ _ (by intro; rfl)
    dsimp only [s]
    rw [@mem_filter _ (fun f => isHom H K3 f ∧ hasBalancedWeight f) (fun _ => Classical.propDecidable _)]
    simp only [mem_univ,true_and,hasBalancedWeight,equal]
    apply and_congr_left'
    constructor
    · intro a i j hij
      exact a _ _ ((h _ _).mp hij)
    · intro a i j hij
      obtain ⟨x,rfl⟩ := e.surjective i
      obtain ⟨y,rfl⟩ := e.surjective j
      exact a x y ((h _ _).mpr hij)
  exact (Nat.card_congr (E.trans (Equiv.subtypeEquiv t fwd))).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe s))

theorem solution : Audit.A3613.claim_22 ↔ Audit.A3613s22.claim_1 := by
  have x := count (copies 2 tri) twoK3 (Equiv.prodComm (Fin 3) (Fin 2)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [twoK3,tri,copies,and_comm])
  have y := count (cover tri) K3bipartite levels (by
    rintro ⟨a,b⟩ ⟨c,d⟩
    fin_cases b <;> fin_cases d <;> simp [K3bipartite,levels,cover,tri,crossG,ne_comm])
  unfold Audit.A3613.claim_22
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨p,q,_⟩
    unfold Audit.A3613s22.claim_1
    rw [← x,← y]
    exact ⟨p,q⟩
  · rintro ⟨p,q⟩
    have a : Nat.card (Bal (copies 2 tri)) = 36 := by rw [x]; exact p
    have b : Nat.card (Bal (cover tri)) = 24 := by rw [y]; exact q
    refine ⟨a,b,?_⟩
    rintro ⟨i,hi⟩
    let j : Bal (copies 2 tri) → Bal (cover tri) := fun u =>
      ⟨i u.val,fun c => (hi _ c).symm.trans (u.property c)⟩
    have le := Nat.card_le_card_of_injective j (by
      intro u v h
      exact Subtype.ext (i.injective (congrArg Subtype.val h)))
    rw [a,b] at le
    omega

end Sub.S3613s22
