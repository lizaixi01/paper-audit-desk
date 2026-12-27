import Audit.A9797
import Audit.A9797s5
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10101

open Set Audit.A9797 Audit.A9797s5
variable {A B L : Type} [CompleteLattice A] [CompleteLattice B] [CompleteLattice L]

theorem toTri {T : Bin L} : tnorm T ↔ tri T := by
  constructor
  · rintro ⟨u,m,c,a⟩
    exact ⟨u,fun x _ _ h => m x h,c,a⟩
  · rintro ⟨u,m,c,a⟩
    exact ⟨u,fun x _ _ h => m x _ _ h,c,a⟩

theorem ordBridge {A B Z : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder Z]
    (i : A → Z) (j : B → Z) : sumModel true i j ↔ isOrdinal i j := by
  constructor
  · rintro ⟨hi,hj,low,high,cov⟩
    exact ⟨⟨hi,hj,cov⟩,fun a b => lt_of_le_not_ge (low a b)
      (fun h => Bool.noConfusion ((high b a).mp h).1)⟩
  · rintro ⟨⟨hi,hj,cov⟩,link⟩
    refine ⟨hi,hj,fun a b => (link a b).le,fun b a => ?_,cov⟩
    exact ⟨fun h => ((link a b).not_ge h).elim,fun h => Bool.noConfusion h.1⟩

theorem targetNontriv {A Z : Type} [CompleteLattice A] [Nontrivial A] [PartialOrder Z]
    {i : A → Z} (hi : ∀ x y, i x ≤ i y ↔ x ≤ y) : Nontrivial Z := by
  exact ⟨i ⊤, i ⊥,fun h => top_ne_bot (le_antisymm ((hi ⊤ ⊥).mp h.le) bot_le)⟩

theorem gluedBridge {A B Z : Type} [CompleteLattice A] [CompleteLattice B] [PartialOrder Z]
    (i : A → Z) (j : B → Z) : sumModel false i j ↔ isGlued i j := by
  constructor
  · rintro ⟨hi,hj,low,high,cov⟩
    exact ⟨⟨hi,hj,cov⟩,le_antisymm (low _ _) ((high _ _).mpr ⟨rfl,rfl,rfl⟩)⟩
  · rintro ⟨⟨hi,hj,cov⟩,link⟩
    have lt : ∀ a, i a ≤ i ⊤ := fun a => (hi _ _).mpr le_top
    have gt : ∀ b, j ⊥ ≤ j b := fun b => (hj _ _).mpr bot_le
    refine ⟨hi,hj,fun a b => (lt a).trans (link.le.trans (gt b)),fun b a => ?_,cov⟩
    constructor
    · intro h
      exact ⟨rfl,le_antisymm ((hj _ _).mp (h.trans ((lt a).trans link.le))) bot_le,
        le_antisymm le_top ((hi _ _).mp (link.le.trans ((gt b).trans h)))⟩
    · rintro ⟨_,rfl,rfl⟩
      exact link.ge

theorem jBridge (q : L) : J q ↔ ji q := by
  constructor <;> intro h x y e <;> exact (h x y e.symm).imp Eq.symm Eq.symm

theorem weakSame : (Audit.A9797.weakT (L:=L)) = (Audit.A9797s5.weakest (K:=L)) := by
  funext x y
  by_cases hx : x = ⊤
  · simp [hx, Audit.A9797.weakT, Audit.A9797s5.weakest]
  by_cases hy : y = ⊤
  · simp [hx,hy, Audit.A9797.weakT, Audit.A9797s5.weakest]
  simp [hx,hy,Audit.A9797.weakT,Audit.A9797s5.weakest]

theorem solution : Audit.A9797.claim_5 ↔ Audit.A9797s5.claim_1 := by
  constructor
  · intro h X Y _ _ _ _ Z _ i j g
    letI : Nontrivial Z := targetNontriv g.1.1
    obtain ⟨m,t,c,d,r,u,w,l⟩ := h X Y Z i j ((ordBridge i j).mpr g)
    have hi : i ⊥ = ⊥ := by
      apply le_antisymm _ bot_le
      rcases g.1.2.2 ⊥ with ⟨x,hx⟩ | ⟨y,hy⟩
      · exact ((g.1.1 _ x).mpr bot_le).trans hx.le
      · exact (g.2 _ y).le.trans hy.le
    rw [weakSame] at u w l
    exact ⟨hi,(gluedBridge _ _).mp m,t,(jBridge _).mp d,
      fun q hq => (jBridge _).mp (r q ((jBridge q).mpr hq)),
      fun S e => c S e.symm,toTri.mp u,l,fun V a => w V (toTri.mpr a)⟩
  · intro h X Y Z _ _ _ _ _ _ i j g
    obtain ⟨_,m,t,d,r,c,u,l,w⟩ := h X Y Z i j ((ordBridge i j).mp g)
    rw [← weakSame] at u w l
    exact ⟨(gluedBridge _ _).mpr m,t,fun S e => c S e.symm,(jBridge _).mpr d,
      fun q hq => (jBridge _).mpr (r q ((jBridge q).mp hq)),toTri.mpr u,
      fun V a => w V (toTri.mp a),l⟩

end Sub.S10101
