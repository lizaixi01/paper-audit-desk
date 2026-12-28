import Mathlib
import Audit.A3526
import Audit.A3526s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3526s3

open Audit.A3526 Audit.A3526s3 Finset
open scoped Classical

private def shift (n : ℕ) : Fin n ↪ ℕ where
  toFun i := i.val + 1
  inj' := by intro i j e; exact Fin.ext (Nat.succ.inj e)

private theorem ground (n : ℕ) : Icc 1 n = (univ.map (shift n)) := by
  ext i
  rw [mem_Icc,mem_map]
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨i-1,by omega⟩,mem_univ _,Nat.sub_add_cancel l⟩
  · rintro ⟨v,_,rfl⟩
    exact ⟨Nat.succ_pos _,v.isLt⟩

private def part (n : ℕ) : Finset (Fin n) ↪ Finset ℕ :=
  (mapEmbedding (shift n)).toEmbedding

private def fam (n : ℕ) : Finset (Finset (Fin n)) ↪ Finset (Finset ℕ) :=
  (mapEmbedding (part n)).toEmbedding

private theorem pieces (n k : ℕ) :
    kSubsets n k = (univ.powersetCard k).map (part n) := by
  rw [kSubsets,ground,powersetCard_map]
  rfl

private theorem matchSup (F : Finset (Finset ℕ)) :
    matchNum F = sSup {r : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r} := by
  let C := {r : ℕ | ∃ M : Finset (Finset ℕ), M ⊆ F ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r}
  have bd : BddAbove C := by
    refine ⟨F.card,?_⟩
    rintro _ ⟨M,sub,_,rfl⟩
    exact card_le_card sub
  have ne : C.Nonempty := ⟨0,∅,empty_subset _,by simp, rfl⟩
  apply le_antisymm
  · apply Finset.sup_le
    intro M h
    obtain ⟨sub,dis⟩ := mem_filter.mp h
    exact le_csSup bd ⟨M,mem_powerset.mp sub,dis,rfl⟩
  · apply csSup_le ne
    rintro k ⟨M,sub,dis,rfl⟩
    exact Finset.le_sup (f := card) (b := M) (mem_filter.mpr ⟨mem_powerset.mpr sub,dis⟩)

private theorem matchMap {n : ℕ} (T : Finset (Finset (Fin n))) :
    matchNum (fam n T) = sSup {r : ℕ | ∃ M : Finset (Finset (Fin n)), M ⊆ T ∧
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = r} := by
  rw [matchSup]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨M,h,dis,c⟩
    obtain ⟨U,sub,rfl⟩ := subset_map_iff.mp (show M ⊆ T.map (part n) from h)
    rw [card_map] at c
    refine ⟨U,sub,?_,c⟩
    intro A a B b ne
    exact (disjoint_map (shift n)).mp (dis _ ((mem_map' (part n)).mpr a)
      _ ((mem_map' (part n)).mpr b) ((part n).injective.ne ne))
  · rintro ⟨M,h,dis,c⟩
    refine ⟨M.map (part n),map_subset_map.mpr h,?_,by rwa [card_map]⟩
    intro A a B b ne
    obtain ⟨X,x,rfl⟩ := mem_map.mp a
    obtain ⟨Y,y,rfl⟩ := mem_map.mp b
    exact (disjoint_map (shift n)).mpr (dis X x Y y (fun e => ne (congrArg _ e)))

private theorem matching {n : ℕ} (T : Finset (Finset (Fin n))) :
    matchNum (fam n T) = nu (T : Set (Finset (Fin n))) := by
  rw [matchMap,nu]
  simp only [Finset.subset_iff,Finset.mem_coe]

private theorem ord {n k : ℕ} (A : Finset (Fin n)) (p : A.card = k)
    (h : (part n A).card = k) (i : Fin k) :
    (part n A).orderEmbOfFin h i = shift n (A.orderEmbOfFin p i) := by
  have sm : StrictMono (shift n) := fun a b ab => Nat.succ_lt_succ ab
  have eq := Finset.orderEmbOfFin_unique h
    (f := fun j => shift n (A.orderEmbOfFin p j))
    (fun j => (mem_map' _).mpr (orderEmbOfFin_mem _ _ _))
    (sm.comp (A.orderEmbOfFin p).strictMono)
  exact (congrFun eq i).symm

private theorem precEq {n : ℕ} (A B : Finset (Fin n)) :
    shiftLt (part n A) (part n B) ↔ prec A B := by
  have ca : (part n A).card = A.card := card_map _
  have cb : (part n B).card = B.card := card_map _
  have sm : StrictMono (shift n) := fun a b ab => Nat.succ_lt_succ ab
  constructor
  · rintro ⟨k,p,q,ne,h⟩
    have a := ca.symm.trans p
    have b := cb.symm.trans q
    refine ⟨(fun e => ne (congrArg _ e)),a.trans b.symm,?_⟩
    intro u v hv
    obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hv
    have lt : j < k := by simpa [a,b] using hj
    have r := h ⟨j,lt⟩
    rw [ord A a,ord B b,sm.le_iff_le,orderEmbOfFin_apply,orderEmbOfFin_apply] at r
    rw [List.getElem_zipWith] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact r
  · rintro ⟨ne,h,p⟩
    refine ⟨B.card,ca.trans h,cb,(part n).injective.ne ne,?_⟩
    intro i
    rw [ord A h,ord B rfl,sm.le_iff_le,orderEmbOfFin_apply,orderEmbOfFin_apply]
    apply p
    apply List.mem_iff_getElem.mpr
    refine ⟨i.val,by simpa [h] using i.isLt,?_⟩
    rw [List.getElem_zipWith]
    rfl

private theorem domain {n k : ℕ} (T : Finset (Finset (Fin n))) :
    fam n T ⊆ kSubsets n k ↔ (∀ A ∈ (T : Set (Finset (Fin n))), A.card = k) := by
  rw [pieces]
  change T.map (part n) ⊆ _ ↔ _
  rw [map_subset_map]
  simp [Finset.subset_iff,mem_powersetCard]

private theorem initial {n k : ℕ} (T : Finset (Finset (Fin n))) :
    isInitial n k (fam n T) ↔
    (∀ A ∈ (T : Set (Finset (Fin n))), A.card = k) ∧ IsInitial (T : Set (Finset (Fin n))) := by
  unfold isInitial
  rw [domain]
  apply and_congr_right
  intro _
  constructor
  · intro h A B hb p
    have z : part n A ⊆ Icc 1 n := by
      rw [ground]
      exact map_subset_map.mpr (subset_univ A)
    exact (mem_map' (part n)).mp (h _ _ ((mem_map' (part n)).mpr hb) z ((precEq A B).mpr p))
  · intro h X Y hy inc p
    rw [ground,subset_map_iff] at inc
    obtain ⟨A,_,rfl⟩ := inc
    obtain ⟨B,hb,rfl⟩ := mem_map.mp (show Y ∈ T.map (part n) from hy)
    exact (mem_map' (part n)).mpr (h A B hb ((precEq A B).mp p))

private theorem back {n k : ℕ} {F : Finset (Finset ℕ)} (sub : F ⊆ kSubsets n k) :
    ∃ T, F = fam n T := by
  rw [pieces,subset_map_iff] at sub
  obtain ⟨T,_,rfl⟩ := sub
  exact ⟨T,rfl⟩

private theorem size {n : ℕ} (T : Finset (Finset (Fin n))) :
    (fam n T).card = (T : Set (Finset (Fin n))).ncard := by
  rw [Set.ncard_coe_finset]
  exact card_map _

theorem solution : Audit.A3526.claim_3 ↔ Audit.A3526s3.claim_1 := by
  constructor
  · intro h m k F sub
    let T := F.toFinset
    have eq : (T : Set (Finset (Fin m))) = F := Set.coe_toFinset F
    have inc : fam m T ⊆ kSubsets m k := (domain T).mpr (by rwa [eq])
    obtain ⟨G,ok,c,v⟩ := h m k _ inc
    obtain ⟨U,rfl⟩ := back ok.1
    rw [initial] at ok
    rw [size,size,eq] at c
    rw [matching,matching,eq] at v
    exact ⟨_,ok.1,ok.2,c,v⟩
  · intro h m k F sub
    obtain ⟨T,rfl⟩ := back sub
    obtain ⟨G,ok,i,c,v⟩ := h m k _ ((domain T).mp sub)
    refine ⟨fam m G.toFinset,?_,?_,?_⟩
    · rw [initial,Set.coe_toFinset]
      exact ⟨ok,i⟩
    · rwa [size,size,Set.coe_toFinset]
    · rwa [matching,matching,Set.coe_toFinset]

end Sub.S3526s3
