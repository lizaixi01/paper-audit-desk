import Mathlib
import Audit.A10338
import Audit.A10338s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10338s2

open Audit.A10338 Audit.A10338s2 Finset

private abbrev J2 (n : ℕ) := ↥(idxSet n)
private abbrev Q2 (n : ℕ) := {p : J2 n × J2 n // p.1 ≠ p.2}
private abbrev Rest2 {n : ℕ} (i : J2 n) := {u : J2 n // u ≠ i}

private noncomputable def names2 (n : ℕ) : Fin n ≃ J2 n :=
  Fintype.equivOfCardEq (by unfold J2; rw [Fintype.card_fin,Fintype.card_coe]; simp [idxSet,Nat.card_Icc])

private def pair2 {n : ℕ} (e : Fin n ≃ J2 n) : OrderedPairN n ≃ Q2 n where
  toFun p := ⟨(e p.1,e p.2.val),e.injective.ne p.2.property⟩
  invFun q := ⟨e.symm q.val.1,⟨e.symm q.val.2,e.symm.injective.ne q.property⟩⟩
  left_inv := by
    have aux {i j a b : Fin n} (h : i ≠ j) (h' : a ≠ b) (hi : i = a) (hj : j = b) :
        (⟨i,⟨j,h⟩⟩ : OrderedPairN n) = ⟨a,⟨b,h'⟩⟩ := by
      subst a b
      rfl
    rintro ⟨i,⟨j,h⟩⟩
    exact aux _ h (e.symm_apply_apply i) (e.symm_apply_apply j)
  right_inv := by rintro ⟨⟨i,j⟩,h⟩; simp

private def other2 {n : ℕ} (e : Fin n ≃ J2 n) (i : Fin n) :
    Others i ≃ Rest2 (e i) :=
  e.subtypeEquiv (fun x => by simp [ne_comm])

private def back2 {n : ℕ} (e : Fin n ≃ J2 n) (i : J2 n) :
    Rest2 i ≃ Others (e.symm i) :=
  e.symm.subtypeEquiv (fun x => by simp [ne_comm])

private theorem bs2 {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (e : U ≃ A) (g : V ≃ B) (R : A → B → ℝ) (h : bistochastic R) :
    bistochastic (fun i j => R (e i) (g j)) := by
  refine ⟨fun i j => h.1 _ _, fun i => ?_, fun j => ?_⟩
  · exact (g.sum_comp (R (e i))).trans (h.2.1 _)
  · exact (e.sum_comp (fun a => R a (g j))).trans (h.2.2 _)

private def block2 {n : ℕ} (T : Matrix (Q2 n) (Q2 n) ℝ) : Prop :=
  ∃ (R : Matrix (J2 n) (J2 n) ℝ)
    (B : ∀ (i j : J2 n), Matrix (Rest2 i) (Rest2 j) ℝ),
    IsBistochastic R ∧ (∀ i j, IsBistochastic (B i j)) ∧
    ∀ (i j : J2 n) (u : Rest2 i) (v : Rest2 j),
      T ⟨(i,u.val),u.property.symm⟩ ⟨(j,v.val),v.property.symm⟩ = R i j * B i j u v

private theorem blocks2 {n : ℕ} (e : Fin n ≃ J2 n)
    (M : PairMatrix n) (T : Matrix (Q2 n) (Q2 n) ℝ)
    (ht : ∀ p q, T (pair2 e p) (pair2 e q) = M p q) :
    hasBlocks M ↔ block2 T := by
  constructor
  · rintro ⟨R,B,hR,hB,h⟩
    refine ⟨Matrix.of (fun i j => R (e.symm i) (e.symm j)),
      fun i j => Matrix.of (fun u v => B (e.symm i) (e.symm j) (back2 e i u) (back2 e j v)),
      bs2 e.symm e.symm R hR,fun i j => bs2 (back2 e i) (back2 e j) _ (hB _ _),?_⟩
    intro i j u v
    let p : Q2 n := ⟨(i,u.val),u.property.symm⟩
    let q : Q2 n := ⟨(j,v.val),v.property.symm⟩
    have he : T p q = M ((pair2 e).symm p) ((pair2 e).symm q) := by
      rw [← ht,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact he.trans (h _ _)
  · rintro ⟨R,B,hR,hB,h⟩
    refine ⟨fun i j => R (e i) (e j),
      fun i j u v => B (e i) (e j) (other2 e i u) (other2 e j v),
      bs2 e e R hR, fun i j => bs2 (other2 e i) (other2 e j) _ (hB _ _),?_⟩
    intro p q
    exact (ht p q).symm.trans
      (h (e p.1) (e q.1) (other2 e p.1 p.2) (other2 e q.1 q.2))

private def swap2 {n : ℕ} (p : Q2 n) : Q2 n :=
  ⟨(p.val.2,p.val.1),p.property.symm⟩

private theorem both2 {n : ℕ} (e : Fin n ≃ J2 n)
    (M : PairMatrix n) (T : Matrix (Q2 n) (Q2 n) ℝ)
    (ht : ∀ p q, T (pair2 e p) (pair2 e q) = M p q) :
    (hasBlocks M ∧ hasBlocks (fun p q => M (swapPair p) (swapPair q))) ↔
      IsTwoBistochastic n T :=
  and_congr (blocks2 e M T ht)
    (blocks2 e _ (Matrix.of fun p q => T (swap2 p) (swap2 q))
      (fun p q => ht (swapPair p) (swapPair q)))

private theorem hull2 {I V : Type} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (f : I → V) (x : V) :
    x ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∑ i, w i • f i) = x := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hw,hs,hx⟩
    rw [affineCombination_eq_linear_combination _ _ _ hs] at hx
    refine ⟨fun i => if i ∈ s then w i else 0,?_,?_,?_⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact hw i hi
      · exact le_rfl
    · simpa using hs
    · simpa [ite_smul] using hx
  · rintro ⟨w,hw,hs,hx⟩
    exact mem_convexHull_of_exists_fintype w f hw hs (fun i => ⟨i,rfl⟩) hx

private theorem entry2 {n : ℕ} (e : Fin n ≃ J2 n) (w : PermN n → ℝ)
    (p q : OrderedPairN n) :
    (∑ π, w π • permTwoMatrix n (e.permCongr π)) (pair2 e p) (pair2 e q) =
      ∑ π, if π p.1 = q.1 ∧ π p.2.val = q.2.val then w π else 0 := by
  rw [Matrix.sum_apply]
  apply sum_congr rfl
  intro π _
  rw [Matrix.smul_apply]
  simp [permTwoMatrix,pair2,Equiv.permCongr_apply]

private theorem perms2 {n : ℕ} (e : Fin n ≃ J2 n)
    (M : PairMatrix n) (T : Matrix (Q2 n) (Q2 n) ℝ)
    (ht : ∀ p q, T (pair2 e p) (pair2 e q) = M p q) :
    convexPerm M ↔ T ∈ convexHull ℝ (Set.range (permTwoMatrix n)) := by
  have hr : Set.range (fun π : PermN n => permTwoMatrix n (e.permCongr π)) =
      Set.range (permTwoMatrix n) := by
    ext U
    constructor
    · rintro ⟨π,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨π,rfl⟩
      exact ⟨e.permCongr.symm π,congrArg (permTwoMatrix n) (e.permCongr.apply_symm_apply π)⟩
  rw [← hr,hull2]
  constructor
  · rintro ⟨w,hw,hs,h⟩
    refine ⟨w,hw,hs,?_⟩
    ext a b
    obtain ⟨p,rfl⟩ := (pair2 e).surjective a
    obtain ⟨q,rfl⟩ := (pair2 e).surjective b
    exact (entry2 e w p q).trans ((h p q).symm.trans (ht p q).symm)
  · rintro ⟨w,hw,hs,h⟩
    refine ⟨w,hw,hs,?_⟩
    intro p q
    rw [← ht,← h]
    exact entry2 e w p q

theorem solution : Audit.A10338.claim_2 ↔ Audit.A10338s2.claim_1 := by
  constructor
  · intro h n T
    let e := names2 n
    let M : PairMatrix n := fun p q => T (pair2 e p) (pair2 e q)
    have ht : ∀ p q, T (pair2 e p) (pair2 e q) = M p q := fun _ _ => rfl
    exact (both2 e M T ht).symm.trans ((h n M).trans (perms2 e M T ht))
  · intro h n M
    let e := names2 n
    let T : Matrix (Q2 n) (Q2 n) ℝ :=
      Matrix.of fun a b => M ((pair2 e).symm a) ((pair2 e).symm b)
    have ht : ∀ p q, T (pair2 e p) (pair2 e q) = M p q := by
      intro p q
      simp only [T,Matrix.of_apply,Equiv.symm_apply_apply]
    exact (both2 e M T ht).trans ((h n T).trans (perms2 e M T ht).symm)

end Sub.S10338s2
