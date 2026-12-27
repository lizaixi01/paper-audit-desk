import Mathlib
import Audit.A2924
import Audit.A2924s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2924s15

open Audit.A2924
open Audit.A2924s15

private theorem sw {n : ℕ} (i j : Fin n) : grSort i j = grSort j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [grSort,h,not_lt.mpr h.le]
  · rw [h]
  · simp [grSort,h,not_lt.mpr h.le]

private theorem num {n : ℕ} {C : Type} (f : Fin n × Fin n → C) (a : C)
    (g : Fin n → Fin n → ℕ) (b : ℕ)
    (h : ∀ i j, i < j → (g i j = b ↔ f (i,j) = a)) :
    Nat.card {e : Fin n × Fin n // e.1 < e.2 ∧ f e = a} = edgeCount n g b := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold edgeCount
  congr 1
  ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact and_congr_right (fun he => (h e.1 e.2 he).symm)

private theorem arith (k n : ℕ) :
    (k : ℝ) ≤ (n : ℝ) / 2 - 1 ↔ 2 * k + 2 ≤ n := by
  have eq : 2 * k + 2 ≤ n ↔ 2 * (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast Iff.rfl
  rw [eq]
  constructor <;> intro h <;> linarith

private theorem steps {n m : ℕ} {C : Type} (f : Fin n × Fin n → C)
    (g : Fin n → Fin n → ℕ)
    (h : ∀ i j a b, g i j = g a b ↔ f (grSort i j) = f (grSort a b))
    (p : Fin (m+1) → Fin n) (hp : IsPrintedRainbowPath n m g p) : grPath f m := by
  refine ⟨p,hp.1,?_⟩
  by_cases h0 : m = 0
  · refine ⟨f (p 0,p 0), fun i j hij => ?_⟩
    omega
  let t : Fin m := ⟨0,by omega⟩
  refine ⟨f (grSort (p t.castSucc) (p t.succ)),fun i j hij => ?_⟩
  let u : Fin m := ⟨i.val,by omega⟩
  have hi : i = u.castSucc := Fin.ext rfl
  have hj : j = u.succ := Fin.ext hij.symm
  rw [hi,hj]
  exact (h _ _ _ _).mp (hp.2 u t)

theorem solution : Audit.A2924.claim_15 ↔ Audit.A2924s15.claim_1 := by
  classical
  constructor
  · rintro ⟨N,h⟩
    refine ⟨max N 2,fun n hn => ?_⟩
    obtain ⟨C,f,hf,hp⟩ := h n (by omega)
    letI : Fintype (Set.range f) := (Set.finite_range f).fintype
    let e := Fintype.equivFin (Set.range f)
    let c := fun p => (e (Set.rangeFactorization f p)).val
    have same (p q) : c p = c q ↔ f p = f q := by
      constructor
      · intro h'
        exact congrArg Subtype.val (e.injective (Fin.ext h'))
      · intro h'
        exact congrArg Fin.val (congrArg e (Subtype.ext h'))
    let g := fun i j => c (grSort i j)
    refine ⟨g,fun i j => congrArg c (sw i j),?_,?_⟩
    · intro k
      rw [arith]
      by_cases hk : ∃ x y, x < y ∧ g x y = k
      · obtain ⟨x,y,hxy,rfl⟩ := hk
        have ht := hf (f (x,y)) ⟨x,y,hxy,rfl⟩
        rw [num f _ g (g x y) (by
          intro i j hij
          change c (grSort i j) = c (grSort x y) ↔ _
          rw [same]
          simp [grSort,hij,hxy])] at ht
        exact ht
      · have hzero : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ g p.1 p.2 = k)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hmem
          exact hk ⟨p.1,p.2,(Finset.mem_filter.mp hmem).2⟩
        simp [edgeCount,hzero]
        omega
    · intro m p hpm
      exact hp m (steps f g (fun i j a b => same _ _) p hpm)
  · rintro ⟨N,h⟩
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨c,hs,hb,hp⟩ := h n hn
    let f := fun p : Fin n × Fin n => c p.1 p.2
    have view (x y) : f (grSort x y) = c x y := by
      unfold grSort
      split
      · rfl
      · exact hs y x
    refine ⟨ℕ,f,?_,?_⟩
    · intro a _
      rw [num f a c a (fun _ _ _ => Iff.rfl)]
      exact (arith _ _).mp (hb a)
    · rintro m ⟨p,hinj,a,ha⟩
      apply hp m p
      refine ⟨hinj,fun i j => ?_⟩
      rw [← view,← view,ha i.castSucc i.succ rfl,ha j.castSucc j.succ rfl]

end Sub.S2924s15
