import Mathlib
import Audit.A1640
import Audit.A1640s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1640s12

open Audit.A1640 Audit.A1640s12 Finset

variable {N : ℕ}

private theorem countTail {k : ℕ} (T : Finset (Fin N)) (h : T.card = k) (x : Fin N) :
    (T.filter (fun y => x ≤ y)).card =
        (univ.filter (fun i => x ≤ T.orderEmbOfFin h i)).card := by
  symm
  apply card_bij (fun i _ => T.orderEmbOfFin h i)
  · exact fun i hi => mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _,(mem_filter.mp hi).2⟩
  · exact fun i _ j _ e => (T.orderEmbOfFin h).injective e
  · intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have r : y ∈ Set.range (T.orderEmbOfFin h) := by simpa
    obtain ⟨i,rfl⟩ := r
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

private theorem tails (T S : Finset (Fin N)) (e : T.card = S.card) :
    (schubertMatroid N S).indep T ↔ sortedLEP2503 N T S := by
  rw [sortedLEP2503,dif_pos e]
  let t := T.orderEmbOfFin rfl
  let s := S.orderEmbOfFin e.symm
  change (∀ x : Fin N, (T.filter (fun y => x ≤ y)).card ≤ (S.filter (fun y => x ≤ y)).card) ↔
    ∀ i, t i ≤ s i
  constructor
  · intro h i
    by_contra! bad
    have sub : (univ.filter (fun j => t i ≤ s j)) ⊆ univ.filter (fun j => t i ≤ t j) := by
      intro j hj
      have u : s i < s j := bad.trans_le (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,t.monotone ((s.lt_iff_lt.mp u).le)⟩
    have strict := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,fun m => bad.not_ge (mem_filter.mp m).2⟩)
    have v := h (t i)
    rw [countTail T rfl,countTail S e.symm] at v
    exact strict.not_ge v
  · intro h x
    rw [countTail T rfl,countTail S e.symm]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 (h i)⟩

private theorem fullSize (S I : Finset (Fin N)) (h : (schubertMatroid N S).indep I) :
    I.card ≤ S.card := by
  cases N with
  | zero => simp [show I = ∅ from eq_empty_of_forall_notMem (fun i => i.elim0)]
  | succ n =>
    have b := h ⟨0,Nat.succ_pos n⟩
    simpa using b

private theorem basis (S T : Finset (Fin N)) :
    isBasis (schubertMatroid N S) T ↔ sortedLEP2503 N T S := by
  constructor
  · rintro ⟨h,p⟩
    have e : T.card = S.card := by
      refine le_antisymm (fullSize S T h) (le_of_not_gt ?_)
      intro bad
      have self : (schubertMatroid N S).indep S := fun _ => le_rfl
      obtain ⟨j,hj,q⟩ := (schubertMatroid N S).exchange h self bad
      have ins := p _ q (subset_insert j T)
      exact (mem_sdiff.mp hj).2 (ins ▸ mem_insert_self j T)
    exact (tails T S e).mp h
  · intro h
    by_cases e : T.card = S.card
    · refine ⟨(tails T S e).mpr h,?_⟩
      intro I hi sub
      exact (eq_of_subset_of_card_le sub ((fullSize S I hi).trans e.symm.le)).symm
    · simp [sortedLEP2503,e] at h

private theorem poly (S : Finset (Fin N)) :
    matroidPolytope (schubertMatroid N S) = matroidPolytopeP2503 N (schubertBasesP2503 N S) := by
  classical
  unfold matroidPolytope matroidPolytopeP2503
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨T,h,rfl⟩
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,(basis S T).mp h⟩,rfl⟩
  · rintro ⟨T,h,rfl⟩
    exact ⟨T,(basis S T).mpr (mem_filter.mp h).2,rfl⟩

private theorem vol (P : Set (Fin N → ℝ)) :
    (MeasureTheory.volume (projLast N '' P)).toReal = volumeP2503 N P := by
  have e : projLast N '' P = {x : Fin (N-1) → ℝ | ∃ y ∈ P,
      ∀ i : Fin (N-1), x i = y (Fin.castLE (Nat.sub_le N 1) i)} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,hy,fun _ => rfl⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨y,hy,(funext h).symm⟩
  rw [e]
  rfl

private theorem descent (m : ℕ) (w : Equiv.Perm (Fin m)) :
    descentCount w = descentCountP2503 m w := by
  unfold descentCount descentCountP2503
  congr 1
  ext i
  by_cases h : i.val+1 < m <;> simp [h]

private theorem euler (m k : ℕ) (hk : 1 ≤ k) :
    eulerianNumber m k = eulerianP2503 m k := by
  classical
  rw [eulerianNumber,if_neg (by omega),eulerianP2503,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and,descent]
  omega

private theorem forms (n a b : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b) :
    ((MeasureTheory.volume (projLast (n*(a+b)) '' matroidPolytope (catalanMatroid n a b))).toReal =
      (eulerianNumber (n*(a+b)-1) (n*b) : ℝ) / ((n * Nat.factorial (2*n-1) : ℕ) : ℝ)) ↔
    volumeP2503 (n*(a+b)) (catalanMatroidPolytopeP2503 n a b) =
      1 / ((n:ℝ) * (2*n-1).factorial) * (eulerianP2503 (n*(a+b)-1) (n*b) : ℝ) := by
  rw [vol,catalanMatroid,poly,euler _ _ (Nat.mul_pos hn hb),Nat.cast_mul,
      one_div,div_eq_mul_inv,mul_comm (eulerianP2503 _ _ : ℝ)]
  rfl

theorem solution : Audit.A1640.claim_12 ↔ Audit.A1640s12.claim_1 := by
  constructor
  · intro h n a b ha hb hn
    exact (forms n a b hn hb).mp (h n a b hn ha hb)
  · intro h n a b hn ha hb
    exact (forms n a b hn hb).mpr (h n a b ha hb hn)

end Sub.S1640s12
