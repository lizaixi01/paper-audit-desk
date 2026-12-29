import Mathlib
import Audit.A3636
import Audit.A3636s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s28

open Audit.A3636 Audit.A3636s28 Matrix Finset
open scoped Matrix Kronecker
variable {m n : ℕ}

def negCount (N : ℕ) (s : ℕ → ℤ) : ℕ :=
  ((Finset.range N).filter (fun k => s k = -1)).card

noncomputable def castZ {V : Type} (M : Matrix V V ℤ) : SgM V := Matrix.of fun i j => (M i j : ℝ)

def walkAdj (n d : ℕ) (t : ℕ → ℕ) (s : ℕ → ℤ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if i.val < d ∧ t i.val = j.val then s i.val
  else if j.val < d ∧ t j.val = i.val then s j.val else 0

theorem negatives {d : ℕ} (t : ℕ → ℕ) (hd : d ≤ n) (ht : ∀ k < d, t k < n)
    (anti : ∀ i j : Fin n, i.val < d ∧ t i.val = j.val → ¬ (j.val < d ∧ t j.val = i.val))
    (s : ℕ → ℤ) :
    sgNegEdges (castZ (walkAdj n d t s)) = (negCount d s : ℝ) := by
  have zcast (z : ℤ) : (z : ℝ) = -1 ↔ z = -1 := by norm_cast
  let c (i j : Fin n) := if (i.val < d ∧ t i.val = j.val) ∧ s i.val = -1 then (1:ℝ) else 0
  have pairs (i j : Fin n) :
      (if castZ (walkAdj n d t s) i j = -1 then (1:ℝ) else 0) = c i j + c j i := by
    by_cases h : i.val < d ∧ t i.val = j.val
    · have hb := anti i j h
      simp [castZ,walkAdj,c,zcast,h,hb]
    · by_cases h' : j.val < d ∧ t j.val = i.val <;> simp [castZ,walkAdj,c,zcast,h,h']
  have per (i : Fin n) : (∑ j, c i j) =
      if i.val < d ∧ s i.val = -1 then (1:ℝ) else 0 := by
    by_cases hi : i.val < d
    · have test (j : Fin n) : t i.val = j.val ↔ (⟨t i.val,ht _ hi⟩ : Fin n) = j := by
        rw [Fin.ext_iff]
      by_cases e : s i.val = -1 <;> simp [c,hi,test,e]
    · simp [c,hi]
  have total : (∑ i, ∑ j, c i j) = (negCount d s : ℝ) := by
    simp_rw [per]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < d ∧ s k = -1 then (1:ℝ) else 0)]
    rw [← sum_filter]
    have he : (range n).filter (fun k => k < d ∧ s k = -1) =
        (range d).filter (fun k => s k = -1) := by
      ext k; simp; omega
    rw [he]
    simp [negCount]
  unfold sgNegEdges
  simp_rw [pairs,sum_add_distrib]
  rw [sum_comm (f := fun i j => c j i), total]
  ring

theorem encoding (A : SgM (Fin n)) {d r : ℕ} (t : ℕ → ℕ) (hd : d ≤ n) (ht : ∀ k < d, t k < n)
    (anti : ∀ i j : Fin n, i.val < d ∧ t i.val = j.val → ¬ (j.val < d ∧ t j.val = i.val)) :
    (∃ s : ℕ → ℤ, ((∀ k < d, s k = 1 ∨ s k = -1) ∧ negCount d s = r) ∧
      A = castZ (walkAdj n d t s)) →
    (sgGraph A ∧ sgNegEdges A = r ∧ ∀ i j, |A i j| =
       (if i.val < d ∧ t i.val = j.val then (1:ℝ) else 0) +
       (if j.val < d ∧ t j.val = i.val then (1:ℝ) else 0)) := by
  rintro ⟨s,⟨hs,rfl⟩,rfl⟩
  refine ⟨⟨?_,?_,?_⟩,negatives t hd ht anti _,?_⟩
  · intro i
    have h : ¬(i.val < d ∧ t i.val = i.val) := fun h => anti i i h h
    simp [castZ,walkAdj,h]
  · intro i j
    by_cases h : i.val < d ∧ t i.val = j.val
    · simp [castZ,walkAdj,h,anti i j h]
    · simp [castZ,walkAdj,h]
  · intro i j
    simp only [castZ,of_apply,walkAdj]
    split_ifs with h h'
    · rcases hs _ h.1 with e|e <;> simp [e,sgEntry,sgSign]
    · rcases hs _ h'.1 with e|e <;> simp [e,sgEntry,sgSign]
    · simp [sgEntry]
  · intro i j
    by_cases h : i.val < d ∧ t i.val = j.val
    · rcases hs _ h.1 with e|e <;> simp [castZ,walkAdj,h,anti i j h,e]
    · by_cases h' : j.val < d ∧ t j.val = i.val
      · rcases hs _ h'.1 with e|e <;> simp [castZ,walkAdj,h,h',e]
      · simp [castZ,walkAdj,h,h']

theorem modLast (i j : Fin n) :
    (i.val+1)%n = j.val ↔ i.val+1 = j.val ∨ j.val=0 ∧ i.val+1=n := by
  by_cases h : i.val+1=n
  · rw [h,Nat.mod_self]; omega
  rw [Nat.mod_eq_of_lt (by omega)]; omega


theorem canonical {r : ℕ} (hn : 3 ≤ n) (hr : r ≤ n) : sgRing (castZ (cycleAdj n r)) r := by
  let t := fun k => (k+1)%n
  let s := fun k => if k < r then (-1:ℤ) else 1
  have hs : negCount n s = r := by
    have he : (range n).filter (fun k => s k = -1) = range r := by
      ext k
      by_cases h : k < r
      · simp [h,s,lt_of_lt_of_le h hr]
      · simp [s,h]
    rw [negCount,he,Finset.card_range]
  have ha (i j : Fin n) (h : i.val < n ∧ t i.val = j.val) :
      ¬(j.val < n ∧ t j.val = i.val) := by
    intro h'
    have hf := (modLast i j).mp h.2
    have hb := (modLast j i).mp h'.2
    omega
  have hw : cycleAdj n r = walkAdj n n t s := by
    ext i j
    by_cases e : t i.val = j.val
    · have ne : t j.val ≠ i.val := fun h => ha i j ⟨i.isLt,e⟩ ⟨j.isLt,h⟩
      simp [walkAdj,cycleAdj,s,← show t i.val = (i.val+1)%n from rfl,
        ← show t j.val = (j.val+1)%n from rfl, e,ne]
    · simp [walkAdj,cycleAdj,s,← show t i.val = (i.val+1)%n from rfl,
        ← show t j.val = (j.val+1)%n from rfl,e]
  have f (i j : Fin n) : (if i.val < n ∧ t i.val = j.val then (1:ℝ) else 0) =
      sgNext i j + (if j.val=0 ∧ i.val+1=n then 1 else 0) := by
    simp only [t,Fin.isLt,true_and,modLast,sgNext]
    split_ifs <;> norm_num <;> omega
  have h := encoding (r:=r) (castZ (cycleAdj n r)) t (le_refl n)
    (fun _ _ => Nat.mod_lt _ (by omega)) ha ⟨s,⟨by intros; unfold s; split <;> simp,hs⟩,congrArg castZ hw⟩
  refine ⟨hn,hr,h.1,h.2.1,fun i j => ?_⟩
  rw [h.2.2 i j,f,f]
  ring

theorem reflects {V : Type} (M N : Matrix V V ℤ) : M = N ↔ castZ M = castZ N := by
  constructor
  · rintro rfl; rfl
  · intro h; ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)

theorem tensorCast (C : Matrix (Fin m) (Fin m) ℤ) (P : Matrix (Fin n) (Fin n) ℤ) :
    castZ (kron C P) = castZ C ⊗ₖ castZ P := by
  ext i j; simp [castZ,kron,Matrix.kroneckerMap_apply]

theorem zAdd {V : Type} (A B : Matrix V V ℤ) :
    castZ (A+B) = castZ A + castZ B := by
  ext i j; simp [castZ]

theorem zSub {V : Type} (A B : Matrix V V ℤ) :
    castZ (A-B) = castZ A - castZ B := by
  ext i j; simp [castZ]

theorem cartMatch (C : Matrix (Fin m) (Fin m) ℤ) (P : Matrix (Fin n) (Fin n) ℤ)
    (hc : sgGraph (castZ C)) (hp : sgGraph (castZ P)) :
    castZ (cartProdAdj C P) = sgCartesian (castZ C) (castZ P) := by
  ext i j
  have hd (u) := hc.1 u
  have he (v) := hp.1 v
  simp only [castZ,of_apply] at hd he
  by_cases f : i.1 = j.1 <;> by_cases g : i.2 = j.2 <;>
    simp [castZ,cartProdAdj,sgCartesian,f,g,hd,he]


def productIdentities (A : SgM (Fin m)) (B : SgM (Fin n)) : Prop :=
  sgCartesian A B = A ⊗ₖ (1:SgM (Fin n)) + (1:SgM (Fin m)) ⊗ₖ B ∧
  sgL (sgCartesian A B) = (4:ℝ) • (1:SgM (Fin m × Fin n)) -
    A ⊗ₖ (1:SgM (Fin n)) - (1:SgM (Fin m)) ⊗ₖ B

theorem fixedDegree {r u : ℕ} {A : SgM (Fin m)} {B : SgM (Fin n)}
    (ha : sgRing A r) (hb : sgRing B u) :
    sgD (sgCartesian A B) = (4:ℝ) • (1:SgM (Fin m × Fin n)) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp only [sgD,diagonal_apply_eq,sgCartDeg B ha.2.2.1,sgRdeg ha,sgRdeg hb]
    norm_num
  · simp [sgD, he]

theorem varySigns {r u : ℕ} {A C : SgM (Fin m)} {B D : SgM (Fin n)}
    (ha : sgRing A r) (hb : sgRing B u) (hc : sgRing C r) (hd : sgRing D u)
    (h : productIdentities C D) : productIdentities A B := by
  have delta : sgCartesian A B - sgCartesian C D =
      (A ⊗ₖ (1:SgM (Fin n)) + (1:SgM (Fin m)) ⊗ₖ B) -
      (C ⊗ₖ (1:SgM (Fin n)) + (1:SgM (Fin m)) ⊗ₖ D) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases x : i=k <;> by_cases y : j=l <;>
      simp [sgCartesian,Matrix.kroneckerMap_apply,Matrix.one_apply,x,y,ha.2.2.1.1,hc.2.2.1.1]
  have lapDelta : sgL (sgCartesian A B) - sgL (sgCartesian C D) =
      -(sgCartesian A B - sgCartesian C D) := by
    rw [sgL,sgL,fixedDegree ha hb,fixedDegree hc hd]
    abel
  constructor
  · rw [h.1] at delta
    simpa only [sub_left_inj] using delta
  · rw [delta,h.2] at lapDelta
    rw [sub_eq_iff_eq_add.mp lapDelta]
    abel

theorem castIdentity (n : ℕ) : castZ (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  ext i j; by_cases e : i=j <;> simp [castZ,Matrix.one_apply,e]

theorem castFour (m n : ℕ) : castZ ((4:ℤ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ)) =
    (4:ℝ) • (1:SgM (Fin m × Fin n)) := by
  ext i j; by_cases e : i=j <;> simp [castZ,Matrix.one_apply,e]

theorem lapMatch {r u : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hr : r ≤ m) (hu : u ≤ n) :
    castZ (toroidalLaplacian m n r u) =
      sgL (sgCartesian (castZ (cycleAdj m r)) (castZ (cycleAdj n u))) := by
  have c := canonical hm hr
  have p := canonical hn hu
  rw [sgL,fixedDegree c p,← cartMatch _ _ c.2.2.1 p.2.2.1]
  ext i j; by_cases e : i = j <;>
    simp [castZ,toroidalLaplacian,graphLaplacian,toroidalAdj,e,Matrix.one_apply]

theorem solution : Audit.A3636.claim_28 ↔ Audit.A3636s28.claim_1 := by
  constructor
  · intro h m n r u hm hn hr hu
    have c := canonical hm hr
    have p := canonical hn hu
    rw [reflects,reflects,lapMatch hm hn hr hu]
    simp only [toroidalAdj,cartMatch _ _ c.2.2.1 p.2.2.1,zAdd,zSub,tensorCast,castIdentity,castFour]
    exact h m n r u _ _ c p
  · intro h m n r u A B ha hb
    have c := canonical ha.1 ha.2.1
    have p := canonical hb.1 hb.2.1
    have hh := h m n r u ha.1 hb.1 ha.2.1 hb.2.1
    rw [reflects,reflects,lapMatch ha.1 hb.1 ha.2.1 hb.2.1] at hh
    simp only [toroidalAdj,cartMatch _ _ c.2.2.1 p.2.2.1,zAdd,zSub,tensorCast,castIdentity,castFour] at hh
    exact varySigns ha hb c p hh

end Sub.S3636s28
