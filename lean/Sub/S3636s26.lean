import Mathlib
import Audit.A3636
import Audit.A3636s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s26

open Audit.A3636 Audit.A3636s26 Matrix Finset
open scoped Matrix Kronecker
variable {m n : ℕ}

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
    (sgGraph A ∧ sgNegEdges A = r ∧ ∀ i j, |A i j| =
       (if i.val < d ∧ t i.val = j.val then (1:ℝ) else 0) +
       (if j.val < d ∧ t j.val = i.val then (1:ℝ) else 0)) ↔
    ∃ s : ℕ → ℤ, ((∀ k < d, s k = 1 ∨ s k = -1) ∧ negCount d s = r) ∧
      A = castZ (walkAdj n d t s) := by
  constructor
  · rintro ⟨hg,hc,hab⟩
    let s := fun k => if h : k < d then
      if A ⟨k,lt_of_lt_of_le h hd⟩ ⟨t k,ht k h⟩ = -1 then (-1:ℤ) else 1 else 1
    have onEdge (i j : Fin n) (hi : i.val < d ∧ t i.val = j.val) :
        A i j = (s i.val : ℝ) := by
      have ha := hab i j
      simp [hi,anti i j hi] at ha
      have hj : (⟨t i.val,ht i.val hi.1⟩ : Fin n) = j := Fin.ext hi.2
      simp only [s,dif_pos hi.1,hj,Fin.eta]
      rcases (hg.2.2 i j) with he | he | he
      · norm_num [he] at ha
      · norm_num [he]
      · norm_num [he]
    have rep : A = castZ (walkAdj n d t s) := by
      ext i j
      simp only [castZ,of_apply,walkAdj]
      split_ifs with h h'
      · exact onEdge i j h
      · rw [hg.2.1 i j]; exact onEdge j i h'
      · simpa [h,h'] using hab i j
    refine ⟨s,⟨?_,?_⟩,rep⟩
    · intro k hk; simp only [s,dif_pos hk]; split <;> simp
    · rw [rep,negatives t hd ht anti] at hc
      exact_mod_cast hc
  · rintro ⟨s,⟨hs,rfl⟩,rfl⟩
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

theorem pathCode {r : ℕ} (hn : 0 < n) (hr : r ≤ n-1) (A : SgM (Fin n)) :
    sgPath A r ↔ ∃ s, IsPathSigning n r s ∧ A = castZ (pathAdj n s) := by
  have hw (s) : walkAdj n (n-1) Nat.succ s = pathAdj n s := by
    ext i j
    have hp (i j : Fin n) : (i.val < n-1 ∧ i.val.succ = j.val) ↔ i.val+1 = j.val := by omega
    simp only [walkAdj,pathAdj,hp]
  have enc := encoding (r:=r) A Nat.succ (Nat.sub_le n 1) (by intros; omega) (by intros; omega)
  have hp (i j : Fin n) : (i.val < n-1 ∧ i.val.succ = j.val) ↔ i.val+1 = j.val := by omega
  simp only [hw,hp] at enc
  simpa only [sgPath,hn,hr,true_and,IsPathSigning,sgNext] using enc

theorem modLast (i j : Fin n) :
    (i.val+1)%n = j.val ↔ i.val+1 = j.val ∨ j.val=0 ∧ i.val+1=n := by
  by_cases h : i.val+1=n
  · rw [h,Nat.mod_self]; omega
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem cycleCode {r : ℕ} (hn : 3 ≤ n) (hr : r ≤ n) (A : SgM (Fin n)) :
    sgRing A r ↔ ∃ s, IsCycleSigning n r s ∧ A = castZ (cycleAdj n s) := by
  let t := fun k => (k+1)%n
  have ha (i j : Fin n) (h : i.val < n ∧ t i.val = j.val) :
      ¬(j.val < n ∧ t j.val = i.val) := by
    intro h'
    have := (modLast i j).mp h.2
    have := (modLast j i).mp h'.2
    omega
  have hw (s) : walkAdj n n t s = cycleAdj n s := by
    ext i j
    simp only [walkAdj,cycleAdj,Fin.isLt,true_and,t]
    split_ifs <;> first | rfl | omega
  have f (i j : Fin n) : (if i.val < n ∧ t i.val = j.val then (1:ℝ) else 0) =
      sgNext i j + (if j.val=0 ∧ i.val+1=n then 1 else 0) := by
    simp only [t,Fin.isLt,true_and,modLast,sgNext]
    split_ifs <;> norm_num <;> omega
  have enc := encoding (r:=r) A t (le_refl n) (fun _ _ => Nat.mod_lt _ (by omega)) ha
  simp only [hw,f] at enc
  rw [← show (sgGraph A ∧ sgNegEdges A = r ∧ ∀ i j, |A i j| = _ ) ↔
    (∃ s, IsCycleSigning n r s ∧ A = castZ (cycleAdj n s)) from enc]
  simp only [sgRing,hn,hr,true_and]
  constructor <;> rintro ⟨g,c,h⟩ <;> refine ⟨g,c,fun i j => ?_⟩ <;> rw [h i j] <;> ring

theorem reflects {V : Type} (M N : Matrix V V ℤ) : M = N ↔ castZ M = castZ N := by
  constructor
  · rintro rfl; rfl
  · intro h; ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)

theorem endCast (n : ℕ) : castZ (endpointJ n) = sgEnds n := by
  ext i j
  by_cases e : i = j
  · subst j
    have e' : i.val = n-1 ↔ i.val+1 = n := by omega
    simp only [castZ,of_apply,endpointJ,sgEnds,diagonal_apply_eq,and_self,← e']
    split_ifs <;> norm_num
  · have h : i.val ≠ j.val := (Fin.ext_iff.not.mp e)
    have h0 : ¬(i.val=0 ∧ j.val=0) := by omega
    have hl : ¬(i.val=n-1 ∧ j.val=n-1) := by omega
    simp [castZ,endpointJ,sgEnds,h0,hl,e]

theorem idCast (n : ℕ) : castZ (ident n) = 1 := by
  ext i j; simp [castZ,ident,Matrix.one_apply,apply_ite]

theorem fourCast (m n : ℕ) :
    castZ (fourIdentPair m n) = (4:ℝ) • (1:SgM (Fin m × Fin n)) := by
  ext i j; by_cases e : i = j <;> simp [castZ,fourIdentPair,e,Matrix.one_apply]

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
    castZ (cartAdj C P) = sgCartesian (castZ C) (castZ P) := by
  ext i j
  have hd (u) := hc.1 u
  have he (v) := hp.1 v
  simp only [castZ,of_apply] at hd he
  by_cases f : i.1 = j.1 <;> by_cases g : i.2 = j.2 <;>
    simp [castZ,cartAdj,sgCartesian,f,g,hd,he]

theorem degreeCast (C : Matrix (Fin m) (Fin m) ℤ) (P : Matrix (Fin n) (Fin n) ℤ)
    (hc : sgGraph (castZ C)) (hp : sgGraph (castZ P)) :
    castZ (degreeDiag (cartAdj C P)) = sgD (castZ (cartAdj C P)) := by
  have he (i j : Fin m × Fin n) : sgEntry (castZ (cartAdj C P) i j) := by
    rw [cartMatch C P hc hp]
    simp only [sgCartesian,of_apply]
    split_ifs
    · exact hp.2.2 _ _
    · exact hc.2.2 _ _
    · exact Or.inl rfl
  have hm (i j : Fin m × Fin n) : |castZ (cartAdj C P) i j| =
      if cartAdj C P i j ≠ 0 then (1:ℝ) else 0 := by
    have hz : cartAdj C P i j = 0 ↔ castZ (cartAdj C P) i j = 0 := by simp [castZ]
    simp only [ne_eq,hz]
    rcases he i j with h|h|h <;> norm_num [h]
  ext i j
  by_cases e : i=j
  · subst j
    simp only [sgD,diagonal_apply_eq,sgDeg,hm,← sum_filter]
    simp [castZ,degreeDiag]
  · simp [sgD,castZ,degreeDiag,e]

theorem solution : Audit.A3636.claim_26 ↔ Audit.A3636s26.claim_1 := by
  constructor
  · intro h m n r u c p hm hn hr hu hc hp
    have ha := (cycleCode hm hr (castZ (cycleAdj m c))).mpr ⟨c,hc,rfl⟩
    have hb := (pathCode hn hu (castZ (pathAdj n p))).mpr ⟨p,hp,rfl⟩
    have g := ha.2.2.1
    have g' := hb.2.2.1
    rw [reflects,reflects]
    simp only [cylGridLap,cylGridAdj,lapFromAdj,zAdd,zSub,tensorCast,idCast,fourCast,endCast,
      degreeCast _ _ g g',cartMatch _ _ g g']
    exact h m n r u _ _ ha hb
  · intro h m n r u C P ha hb
    obtain ⟨c,hc,rfl⟩ := (cycleCode ha.1 ha.2.1 C).mp ha
    obtain ⟨p,hp,rfl⟩ := (pathCode hb.1 hb.2.1 P).mp hb
    have hh := h m n r u c p ha.1 hb.1 ha.2.1 hb.2.1 hc hp
    rw [reflects,reflects] at hh
    simp only [cylGridLap,cylGridAdj,lapFromAdj,zAdd,zSub,tensorCast,idCast,fourCast,endCast,
      degreeCast _ _ ha.2.2.1 hb.2.2.1,cartMatch _ _ ha.2.2.1 hb.2.2.1] at hh
    exact hh

end Sub.S3636s26
