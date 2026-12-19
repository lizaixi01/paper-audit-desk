import Mathlib
import Audit.A7293

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8106

open Audit.A7293

open Finset Polynomial

abbrev Entries (s : ℕ → ℕ) (m : ℕ) := (i : Fin m) → Fin (s (i+1))
variable {s : ℕ → ℕ} {m : ℕ}

def addLast (e : Entries s m) (k : Fin (s (m+1))) : Entries s (m+1) :=
  Fin.snoc (α:=fun i : Fin (m+1) => Fin (s (i+1))) e k

theorem lastAdded (e : Entries s m) (k : Fin (s (m+1))) :
    pa_last (addLast e k) = k.val := by
  rw [pa_last,dite_eq_right (Nat.succ_ne_zero _)]
  change ((addLast e k) (Fin.last m)).val = _
  rw [addLast,Fin.snoc_last]

theorem lastBound (e : Entries s m) (h : 0 < s m) : pa_last e < s m := by
  cases m with
  | zero => simpa [pa_last] using h
  | succ m =>
    rw [pa_last,dite_eq_right (Nat.succ_ne_zero _)]
    exact (e (Fin.last m)).isLt

theorem lastRatio (e : Entries s m) :
    pa_ratio e (Fin.last m) = (pa_last e:ℚ) / (s m:ℚ) := by
  cases m with
  | zero => simp [pa_ratio,pa_last,pa_augVal,pa_augSize]
  | succ m =>
    rw [pa_ratio,pa_last,dite_eq_right (Nat.succ_ne_zero _),
      ← Fin.succ_last,pa_augVal,pa_augSize,Fin.cons_succ,Fin.cons_succ]
    rfl

theorem previousRatio (e : Entries s m) (k : Fin (s (m+1))) (i : Fin (m+1)) :
    pa_ratio (addLast e k) i.castSucc = pa_ratio e i := by
  cases i using Fin.cases with
  | zero => simp [pa_ratio,pa_augVal,pa_augSize]
  | succ i =>
    simp only [Fin.castSucc_succ,pa_ratio,pa_augVal,pa_augSize,Fin.cons_succ,
      addLast,Fin.snoc_castSucc,Fin.val_castSucc]

noncomputable def term (e : Entries s m) : ℕ[X] :=
  (1+X) ^ pa_colCount e * X ^ pa_ascCount e

noncomputable def boundaryWeight (a b k i : ℕ) : ℕ[X] :=
  if (i:ℚ)/a < (k:ℚ)/b then X else if (i:ℚ)/a = (k:ℚ)/b then 1+X else 1

theorem weightAdded (e : Entries s m) (k : Fin (s (m+1))) :
    term (addLast e k) = boundaryWeight (s m) (s (m+1)) k (pa_last e) * term e := by
  have hc : pa_colCount (addLast e k) = pa_colCount e +
      (if (pa_last e:ℚ)/s m = (k.val:ℚ)/s (m+1) then 1 else 0) := by
    rw [pa_colCount,pa_colCount,card_filter,card_filter,Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ,previousRatio,Fin.succ_last,lastRatio,lastAdded]
  have ha : pa_ascCount (addLast e k) = pa_ascCount e +
      (if (pa_last e:ℚ)/s m < (k.val:ℚ)/s (m+1) then 1 else 0) := by
    rw [pa_ascCount,pa_ascCount,card_filter,card_filter,Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ,previousRatio,Fin.succ_last,lastRatio,lastAdded]
  rw [term,term,hc,ha,pow_add,pow_add,boundaryWeight]
  split_ifs <;> first | (exfalso; linarith) | ring

theorem addLastSum (k : Fin (s (m+1))) :
    pa_p s (m+1) k.val = ∑ e : Entries s m, term (addLast e k) := by
  let E : Fin (s (m+1)) × Entries s m ≃ Entries s (m+1) :=
    Fin.snocEquiv (fun i : Fin (m+1) => Fin (s (i+1)))
  change (∑ e : Entries s (m+1), if pa_last e = k.val then term e else 0) = _
  rw [← E.sum_comp,Fintype.sum_prod_type]
  rw [sum_eq_single k]
  · refine sum_congr rfl ?_
    intro e _
    change (if pa_last (addLast e k) = k.val then term (addLast e k) else 0) = _
    rw [lastAdded,ite_eq_left rfl]
  · intro j _ hj
    apply sum_eq_zero
    intro e _
    change (if pa_last (addLast e j) = k.val then term (addLast e j) else 0) = 0
    rw [lastAdded,ite_eq_right (fun he => hj (Fin.ext he))]
  · simp

theorem splitLast (h : 0 < s m) (k : Fin (s (m+1))) :
    pa_p s (m+1) k.val =
      ∑ i ∈ range (s m), boundaryWeight (s m) (s (m+1)) k i * pa_p s m i := by
  rw [addLastSum]
  simp_rw [pa_p,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [weightAdded,sum_eq_single (pa_last e)]
  · rw [ite_eq_left rfl]
    rfl
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (lastBound e h))).elim

theorem boundaryRule {a b k i : ℕ} (ha : 0 < a) (hb : 0 < b) :
    boundaryWeight a b k i = if i*b < k*a then X else if i*b = k*a then 1+X else 1 := by
  have ha' : 0 < (a:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  have hl : (i:ℚ)/a < (k:ℚ)/b ↔ i*b < k*a := by rw [div_lt_div_iff₀ ha' hb']; norm_cast
  have he : (i:ℚ)/a = (k:ℚ)/b ↔ i*b = k*a := by
    rw [div_eq_div_iff ha'.ne' hb'.ne']
    norm_cast
  simp only [boundaryWeight,hl,he]

-- The predecessor has values 0 through a-1, where a is the preceding
-- entry of the size sequence. Both cases must sum to this same endpoint.
theorem correctedSplit {a b k : ℕ} (ha : 0 < a) (hk : k < b) (p : ℕ → ℕ[X]) :
    let t := (k*a+(b-1))/b
    let P := ∑ i ∈ range a, boundaryWeight a b k i * p i
    (b ∣ k*a → P = X * (∑ i ∈ range t, p i) + (1+X)*p t + ∑ i ∈ Ico (t+1) a, p i) ∧
    (¬b ∣ k*a → P = X * (∑ i ∈ range t, p i) + ∑ i ∈ Ico t a, p i) := by
  intro t P
  have hb : 0 < b := by omega
  have hl (i : ℕ) : i < t ↔ i*b < k*a := by
    unfold t
    rw [Nat.lt_div_iff_mul_lt hb,Nat.add_sub_cancel]
  have he (i) (hi : i*b = k*a) : i = t := by
    have h₁ : ¬i < t := by rw [hl,hi]; exact lt_irrefl _
    by_cases h₀ : i=0
    · exact Nat.le_antisymm (by rw [h₀]; exact Nat.zero_le _) (le_of_not_gt h₁)
    have h₂ : i-1 < t := (hl _).mpr (by rw [← hi]; exact Nat.mul_lt_mul_of_pos_right (by omega) hb)
    exact Nat.le_antisymm (Nat.le_of_pred_lt h₂) (le_of_not_gt h₁)
  have ht : t ≤ a := by
    by_contra! h
    have h' := (hl _).mp h
    rw [mul_comm a] at h'
    exact (Nat.mul_lt_mul_of_pos_right hk ha).not_ge h'.le
  let f (i : ℕ) := boundaryWeight a b k i * p i
  have hp : (∑ i ∈ range t, f i) = X * ∑ i ∈ range t, p i := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    unfold f
    rw [boundaryRule ha hb,ite_eq_left ((hl _).mp (mem_range.mp hi))]
  have hs (i) (hi : t ≤ i) (hne : i*b ≠ k*a) : f i = p i := by
    unfold f
    rw [boundaryRule ha hb,ite_eq_right (mt (hl i).mpr (not_lt.mpr hi)),ite_eq_right hne,one_mul]
  constructor
  · rintro ⟨j,hj⟩
    have hj' : j = t := he _ ((mul_comm _ _).trans hj.symm)
    subst j
    have htb : t*b = k*a := (mul_comm _ _).trans hj.symm
    have hta : t < a := by
      have hlt := Nat.mul_lt_mul_of_pos_right hk ha
      rw [hj,mul_comm b t,mul_comm b a] at hlt
      exact (mul_lt_mul_iff_left₀ hb).mp hlt
    change (∑ i ∈ range a, f i) = _
    rw [← sum_range_add_sum_Ico f (show t+1 ≤ a from hta),sum_range_succ,hp]
    have ht' : f t = (1+X)*p t := by
      unfold f
      rw [boundaryRule ha hb,htb,ite_eq_right (lt_irrefl _),ite_eq_left rfl]
    rw [ht']
    refine congrArg₂ (·+·) rfl ?_
    refine sum_congr rfl ?_
    intro i hi
    rw [mem_Ico] at hi
    exact hs i (by omega) (fun h => by have := he i h; omega)
  · intro hn
    change (∑ i ∈ range a, f i) = _
    rw [← sum_range_add_sum_Ico f ht,hp]
    refine congrArg₂ (·+·) rfl ?_
    refine sum_congr rfl ?_
    intro i hi
    exact hs i (mem_Ico.mp hi).1 (fun hh => hn ⟨i,hh.symm.trans (mul_comm _ _)⟩)

theorem correctedRecurrence {k : ℕ} (ha : 0 < s m) (hk : k < s (m+1)) :
    let t := (k*s m+(s (m+1)-1))/s (m+1)
    (s (m+1) ∣ k*s m → pa_p s (m+1) k =
      X * (∑ i ∈ range t, pa_p s m i) + (1+X)*pa_p s m t +
      ∑ i ∈ Ico (t+1) (s m), pa_p s m i) ∧
    (¬s (m+1) ∣ k*s m → pa_p s (m+1) k =
      X * (∑ i ∈ range t, pa_p s m i) + ∑ i ∈ Ico t (s m), pa_p s m i) := by
  rw [show pa_p s (m+1) k = _ from splitLast ha (⟨k,hk⟩:Fin (s (m+1)))]
  exact correctedSplit ha hk (pa_p s m)

theorem firstRow {k : ℕ} (h : s 0 = 1) (hk : k < s 1) :
    pa_p s 1 k = if k=0 then 1+X else X := by
  have he : pa_p s 0 0 = 1 := by
    simp [pa_p,pa_last,pa_ascCount,pa_colCount]
  have ht := splitLast (m:=0) (show 0 < s 0 by omega) (⟨k,hk⟩:Fin (s 1))
  change pa_p s 1 k = _ at ht
  rw [ht,h,sum_range_one,boundaryRule (a:=1) (b:=s 1) (by decide) (by omega),he,mul_one]
  by_cases hz : k = 0
  · simp [hz]
  · simp [hz,Nat.pos_of_ne_zero hz]

-- The two printed upper limits can both omit a nonzero term.
def sizePair (a b : ℕ) (n : ℕ) := if n=1 then a else if n=2 then b else 1

theorem tieValue : pa_p (sizePair 2 1) 2 0 = (1+X)^2 + X := by
  have he := (correctedRecurrence (s:=sizePair 2 1) (m:=1) (k:=0)
    (by decide) (by decide)).1 (by decide)
  change pa_p _ 2 _ = X*(∑ i ∈ range 0, pa_p _ 1 i) + (1+X)*pa_p _ 1 0 +
    ∑ i ∈ Ico 1 2, pa_p _ 1 i at he
  rw [he,show Ico 1 2 = ({1}:Finset ℕ) by decide,sum_singleton,
    firstRow (k:=0) rfl (by decide),firstRow (k:=1) rfl (by decide)]
  simp [sq]

theorem nonTieValue : pa_p (sizePair 3 2) 2 1 = X*((1+X)+X)+X := by
  have he := (correctedRecurrence (s:=sizePair 3 2) (m:=1) (k:=1)
    (by decide) (by decide)).2 (by decide)
  change pa_p _ 2 _ = X*(∑ i ∈ range 2, pa_p _ 1 i) + ∑ i ∈ Ico 2 3, pa_p _ 1 i at he
  rw [he,show Ico 2 3 = ({2}:Finset ℕ) by decide,sum_singleton,sum_range_succ,sum_range_one,
    firstRow (k:=0) rfl (by decide),firstRow (k:=1) rfl (by decide),firstRow (k:=2) rfl (by decide)]
  simp

theorem nonTieWrong : pa_p (sizePair 3 2) 2 1 ≠
    X * (∑ i ∈ range 2, pa_p (sizePair 3 2) 1 i) +
      ∑ i ∈ Ico 2 2, pa_p (sizePair 3 2) 1 i := by
  intro he
  rw [nonTieValue,sum_range_succ,sum_range_one,firstRow (k:=0) rfl (by decide),
    firstRow (k:=1) rfl (by decide)] at he
  have hh := congrArg (Polynomial.eval (1:ℕ)) he
  norm_num at hh

theorem refute_claim_2 : ¬ Audit.A7293.claim_2 := by
  intro h
  have hp (i) (_ : 1 ≤ i) (_ : i ≤ 2) : 0 < sizePair 2 1 i := by
    unfold sizePair; split_ifs <;> decide
  have he := ((h (sizePair 2 1) 2 (by decide) rfl hp).2.2 2 0 (by decide)
    (by decide) (by decide)).1 (by decide)
  change pa_p (sizePair 2 1) 2 0 = X*(∑ i ∈ range 0, pa_p (sizePair 2 1) 1 i) +
    (1+X)*pa_p (sizePair 2 1) 1 0 + ∑ i ∈ Ico 1 1, pa_p (sizePair 2 1) 1 i at he
  rw [tieValue,firstRow (k:=0) rfl (by decide)] at he
  have hh := congrArg (Polynomial.eval (1:ℕ)) he
  norm_num at hh

end Sub.S8106
