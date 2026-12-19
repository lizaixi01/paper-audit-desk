import Mathlib
import Audit.A7304

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8398

open Audit.A7304 Finset
open scoped Classical
variable {ι : Type} {t p : ι → ℝ} {μ ν : ℝ} {i j k : ι}

-- Theorem 3.1. A sharper bound follows by a pairwise comparison
-- against the positive semidefinite kernel min(x,y) on nonnegative reals.
-- Removing the lowest level of the kernel contributes a square.
lemma minQuadratic {β : Type} (s : Finset β) (w f : β → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (f i) (f j) := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s f h
    let g (i : β) := f i - f a
    let q (i j : β) := w i * w j * min (g i) (g j)
    have hg (i : β) (hi : i ∈ s) : 0 ≤ g i := sub_nonneg.mpr (hmin i hi)
    have ga : g a = 0 := sub_self _
    have good : 0 ≤ ∑ i ∈ s.erase a, ∑ j ∈ s.erase a, q i j :=
      ih (s.erase a) (erase_ssubset ha) g (fun i hi => hg i (mem_of_mem_erase hi))
    have keep : (∑ i ∈ s, ∑ j ∈ s, q i j) = ∑ i ∈ s.erase a, ∑ j ∈ s.erase a, q i j := by
      have z : (∑ j ∈ s, q a j) = 0 := by
        apply sum_eq_zero
        intro j hj
        unfold q
        rw [ga,min_eq_left (hg j hj),mul_zero]
      rw [← add_sum_erase s (fun i => ∑ j ∈ s, q i j) ha,z,zero_add]
      apply sum_congr rfl
      intro i hi
      rw [← add_sum_erase s (q i) ha]
      have hz : q i a = 0 := by
        unfold q
        rw [ga,min_eq_right (hg i (mem_of_mem_erase hi)),mul_zero]
      rw [hz,zero_add]
    have e (i j : β) : w i * w j * min (f i) (f j) = q i j + w i * w j * f a := by
      dsimp [q,g]
      rw [min_sub_sub_right]
      ring
    simp_rw [e, sum_add_distrib]
    rw [keep]
    apply add_nonneg good
    have sq : (∑ i ∈ s, ∑ j ∈ s, w i * w j * f a) = (∑ i ∈ s, w i)^2 * f a := by
      simp only [← sum_mul, ← mul_sum, pow_two]
    rw [sq]
    exact mul_nonneg (sq_nonneg _) (nonneg a ha)

lemma kernelSum {β : Type} [Fintype β] (M m : β → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hM : ∀ i, 0 ≤ M i) {r : ℝ}
    (hr : 0 < r) (gold : r^2 = r+1) :
    (∑ i, ∑ j, (min (M i) (M j) + min (m i) (M j) + min (M i) (m j))) ≤
    r * (∑ i, ∑ j, (min (M i) (M j) + min (m i) (m j))) := by
  have h := minQuadratic (univ : Finset (β ⊕ β))
    (Sum.elim (fun _ => (1:ℝ)) (fun _ => -r)) (Sum.elim M m)
    (by intro i _; cases i with
        | inl i => exact hM i
        | inr i => exact hm i)
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    one_mul,mul_one,neg_mul_neg,sum_add_distrib,← mul_sum] at h
  simp only [sum_add_distrib]
  apply le_of_mul_le_mul_left _ hr
  have hA := congrArg (fun z : ℝ => z * ∑ i, ∑ j, min (M i) (M j)) gold
  linarith only [h,hA]

theorem pairCost (gp : obligGenPos t p) (lt : t i<t j) :
    obligD t p i j =
      if p i < t j then t i+p i else t i+t j+min (p i) (p j) := by
  have ne : i ≠ j := by intro h;subst j;exact lt.false
  have pi : p i ≠ t j := (gp.2.2.2.1 j i).symm
  have pp : p i ≠ p j := fun e => ne (gp.2.1 _ _ e)
  rcases pi.lt_or_gt with l|l
  · simp [obligD,obligDelayOne,obligPairOrder,obligChain,obligMerge,lt.le,lt.not_ge,l,l.le,l.not_ge,
      obligSumBefore,obligOpDur]
  rcases pp.lt_or_gt with a|a
  · simp [obligD,obligDelayOne,obligPairOrder,obligChain,obligMerge,lt.le,lt.not_ge,l.not_gt,l.le,l.not_ge,
      a.le,a.not_ge,obligSumBefore,obligOpDur]
    ring
  · simp [obligD,obligDelayOne,obligPairOrder,obligChain,obligMerge,lt.le,lt.not_ge,l.not_gt,l.le,l.not_ge,
      a.le,a.not_ge,obligSumBefore,obligOpDur]
    ring

def topPair (t p : ι → ℝ) (i j : ι) : ℝ :=
  min (obligM t p i) (obligM t p j) + min (min (t i) (p i)) (obligM t p j) +
  min (obligM t p i) (min (t j) (p j))

def lowPair (t p : ι → ℝ) (i j : ι) : ℝ :=
  min (obligM t p i) (obligM t p j) + min (min (t i) (p i)) (min (t j) (p j))

lemma pairUpperForward (nn : obligNonneg t p) (gp : obligGenPos t p)
    (h : t i < t j) : obligD t p i j ≤ topPair t p i j := by
  rw [pairCost gp h]
  unfold topPair obligM
  split
  · rename_i e
    have l : max (t i) (p i) ≤ max (t j) (p j) :=
      (max_le h.le e.le).trans (le_max_left _ _)
    have k : min (t i) (p i) ≤ max (t j) (p j) :=
      (min_le_left _ _).trans (h.le.trans (le_max_left _ _))
    rw [min_eq_left l,min_eq_left k,max_add_min]
    exact le_add_of_nonneg_right (le_min ((nn.1 _).trans (le_max_left _ _))
      (le_min (nn.1 _) (nn.2 _)))
  · rename_i e
    have hi := h.le.trans (le_of_not_gt e)
    rw [max_eq_right hi,min_eq_left hi,min_eq_left (h.le.trans (le_max_left _ _))]
    rcases le_total (t j) (p j) with l | l
    · rw [max_eq_right l,min_eq_left l,min_eq_right (le_of_not_gt e)]
      exact le_of_eq (by ring)
    · rw [max_eq_left l,min_eq_right l,min_eq_right (le_of_not_gt e)]
      exact le_of_eq (by ring)

lemma pairUpper (nn : obligNonneg t p) (gp : obligGenPos t p)
    (h : i ≠ j) : obligD t p i j ≤ topPair t p i j := by
  have hne : t i ≠ t j := fun e => h (gp.1 _ _ e)
  rcases hne.lt_or_gt with l | l
  · exact pairUpperForward nn gp l
  have hD : obligD t p i j = obligD t p j i := by unfold obligD;exact add_comm _ _
  have hU : topPair t p i j = topPair t p j i := by
    unfold topPair
    rw [min_comm (obligM t p i) (obligM t p j),
      min_comm (min (t i) (p i)) (obligM t p j),
      min_comm (obligM t p i) (min (t j) (p j))]
    ring
  rw [hD,hU]
  exact pairUpperForward nn gp l

lemma pairLowerOpt : lowPair t p i j ≤ obligDStar t p i j := by
  unfold lowPair obligDStar obligM obligSigma
  apply min_add_min_le_min_add_add.trans
  simp only [max_add_min, le_refl]

lemma upperTotal [Fintype ι] [DecidableEq ι] (nn : obligNonneg t p) (gp : obligGenPos t p) :
    2*obligAlg t p ≤ (∑ i, obligSigma t p i) + ∑ i, ∑ j, topPair t p i j := by
  have pair (i j : ι) :
      2*(if i = j then 0 else obligD t p i j/2) +
      (if i = j then obligSigma t p i else 0) ≤ topPair t p i j := by
    by_cases e : i = j
    · subst j
      have h : 0 ≤ min (t i) (p i) := le_min (nn.1 i) (nn.2 i)
      have hm : min (t i) (p i) ≤ max (t i) (p i) :=
        (min_le_left _ _).trans (le_max_left _ _)
      simp only [ite_true,mul_zero,zero_add,topPair,obligM,min_self,min_eq_left hm,
        min_eq_right hm,max_add_min,obligSigma]
      linarith
    · rw [ite_eq_right e,ite_eq_right e]
      linarith [pairUpper nn gp e]
  have h := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true] at h
  unfold obligAlg
  linarith

lemma lowerTotal [Fintype ι] [DecidableEq ι] (t p : ι → ℝ) :
    (∑ i, obligSigma t p i) + (∑ i, ∑ j, lowPair t p i j) ≤ 2*obligOpt t p := by
  have pair (i j : ι) : lowPair t p i j ≤
      2*(if i = j then 0 else obligDStar t p i j/2) +
      (if i = j then obligSigma t p i else 0) := by
    by_cases e : i = j
    · subst j
      simp [lowPair,obligM,obligSigma,max_add_min]
    · rw [ite_eq_right e,ite_eq_right e]
      linarith [pairLowerOpt (t := t) (p := p) (i := i) (j := j)]
  have h := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,ite_true] at h
  unfold obligOpt
  linarith

lemma goldenBound [Fintype ι] [DecidableEq ι] (nn : obligNonneg t p) (gp : obligGenPos t p)
    {r : ℝ} (hr : 1 ≤ r) (gold : r^2 = r+1) :
    obligAlg t p ≤ r * obligOpt t p := by
  have rp := zero_lt_one.trans_le hr
  have h : (∑ i, ∑ j, topPair t p i j) ≤ r * ∑ i, ∑ j, lowPair t p i j :=
    kernelSum (obligM t p) (fun i => min (t i) (p i))
      (fun i => le_min (nn.1 i) (nn.2 i)) (fun i => (nn.1 i).trans (le_max_left _ _)) rp gold
  have hn : 0 ≤ ∑ i, obligSigma t p i := sum_nonneg fun i _ => add_nonneg (nn.1 i) (nn.2 i)
  have hs := mul_le_mul_of_nonneg_right hr hn
  have ho := mul_le_mul_of_nonneg_left (lowerTotal t p) rp.le
  linarith only [h,hs,ho,upperTotal nn gp]

lemma lowerRho {r : ℝ} (hr : 1 ≤ r) (gold : r^2 = r+1) (par : obligParam μ ν) :
    r ≤ obligRhoBound μ ν := by
  obtain ⟨hm,hv,_,hdiv,_⟩ := par
  have mp := zero_lt_one.trans hm
  unfold obligRhoBound obligMaxList
  simp only [List.foldr_cons,List.foldr_nil,le_max_iff]
  by_cases e : r ≤ 1+ν
  · tauto
  have em : r ≤ μ := by
    by_contra! h
    have h1 := (div_lt_iff₀ hv).mp hdiv
    have h2 := mul_le_mul_of_nonneg_right h.le hv.le
    have h3 := mul_le_mul_of_nonneg_left (show ν ≤ r-1 by linarith) (zero_le_one.trans hr)
    linarith
  have term : r ≤ (2*μ+1)/(μ+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have h2 : r ≤ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left em (sub_nonneg.mpr h2)]
  tauto

theorem prove_claim_1 : Audit.A7304.claim_1 := by
  intro β _ _ _ t p nn gp u v par
  let r := (1+Real.sqrt 5)/2
  have sq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : 1 ≤ r := by unfold r; nlinarith [Real.sqrt_nonneg 5]
  have hg : r^2 = r+1 := by unfold r;linarith
  have pos (i) : 0 ≤ obligSigma t p i := add_nonneg (nn.1 i) (nn.2 i)
  have ho : 0 ≤ obligOpt t p := by
    unfold obligOpt
    apply add_nonneg (sum_nonneg (fun i _ => pos i))
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    split
    · exact le_rfl
    · exact div_nonneg (le_min (pos _) (pos _)) (by norm_num)
  exact (goldenBound nn gp hr hg).trans
    (mul_le_mul_of_nonneg_right (lowerRho hr hg par) ho)

-- arXiv 2406.16734v1, Section 4. Service cost is the sum of
-- completion times in the absence of tests.
noncomputable def tri (x : ℝ) := x*(x+1)/2

def service : List ℝ → ℝ
  | [] => 0
  | a :: l => a * (l.length + (1:ℝ)) + service l

def tested (l : List ℝ) : List (Bool × ℝ) :=
  l.flatMap (fun a => [(false,1),(true,a)])

def processing (l : List ℝ) := l.map (fun a => (true,a))

lemma serviceAppend (l r : List ℝ) :
    service (l ++ r) = service l + service r + r.length * l.sum := by
  induction l with
  | nil => simp [service]
  | cons a l ih =>
    simp only [List.cons_append,service,ih,List.length_append,List.sum_cons,Nat.cast_add]
    ring

lemma goTested (l : List ℝ) (u c : ℝ) :
    obligCostGo (tested l) u c =
      c + l.length*u + tri l.length + service l := by
  induction l generalizing u c with
  | nil => simp [tested,obligCostGo,tri,service]
  | cons x l ih =>
    change obligCostGo ((false,1) :: (true,x) :: tested l) _ _ = _
    rw [obligCostGo,obligCostGo,ih]
    simp [List.length_cons,service,tri]
    ring

lemma goProc (l : List ℝ) (u c : ℝ) :
    obligCostGo (processing l) u c = c + l.length*u + service l := by
  induction l generalizing u c with
  | nil => simp [processing,obligCostGo,service]
  | cons x l ih =>
    change obligCostGo ((true,x) :: processing l) _ _ = _
    rw [obligCostGo,ih]
    simp [List.length_cons,service]
    ring

lemma sumTested (l r : List ℝ) :
    obligSumC (tested (l++r)) =
      tri l.length + service l + r.length * ((l.length:ℝ)+l.sum) +
      tri r.length + service r := by
  rw [obligSumC,goTested,serviceAppend,List.length_append,Nat.cast_add]
  unfold tri
  ring

lemma payout (l : List ℝ) (y : ℝ) (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ y) :
    0 ≤ l.sum ∧ l.sum ≤ l.length*y ∧
      y*l.sum + l.sum^2 ≤ 2*y*service l ∧
      2*y*service l ≤ y*(2*l.length+1)*l.sum - l.sum^2 := by
  induction l with
  | nil => simp [service]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨⟨ha,hy⟩,h⟩ := h
    obtain ⟨hs,hsy,low,high⟩ := ih h
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,service]
    refine ⟨add_nonneg ha hs,by linarith,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hsy ha, mul_le_mul_of_nonneg_left hy ha]
    · linarith [mul_le_mul_of_nonneg_left hy ha, mul_le_mul_of_nonneg_left hy hs]

lemma serviceLower (l : List ℝ) (y : ℝ) (h : ∀ a ∈ l, y ≤ a) :
    y * tri l.length ≤ service l := by
  induction l with
  | nil => simp [tri,service]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    specialize ih h.2
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,service]
    unfold tri at *
    linarith [mul_le_mul_of_nonneg_right h.1 (show 0 ≤ (l.length:ℝ)+1 by positivity)]

noncomputable def shortList (y : ℝ) (s : List ℝ) :=
  s.filter (fun x => decide (x ≤ y))

noncomputable def longList (y : ℝ) (s : List ℝ) :=
  s.filter (fun x => decide (y < x))

noncomputable def firstOps (y : ℝ) (s : List ℝ) : List (Bool × ℝ) :=
  s.flatMap fun x => if x ≤ y then [(false,1),(true,x)] else [(false,1)]

lemma sortedSplit (y : ℝ) (s r : List ℝ) (perm : s.Perm r) :
    s.mergeSort = (shortList y r).mergeSort ++ (longList y r).mergeSort := by
  have all : (shortList y r ++ longList y r).Perm r := by
    unfold shortList longList
    have e : (fun x : ℝ => decide (y < x)) = (fun x : ℝ => !(decide (x ≤ y))) := by
      funext x
      by_cases hx : x ≤ y
      · simp [hx,not_lt.mpr hx]
      · simp [hx,lt_of_not_ge hx]
    rw [e]
    exact List.filter_append_perm _ _
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_mergeSort' _ _) ?_ ?_
  · rw [List.pairwise_append]
    refine ⟨List.pairwise_mergeSort' _ _, List.pairwise_mergeSort' _ _, ?_⟩
    intro x hx z hz
    simp only [shortList,longList,List.mem_mergeSort,List.mem_filter,decide_eq_true_eq] at hx hz
    exact hx.2.trans hz.2.le
  · exact ((List.mergeSort_perm _ _).trans perm).trans
      (((List.mergeSort_perm _ _).append (List.mergeSort_perm _ _)).trans all).symm

lemma goFirst (y : ℝ) (s l : List ℝ) (u c : ℝ) :
    obligCostGo (firstOps y s ++ processing l) u c ≤
      c + (shortList y s).length * (u + (longList y s).length) +
      tri (shortList y s).length + service (shortList y s) +
      l.length * (u + (shortList y s).length + (longList y s).length + (shortList y s).sum) +
      service l := by
  induction s generalizing u c with
  | nil =>
    simp [firstOps,shortList,longList,goProc,tri,service]
  | cons x s ih =>
    by_cases hx : x ≤ y
    · have e : firstOps y (x :: s) = (false,1) :: (true,x) :: firstOps y s := by
        simp [firstOps,hx]
      have hs : shortList y (x :: s) = x :: shortList y s := by simp [shortList,hx]
      have hl : longList y (x :: s) = longList y s := by simp [longList,not_lt.mpr hx]
      rw [e,hs,hl,List.cons_append,List.cons_append,obligCostGo,obligCostGo]
      simp only [Bool.false_eq_true,↓reduceIte,List.length_cons,List.sum_cons,
        Nat.cast_add,Nat.cast_one,service]
      apply (ih (u+1+x) (c+(u+1+x))).trans
      unfold tri
      linarith [Nat.cast_nonneg (α := ℝ) (longList y s).length]
    · have e : firstOps y (x :: s) = (false,1) :: firstOps y s := by
        simp [firstOps,hx]
      have hs : shortList y (x :: s) = shortList y s := by simp [shortList,hx]
      have hl : longList y (x :: s) = x :: longList y s := by simp [longList,lt_of_not_ge hx]
      rw [e,hs,hl,List.cons_append,obligCostGo]
      simp only [Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.cast_add,Nat.cast_one]
      apply (ih (u+1) c).trans
      exact le_of_eq (by ring)

lemma sidleDuration {α : Type} [DecidableEq α] (y : ℝ) (p : α → ℝ) (o : List α) :
    obligSidleDur y p o = firstOps y (o.map p) ++
      processing (longList y (o.map p)).mergeSort := by
  rw [obligSidleDur,firstOps,List.flatMap_map,longList,List.filter_map]
  rfl

def thresholdCubic (y : ℝ) := 2*y^3-9*y^2+10*y-2
def discriminantS (y : ℝ) := 9-2*y-y^2-2*y^3+y^4
noncomputable def sidleRatio (y : ℝ) :=
  1/2 * (1-y+y^2+Real.sqrt (discriminantS y))

lemma thresholdRoot : ∃ y ∈ Set.Icc (1.35:ℝ) 1.36, thresholdCubic y = 0 := by
  have hc : Continuous (fun z => -thresholdCubic z) := by unfold thresholdCubic;fun_prop
  obtain ⟨y,h,e⟩ := intermediate_value_Icc (by norm_num : (1.35:ℝ) ≤ 1.36)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (-thresholdCubic 1.35) (-thresholdCubic 1.36)
      by norm_num [thresholdCubic])
  exact ⟨y,h,neg_eq_zero.mp e⟩

lemma thresholdUnique {x y : ℝ} (hx : 1 < x) (hx' : x < 2)
    (hy : 1 < y) (hy' : y < 2) (ex : thresholdCubic x = 0) (ey : thresholdCubic y = 0) :
    x = y := by
  have neg : 2*x^2+2*x*y+2*y^2-9*(x+y)+10 < 0 := by
    nlinarith [sq_nonneg (x-y)]
  have h : (x-y)*(2*x^2+2*x*y+2*y^2-9*(x+y)+10) = 0 := by
    unfold thresholdCubic at ex ey
    linear_combination ex - ey
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right neg.ne)

lemma ratioFacts {y : ℝ} (hy : 1.35 ≤ y) (hy' : y ≤ 1.36) :
    1 ≤ sidleRatio y ∧ sidleRatio y ≤ 1.585 ∧
    (sidleRatio y-1-(1-y)^2)*(sidleRatio y+1-y) = y*(2-y)^2 := by
  have tr : 1 ≤ 1-y+y^2 := by nlinarith
  have hr : (1-y+y^2)^2 ≤ discriminantS y := by
    unfold discriminantS
    linarith [show y^2 ≤ 2 by nlinarith]
  have hr' : 0 ≤ discriminantS y := (sq_nonneg _).trans hr
  have root := Real.sq_sqrt hr'
  have lower : 1-y+y^2 ≤ Real.sqrt (discriminantS y) :=
    le_of_sq_le_sq (hr.trans_eq root.symm) (Real.sqrt_nonneg _)
  have upper : Real.sqrt (discriminantS y) ≤ 2*1.585 - (1-y+y^2) := by
    apply le_of_sq_le_sq
    · rw [root]
      unfold discriminantS
      linarith [mul_nonneg (show 0 ≤ y-1.35 by linarith) (show 0 ≤ 1.36-y by linarith)]
    · nlinarith
  unfold sidleRatio
  refine ⟨by linarith,by linarith,?_⟩
  unfold discriminantS at *
  linear_combination root / 4

-- Completing two squares is enough. No change to the processing
-- times and no continuous relaxation of the list lengths is needed.
lemma homogeneousS {y r : ℝ} (hy : 1.35 ≤ y) (hy' : y ≤ 1.36) (hr : 1 ≤ r)
    (eq : (r-1-(1-y)^2)*(r+1-y) = y*(2-y)^2) (n z l : ℝ) :
    0 ≤ y*(r-1-(1-y)^2)*n^2 - 2*y*(2-y)*n*z + (r+1-y)*z^2 +
      y*(l-((1-y)*n+z))^2 := by
  have pos : 0 < r+1-y := by linarith
  have fy : 0 ≤ y := by linarith
  apply add_nonneg _ (mul_nonneg fy (sq_nonneg _))
  apply nonneg_of_mul_nonneg_left _ pos
  have e : (y*(r-1-(1-y)^2)*n^2 - 2*y*(2-y)*n*z + (r+1-y)*z^2)*(r+1-y) =
      ((r+1-y)*z - y*(2-y)*n)^2 := by
    linear_combination y*n^2*eq
  rw [e]
  exact sq_nonneg _

lemma combineS {y r : ℝ} (hy : 1.35 ≤ y) (hy' : y ≤ 1.36) (hr : 1 ≤ r)
    (eq : (r-1-(1-y)^2)*(r+1-y) = y*(2-y)^2)
    {k l P A B C : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hp : 0 ≤ P)
    (ha : 2*y*A ≤ y*(2*k+1)*P - P^2) (hb : y*P + P^2 ≤ 2*y*B)
    (hc : y*tri l ≤ C) :
    k*l + tri k + A + l*(k+l+P) + C ≤
      r * (tri k + B + l*(k+P) + tri l + C) := by
  have yp : 0 < y := by linarith
  have rp : 0 ≤ r := by linarith
  have hcapital := homogeneousS hy hy' hr eq (k+l) (P+y*l) l
  have linear : 0 ≤ y*((r-1)*(k+P+(y+1)*l)+l) :=
    mul_nonneg yp.le (add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) hl)
  have hs := mul_le_mul_of_nonneg_left hb rp
  have ht := mul_le_mul_of_nonneg_left hc (mul_nonneg
    (show 0 ≤ 2*y by positivity) (sub_nonneg.mpr hr))
  apply le_of_mul_le_mul_left _ (show 0 < 2*y by positivity)
  unfold tri at *
  linarith only [hcapital,linear,ha,hs,ht]

theorem prove_claim_14 : Audit.A7304.claim_14 := by
  obtain ⟨y,⟨hy,hy'⟩,ey⟩ := thresholdRoot
  obtain ⟨hr,hup,eq⟩ := ratioFacts hy hy'
  refine ⟨y,ey,by linarith,by linarith,?_,?_,hup⟩
  · intro x hx hx' ex
    exact thresholdUnique hx hx' (by linarith) (by linarith) ex ey
  intro α _ _ p o hp ho hall
  let a := o.map p
  let s := shortList y a
  let l := longList y a
  let S := s.mergeSort
  let L := l.mergeSort
  have hs : S.Perm s := List.mergeSort_perm _ _
  have hl : L.Perm l := List.mergeSort_perm _ _
  have hshort (x : ℝ) (hx : x ∈ s) : 0 ≤ x ∧ x ≤ y := by
    obtain ⟨h,hyx⟩ := List.mem_filter.mp hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨hp i,of_decide_eq_true hyx⟩
  have hlong (x : ℝ) (hx : x ∈ L) : y ≤ x := by
    have h : x ∈ l := hl.mem_iff.mp hx
    exact le_of_lt (of_decide_eq_true (List.mem_filter.mp h).2)
  have h1 := payout s y hshort
  have h2 := (payout S y (fun x hx => hshort x (hs.mem_iff.mp hx))).2.2.1
  rw [hs.sum_eq] at h2
  have h3 := serviceLower L y hlong
  have optOrder : ((univ : Finset α).toList.map p).Perm a := by
    apply List.Perm.map
    exact (List.perm_ext_iff_of_nodup (nodup_toList _) ho).mpr (fun j => by simp [hall j])
  change obligSumC (obligSidleDur y p o) ≤ sidleRatio y *
    obligSumC (tested ((univ.toList.map p).mergeSort))
  rw [sidleDuration, sortedSplit y _ a optOrder]
  change obligCostGo (firstOps y a ++ processing L) 0 0 ≤ sidleRatio y * obligSumC (tested (S ++ L))
  apply (goFirst y a L 0 0).trans
  rw [sumTested,hs.length_eq, hs.sum_eq]
  change 0 + s.length * (0 + (l.length:ℝ)) + tri s.length + service s +
      L.length * (0 + (s.length:ℝ) + l.length + s.sum) + service L ≤ _
  rw [← hl.length_eq, zero_add, zero_add, zero_add]
  exact combineS hy hy' hr eq (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1.1 h1.2.2.2 h2 h3

-- Theorem 4.1. Split the cost of each completion among the
-- contributing jobs, recording tests and executions separately.
variable {α : Type} [Fintype α] [DecidableEq α]

lemma opIdx (s : List (obligOp α)) (i : α) (b : Bool) :
    s.findIdx (fun o => decide (o.1 = i ∧ o.2 = b)) = s.idxOf (i,b) := by
  rw [List.idxOf]
  congr 1

lemma validMember {s : List (obligOp α)} (h : obligValidSchedule s) (o : obligOp α) :
    o ∈ s := by
  rw [h.1.mem_iff]
  obtain ⟨i,b⟩ := o
  exact List.mem_flatMap.mpr ⟨i,by simp,by cases b <;> simp⟩

lemma validEarly {s : List (obligOp α)} (h : obligValidSchedule s) (j : α) :
    s.idxOf (j,false) < s.idxOf (j,true) := by
  rw [← opIdx,← opIdx]
  exact h.2 j

lemma validUnique {s : List (obligOp α)} (h : obligValidSchedule s) : s.Nodup := by
  rw [h.1.nodup_iff,List.nodup_flatMap]
  refine ⟨by simp,?_⟩
  apply List.Pairwise.imp _ (show (univ : Finset α).toList.Pairwise (· ≠ ·) from nodup_toList _)
  intro i j hij
  apply List.disjoint_left.mpr
  intro x hx hx'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with e | e <;> exact hij (congrArg Prod.fst e)

def contribution (p : α → ℝ) (s : List (obligOp α)) (i j : α) :=
  (if s.idxOf (i,true) ≤ s.idxOf (j,true) then p i else 0) +
  (if s.idxOf (i,false) ≤ s.idxOf (j,true) then 1 else 0)

lemma costContrib {s : List (obligOp α)} (h : obligValidSchedule s) (p : α → ℝ) :
    obligScheduleCost p s = ∑ j, ∑ i, contribution p s i j := by
  unfold obligScheduleCost
  apply Finset.sum_congr rfl
  intro j _
  rw [opIdx]
  let m := s.idxOf (j,true)+1
  have un : (s.take m).Nodup := (validUnique h).sublist (List.take_sublist _ _)
  have eq : (s.take m).toFinset =
      (univ : Finset (obligOp α)).filter (fun o => s.idxOf o < m) := by
    ext o
    simp only [List.mem_toFinset,List.mem_take_iff_idxOf_lt (validMember h o),
      mem_filter,mem_univ,true_and]
  rw [← List.sum_toFinset _ un,eq,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [obligOpTime,m,contribution,Nat.lt_succ_iff]

lemma testedIdx {s : List (obligOp α)} (h : obligValidSchedule s) (i : α) (m : ℕ) :
    i ∈ obligTestedBefore s m ↔ s.idxOf (i,false) < m := by
  rw [obligTestedBefore,List.mem_toFinset,List.mem_filterMap,
    ← List.mem_take_iff_idxOf_lt (validMember h (i,false))]
  constructor
  · rintro ⟨⟨j,b⟩,hj,he⟩
    cases b with
    | true => simp at he
    | false =>
      have e : j = i := by simpa using he
      exact e ▸ hj
  · exact fun hi => ⟨(i,false),hi,rfl⟩

lemma existsCut {s : List (obligOp α)} (h : obligValidSchedule s)
    {m : ℕ} (hm : m ≤ Fintype.card α) : ∃ l, (obligTestedBefore s l).card = m := by
  have full : obligTestedBefore s s.length = univ := by
    ext i
    rw [testedIdx h,List.idxOf_lt_length_iff]
    exact iff_of_true (validMember h _) (mem_univ _)
  have ex : ∃ l, m ≤ (obligTestedBefore s l).card := ⟨s.length,by rwa [full,card_univ]⟩
  have step (l : ℕ) :
      (obligTestedBefore s (l+1)).card ≤ (obligTestedBefore s l).card + 1 := by
    unfold obligTestedBefore
    rw [List.take_succ,List.filterMap_append,List.toFinset_append]
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    cases s[l]? with
    | none => simp
    | some o =>
      obtain ⟨i,b⟩ := o
      cases b <;> simp
  refine ⟨Nat.find ex,le_antisymm ?_ (Nat.find_spec ex)⟩
  cases e : Nat.find ex with
  | zero => simp [obligTestedBefore]
  | succ l =>
    have h1 : ¬ m ≤ (obligTestedBefore s l).card := Nat.find_min ex (by omega)
    exact (step l).trans (by omega)

def heavyFirst (p : α → ℝ) (s : List (obligOp α)) :=
  ∀ i j, p i = 1 → p j = 0 → s.idxOf (i,false) < s.idxOf (j,false)

-- First run the algorithm on all ones. The m tests revealed by the
-- cut are the only entries fixed at one in the actual instance.
lemma adaptive (A : (α → ℝ) → List (obligOp α)) (causal : obligCausal A)
    (valid : ∀ p, obligValidSchedule (A p)) {m : ℕ} (hm : m ≤ Fintype.card α) :
    ∃ p : α → ℝ, (∀ i, p i = 0 ∨ p i = 1) ∧ (∑ i, p i) = m ∧ heavyFirst p (A p) := by
  let q : α → ℝ := fun _ => 1
  obtain ⟨l,hl⟩ := existsCut (valid q) hm
  let U := obligTestedBefore (A q) l
  let p : α → ℝ := fun i => if i ∈ U then 1 else 0
  have eq (r : ℕ) (hr : r ≤ l) : (A q).take r = (A p).take r := by
    induction r with
    | zero => simp
    | succ r ih =>
      apply causal q p r (ih (by omega))
      intro i hi
      have hu : i ∈ U := (testedIdx (valid q) i l).mpr
        (((testedIdx (valid q) i r).mp hi).trans_le (by omega))
      simp [p,q,hu]
  have e : U = obligTestedBefore (A p) l := by
    unfold U obligTestedBefore
    rw [eq l le_rfl]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    unfold p
    split <;> simp
  · unfold p
    rw [Finset.sum_boole]
    have hu : univ.filter (fun i => i ∈ U) = U := by ext; simp
    rw [hu]
    exact congrArg Nat.cast hl
  · intro i j hi hj
    have hin : i ∈ U := by by_contra h; simp [p,h] at hi
    have hout : j ∉ U := by intro h; simp [p,h] at hj
    rw [e,testedIdx (valid p)] at hin hout
    omega

lemma onePair {s : List (obligOp α)} {p : α → ℝ} (h : obligValidSchedule s)
    (bin : ∀ i, p i = 0 ∨ p i = 1) (first : heavyFirst p s)
    {i j : α} (hi : s.idxOf (i,true) ≤ s.idxOf (j,true)) :
    1 + p i + p j - p i*p j ≤ contribution p s i j + contribution p s j i := by
  have t := validEarly h i
  have nn : 0 ≤ p j := by rcases bin j with e|e <;> simp [e]
  have nn' : 0 ≤ contribution p s j i := by unfold contribution; split_ifs <;> positivity
  have own : contribution p s i j = p i + 1 := by
    unfold contribution
    rw [ite_eq_left hi,ite_eq_left (t.le.trans hi)]
  rw [own]
  rcases bin i with zi | oi
  · rcases bin j with zj | oj
    · rw [zi,zj]; linarith
    have test := (first j i oj zi).trans t
    rw [zi, oj, contribution, ite_eq_left test.le,oj]
    split <;> norm_num
  · rw [oi]
    linarith

lemma pairLower {s : List (obligOp α)} {p : α → ℝ} (h : obligValidSchedule s)
    (bin : ∀ i, p i = 0 ∨ p i = 1) (first : heavyFirst p s) (i j : α) :
    1 + p i + p j - p i*p j + (if i = j then 1+p i else 0) ≤
      contribution p s i j + contribution p s j i := by
  by_cases e : i = j
  · subst j
    unfold contribution
    simp only [le_refl,ite_true,ite_eq_left (validEarly h i).le]
    rcases bin i with a|a <;> rw [a] <;> norm_num
  rw [ite_eq_right e,add_zero]
  rcases le_total (s.idxOf (i,true)) (s.idxOf (j,true)) with l | l
  · exact onePair h bin first l
  · linarith [onePair h bin first l]

lemma algorithmLower {s : List (obligOp α)} {p : α → ℝ} (h : obligValidSchedule s)
    (bin : ∀ i, p i = 0 ∨ p i = 1) (first : heavyFirst p s) :
    let n := (Fintype.card α : ℝ)
    let m := ∑ i, p i
    n^2 + 2*m*n - m^2 + n + m ≤ 2*obligScheduleCost p s := by
  dsimp only
  have hl := Finset.sum_le_sum (s := univ) fun j _ =>
    Finset.sum_le_sum (s := univ) fun i _ => pairLower h bin first i j
  rw [costContrib h]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,ite_true,mul_one,← sum_mul,← mul_sum] at hl
  have swap : (∑ j, ∑ i, contribution p s j i) = ∑ j, ∑ i, contribution p s i j := sum_comm
  rw [swap] at hl
  linarith

lemma onesSum (s : List ℝ) (h : ∀ x ∈ s, x = 1) : s.sum = s.length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons,h.1,ih h.2,List.length_cons]
    push_cast
    ring

lemma binaryService (s : List ℝ) (ord : s.Pairwise (· ≤ ·))
    (bin : ∀ a ∈ s, a = 0 ∨ a = 1) : service s = tri s.sum := by
  induction s with
  | nil => simp [service,tri]
  | cons x s ih =>
    rw [List.pairwise_cons] at ord
    rw [List.forall_mem_cons] at bin
    rw [service,List.sum_cons,ih ord.2 bin.2]
    rcases bin.1 with hx | hx
    · simp [hx]
    · have all (a : ℝ) (ha : a ∈ s) : a = 1 := by
        have := ord.1 a ha
        rcases bin.2 a ha with l|l <;> linarith
      rw [hx,onesSum s all]
      unfold tri
      ring

lemma optimumBinary {p : α → ℝ} (bin : ∀ i, p i = 0 ∨ p i = 1) :
    obligOptUniform p = tri (Fintype.card α) + tri (∑ i, p i) := by
  let s := (univ : Finset α).toList.map p
  let r := s.mergeSort
  have hr : r.Perm s := List.mergeSort_perm _ _
  have hs : s.sum = ∑ i, p i := by
    rw [← List.sum_toFinset p (nodup_toList (univ : Finset α))]
    simp
  have hl : r.length = Fintype.card α := by rw [hr.length_eq];simp [s]
  have hb (x : ℝ) (hx : x ∈ r) : x = 0 ∨ x = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (hr.mem_iff.mp hx)
    exact bin i
  change obligCostGo (tested r) 0 0 = _
  rw [goTested, binaryService r (List.pairwise_mergeSort' _ _) hb,hl, hr.sum_eq,hs]
  ring

lemma integerError {r n m ε : ℝ} (hr : r^2 = 2) (h₁ : 1 < r) (h₂ : r < 2)
    (hn : 1 ≤ n) (hm : 0 ≤ m) (hmn : m ≤ n) (he : 0 < ε)
    (hb : 5 < n*ε) (ml : m ≤ (r-1)*n) (mu : (r-1)*n < m+1) :
    2 * ((r-ε) * (tri n + tri m)) ≤ n^2 + 2*m*n - m^2 + n + m := by
  have e : (r+1)*(m-(r-1)*n)^2 + (r-1)*(n+m) =
      r*(n^2+m^2+n+m) - (n^2+2*m*n-m^2+n+m) := by
    linear_combination ((r-1)*n^2-2*n*m)*hr
  have hdiff : (m-(r-1)*n)^2 ≤ 1 := by
    have h : -1 ≤ m-(r-1)*n := by linarith
    have h' : m-(r-1)*n ≤ 0 := by linarith
    nlinarith only [h,h']
  have hs : (r+1)*(m-(r-1)*n)^2 ≤ 3 :=
    (mul_le_mul_of_nonneg_left hdiff (show 0 ≤ r+1 by linarith)).trans (by linarith)
  have hj : (r-1)*(n+m) ≤ 2*n :=
    (mul_le_mul_of_nonneg_right (show r-1 ≤ 1 by linarith)
      (show 0 ≤ n+m by linarith)).trans (by linarith)
  have hn' : 0 ≤ n := by linarith
  have hsz := mul_le_mul_of_nonneg_left (show 0 ≤ m^2 + n + m by positivity) he.le
  unfold tri
  linarith only [e,hs,hj,hn,hsz,mul_le_mul_of_nonneg_right hb.le hn']

theorem prove_claim_13 : Audit.A7304.claim_13 := by
  intro A causal valid ε he
  obtain ⟨n,large⟩ := exists_nat_gt (5/ε)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) large
  have hn : 0 < n := by exact_mod_cast hp
  let r := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have r₁ : 1 < r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have r₂ : r < 2 := by nlinarith
  let m := ⌊(r-1)*(n:ℝ)⌋₊
  have ml : (m:ℝ) ≤ (r-1)*n := Nat.floor_le (mul_nonneg (sub_nonneg.mpr r₁.le) hp.le)
  have mu : (r-1)*n < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have mn : (m:ℝ) ≤ n := ml.trans (mul_le_of_le_one_left hp.le (by linarith))
  have mc : m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact_mod_cast mn
  obtain ⟨p,bin,tot,h⟩ := adaptive (A n) (causal n) (valid n) mc
  refine ⟨n,hn,p,?_,?_⟩
  · intro j
    rcases bin j with e|e <;> simp [e]
  rw [optimumBinary bin, Fintype.card_fin,tot]
  have ht : 0 < tri n + tri m := by unfold tri; positivity
  apply (le_div_iff₀ ht).mpr
  have alg := algorithmLower (valid n p) bin h
  dsimp only at alg
  rw [Fintype.card_fin,tot] at alg
  have approx := integerError hr r₁ r₂
    (show (1:ℝ) ≤ n by exact_mod_cast hn) (Nat.cast_nonneg m) mn he
    ((div_lt_iff₀ he).mp large) ml mu
  exact le_of_mul_le_mul_left (approx.trans alg) (by norm_num : (0:ℝ) < 2)

end Sub.S8398
