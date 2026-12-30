import Audit.A9224
import Audit.A9224s11
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Finset.Sort

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11336

open Audit.A9224.Friedman0405020PolynomialReadback (coefficientNorm)
open Audit.A9224.Friedman0405020LateReadback (outgoing)
open Audit.A9224.Friedman0405020TangleReadback (TaggedGraph)
open Audit.A9224 Audit.A9224.Friedman0405020WalkReadback Audit.A9224.Friedman0405020LateReadback
open Audit.A9224.Friedman0405020PolynomialReadback (ramanujanOrder proveDefinition71Uniqueness)
open scoped Classical
open Finset Filter
variable {s d k n : ℕ}
private abbrev It (n k : ℕ) := Fin (k+1) → Fin n
private abbrev Wd (s k : ℕ) := Fin k → Fin s × Bool

open PowerSeries
private noncomputable def rr (f : ℕ → ℝ) (P : PowerSeries ℝ) (m n : ℕ) : ℝ :=
  (n:ℝ)^m * (f n - ∑ j ∈ range m, coeff j P / (n:ℝ)^j)
private def Good (f : ℕ → ℝ) (P : PowerSeries ℝ) : Prop :=
  ∀ m, Tendsto (rr f P m) atTop (nhds (coeff m P))
variable {f g : ℕ → ℝ} {P Q : PowerSeries ℝ}

private theorem rrzero : rr f P 0 n = f n := by simp [rr]
private theorem rrsucc (hn : 0<n) (m : ℕ) :
    rr f P (m+1) n = (n:ℝ) * (rr f P m n - coeff m P) := by
  unfold rr
  rw [sum_range_succ,pow_succ]
  field_simp
  <;> ring
private theorem Good.congr (hf : Good f P) (h : f =ᶠ[atTop] g) : Good g P := by
  intro m
  apply (hf m).congr'
  filter_upwards [h] with n hn
  simp only [rr,hn]
private theorem goodOne : Good (fun _ => 1) 1 := by
  intro m
  apply tendsto_const_nhds.congr'
  filter_upwards with n
  cases m with
  | zero => simp [rr]
  | succ m =>
    simp [rr,coeff_one,ite_div,Finset.sum_ite_eq']
private theorem goodSum {I : Type} (S : Finset I) (v : I → ℕ → ℝ)
    (B : I → PowerSeries ℝ) (h : ∀ i ∈ S, Good (v i) (B i)) :
    Good (fun n => ∑ i ∈ S, v i n) (∑ i ∈ S, B i) := by
  intro m
  rw [map_sum]
  apply (tendsto_finsetSum (f:=fun i => rr (v i) (B i) m) S (fun i hi => h i hi m)).congr'
  filter_upwards with n
  simp only [rr, map_sum, sum_div]
  rw [sum_comm (s:=range m), ← sum_sub_distrib, mul_sum]

private noncomputable def fac (a n : ℕ) : ℝ := 1 - (a:ℝ)/n
private theorem lc0 (a : ℕ) : coeff 0 (P * linearFactor a) = coeff 0 P := by
  simp [linearFactor,mul_sub,←mul_assoc]
private theorem lcs (a m : ℕ) :
    coeff (m+1) (P * linearFactor a) = coeff (m+1) P - coeff m P * (a:ℝ) := by
  simp only [linearFactor,mul_sub,mul_one,←mul_assoc,map_sub,coeff_succ_mul_X,coeff_mul_C]
private theorem rrMul (a m : ℕ) (hn : 0<n) :
    rr (fun l => f l * fac a l) (P * linearFactor a) (m+1) n =
      rr f P (m+1) n - rr f P m n * (a:ℝ) := by
  induction m with
  | zero =>
    rw [rrsucc hn,rrsucc hn,rrzero,rrzero,lc0]
    unfold fac
    field_simp
    <;> ring
  | succ m ih =>
    rw [rrsucc hn, ih, lcs, rrsucc hn (m+1)]
    rw [rrsucc hn m]; ring
private theorem facLim (a : ℕ) : Tendsto (fac a) atTop (nhds 1) := by
  unfold fac
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_const_nhds (x:=(a:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)

private theorem goodFac (hf : Good f P) (a : ℕ) :
    Good (fun n => f n * fac a n) (P * linearFactor a) := by
  intro m
  cases m with
  | zero =>
    simpa only [show (rr (fun l => f l * fac a l) (P*linearFactor a) 0) =
      (fun n => rr f P 0 n * fac a n) by ext; simp [rrzero], lc0, mul_one] using
      (show Tendsto (fun n => rr f P 0 n * fac a n) _ (nhds (coeff 0 P)) by
        simpa using (hf 0).mul (facLim a))
  | succ m =>
    rw [lcs]
    apply ((hf (m+1)).sub ((hf m).mul_const (a:ℝ))).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (rrMul a m hn).symm

private theorem unFac (a : ℕ) (hf : Good (fun n => f n * fac a n) (P * linearFactor a)) :
    Good f P := by
  intro m
  induction m with
  | zero =>
    have hu := hf 0
    rw [lc0] at hu
    have he := hu.div (facLim a) one_ne_zero
    rw [div_one] at he
    apply he.congr'
    filter_upwards [(facLim a).eventually_ne one_ne_zero] with n hn
    rw [Pi.div_apply,rrzero,rrzero,mul_div_cancel_right₀ _ hn]
  | succ m ih =>
    have hu := hf (m+1)
    rw [lcs] at hu
    have he := hu.add (ih.mul_const (a:ℝ))
    rw [sub_add_cancel] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [rrMul a m hn,sub_add_cancel]

private theorem goodDiv (hf : Good f P) (a : ℕ) :
    Good (fun n => f n / fac a n) (P * (linearFactor a)⁻¹) := by
  apply unFac a
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [linearFactor]),mul_one]
  apply hf.congr
  filter_upwards [(facLim a).eventually_ne one_ne_zero] with n hn
  exact (div_mul_cancel₀ _ hn).symm

private theorem shift (hf : Good f P) : Good (fun n => f n / n) (X * P) := by
  have eq (n : ℕ) (hn : 0<n) (m : ℕ) :
      rr (fun n => f n / n) (X * P) (m+1) n = rr f P m n := by
    induction m with
    | zero =>
      rw [rrsucc hn, rrzero, coeff_zero_X_mul, rrzero, sub_zero]
      field_simp
    | succ m ih => rw [rrsucc hn, ih, coeff_succ_X_mul, ← rrsucc hn]
  intro m
  cases m with
  | zero =>
    rw [coeff_zero_X_mul]
    have he := (hf 0).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply he.congr'
    filter_upwards with n
    simp [rrzero]
  | succ m =>
    rw [coeff_succ_X_mul]
    apply (hf m).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (eq n hn m).symm

private theorem shiftMany (hf : Good f P) (k : ℕ) :
    Good (fun n => f n / (n:ℝ)^k) (X^k * P) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    apply (shift ih).congr
    filter_upwards with n
    rw [pow_succ,div_mul_eq_div_div]
private noncomputable def den (a : ℕ) : PowerSeries ℝ := ∏ i ∈ range a, linearFactor i
private noncomputable def scales (a n : ℕ) : ℝ := ∏ i ∈ range a, fac i n
private theorem goodScales (a : ℕ) : Good (scales a) (den a) := by
  induction a with
  | zero =>
    simp only [show scales 0 = fun _ => 1 by ext; simp [scales],den]
    simpa using goodOne
  | succ a ih =>
    unfold den
    rw [prod_range_succ]
    apply (goodFac ih a).congr
    filter_upwards with n
    simp [scales,prod_range_succ]
private theorem goodScalesInv (hf : Good f P) (a : ℕ) :
    Good (fun n => f n / scales a n) (P * ∏ i ∈ range a, (linearFactor i)⁻¹) := by
  induction a with
  | zero => simpa [scales] using hf
  | succ a ih =>
    rw [prod_range_succ,←mul_assoc]
    apply (goodDiv ih a).congr
    filter_upwards with n
    simp only [scales,prod_range_succ,div_mul_eq_div_div]
private theorem scalesEq (a n : ℕ) (hn : a ≤ n) (hp : 0 < n) :
    scales a n = (n.descFactorial a : ℝ) / (n:ℝ)^a := by
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  unfold scales
  have eq : (n:ℝ)^a = ∏ _i ∈ range a, (n:ℝ) := by simp
  rw [eq,← prod_div_distrib]
  apply prod_congr rfl
  intro i hi
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans hn)]
  unfold fac
  field_simp
  <;> ring

private theorem divideAll {I : Type} (a : I → ℕ) (S : Finset I)
    (hf : Good f P) :
    Good (fun n => f n / ∏ j ∈ S, scales (a j) n)
      (P * ∏ j ∈ S, ∏ i ∈ range (a j), (linearFactor i)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert j S hj ih =>
    rw [prod_insert hj,mul_comm (∏ i ∈ range (a j), (linearFactor i)⁻¹), ←mul_assoc]
    apply (goodScalesInv ih (a j)).congr
    filter_upwards with n
    rw [prod_insert hj,mul_comm (scales (a j) n),div_mul_eq_div_div]

private theorem descEq (hn : k ≤ n) :
    ((n-k).factorial:ℝ) / n.factorial = 1/(n.descFactorial k:ℝ) := by
  have hn0 : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : ((n-k).factorial:ℝ) * n.descFactorial k = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hn
  have hz : (n.descFactorial k:ℝ) ≠ 0 := right_ne_zero_of_mul (he ▸ hn0)
  exact (div_eq_div_iff hn0 hz).mpr (by simpa using he)

private noncomputable def invD (v : ℕ) (a : Fin s → ℕ) (n : ℕ) : ℝ :=
  (n.descFactorial v:ℝ) * (∏ j, ((n-a j).factorial:ℝ) / n.factorial) / n
private noncomputable def valD (v : ℕ) (a : Fin s → ℕ) : PowerSeries ℝ :=
  X^((∑ j, a j)+1-v) * (den v * ∏ j, ∏ i ∈ range (a j), (linearFactor i)⁻¹)
private theorem invGood (v : ℕ) (a : Fin s → ℕ) (hv : v ≤ (∑ j, a j)+1) :
    Good (invD v a) (valD v a) := by
  apply (shiftMany (divideAll a univ (goodScales v)) ((∑ j, a j)+1-v)).congr
  filter_upwards [eventually_ge_atTop v, eventually_ge_atTop (∑ j, a j), eventually_gt_atTop 0] with n hn ht hp
  have ha (j : Fin s) : a j ≤ n := (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ht
  have e : (∏ j, scales (a j) n) =
      (∏ j, (n.descFactorial (a j):ℝ)) / (n:ℝ)^(∑ j, a j) := by
    rw [← prod_pow_eq_pow_sum, ← prod_div_distrib]
    exact prod_congr rfl fun j _ => scalesEq _ _ (ha j) hp
  unfold invD
  rw [e,scalesEq _ _ hn hp,prod_congr rfl (fun j _ => descEq (ha j)),prod_div_distrib,prod_const_one,
    div_div_eq_mul_div,div_mul_eq_mul_div,←div_mul_eq_div_div,←div_mul_eq_div_div]
  have hp' : (n:ℝ) ≠ 0 := by positivity
  rw [mul_left_comm ((n:ℝ)^v), ←pow_add, Nat.add_sub_of_le hv, pow_succ]
  rw [mul_comm ((n:ℝ)^(∑ j,a j)) (n:ℝ),←mul_assoc, mul_div_mul_right _ _ (pow_ne_zero _ hp')]
  rw [div_mul_eq_div_div,mul_one_div]

private abbrev Sys (s n : ℕ) := Fin s → Equiv.Perm (Fin n)
private def accepts (w : Wd s k) (t : It n k) (p : Sys s n) : Prop :=
  ∀ i, p (w i).1 (source w t i) = target w t i
private def returns (t : It n k) := t 0 = t (Fin.last _)
private def stepP (w : Wd s k) (p : Sys s n) (x : Fin n) (i : Fin k) :=
  if (w i).2 then (p (w i).1).symm x else p (w i).1 x
private theorem stepIff (w : Wd s k) (t : It n k) (p : Sys s n) :
    accepts w t p ↔ ∀ i, stepP w p (t i.castSucc) i = t i.succ := by
  unfold accepts
  apply forall_congr'
  intro i
  cases h : (w i).2 <;> simp [source,target,stepP,h,Equiv.symm_apply_eq]
  exact eq_comm
private theorem foldLast {A : Type} (F : A → Fin k → A) (t : Fin (k+1) → A)
    (ht : ∀ i : Fin k, F (t i.castSucc) i = t i.succ) :
    (List.finRange k).foldl F (t 0) = t (Fin.last k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ_last,List.foldl_append, List.foldl_map]
    have he := ih (fun x i => F x i.castSucc) (fun j => t j.castSucc)
      (fun i => ht i.castSucc)
    change F ((List.finRange k).foldl (fun x i => F x i.castSucc) (t 0)) (Fin.last k) = _
    rw [show t 0 = t (0 : Fin (k+1)).castSucc by rfl,he]
    exact ht (Fin.last k)

private def route (w : Wd s k) (p : Sys s n) (x : Fin n) : It n k :=
  fun i => Fin.induction (motive:=fun _ => Fin n) x (fun j v => stepP w p v j) i
private theorem routeOK (w : Wd s k) (p : Sys s n) (x : Fin n) :
    accepts w (route w p x) p := by
  rw [stepIff]
  intro i
  exact (Fin.induction_succ (motive:=fun _ => Fin n) x (fun j v => stepP w p v j) i).symm
private theorem routeEq (w : Wd s k) (p : Sys s n) (t : It n k)
    (h : accepts w t p) : route w p (t 0) = t := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← (stepIff ..).mp (routeOK w p (t 0)) i,ih]
    exact (stepIff ..).mp h i

private theorem countTraj (w : Wd s k) (p : Sys s n) :
    (∑ x : Fin n, if (List.finRange k).foldl (stepP w p) x = x then (1:ℝ) else 0) =
    ∑ t : It n k, if returns t ∧ accepts w t p then (1:ℝ) else 0 := by
  rw [←sum_filter,←sum_filter]
  refine sum_bij' (fun x _ => route w p x) (fun t _ => t 0) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    have ha := routeOK w p x
    refine mem_filter.mpr ⟨mem_univ _,?_,ha⟩
    unfold returns
    rw [←foldLast _ _ ((stepIff ..).mp ha)]
    exact (mem_filter.mp hx).2.symm
  · intro t ht
    obtain ⟨he,ha⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, (foldLast _ _ ((stepIff ..).mp ha)).trans he.symm⟩
  · intros; rfl
  · intro t ht
    exact routeEq _ _ _ (mem_filter.mp ht).2.2

private theorem hitSum (w : Wd s k) (t : It n k) :
    (∑ p : Sys s n, if accepts w t p then (1:ℝ) else 0) / (Fintype.card (Sys s n):ℝ) =
      walkProbability w t := by
  have he : univ.filter (accepts w t) = Fintype.piFinset (satisfying w t) := by
    ext p
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,satisfying,stepPositions]
    constructor
    · intro h j i hi
      subst j
      exact h i
    · intro h i
      exact h (w i).1 i rfl
  rw [←sum_filter,he,sum_const,nsmul_eq_mul,mul_one,Fintype.card_piFinset]
  simp only [Sys,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,Nat.cast_prod,Nat.cast_pow]
  unfold walkProbability
  rw [prod_div_distrib]
  simp

private noncomputable def probP (w : Wd s k) (n : ℕ) : ℝ :=
  (∑ p : Sys s n, ∑ x : Fin n, if (List.finRange k).foldl (stepP w p) x = x then (1 : ℝ) else 0) /
    ((Fintype.card (Sys s n) : ℝ) * n)
private theorem allTraj (w : Wd s k) (n : ℕ) :
    probP w n = ∑ t ∈ univ.filter (fun t : It n k => returns t ∧ walkFeasible w t),
      walkProbability w t / n := by
  unfold probP
  rw [sum_congr rfl (fun _ _ => countTraj w _),sum_comm,div_mul_eq_div_div,sum_div,sum_div, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : returns t
  · simp only [ht,true_and,hitSum]
    split
    · rfl
    · rename_i hn
      rw [←hitSum,sum_eq_zero]
      · simp
      · intro p _
        exact if_neg (fun hp => hn ⟨p,hp⟩)
  · simp [ht]

private def Same {m : ℕ} (t : It n k) (u : It m k) : Prop :=
  ∀ i j, t i = t j ↔ u i = u j
private theorem sameFlip {m : ℕ} {t : It n k} {u : It m k} (h : Same t u) :
    Same u t := fun i j => (h i j).symm
private theorem namedUnique {t u : It (k+1) k} (ht : initialNaming t)
    (hu : initialNaming u) (hs : Same t u) : t = u := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy (t i) (u i) with h|h|h
    · obtain ⟨j,hj,he⟩ := hu i (t i) h
      have hji : j < i := lt_of_le_of_ne hj (by rintro rfl; exact h.ne he.symm)
      have e := (hs j i).mp ((ih j hji).trans he)
      exact he.symm.trans e
    · exact h
    · obtain ⟨j,hj,he⟩ := ht i (u i) h
      have hji : j < i := lt_of_le_of_ne hj (by rintro rfl; exact h.ne he.symm)
      have e := (hs j i).mpr ((ih j hji).symm.trans he)
      exact e.symm.trans he
private def firstAt (t : It n k) (i : Fin (k+1)) : Fin (k+1) :=
  (univ.filter fun j => t j = t i).min' ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
private theorem firstVal (t : It n k) (i : Fin (k+1)) : t (firstAt t i) = t i :=
  by
  have h : firstAt t i ∈ univ.filter fun j => t j = t i := Finset.min'_mem _ _
  exact (mem_filter.mp h).2
private theorem firstLe (t : It n k) (i : Fin (k+1)) : firstAt t i ≤ i :=
  Finset.min'_le (univ.filter fun j => t j = t i) i (mem_filter.mpr ⟨mem_univ _,rfl⟩)
private theorem firstSame (t : It n k) (i j : Fin (k+1)) :
    firstAt t i = firstAt t j ↔ t i = t j := by
  constructor
  · intro h
    rw [←firstVal t i,h,firstVal t j]
  · intro h
    unfold firstAt
    simp only [h]

private theorem naming (t : It n k) : ∃ u : It (k+1) k, initialNaming u ∧ Same t u := by
  let S := univ.image (firstAt t)
  have hl : S.card ≤ k+1 := by simpa using card_le_univ S
  let e := S.orderIsoOfFin rfl
  let r : Fin (k+1) → ↥S := fun i => ⟨firstAt t i,mem_image_of_mem _ (mem_univ _)⟩
  let u : It (k+1) k := fun i => Fin.castLE hl (e.symm (r i))
  have hs : Same t u := by
    intro i j
    rw [←firstSame t i j]
    change (r i).val = (r j).val ↔ Fin.castLE hl (e.symm (r i)) = Fin.castLE hl (e.symm (r j))
    rw [(Fin.castLE_injective hl).eq_iff,e.symm.injective.eq_iff,Subtype.val_inj]
  refine ⟨u,?_,hs⟩
  intro i v hv
  change v.val < (e.symm (r i)).val at hv
  let q := (⟨v.val,hv.trans (e.symm (r i)).isLt⟩ : Fin S.card)
  obtain ⟨j,_,hj⟩ := mem_image.mp (e q).property
  have hq : r j = e q := Subtype.ext hj
  have hj' : firstAt t j ≤ firstAt t i := by
    change r j ≤ r i
    rw [hq, ← e.le_symm_apply]
    exact le_of_lt hv
  refine ⟨firstAt t j,hj'.trans (firstLe t i),?_⟩
  rw [(hs _ _).mp (firstVal t j)]
  change Fin.castLE hl (e.symm (r j)) = v
  rw [hq,e.symm_apply_apply]
  rfl
private noncomputable def canon (t : It n k) := (naming t).choose
private theorem canonOK (t : It n k) : initialNaming (canon t) ∧ Same t (canon t) :=
  (naming t).choose_spec
private theorem canonIff (u : It (k+1) k) (hu : initialNaming u) (t : It n k) :
    canon t = u ↔ Same t u := by
  constructor
  · intro h; rw [←h]; exact (canonOK t).2
  · intro h
    exact namedUnique (canonOK t).1 hu (fun i j => ((canonOK t).2 i j).symm.trans (h i j))

private theorem chooseRep {A B : Type} [DecidableEq B] (I : Finset A) (f : A → B) :
    ∃ u : ↥(I.image f) → A, ∀ j, u j ∈ I ∧ f (u j) = j.val := by
  choose u h using (fun j : ↥(I.image f) => mem_image.mp j.property)
  exact ⟨u,h⟩
private theorem eqImage {A B C : Type} [DecidableEq B] [DecidableEq C]
    (I : Finset A) (f : A → B) (g : A → C)
    (h : ∀ i ∈ I, ∀ j ∈ I, f i = f j ↔ g i = g j) :
    (I.image f).card = (I.image g).card := by
  obtain ⟨u,hu⟩ := chooseRep I f
  rw [←Fintype.card_coe,←card_univ]
  refine card_bij (fun j _ => g (u j)) (fun j _ => mem_image_of_mem _ (hu j).1) ?_ ?_
  · intro i _ j _ e
    exact Subtype.ext (by simpa [(hu i).2,(hu j).2] using (h _ (hu i).1 _ (hu j).1).mpr e)
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    let j := (⟨f i, mem_image_of_mem f hi⟩ : ↥(I.image f))
    exact ⟨j,mem_univ _,(h _ (hu j).1 _ hi).mp (hu j).2⟩
private theorem permOf {A : Type} (I : Finset A) (f g : A → Fin n)
    (h : ∀ i ∈ I, ∀ j ∈ I, f i = f j ↔ g i = g j) :
    ∃ p : Equiv.Perm (Fin n), ∀ i ∈ I, p (f i) = g i := by
  obtain ⟨u,hu⟩ := chooseRep I f
  have hin : Function.Injective (fun j => g (u j)) := by
    intro i j e
    exact Subtype.ext (by simpa [(hu i).2,(hu j).2] using (h _ (hu i).1 _ (hu j).1).mpr e)
  obtain ⟨p,hp⟩ := completeFiniteBijection511 (u:=fun j : ↥(I.image f) => j.val)
    Subtype.val_injective hin
  refine ⟨p,?_⟩
  intro i hi
  let j := (⟨f i, mem_image_of_mem f hi⟩ : ↥(I.image f))
  exact (hp j).trans ((h _ (hu j).1 _ hi).mp (hu j).2)

variable {m : ℕ} {w : Wd s k} {t : It n k} {u : It m k}
private theorem sameSource (hs : Same t u) (w : Wd s k) (i j : Fin k) :
    source w t i = source w t j ↔ source w u i = source w u j := by
  cases hi : (w i).2 <;> cases hj : (w j).2 <;>
    simp only [source,hi,hj,Bool.false_eq_true,↓reduceIte] <;> exact hs _ _
private theorem sameTarget (hs : Same t u) (w : Wd s k) (i j : Fin k) :
    target w t i = target w t j ↔ target w u i = target w u j := by
  cases hi : (w i).2 <;> cases hj : (w j).2 <;>
    simp only [target,hi,hj,Bool.false_eq_true,↓reduceIte] <;> exact hs _ _
private theorem samePres (hs : Same t u) (w : Wd s k) : prescribed w t = prescribed w u := by
  funext l
  exact eqImage (stepPositions w l) _ _ fun i _ j _ => sameSource hs w i j
private theorem sameFeas (hs : Same t u) (hw : walkFeasible w t) : walkFeasible w u := by
  obtain ⟨p,hp⟩ := hw
  have hj (l : Fin s) (i : Fin k) (hi : i ∈ stepPositions w l) :
      p l (source w t i) = target w t i := by
    rw [← (mem_filter.mp hi).2]
    exact hp i
  have hr (l : Fin s) := permOf (stepPositions w l) (source w u) (target w u) (by
    intro i hi j hj'
    rw [← sameSource hs, ← sameTarget hs, ← hj l i hi, ← hj l j hj', (p l).injective.eq_iff])
  choose q hq using hr
  exact ⟨q,fun i => hq _ i (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩

private noncomputable def copies (u : It m k) (n : ℕ) : Finset (It n k) :=
  univ.filter fun t => Same u t
private theorem copiesCount (u : It m k) (n : ℕ) : (copies u n).card = n.descFactorial (visited u) := by
  let v : Fin (k+1) → ↥(univ.image u) := fun j => ⟨u j,mem_image_of_mem _ (mem_univ j)⟩
  have hi : ∀ i j, v i = v j ↔ u i = u j := fun _ _ => Subtype.ext_iff
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨i,_,he⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext he⟩
  suffices he : (univ : Finset (↥(univ.image u) ↪ Fin n)).card = (copies u n).card by
    rw [←he,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
    rfl
  refine card_bij (fun e _ => fun i => e (v i)) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_univ _,fun i j => ?_⟩
    rw [e.injective.eq_iff,hi]
  · intro e _ f _ h
    apply Function.Embedding.ext
    intro x
    obtain ⟨i,rfl⟩ := hv x
    exact congrFun h i
  · intro t ht
    have hs : Same u t := (mem_filter.mp ht).2
    choose r hr using hv
    have hin : Function.Injective (fun j => t (r j)) := by
      intro i j h
      have hx := (hi _ _).mpr ((hs _ _).mpr h)
      rwa [hr,hr] at hx
    refine ⟨⟨_,hin⟩,mem_univ _,?_⟩
    funext i
    exact (hs _ _).mp ((hi _ _).mp (hr (v i)))

private noncomputable def usable (w : Wd s k) (n : ℕ) :=
  univ.filter fun t : It n k => returns t ∧ walkFeasible w t
private noncomputable def patterns (w : Wd s k) :=
  (usable w (k+1)).filter initialNaming
private theorem fiberEq (n : ℕ) (u : It (k+1) k) (hu : u ∈ patterns w) :
    (usable w n).filter (fun t => canon t = u) = copies u n := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hu
  obtain ⟨hc,hd⟩ := (mem_filter.mp ha).2
  ext t
  constructor
  · intro h
    exact mem_filter.mpr ⟨mem_univ _,sameFlip ((canonIff u hb t).mp (mem_filter.mp h).2)⟩
  · intro h
    have he : Same u t := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(he _ _).mp hc,sameFeas he hd⟩,
      (canonIff u hb t).mpr (sameFlip he)⟩
private theorem probPieces (hs : 0 < s) (hk : 0 < k) (hn : 0 < n) (w : Wd s k) :
    probP w n = ∑ u ∈ patterns w, invD (visited u) (prescribed w u) n := by
  rw [allTraj]
  have hu : ∀ t ∈ usable w n, canon t ∈ patterns w := by
    intro t ht
    obtain ⟨hc,hd⟩ := (mem_filter.mp ht).2
    obtain ⟨h₁,h₂⟩ := canonOK t
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h₂ _ _).mp hc,sameFeas h₂ hd⟩,h₁⟩
  change (∑ t ∈ usable w n, walkProbability w t / n) = _
  rw [←sum_fiberwise_of_maps_to (g:=canon) hu]
  refine sum_congr rfl fun u hm => ?_
  rw [fiberEq n u hm]
  let V := ∏ j, ((n-prescribed w u j).factorial:ℝ) / n.factorial
  have he : ∀ t ∈ copies u n, walkProbability w t / n = V / n := by
    intro t ht
    have hr : Same u t := (mem_filter.mp ht).2
    have hf : walkFeasible w u := (mem_filter.mp (mem_filter.mp hm).1).2.2
    rw [proveEquation16 s n k hs hn hk w t (sameFeas hr hf),←samePres hr w]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,copiesCount,←mul_div_assoc]
  rfl

private def fresh (t : It n k) (i : Fin k) : Prop :=
  ∀ j : Fin (k+1), j < i.succ → t j ≠ t i.succ
private noncomputable def starts (t : It n k) := univ.filter (fresh t)
private theorem visits (t : It n k) : visited t = (starts t).card + 1 := by
  have he : univ.image t = insert (t 0) ((starts t).image (fun i => t i.succ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      rw [←firstVal t j]
      have h : ∀ v, v < firstAt t j → t v ≠ t (firstAt t j) := by
        intro v hv hv'
        exact (not_le_of_gt hv) (Finset.min'_le (univ.filter fun i => t i = t j) v
          (mem_filter.mpr ⟨mem_univ _,hv'.trans (firstVal t j)⟩))
      generalize firstAt t j = v at *
      cases v using Fin.cases with
      | zero => exact mem_insert_self ..
      | succ i =>
        exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    · intro hx
      rcases mem_insert.mp hx with rfl|hh
      · exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      exact mem_image_of_mem _ (mem_univ _)
  have h0 : t 0 ∉ (starts t).image (fun i => t i.succ) := by
    intro h
    obtain ⟨i,hi,hv⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2 0 (Fin.succ_pos i) hv.symm
  have hin : Set.InjOn (fun i => t i.succ) (starts t : Set (Fin k)) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((mem_filter.mp hj).2 i.succ (Fin.succ_lt_succ_iff.mpr h) e)
    · exact h
    · exact False.elim ((mem_filter.mp hi).2 j.succ (Fin.succ_lt_succ_iff.mpr h) e.symm)
  unfold visited
  rw [he,card_insert_of_notMem h0,card_image_of_injOn hin]

private def keyP (w : Wd s k) (t : It n k) (i : Fin k) : Σ _ : Fin s, Fin n :=
  ⟨(w i).1,source w t i⟩
private noncomputable def arrows (w : Wd s k) (t : It n k) :=
  univ.sigma fun j => (stepPositions w j).image (source w t)
private theorem keyIn (w : Wd s k) (t : It n k) (i : Fin k) :
    keyP w t i ∈ arrows w t :=
  mem_sigma.mpr ⟨mem_univ _,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩
private theorem forcedEq (w : Wd s k) (t : It n k) :
    forced w t = (arrows w t).card := by
  rw [arrows,card_sigma]
  rfl

private theorem edgeMatch (hw : walkFeasible w t) {i j : Fin k}
    (he : keyP w t i = keyP w t j) :
    (w i).1 = (w j).1 ∧ source w t i = source w t j ∧ target w t i = target w t j := by
  have h₁ : (w i).1 = (w j).1 := congrArg Sigma.fst he
  have h₂ : source w t i = source w t j := congrArg (fun z : Σ _ : Fin s, Fin n => z.2) he
  obtain ⟨p,hp⟩ := hw
  refine ⟨h₁,h₂,?_⟩
  rw [←hp,←hp,h₁,h₂]
private theorem freshNew (hw : walkFeasible w t) {i j : Fin k}
    (hi : fresh t i) (hj : j < i) : keyP w t i ≠ keyP w t j := by
  intro h
  obtain ⟨_,he,hf⟩ := edgeMatch hw h
  have hs := hi j.succ (Fin.succ_lt_succ_iff.mpr hj)
  have hc := hi j.castSucc (by change j.val < i.val+1; omega)
  cases h₁ : (w i).2 <;> cases h₂ : (w j).2 <;>
    simp only [source,target,h₁,h₂,Bool.false_eq_true,↓reduceIte] at he hf <;> first | exact hs hf.symm | exact hs he.symm | exact hc he.symm | exact hc hf.symm
private theorem hitIn (w : Wd s k) (t : It n k) :
    (starts t).image (keyP w t) ⊆ arrows w t :=
  image_subset_iff.mpr fun i _ => keyIn w t i
private theorem hits (hw : walkFeasible w t) :
    ((starts t).image (keyP w t)).card = (starts t).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (freshNew hw (mem_filter.mp hj).2 h he.symm)
  · exact h
  · exact False.elim (freshNew hw (mem_filter.mp hi).2 h he)
private theorem visitedBound (hw : walkFeasible w t) : visited t ≤ forced w t + 1 := by
  rw [visits,forcedEq,←hits hw]
  exact Nat.add_le_add_right (card_le_card (hitIn _ _)) 1

private theorem closedBound (hw : walkFeasible w t) (hc : returns t)
    (hir : irreducible w) (hk : 0 < k) : visited t ≤ forced w t := by
  by_contra! hbad
  have he : (starts t).image (keyP w t) = arrows w t := by
    apply eq_of_subset_of_card_le (hitIn _ _)
    rw [hits hw, ←forcedEq]
    rw [visits] at hbad
    omega
  have every (i : Fin k) : fresh t i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hin := keyIn w t i
      rw [←he] at hin
      obtain ⟨j,hj,heq⟩ := mem_image.mp hin
      have hf : fresh t j := (mem_filter.mp hj).2
      rcases lt_trichotomy j i with h|h|h
      · let p : Fin k := ⟨i.val-1,by omega⟩
        have hpi : p.val + 1 = i.val := by dsimp [p]; omega
        have hp := ih p (show p.val < i.val by omega)
        have hex : p.succ = i.castSucc := Fin.ext hpi
        have hneq : t j.castSucc ≠ t i.castSucc := by
          rw [←hex]
          exact hp _ (show j.val < p.val + 1 by omega)
        obtain ⟨ha,hb,hd⟩ := edgeMatch hw heq
        have hcross : t j.succ = t i.castSucc ∧ (w i).2 = !(w j).2 := by
          cases h₁ : (w j).2 <;> cases h₂ : (w i).2 <;>
            simp only [source,target,h₁,h₂,Bool.false_eq_true,↓reduceIte] at hb hd <;>
            first | exact False.elim (hneq hb) | exact False.elim (hneq hd) | exact ⟨hb,rfl⟩ | exact ⟨hd,rfl⟩
        have hij : i.val = j.val + 1 := by
          by_contra hn
          exact hp j.succ (show j.val+1 < p.val+1 by omega) (hcross.1.trans (congrArg t hex.symm))
        exact False.elim (hir j i hij (Prod.ext ha.symm hcross.2))
      · exact h ▸ hf
      · exact False.elim (freshNew hw hf h heq)
  let l : Fin k := ⟨k-1,by omega⟩
  have hel : l.succ = Fin.last k := Fin.ext (show k-1+1 = k by omega)
  exact every l 0 (Fin.succ_pos _) (hc.trans (congrArg t hel.symm))

private noncomputable def series (w : Wd s k) : PowerSeries ℝ :=
  if k=0 then 1 else ∑ u ∈ patterns w, valD (visited u) (prescribed w u)
private theorem wordGood (hs : 0<s) (w : Wd s k) : Good (probP w) (series w) := by
  by_cases hk : k=0
  · subst k
    rw [series,if_pos rfl]
    apply goodOne.congr
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold probP
    simp only [List.finRange_zero,List.foldl_nil,ite_true,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one]
    rw [div_self (by positivity)]
  rw [series,if_neg hk]
  have hb (u) (hu : u ∈ patterns w) :
      Good (invD (visited u) (prescribed w u)) (valD (visited u) (prescribed w u)) :=
    invGood _ _ (visitedBound (mem_filter.mp (mem_filter.mp hu).1).2.2)
  apply (goodSum (patterns w) _ _ hb).congr
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (probPieces hs (Nat.pos_of_ne_zero hk) hn w).symm

private noncomputable def exactCoeffs (d : ℕ) : Audit.A9224s11.Coeffs d :=
  fun _ w j => coeff j (series w)
private theorem allGood (hd : 3 ≤ d) :
    Audit.A9224s11.expansion (d:=d) (exactCoeffs d) := by
  intro k w j
  exact wordGood (s:=d/2) (by omega) w j

private theorem coeffUniq (hd : 3 ≤ d) {Q : Audit.A9224s11.Coeffs d}
    (hq : Audit.A9224s11.expansion (d:=d) Q) : Q = exactCoeffs d := by
  funext k w j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hj := hq k w j
    have he := allGood hd k w j
    apply tendsto_nhds_unique hj
    apply he.congr'
    filter_upwards with n
    exact congrArg (fun b => (n:ℝ)^j * (Audit.A9224s11.prob (d:=d) w n - b))
      (sum_congr rfl (fun i hi => congrArg (fun b => b/(n:ℝ)^i) (ih i (mem_range.mp hi)).symm))

private theorem valAgree (w : Wd s k) (t : It n k) (i : ℕ) (hle : visited t ≤ forced w t) :
    coeff (i+1) (valD (visited t) (prescribed w t)) =
    if Friedman0405020WalkReadback.order w t ≤ (i:ℤ) then coefficient w t (((i:ℤ)-Friedman0405020WalkReadback.order w t).toNat) else 0 := by
  unfold valD
  rw [coeff_X_pow_mul']
  change (if forced w t + 1 - visited t ≤ i + 1 then _ else _) = _
  unfold Friedman0405020WalkReadback.order
  split_ifs <;> first | rfl | omega | skip
  have e : i + 1 - (forced w t + 1 - visited t) =
      ((i:ℤ) - ((forced w t:ℤ) - visited t)).toNat := by omega
  rw [←e]
  rfl
private theorem gEq (d i k : ℕ) (hk : 0 < k) :
    gCoefficient (d/2) i k = Audit.A9224s11.g (d:=d) (exactCoeffs d) i k := by
  unfold gCoefficient walkCollectionCoefficient Audit.A9224s11.g
  rw [sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro w _
  have hI : irreducible w ↔ Audit.A9224s11.irreducible (d:=d) w :=
    ⟨fun h a b e => h a b e.symm,fun h a b e => h a b e.symm⟩
  simp only [irreducibleClosedCollection, Set.mem_setOf_eq, ← hI]
  by_cases hr : irreducible w
  · rw [if_pos hr]
    change _ = coeff (i+1) (series w)
    rw [series,if_neg (Nat.ne_of_gt hk),map_sum,patterns,usable,sum_filter,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases hw : walkFeasible w t
    · by_cases hc : returns t
      · have hl := closedBound hw hc hr hk
        have ho : 0 ≤ Friedman0405020WalkReadback.order w t := by unfold Friedman0405020WalkReadback.order; omega
        rw [valAgree w t i hl]
        unfold returns at hc
        by_cases hm : initialNaming t <;> simp [returns,hr,hw,hc,hm,ho]
      · unfold returns at hc
        simp [returns,hc]
    · simp [hw]
  · simp [hr]

private theorem gapD (hd : 3 ≤ d) : 1 < (d:ℝ)-1 := by
  have hv : (3:ℝ) ≤ d := by exact_mod_cast hd
  linarith
private noncomputable def cP (d : ℕ) := Polynomial.C ((d:ℝ)/((d:ℝ)-1))
private theorem principalAt (hd : 3 ≤ d) (hk : 0 < k) :
    Audit.A9224s11.principal d (cP d) k = (d:ℝ) * ((d:ℝ)-1)^(k-1) := by
  have hb := gapD hd
  unfold Audit.A9224s11.principal cP
  rw [Polynomial.eval_C]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ,Nat.succ_sub_one]
  have hp : (d:ℝ)-1 ≠ 0 := by linarith
  field_simp
private theorem ramEq (hd : 3 ≤ d) (i : ℕ) (p : Polynomial ℝ) :
    dTreePrincipal d (gCoefficient (d/2) i) p ↔
      Audit.A9224s11.ramanujan d (Audit.A9224s11.g (d:=d) (exactCoeffs d) i) p := by
  unfold dTreePrincipal Friedman0405020PolynomialReadback.ramanujanPrincipalWitness
    Audit.A9224s11.ramanujan Audit.A9224s11.principal
  apply exists_congr; intro c
  apply and_congr_right; intro _
  apply forall_congr'; intro k
  apply forall_congr'; intro hk
  have h : ((d:ℝ)-1)^((k:ℝ)/2) = Real.sqrt ((d:ℝ)-1)^k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (le_trans zero_le_one (gapD hd).le)]
    congr 1; ring
  rw [h,gEq d i k hk]

private theorem princUniq (hd : 3 ≤ d) {f : ℕ → ℝ} {P Q : Polynomial ℝ}
    (hp : dTreePrincipal d f P) (hq : dTreePrincipal d f Q) (k : ℕ) (hk : 0 < k) :
    Audit.A9224s11.principal d P k = Audit.A9224s11.principal d Q k := by
  have h := gapD hd
  have hx : 0 < (d:ℝ)-1 := by linarith
  have hs : Real.sqrt ((d:ℝ)-1) < (d:ℝ)-1 :=
    (Real.sqrt_lt' hx).mpr (by nlinarith)
  exact (proveDefinition71Uniqueness d _ f P Q (Real.sqrt_pos.mpr hx) hs hp hq k hk).1
private theorem changePrincipal {f : ℕ → ℝ} {P Q : Polynomial ℝ}
    (hp : dTreePrincipal d f P) (he : ∀ k, 0<k →
      Audit.A9224s11.principal d P k = Audit.A9224s11.principal d Q k) :
    dTreePrincipal d f Q := by
  obtain ⟨c,hc,hf⟩ := hp
  refine ⟨c,hc,?_⟩
  intro k hk
  have h := he k hk
  unfold Audit.A9224s11.principal at h
  rw [←h]
  exact hf k hk
private theorem toWitness (base : Audit.A9224.claim_11) : Audit.A9224s11.claim_1 := by
  intro d r hd he hr Q hQ p hp
  rw [coeffUniq hd hQ] at hp
  obtain ⟨s,hs⟩ := he
  rw [←two_mul] at hs
  subst d
  have hh : 2*s/2=s := Nat.mul_div_cancel_left _ (by decide)
  have hw (i) (hi : i ≤ r) : dTreePrincipal (2*s) (gCoefficient s i) (p i) := by
    have hl := (ramEq hd i (p i)).mpr (hp i hi)
    rwa [hh] at hl
  have ht (i) (hi : i ≤ r) : dTreelike (2*s) (gCoefficient s i) :=
    ⟨Real.sqrt_pos.mpr (lt_trans zero_lt_one (gapD hd)),p i,hw i hi⟩
  obtain ⟨h₀,h₁⟩ := base s r (by omega) hr ht
  constructor
  · intro i hi hr' k hk
    rw [princUniq hd (hw i hr') (h₁ i hi hr') k hk]
    simp [Audit.A9224s11.principal]
  · intro k hk
    have h₀' : dTreePrincipal (2*s) (gCoefficient s 0) (cP (2*s)) := by
      simpa only [cP, Nat.cast_mul, Nat.cast_ofNat] using h₀
    exact (princUniq hd (hw 0 (Nat.zero_le r)) h₀' k hk).trans (principalAt hd hk)

private theorem fromWitness (comp : Audit.A9224s11.claim_1) : Audit.A9224.claim_11 := by
  intro s r hs hr H
  have hd : 3 ≤ 2*s := by omega
  have hh : 2*s/2=s := Nat.mul_div_cancel_left _ (by decide)
  have hw (i : ℕ) : ∃ p, i ≤ r → dTreePrincipal (2*s) (gCoefficient s i) p := by
    by_cases hi : i ≤ r
    · obtain ⟨_,p,hp⟩ := H i hi
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose p hp using hw
  have ha (i) (hi : i ≤ r) : Audit.A9224s11.ramanujan (2*s)
      (Audit.A9224s11.g (d:=2*s) (exactCoeffs (2*s)) i) (p i) := by
    apply (ramEq hd _ _).mp
    rw [hh]
    exact hp i hi
  obtain ⟨h₁,h₀⟩ := comp (2*s) r hd ⟨s,two_mul s⟩ hr _ (allGood hd) p ha
  constructor
  · have hP : dTreePrincipal (2*s) (gCoefficient s 0) (cP (2*s)) := by
      apply changePrincipal (hp 0 (Nat.zero_le r))
      intro k hk
      exact (h₀ k hk).trans (principalAt hd hk).symm
    simpa only [cP,Nat.cast_mul,Nat.cast_ofNat] using hP
  · intro i hi hi'
    apply changePrincipal (hp i hi')
    intro k hk
    rw [h₁ i hi hi' k hk]
    simp [Audit.A9224s11.principal]

theorem solution : Audit.A9224.claim_11 ↔ Audit.A9224s11.claim_1 :=
  ⟨toWitness,fromWitness⟩

end Sub.S11336
