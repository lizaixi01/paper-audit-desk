import Audit.A1743
import Audit.A1743s1
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10973

open Audit.A1743 Audit.A1743s1 Filter
open scoped Topology NNReal ENNReal Classical
private noncomputable def coeffOp (S : Set ℕ) (d : ℕ) : ℂ := if d ∈ S then 1 else 0

private theorem radius_pos (S : Set ℕ) :
    0 < (FormalMultilinearSeries.ofScalars ℂ (coeffOp S)).radius := by
  have h : ((1 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ (coeffOp S)).radius := by
    apply FormalMultilinearSeries.le_radius_of_bound _ 1
    intro n
    by_cases hx : n ∈ S <;> simp [coeffOp,hx]
  exact lt_of_lt_of_le (by simp) h

private theorem lacunary (u : ℕ → ℕ) (hu : StrictMono u) (q : ℂ) :
    (FormalMultilinearSeries.ofScalars ℂ (coeffOp (Set.range u))).sum q =
    ∑' j : ℕ, q^(u j) := by
  let f := fun d : ℕ => coeffOp (Set.range u) d * q^d
  have h : Function.support f ⊆ Set.range u := by
    intro n hn
    by_contra he
    exact hn (by simp only [f,coeffOp,ite_eq_right he,zero_mul])
  rw [FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq']
  simp only [smul_eq_mul]
  rw [← hu.injective.tsum_eq h]
  exact tsum_congr (fun j => by simp [f,coeffOp])

private theorem series_iff (u v : ℕ → ℕ) (hu : StrictMono u) (hv : StrictMono v) :
    (∀ q : ℂ, ‖q‖ < 1 → (∑' j : ℕ, q^(u j)) = ∑' j : ℕ, q^(v j)) ↔
    Set.range u = Set.range v := by
  let p := fun S => FormalMultilinearSeries.ofScalars ℂ (coeffOp S)
  have hp (S : Set ℕ) : HasFPowerSeriesAt (p S).sum (p S) 0 :=
    ((p S).hasFPowerSeriesOnBall (radius_pos S)).hasFPowerSeriesAt
  constructor
  · intro h
    have e : p (Set.range u) = p (Set.range v) := by
      apply (hp _).eq_formalMultilinearSeries_of_eventually (hp _)
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with q hq
      simp only [Metric.mem_ball, dist_zero_right] at hq
      simp only [p,lacunary u hu,lacunary v hv,h q hq]
    have hc := FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ e
    ext i
    have he := congrFun hc i
    by_cases hx : i ∈ Set.range u <;> by_cases hy : i ∈ Set.range v <;>
      simp only [coeffOp,hx,hy,↓reduceIte,one_ne_zero,zero_ne_one] at he ⊢
  · intro h q _
    rw [← lacunary u hu,← lacunary v hv,h]

private noncomputable def kernelSum (d : ℕ) (S : Set ℕ) :=
  ∑ i ∈ Finset.range (d+1), if i ∈ S then shiftedOverpartitionCoeff d i else 0

private theorem groupSum (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), shiftedOverpartitionCoeff d (u j)) =
    kernelSum d (Set.range u) := by
  let A := (Finset.range (d+1)).filter (fun i => u i ≤ d)
  have h : A.image u = (Finset.range (d+1)).filter (fun i => i ∈ Set.range u) := by
    ext i
    simp only [A,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Set.mem_range]
    constructor
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩
      exact ⟨by omega,a,rfl⟩
    · rintro ⟨hx,a,rfl⟩
      have ha : a ≤ u a := hu.id_le a
      exact ⟨a,⟨by omega,by omega⟩,rfl⟩
  unfold kernelSum
  rw [← Finset.sum_filter, ← h, Finset.sum_image hu.injective.injOn]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hn
  have ht : ¬ u a ≤ d := fun he => hn (Finset.mem_filter.mpr ⟨ha,he⟩)
  simp [shiftedOverpartitionCoeff, ht]

private theorem invertSum (S T : Set ℕ) (hS : 0 ∉ S) (hT : 0 ∉ T) :
    (∀ d : ℕ, 0 < d → kernelSum d S = kernelSum d T) ↔ S = T := by
  constructor
  · intro h
    ext d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hd : d = 0
      · simp [hd,hS,hT]
      have he := h d (Nat.pos_of_ne_zero hd)
      have hpre :
          (∑ i ∈ Finset.range d, if i ∈ S then shiftedOverpartitionCoeff d i else 0) =
          (∑ i ∈ Finset.range d, if i ∈ T then shiftedOverpartitionCoeff d i else 0) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [ih i (Finset.mem_range.mp hi)]
      unfold kernelSum at he
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hpre] at he
      have hv : shiftedOverpartitionCoeff d d = 1 := by
        simp [shiftedOverpartitionCoeff,overpartitions]
      have hl := add_left_cancel he
      by_cases hs : d ∈ S <;> by_cases ht : d ∈ T <;> simp [hs,ht,hv] at hl ⊢
  · rintro rfl d _
    rfl

private theorem finiteWords {α : Type} (S : Set α) (hS : S.Finite) (n : ℕ) :
    Set.Finite {l : List α | l.length ≤ n ∧ ∀ a ∈ l, a ∈ S} := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List α)).subset
    intro l h
    simpa using h.1
  | succ n ih =>
    let f := fun p : α × List α => p.1 :: p.2
    apply (((hS.prod ih).image f).insert ([] : List α)).subset
    rintro (_|⟨a,l⟩) h
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨(a,l),?_,rfl⟩
      exact ⟨h.2 a (List.mem_cons_self),Nat.le_of_succ_le_succ h.1,
        fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

private theorem partsFinite (n : ℕ) :
    Set.Finite {l : List (ℕ × Bool) | isOverpartition n l} := by
  apply (finiteWords (Set.Iic n ×ˢ (Set.univ : Set Bool))
    ((Set.finite_Iic n).prod (Set.finite_univ)) n).subset
  intro l h
  obtain ⟨ha,_,hs,_⟩ := h
  have hb := List.length_le_sum_of_one_le (l.map Prod.fst) (by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.exists_of_mem_map hi
    exact ha _ hp)
  refine ⟨by simpa [hs] using hb,?_⟩
  intro a ea
  refine ⟨?_,Set.mem_univ _⟩
  change a.1 ≤ n
  rw [← hs]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ea)

private def smallOdds (k : ℕ) :=
  (List.range (k+1)).reverse.map (fun i => (2*i+1,false))

private def blockOdd (k B : ℕ) :=
  (2*k+B+4,false) :: smallOdds k

private theorem legalOdd (k B : ℕ) :
    isOverpartition ((blockOdd k B).map Prod.fst).sum (blockOdd k B) := by
  refine ⟨?_,?_,rfl,?_⟩
  · intro p h
    simp only [blockOdd,smallOdds,List.mem_cons,List.mem_map,List.mem_reverse,List.mem_range] at h
    rcases h with rfl | ⟨i,_,rfl⟩ <;> simp
  · rw [blockOdd,List.pairwise_cons]
    constructor
    · intro x hx
      simp only [smallOdds,List.mem_map,List.mem_reverse,List.mem_range] at hx
      obtain ⟨i,hi,rfl⟩ := hx
      exact Or.inl (by dsimp; omega)
    · rw [smallOdds,List.pairwise_map,List.pairwise_reverse]
      apply List.pairwise_lt_range.imp
      intro x y h
      exact Or.inl (by dsimp; omega)
  · simp [blockOdd,smallOdds,List.filter_map,Function.comp_def]

private theorem firstNumber (N a : ℕ) (ha : a < N) (f : ℕ → Bool)
    (hy : f a = true) (hn : ∀ j, j < a → ¬ f j = true) :
    (List.range N).find? f = some a := by
  have he : List.range N = List.ofFn (fun i : Fin N => i.val) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp
  rw [he]
  exact (List.find?_ofFn_eq_some_of_injective (i:=⟨a,ha⟩) Fin.val_injective).mpr
    ⟨hy,fun j hj => hn j.val hj⟩

private theorem mexOdd (k B : ℕ) :
    overMex 2 1 (blockOdd k B) = 2*(k+1)+1 := by
  let f := fun m : ℕ => decide (1 ≤ m ∧ m % 2 = 1 % 2) &&
    !((blockOdd k B).any (fun p => decide (p = (m, false))))
  have hf (m : ℕ) : f m = true ↔ 1 ≤ m ∧ m % 2 = 1 ∧ (m, false) ∉ blockOdd k B := by
    simp [f,and_assoc]
    intro _ _
    constructor
    · exact fun h hx => h m hx rfl
    · exact fun h a ha e => h (e ▸ ha)
  have h1 : f (2*(k+1)+1) = true := by
    rw [hf]
    refine ⟨by omega,by omega,?_⟩
    simp only [blockOdd,smallOdds,List.mem_cons,List.mem_map,List.mem_reverse,
      List.mem_range,Prod.mk.injEq]
    rintro (⟨hd,_⟩|⟨i,hi,he,_⟩) <;> omega
  have h2 (m : ℕ) (h : m < 2*(k+1)+1) : ¬ f m = true := by
    rw [hf]
    rintro ⟨a,b,c⟩
    apply c
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨m/2, List.mem_reverse.mpr (List.mem_range.mpr (by omega)),by congr 1; omega⟩
  have h3 : 2*(k+1)+1 < (listMax (blockOdd k B)+1)*2+1%2+1 := by
    rw [blockOdd, listMax]
    simp only
    omega
  unfold overMex
  rw [firstNumber _ _ h3 f h1 h2]
  rfl

private theorem leftZero (k : ℕ) :
    (∑' n : ℕ, (op₂₁ (n+1) (k+1) : ℂ)) = 0 := by
  apply tsum_eq_zero_of_not_summable
  intro hs
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hs.tendsto_atTop_zero.eventually
    (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1)))
  let v := blockOdd k B
  let n := (v.map Prod.fst).sum
  have hn : B+1 ≤ n := by
    simp only [n,v,blockOdd,List.map_cons,List.sum_cons]
    omega
  have he : 0 < op₂₁ n (k+1) := by
    unfold op₂₁
    let P := {l : List (ℕ × Bool) | isOverpartition n l ∧
      2*(k+1)+1 ≤ overMex 2 1 l ∧ overMex 2 1 l % 4 = (2*(k+1)+1) % 4}
    have hp : P.Finite := (partsFinite n).subset (fun _ h => h.1)
    let : Finite P := hp.to_subtype
    have : Nonempty P := ⟨⟨v,legalOdd k B,by simp [v,mexOdd]⟩⟩
    exact Nat.card_pos (α := P)
  have hv := hB (n-1) (by omega)
  simp only [dist_zero_right,Complex.norm_natCast,show n-1+1=n by omega] at hv
  exact (not_le.mpr hv) (by exact_mod_cast he)

private theorem pochNE {q a : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) :
    qPochhammerInf a q ≠ 0 := by
  let f := fun i : ℕ => -(a*q^i)
  have he : ∀ i, 1 + f i ≠ 0 := by
    intro i
    change 1 + -(a*q^i) ≠ 0
    rw [← sub_eq_add_neg]
    apply sub_ne_zero.mpr
    intro h
    have ht : ‖a*q^i‖ < 1 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt ha
    rw [← h,norm_one] at ht
    exact lt_irrefl _ ht
  have hs : Summable (fun i => ‖f i‖) := by
    simpa only [f,norm_neg,norm_mul,norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖a‖
  simpa only [qPochhammerInf,sub_eq_add_neg,f] using
    (tprod_one_add_ne_zero_of_summable (f:=f) he hs)

private def leftExp (k j : ℕ) := (k+2*j+1)^2
private def rightExp (k j : ℕ) := (k+2*j+1)^2+(2*k+4*j+3)
private theorem leftMono (k : ℕ) : StrictMono (leftExp k) := by
  intro i j hj
  unfold leftExp
  exact Nat.pow_lt_pow_left (by omega) (by decide)
private theorem rightMono (k : ℕ) : StrictMono (rightExp k) := by
  intro i j hij
  exact Nat.add_lt_add (leftMono k hij) (by omega)
private theorem sumOdd (n : ℕ) :
    (∑ i ∈ Finset.range n, (2*i+1)) = n^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private theorem powerSum (k : ℕ) (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' j : ℕ, q^((k+2*j+1)^2) * (1-q^(2*k+4*j+3))) =
    (∑' j : ℕ, q^(leftExp k j)) - ∑' j : ℕ, q^(rightExp k j) := by
  have he := summable_geometric_of_norm_lt_one hq
  have hu : Summable (fun j => q^(leftExp k j)) := he.comp_injective (leftMono k).injective
  have hv : Summable (fun j => q^(rightExp k j)) := he.comp_injective (rightMono k).injective
  rw [← hu.tsum_sub hv]
  apply tsum_congr
  intro j
  unfold rightExp leftExp
  rw [mul_sub,mul_one,← pow_add]

private theorem sumUp (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,Finset.sum_range_succ]

private theorem coeffLink (k d : ℕ) :
    rightCoefficient k d = kernelSum d (Set.range (leftExp k)) -
      kernelSum d (Set.range (rightExp k)) := by
  unfold rightCoefficient
  rw [sumUp,← groupSum _ (leftMono k),← groupSum _ (rightMono k),← Finset.sum_sub_distrib]
  rfl

private theorem coeffForm :
    Audit.A1743.claim_1 ↔ ∀ k : ℕ, 1 ≤ k →
      Set.range (leftExp k) = Set.range (rightExp k) := by
  have ha (k : ℕ) : 0 ∉ Set.range (leftExp k) := by
    rintro ⟨j,hj⟩
    have h : 0 < leftExp k j := by unfold leftExp; positivity
    exact h.ne' hj
  have hb (k : ℕ) : 0 ∉ Set.range (rightExp k) := by
    rintro ⟨j,hj⟩
    have h : 0 < rightExp k j := by unfold rightExp; positivity
    exact h.ne' hj
  constructor
  · intro h k hk
    apply (invertSum _ _ (ha k) (hb k)).mp
    intro d hd
    obtain ⟨B,hB⟩ := h k d hk hd
    have ht := hB B le_rfl
    rw [leftCoefficient,ite_eq_right hd.ne',coeffLink] at ht
    exact sub_eq_zero.mp ht.symm
  · intro h k d hk hd
    refine ⟨0,fun m _ => ?_⟩
    rw [leftCoefficient,ite_eq_right hd.ne',coeffLink,h k hk,sub_self]

private theorem middle (k : ℕ) (q : ℂ) :
    qPochhammerInf (-q) q *
        (∑' j : ℕ, (q ^ (∑ i ∈ Finset.range (k + 2 * j + 1), (2 * i + 1)) *
          (1 - q ^ (2 * k + 4 * j + 3)) / qPochhammerInf q q)) =
    (qPochhammerInf (-q) q / qPochhammerInf q q) *
        ∑' j : ℕ, (q ^ ((k + 2 * j + 1) ^ 2) * (1 - q ^ (2 * k + 4 * j + 3))) := by
  simp only [sumOdd,tsum_div_const]
  ring

private theorem analyticForm :
    Audit.A1743s1.claim_1 ↔ ∀ k : ℕ, 1 ≤ k →
      Set.range (leftExp k) = Set.range (rightExp k) := by
  constructor
  · intro h k hk
    apply (series_iff _ _ (leftMono k) (rightMono k)).mp
    intro q hq
    have ht := (h k hk q hq).1.trans (h k hk q hq).2
    rw [leftZero,powerSum k q hq] at ht
    have hn : qPochhammerInf (-q) q / qPochhammerInf q q ≠ 0 :=
      div_ne_zero (pochNE hq (by simpa using hq)) (pochNE hq hq)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left hn)
  · intro h k hk q hq
    have he := (series_iff _ _ (leftMono k) (rightMono k)).mpr (h k hk) q hq
    exact ⟨by rw [leftZero,middle,powerSum k q hq,he,sub_self,mul_zero],middle k q⟩

theorem solution : Audit.A1743.claim_1 ↔ Audit.A1743s1.claim_1 :=
  coeffForm.trans analyticForm.symm

end Sub.S10973
