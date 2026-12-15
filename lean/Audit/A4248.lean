import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4248

open scoped BigOperators
open Finset

noncomputable def smallFamilies (s n : ℕ) (limit : ℝ) :
    Finset (Fin s → Finset (Fin n)) := by
  classical
  exact univ.filter fun T => ((∑ i, (T i).card : ℕ) : ℝ) ≤ limit

def claim_59 : Prop :=
  ∀ (s n : ℕ) (θ : ℝ), 0 ≤ θ → θ ≤ 1 →
    ((smallFamilies s n ((s : ℝ) * θ * n)).card : ℝ) ≤
      Real.exp ((s : ℝ) * θ * n * (1 + Real.log (1 / θ)))

noncomputable def packFamily {s n : ℕ} (T : Fin s → Finset (Fin n)) :
    Finset (Σ _ : Fin s, Fin n) :=
  univ.sigma T

theorem packFamily_injective {s n : ℕ} :
    Function.Injective (@packFamily s n) := by
  intro T U h
  funext i
  ext j
  have hj : (Sigma.mk i j : Σ _ : Fin s, Fin n) ∈ packFamily T ↔
      (Sigma.mk i j : Σ _ : Fin s, Fin n) ∈ packFamily U := by rw [h]
  simpa [packFamily] using hj

theorem powerSumBound {α : Type} [Fintype α] [DecidableEq α]
    (θ : ℝ) (hθ : 0 ≤ θ) (hle : θ ≤ 1) :
    let D : ℝ := (Fintype.card α : ℝ) * θ
    (((univ : Finset α).powerset.filter fun A => (A.card : ℝ) ≤ D).card : ℝ) ≤
      Real.exp (D * (1 + Real.log (1 / θ))) := by
  classical
  dsimp only
  let D : ℝ := (Fintype.card α : ℝ) * θ
  let B := ((univ : Finset α).powerset.filter fun A => (A.card : ℝ) ≤ D)
  change (B.card : ℝ) ≤ Real.exp (D * (1 + Real.log (1 / θ)))
  rcases eq_or_lt_of_le hθ with hzero | hpos
  · subst θ
    have hB : B ⊆ {∅} := by
      intro A hA
      have hc := (mem_filter.mp hA).2
      have hc0 : A.card = 0 := by
        simp only [D, mul_zero] at hc
        exact_mod_cast (le_antisymm hc (by positivity))
      simpa using card_eq_zero.mp hc0
    have leB := card_le_card hB
    simpa [D] using (show (B.card : ℝ) ≤ (1 : ℝ) by exact_mod_cast leB)
  · have hweight : (B.card : ℝ) * θ ^ D ≤
        ∑ A ∈ (univ : Finset α).powerset, θ ^ A.card := by
      calc
        (B.card : ℝ) * θ ^ D = ∑ _A ∈ B, θ ^ D := by simp
        _ ≤ ∑ A ∈ B, θ ^ A.card := by
          apply sum_le_sum
          intro A hA
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hle (mem_filter.mp hA).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
          intro A _ _
          positivity)
    have htotal : (∑ A ∈ (univ : Finset α).powerset, θ ^ A.card) ≤ Real.exp D := by
      calc
        (∑ A ∈ (univ : Finset α).powerset, θ ^ A.card) =
            ∏ _a ∈ (univ : Finset α), (1 + θ) := by
          simpa using (Finset.prod_one_add (f := fun _ : α => θ) univ).symm
        _ ≤ Real.exp D := by
          simpa [D] using
            (Real.prod_one_add_le_exp_sum (univ : Finset α) (f := fun _ => θ)
              (by intro a; exact hθ))
    calc
      (B.card : ℝ) ≤ Real.exp D / θ ^ D :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr (hweight.trans htotal)
      _ = Real.exp (D * (1 + Real.log (1 / θ))) := by
        rw [Real.rpow_def_of_pos hpos, ← Real.exp_sub, Real.log_div one_ne_zero hpos.ne',
          Real.log_one]
        congr 1
        ring

theorem prove_claim_59 : claim_59 := by
  classical
  intro s n θ hθ hle
  let D : ℝ := (s : ℝ) * θ * n
  let α := Σ _ : Fin s, Fin n
  let B := ((univ : Finset α).powerset.filter fun A => (A.card : ℝ) ≤ D)
  have hcards : (smallFamilies s n D).card ≤ B.card := by
    apply card_le_card_of_injOn packFamily ?_ packFamily_injective.injOn
    intro T hT
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    change (((univ.sigma T).card : ℕ) : ℝ) ≤ D
    rw [card_sigma]
    exact (mem_filter.mp hT).2
  refine (Nat.cast_le.mpr hcards).trans ?_
  have hD : (Fintype.card α : ℝ) * θ = D := by
    simp [D, α, Fintype.card_sigma]
    ring
  simpa only [hD] using (powerSumBound (α := α) θ hθ hle)

open scoped BigOperators

noncomputable def stGoodPrefixes (n : ℕ) (s : ℕ → ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun v => a*(v+1 : ℕ) ≤ (∑ i ∈ Finset.range (v+1), (s i : ℝ))

def claim_62 : Prop :=
  ∀ (n : ℕ) (μ : ℕ → ℝ) (s : ℕ → ℕ),
    (∀ i j, i ≤ j → j < n → μ j ≤ μ i) → (∀ i < n, 0 ≤ μ i) →
    ∀ a : ℝ, 0 ≤ a →
      a * (∑ i ∈ stGoodPrefixes n s a, μ i) ≤ ∑ i ∈ Finset.range n, s i * μ i

private lemma stWeightedPrefix {n : ℕ} (μ f : ℕ → ℝ)
    (hmono : ∀ i j, i ≤ j → j < n → μ j ≤ μ i)
    (hμ : ∀ i < n, 0 ≤ μ i)
    (hF : ∀ k ≤ n, 0 ≤ ∑ i ∈ Finset.range k, f i) :
    0 ≤ ∑ i ∈ Finset.range n, f i * μ i := by
  induction n generalizing μ with
  | zero => simp
  | succ n ih =>
    have hshift : 0 ≤ ∑ i ∈ Finset.range n, f i * (μ i-μ n) := by
      apply ih
      · intro i j hij hj
        exact sub_le_sub_right (hmono i j hij (Nat.lt_succ_of_lt hj)) _
      · intro i hi
        exact sub_nonneg.mpr (hmono i n hi.le (Nat.lt_succ_self _))
      · intro k hk
        exact hF k (hk.trans (Nat.le_succ _))
    have htotal : 0 ≤ (∑ i ∈ Finset.range (n+1), f i) * μ n :=
      mul_nonneg (hF _ le_rfl) (hμ n (Nat.lt_succ_self _))
    have hbalance :
        (∑ i ∈ Finset.range (n+1), f i*μ i) =
          (∑ i ∈ Finset.range n, f i*(μ i-μ n)) +
          (∑ i ∈ Finset.range (n+1), f i)*μ n := by
      simp only [Finset.sum_range_succ (n := n), mul_sub, Finset.sum_sub_distrib,← Finset.sum_mul]
      ring
    rw [hbalance]
    exact add_nonneg hshift htotal

theorem prove_claim_62 : claim_62 := by
  classical
  intro n μ s hm hn a ha
  let W := stGoodPrefixes n s a
  let gap (i : ℕ) := (s i : ℝ) - if i ∈ W then a else 0
  have hpref (k : ℕ) (hk : k ≤ n) :
      a*((W ∩ Finset.range k).card : ℝ) ≤ ∑ i ∈ Finset.range k, (s i : ℝ) := by
    let S := W ∩ Finset.range k
    by_cases hS : S.Nonempty
    · let v := S.max' hS
      have hv : v ∈ S := Finset.max'_mem S hS
      have hv' := Finset.mem_inter.mp hv
      have hvk := Finset.mem_range.mp hv'.2
      have hvg : a*(v+1 : ℕ) ≤ ∑ i ∈ Finset.range (v+1), (s i : ℝ) :=
        (Finset.mem_filter.mp hv'.1).2
      have hsmall : S ⊆ Finset.range (v+1) := by
        intro i hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S i hi))
      have hcard := Finset.card_le_card hsmall
      calc
        _ ≤ a*(v+1 : ℕ) := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show S.card ≤ v+1 by simpa using hcard)) ha
        _ ≤ _ := hvg
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (Nat.succ_le_of_lt hvk)) (by intro i hi hiNot; exact Nat.cast_nonneg _)
    · have hz := Finset.not_nonempty_iff_eq_empty.mp hS
      have hh : (W ∩ Finset.range k).card = 0 := by change S.card = _; simp [hz]
      simp [hh, Finset.sum_nonneg]
  have hp (k : ℕ) (hk : k ≤ n) : 0 ≤ ∑ i ∈ Finset.range k, gap i := by
    simp only [gap,Finset.sum_sub_distrib]
    apply sub_nonneg.mpr
    have hset : ((Finset.range k).filter (· ∈ W)) = W ∩ Finset.range k := by
      ext i
      simp [and_comm]
    rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hpref k hk
  have hfin := stWeightedPrefix μ gap hm hn hp
  have hset : ((Finset.range n).filter (· ∈ W)) = W := by
    ext i
    constructor
    · exact fun hi => (Finset.mem_filter.mp hi).2
    · exact fun hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,hi⟩
  have hw : ∑ i ∈ Finset.range n, (if i ∈ W then a else 0)*μ i =
      a*(∑ i ∈ W, μ i) := by
    simp only [ite_mul,zero_mul,← Finset.sum_filter,hset,Finset.mul_sum]
  simp only [gap,sub_mul,Finset.sum_sub_distrib,hw] at hfin
  exact sub_nonneg.mp hfin

noncomputable def stMeasure {n : ℕ} (μ : Fin n → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ v ∈ T, μ v

def stPrefix {n : ℕ} (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ≤ v)

noncomputable def stAveragePrefix {n s : ℕ} (T : Fin s → Finset (Fin n)) (v : Fin n) : ℝ :=
  (∑ i, ((T i ∩ stPrefix v).card : ℝ)) / s

def claim_63 : Prop :=
  ∀ (n s t : ℕ), 0 < s → 0 < t → ∀ (μ : Fin n → ℝ),
    Antitone μ → (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
    ∀ (T : Fin s → Finset (Fin n)) (C : Fin t → Finset (Fin n))
      (lam c η : ℝ), 0 < c → 0 < η →
      (∀ i, stMeasure μ (T i) ≤ lam) →
      (∀ j, stMeasure μ (C j) ≤ 1-c-η) →
      ∀ k : Fin n, stMeasure μ (stPrefix k) ≤ η*c →
        ∃ v : Fin n, k ≤ v ∧
          stAveragePrefix T v < lam/η * (v.val+1 : ℝ) ∧
          stAveragePrefix C v < (1-c) * (v.val+1 : ℝ)

theorem refute_claim_63 : ¬ claim_63 := by
  intro h
  let μ : Fin 4 → ℝ := fun _ => 1/4
  let T : Fin 1 → Finset (Fin 4) := fun _ => ∅
  let C : Fin 1 → Finset (Fin 4) := fun _ => ∅
  have hk : stPrefix (0 : Fin 4) = {0} := by
    ext i
    fin_cases i <;> decide
  obtain ⟨v,_,hv,_⟩ :=
    h 4 1 1 (by decide) (by decide) μ
      (fun _ _ _ => le_rfl) (by intro; norm_num [μ]) (by norm_num [μ])
      T C 0 (1/2) (1/2) (by norm_num) (by norm_num)
      (by simp [stMeasure,T]) (by norm_num [stMeasure,C])
      0 (by norm_num [hk,stMeasure,μ])
  norm_num [stAveragePrefix,T] at hv

open scoped BigOperators

abbrev STGraph (n : ℕ) := Multiset (Finset (Fin n))

def stUniform {n : ℕ} (r : ℕ) (G : STGraph n) : Prop :=
  ∀ e ∈ G, e.card = r

def stSimple {n : ℕ} (G : STGraph n) : Prop :=
  G.Nodup ∧ ∀ e ∈ G, ∀ f ∈ G, e ≠ f → (e ∩ f).card ≤ 1

def stInduced {n : ℕ} (G : STGraph n) (S : Finset (Fin n)) : STGraph n :=
  G.filter fun e => e ⊆ S

def stIndependent {n : ℕ} (G : STGraph n) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, ¬ e ⊆ S

def stDegree {n : ℕ} (G : STGraph n) (S : Finset (Fin n)) : ℕ :=
  (G.filter fun e => S ⊆ e).card

noncomputable def stAverageDegree {n : ℕ} (G : STGraph n) : ℝ :=
  (∑ i : Fin n, (stDegree G {i} : ℝ))/n

noncomputable def stDegreeMeasure {n : ℕ} (G : STGraph n) (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, (stDegree G {i} : ℝ))/(n*stAverageDegree G)

private lemma stDoubleCount {n : ℕ} (G : STGraph n) (S : Finset (Fin n)) :
    ∑ i ∈ S, stDegree G {i} = (G.map fun e => (e ∩ S).card).sum := by
  induction G using Multiset.induction_on with
  | empty => simp [stDegree]
  | cons e G ih =>
    have hᵢ (i : Fin n) : stDegree (e ::ₘ G) {i} =
        stDegree G {i} + if i ∈ e then 1 else 0 := by
      simp only [stDegree, Multiset.filter_cons, Finset.singleton_subset_iff]
      split <;> simp
    simp only [hᵢ,Finset.sum_add_distrib,Multiset.map_cons,Multiset.sum_cons]
    rw [ih,add_comm]
    congr 1
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter,Finset.inter_comm]

private lemma stUniformCount {n r : ℕ} (G : STGraph n) (hG : stUniform r G) :
    ∑ i : Fin n, stDegree G {i} = r*G.card := by
  rw [stDoubleCount]
  have h : G.map (fun e => (e ∩ (Finset.univ : Finset (Fin n))).card) = G.map (fun _ => r) := by
    apply Multiset.map_congr rfl
    intro e he
    simpa using hG e he
  rw [h]
  simp [Nat.mul_comm]

private lemma stMass {n r : ℕ} (G : STGraph n) (hn : 0 < n) (hG : stUniform r G) :
    (n : ℝ) * stAverageDegree G = (r : ℝ)*G.card := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    _ = ∑ i : Fin n, (stDegree G {i} : ℝ) := by
      rw [stAverageDegree,mul_comm,div_mul_cancel₀ _ hnR]
    _ = _ := by exact_mod_cast stUniformCount G hG

def claim_35 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G →
      stDegreeMeasure G Finset.univ = 1 ∧
      ((∀ i : Fin n, (stDegree G {i} : ℝ) = stAverageDegree G) →
        ∀ S : Finset (Fin n), stDegreeMeasure G S = (S.card : ℝ)/n)

theorem prove_claim_35 : claim_35 := by
  intro n r hn hr G hcard hG
  have hp : 0 < (n : ℝ) * stAverageDegree G := by
    rw [stMass G hn hG]
    exact mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hcard)
  have hd : 0 < stAverageDegree G :=
    pos_of_mul_pos_right hp (Nat.cast_nonneg _)
  constructor
  · unfold stDegreeMeasure
    conv_lhs => arg 1; rw [show (∑ i : Fin n, (stDegree G {i} : ℝ)) =
        n*stAverageDegree G by rw [stAverageDegree,mul_comm,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]]
    exact div_self hp.ne'
  · intro h S
    simp only [stDegreeMeasure,h,Finset.sum_const,nsmul_eq_mul]
    field_simp

def claim_36 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G →
      ∀ S : Finset (Fin n),
        ((stInduced G S).card : ℝ) ≤ (1/(r : ℝ)) * (∑ i ∈ S, (stDegree G {i} : ℝ)) ∧
        (1/(r : ℝ)) * (∑ i ∈ S, (stDegree G {i} : ℝ)) =
          (1/(r : ℝ)) * stDegreeMeasure G S * n * stAverageDegree G ∧
        (1/(r : ℝ)) * stDegreeMeasure G S * n * stAverageDegree G =
          stDegreeMeasure G S * G.card

private lemma stInducedDoubleCount {n r : ℕ} (G : STGraph n)
    (hG : stUniform r G) (S : Finset (Fin n)) :
    r*(stInduced G S).card ≤ ∑ i ∈ S, stDegree G {i} := by
  unfold stUniform at hG
  induction G using Multiset.induction_on with
  | empty => simp [stDegree,stInduced]
  | cons e G ih =>
    have hcard : e.card = r := hG e (by simp)
    have hi := ih (fun e he => hG e (by simp [he]))
    rw [stDoubleCount] at hi ⊢
    simp only [stInduced,Multiset.filter_cons,Multiset.map_cons,Multiset.sum_cons]
    split
    · rename_i he
      rw [Finset.inter_eq_left.mpr he,hcard]
      simpa [stInduced,mul_add,add_comm,add_left_comm] using Nat.add_le_add_left hi r
    · simpa [stInduced] using hi.trans (Nat.le_add_left _ (e ∩ S).card)

theorem prove_claim_36 : claim_36 := by
  intro n r hn hr G hcard hG S
  have Hr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp : 0 < (n : ℝ)*stAverageDegree G := by
    rw [stMass G hn hG]
    exact mul_pos Hr (Nat.cast_pos.mpr hcard)
  have h0 := stMass G hn hG
  have h1 : stDegreeMeasure G S * ((n:ℝ)*stAverageDegree G) =
      ∑ i ∈ S, (stDegree G {i} : ℝ) := by
    unfold stDegreeMeasure
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨?_,?_,?_⟩
  · rw [one_div_mul_eq_div]
    apply (le_div_iff₀ Hr).mpr
    exact_mod_cast (show (stInduced G S).card*r ≤ _ by simpa [Nat.mul_comm] using stInducedDoubleCount G hG S)
  · rw [← h1]
    ring
  · calc
      _ = (1/(r : ℝ))*stDegreeMeasure G S * ((n : ℝ)*stAverageDegree G) := by ring
      _ = _ := by rw [h0]; field_simp

def claim_37 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G →
      ∀ I : Finset (Fin n), stIndependent G I → stDegreeMeasure G I ≤ 1-1/(r : ℝ)

private lemma stIndependentDegree {n r : ℕ} (G : STGraph n) (hG : stUniform r G)
    (I : Finset (Fin n)) (hI : stIndependent G I) :
    ∑ i ∈ I, stDegree G {i} ≤ (r-1)*G.card := by
  rw [stDoubleCount]
  induction G using Multiset.induction_on with
  | empty => simp
  | cons e G ih =>
    have he : e ∈ e ::ₘ G := by simp
    have ht : e ∩ I ⊂ e :=
      lt_of_le_of_ne Finset.inter_subset_left (fun hh => hI e he (hh ▸ Finset.inter_subset_right))
    have hcard := Finset.card_lt_card ht
    rw [hG e he] at hcard
    have hstep := Nat.add_le_add (show (e ∩ I).card ≤ r-1 by omega)
      (ih (fun f hf => hG f (by simp [hf])) (fun f hf => hI f (by simp [hf])))
    simpa [Nat.mul_add,add_comm,add_left_comm] using hstep

theorem prove_claim_37 : claim_37 := by
  intro n r hn hr G hcard hG I hI
  have Hr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hg : 0 < (G.card : ℝ) := Nat.cast_pos.mpr hcard
  unfold stDegreeMeasure
  rw [stMass G hn hG]
  apply (div_le_iff₀ (mul_pos Hr hg)).mpr
  have hstep := stIndependentDegree G hG I hI
  have hreal : (∑ i ∈ I, (stDegree G {i} : ℝ)) ≤ ((r : ℝ)-1)*G.card := by
    rw [← Nat.cast_one,← Nat.cast_sub (Nat.succ_le_of_lt hr)]
    exact_mod_cast hstep
  apply hreal.trans_eq
  field_simp


private lemma stInducedCountLower {n r : ℕ} (G : STGraph n)
    (hG : stUniform r G) (S : Finset (Fin n)) :
    ∑ i ∈ S, stDegree G {i} ≤ (r-1)*G.card + (stInduced G S).card := by
  rw [stDoubleCount]
  induction G using Multiset.induction_on with
  | empty => simp [stInduced]
  | cons e G ih =>
    have hcard := hG e (by simp)
    have hb := ih (fun f hf => hG f (by simp [hf]))
    unfold stInduced at hb
    simp only [stInduced,Multiset.filter_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.mul_succ]
    by_cases he : e ⊆ S
    · simp only [he,ite_true,Multiset.card_add,Multiset.card_singleton,Finset.inter_eq_left.mpr he,hcard]
      omega
    · have hsub : e ∩ S ⊂ e :=
        lt_of_le_of_ne Finset.inter_subset_left (fun eq => he (eq ▸ Finset.inter_subset_right))
      have hlt := Finset.card_lt_card hsub
      rw [hcard] at hlt
      simp only [he,ite_false,zero_add]
      omega

def claim_41 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G →
      ∀ S : Finset (Fin n),
      (stDegreeMeasure G S-1+1/(r : ℝ))*n*stAverageDegree G ≤ (stInduced G S).card

theorem prove_claim_41 : claim_41 := by
  intro n r hn hr G hcard hG S
  have Hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hp : (n : ℝ)*stAverageDegree G ≠ 0 := by
    rw [stMass G hn hG]
    exact mul_ne_zero Hr (Nat.cast_ne_zero.mpr hcard.ne')
  have hm : stDegreeMeasure G S*((n : ℝ)*stAverageDegree G) =
      ∑ i ∈ S, (stDegree G {i} : ℝ) := by
    unfold stDegreeMeasure
    exact div_mul_cancel₀ _ hp
  have he : (∑ i ∈ S, (stDegree G {i} : ℝ)) ≤
      ((r : ℝ)-1)*G.card + (stInduced G S).card := by
    rw [← Nat.cast_one,← Nat.cast_sub (Nat.succ_le_of_lt hr)]
    exact_mod_cast stInducedCountLower G hG S
  have h₁ : (stDegreeMeasure G S-1+1/(r : ℝ))*n*stAverageDegree G =
      (∑ i ∈ S, (stDegree G {i} : ℝ))-((r : ℝ)-1)*G.card := by
    calc
      _ = stDegreeMeasure G S*((n : ℝ)*stAverageDegree G) -
          (1-1/(r : ℝ))*((n : ℝ)*stAverageDegree G) := by ring
      _ = _ := by rw [hm,stMass G hn hG]; field_simp
  rw [h₁]
  linarith only [he]

def claim_42 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G →
      ∀ (C : Finset (Fin n)) (ε : ℝ), (stInduced G C).card ≤ ε*G.card →
        stDegreeMeasure G C ≤ 1-1/(r : ℝ)+ε/r ∧
        ((∀ i : Fin n, (stDegree G {i} : ℝ) = stAverageDegree G) →
          (C.card : ℝ) ≤ (1-1/(r : ℝ)+ε/r)*n)

theorem prove_claim_42 : claim_42 := by
  intro n r hn hr G hcard hG C ε he
  have h0 := (prove_claim_41 n r hn hr G hcard hG C).trans he
  rw [mul_assoc,stMass G hn hG] at h0
  have hg : 0 < (G.card : ℝ) := Nat.cast_pos.mpr hcard
  have Hr : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have h1 : (stDegreeMeasure G C-1+1/(r : ℝ)) * r ≤ ε :=
    le_of_mul_le_mul_right (by simpa only [mul_assoc] using h0) hg
  have h2 := (le_div_iff₀ Hr).mpr h1
  have h3 : stDegreeMeasure G C ≤ 1-1/(r : ℝ)+ε/r := by linarith only [h2]
  refine ⟨h3,fun h => ?_⟩
  rw [(prove_claim_35 n r hn hr G hcard hG).2 h C] at h3
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp h3

def claim_38 : Prop :=
  ∀ n r : ℕ, 0 < n → 0 < r → ∀ G : STGraph n, 0 < G.card → stUniform r G →
    (∀ i : Fin n, (stDegree G {i} : ℝ) = stAverageDegree G) →
    ∀ I : Finset (Fin n), stIndependent G I →
      (I.card : ℝ) ≤ (1-1/(r:ℝ))*n

theorem prove_claim_38 : claim_38 := by
  intro n r hn hr G he hG hreg I hI
  have h := prove_claim_37 n r hn hr G he hG I hI
  rw [(prove_claim_35 n r hn hr G he hG).2 hreg] at h
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp h

noncomputable def stMaximumDegree {n : ℕ} (G : STGraph n) (v : Fin n) (j : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => v ∈ S)).sup (stDegree G)

noncomputable def stCodegreeTerm {n : ℕ} (G : STGraph n) (τ : ℝ) (j : ℕ) : ℝ :=
  (∑ v, (stMaximumDegree G v j : ℝ))/(τ^(j-1)*(n*stAverageDegree G))

def stTriangular (n : ℕ) : ℤ := n.choose 2

lemma stTriangular_succ (n : ℕ) : stTriangular (n+1) = stTriangular n + n := by
  unfold stTriangular
  rw [show (2:ℕ) = 1+1 by decide,Nat.choose_succ_succ',Nat.choose_one_right,Nat.cast_add,add_comm]

noncomputable def stCodegree {n : ℕ} (r : ℕ) (G : STGraph n) (τ : ℝ) : ℝ :=
  (2 : ℝ)^(stTriangular r-1) *
    ∑ l ∈ Finset.range (r-1), (2:ℝ)^(-stTriangular (l+1))*stCodegreeTerm G τ (l+2)

noncomputable def stRecurrence (δ : ℕ → ℝ) (s j : ℕ) : ℕ → ℝ
  | 0 => δ j
  | d+1 => (2:ℝ)^s*stRecurrence δ (s+1) j d + stRecurrence δ (s+1) (j+1) d

noncomputable def stCoeff (s : ℕ) : ℕ → ℕ → ℝ
  | 0,l => if l=0 then 1 else 0
  | d+1,0 => (2:ℝ)^s*stCoeff (s+1) d 0
  | d+1,l+1 => (2:ℝ)^s*stCoeff (s+1) d (l+1)+stCoeff (s+1) d l

private lemma stCoeff_zero_outside (s d l : ℕ) (hlt : d < l) :
    stCoeff s d l = 0 := by
  induction d generalizing s l with
  | zero => simp [stCoeff,Nat.ne_of_gt hlt]
  | succ d ih =>
    cases l with
    | zero => omega
    | succ l =>
      rw [stCoeff,ih (s+1) (l+1) (by omega),ih (s+1) l (by omega)]
      simp

private lemma stCoeff_expand (δ : ℕ → ℝ) (s d j : ℕ) :
    stRecurrence δ s j d =
      ∑ l ∈ Finset.range (d+1), stCoeff s d l * δ (j+l) := by
  induction d generalizing s j with
  | zero => simp [stRecurrence,stCoeff]
  | succ d ih =>
    rw [stRecurrence,ih,ih]
    have hsame : ∑ l ∈ Finset.range (d+1), stCoeff (s+1) d l * δ (j+l) =
        ∑ l ∈ Finset.range (d+2), stCoeff (s+1) d l * δ (j+l) := by
      simp [Finset.sum_range_succ (n := d+1),stCoeff_zero_outside _ _ _ (Nat.lt_succ_self d)]
    rw [hsame,Finset.mul_sum]
    conv_lhs => arg 1; rw [Finset.sum_range_succ' (n := d+1)]
    conv_rhs => rw [Finset.sum_range_succ' (n := d+1)]
    simp only [stCoeff,add_zero,add_mul,Finset.sum_add_distrib,mul_assoc]
    simp only [Nat.add_assoc,Nat.add_comm 1]
    ring


private lemma stCoeff_le (s d l : ℕ) :
    stCoeff s d l ≤ (2 : ℝ)^(stTriangular (s+d) - stTriangular (s+l)+(l:ℤ)) := by
  induction d generalizing s l with
  | zero =>
    by_cases h : l=0
    · subst l
      simp [stCoeff]
    · simp only [stCoeff,if_neg h]
      positivity
  | succ d ih =>
    let r := s+(d+1)
    have hR : s+1+d = r := by omega
    have hc : (2:ℝ) ≠ 0 := by norm_num
    cases l with
    | zero =>
      simp only [stCoeff, add_zero, Nat.cast_zero,zero_add]
      calc
        _ ≤ (2:ℝ)^s * (2:ℝ)^(stTriangular r-stTriangular (s+1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [hR] using ih (s+1) 0
        _ = _ := by
          rw [← zpow_natCast,← zpow_add₀ hc,stTriangular_succ]
          congr 1
          unfold r
          omega
    | succ l =>
      let D := stTriangular r-stTriangular (s+(l+1))+((l+1:ℕ):ℤ)
      have hfirst : (s:ℤ) + (stTriangular r-stTriangular (s+1+(l+1))+((l+1:ℕ):ℤ)) =
          D - ((l+1:ℕ):ℤ) := by
        have he : s+1+(l+1) = (s+(l+1))+1 := by omega
        rw [he,stTriangular_succ]
        dsimp [D]
        push_cast
        omega
      have hsecond : stTriangular r-stTriangular (s+1+l)+(l:ℤ) = D-1 := by
        have he : s+1+l = s+(l+1) := by omega
        rw [he]
        dsimp [D]
        push_cast
        omega
      change 2^s*stCoeff (s+1) d (l+1)+stCoeff (s+1) d l ≤ (2:ℝ)^D
      have hl : (2:ℝ)^(-((l+1:ℕ):ℤ)) ≤ (2:ℝ)^(-1:ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc
        _ ≤ (2:ℝ)^s * (2:ℝ)^(stTriangular r-stTriangular (s+1+(l+1))+((l+1:ℕ):ℤ))
                     + (2:ℝ)^(stTriangular r-stTriangular (s+1+l)+(l:ℤ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (by simpa [hR] using ih (s+1) (l+1)) (by positivity))
            (by simpa [hR] using ih (s+1) l)
        _ = (2:ℝ)^D * ((2:ℝ)^(-((l+1:ℕ):ℤ))+(2:ℝ)^(-1:ℤ)) := by
          have hA : (2:ℝ)^(D-((l+1:ℕ):ℤ)) =
              (2:ℝ)^D*(2:ℝ)^(-((l+1:ℕ):ℤ)) := by rw [sub_eq_add_neg,zpow_add₀ hc]
          have hB : (2:ℝ)^(D-1) = (2:ℝ)^D*(2:ℝ)^(-1:ℤ) := by rw [sub_eq_add_neg,zpow_add₀ hc]
          rw [← zpow_natCast,← zpow_add₀ hc,hfirst,hsecond,hA,hB,mul_add]
        _ ≤ _ := by
          have ht : (2:ℝ)^(-((l+1:ℕ):ℤ))+(2:ℝ)^(-1:ℤ) ≤ 1 := by norm_num at hl ⊢; linarith
          simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^D)

private lemma stTriangular_shift (s l : ℕ) (hs : 2 ≤ s) :
    stTriangular (l+2) + 2*((s:ℤ)-2) ≤ stTriangular (s+l) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
  induction d with
  | zero => simp [Nat.add_comm]
  | succ d ih =>
    have he : 2+(d+1)+l = (2+d+l)+1 := by omega
    rw [he,stTriangular_succ (2+d+l)]
    push_cast at *
    omega

def claim_53 : Prop :=
  ∀ n r : ℕ, 0 < n → ∀ G : STGraph n, stUniform r G → 0 < G.card →
    ∀ τ : ℝ, 0 < τ → ∀ s : ℕ, 2 ≤ s → s ≤ r →
      stRecurrence (stCodegreeTerm G τ) s 2 (r-s) ≤ (4:ℝ)^(2-(s:ℤ))*stCodegree r G τ

theorem prove_claim_53 : claim_53 := by
  intro n r hn G hG hcard τ hτ s hs hr
  have hδ (j : ℕ) : 0 ≤ stCodegreeTerm G τ j := by
    unfold stCodegreeTerm
    rw [stMass G hn hG]
    positivity
  have hx : s+(r-s) = r := Nat.add_sub_of_le hr
  have hn' : r-s+1 ≤ r-1 := by omega
  let pref := (4:ℝ)^(2-(s:ℤ))*(2:ℝ)^(stTriangular r-1)
  have hpower (l : ℕ) :
      (2:ℝ)^(stTriangular r-stTriangular (s+l)+(l:ℤ)) ≤
      pref*(2:ℝ)^(-stTriangular (l+1)) := by
    have hb := stTriangular_shift s l hs
    have htri := stTriangular_succ (l+1)
    have hh : l+1+1 = l+2 := rfl
    rw [hh] at htri
    dsimp [pref]
    rw [show (4:ℝ) = (2:ℝ)^(2:ℤ) by norm_num,← zpow_mul,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    apply zpow_le_zpow_right₀ (by norm_num)
    push_cast at *
    omega
  rw [stCoeff_expand]
  calc
    _ ≤ ∑ l ∈ Finset.range (r-s+1), pref*(2:ℝ)^(-stTriangular (l+1))*stCodegreeTerm G τ (2+l) := by
      apply Finset.sum_le_sum
      intro l _
      have hh := stCoeff_le s (r-s) l
      rw [hx] at hh
      exact mul_le_mul_of_nonneg_right (hh.trans (hpower l)) (hδ _)
    _ ≤ ∑ l ∈ Finset.range (r-1), pref*(2:ℝ)^(-stTriangular (l+1))*stCodegreeTerm G τ (2+l) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hn')
      intro l hl hn
      exact mul_nonneg (by dsimp [pref]; positivity) (hδ _)
    _ = _ := by simp only [stCodegree,pref,mul_assoc,←Finset.mul_sum,Nat.add_comm]

structure STStage (n : ℕ) where
  edges : STGraph n
  blocked : Finset (Finset (Fin n))
  chosen : Finset (Fin n)
  removed : Finset (Fin n)

def stEmptyStage (n : ℕ) : STStage n := ⟨0, ∅, ∅, ∅⟩

def stCandidateEdges {n : ℕ} (s : ℕ) (P : STGraph n)
    (blocked : Finset (Finset (Fin n))) (v : Fin n) : STGraph n :=
  ((P.filter (fun e => v ∈ e ∧ (e.erase v).card = s ∧
      (∀ u ∈ e.erase v, v < u) ∧ ∀ σ ∈ blocked, ¬ σ ⊆ e.erase v)).map (fun e => e.erase v))

noncomputable def stAtThreshold {n : ℕ} (r s : ℕ) (G : STGraph n)
    (v : Fin n) (F : STGraph n) (τ ζ : ℝ) : Prop :=
  ζ*stAverageDegree G ≤ stDegree G {v} ∧
    ζ*τ^(r-s-1)*(stDegree G {v} : ℝ) ≤ F.card

noncomputable def stNewBlocked {n : ℕ} (r s : ℕ) (G P E : STGraph n)
    (v : Fin n) (τ : ℝ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Finset (Fin n))).filter fun σ =>
    (∀ u ∈ σ, v < u) ∧
      ((∃ u, σ = {u} ∧ τ^(r-s)*(stDegree G {u} : ℝ) < (stDegree E σ : ℝ)) ∨
        (1 < σ.card ∧ (2:ℝ)^s*τ*(stDegree P σ : ℝ) < (stDegree E σ : ℝ)))

noncomputable def stStageStep {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (judge : Fin n → Prop → Prop) (q : STStage n) (v : Fin n) : STStage n := by
  classical
  let F := stCandidateEdges s P q.blocked v
  let eligible := stAtThreshold r s G v F τ ζ
  let R := if eligible then insert v q.removed else q.removed
  exact if judge v eligible then
    let E := q.edges + F
    ⟨E,q.blocked ∪ stNewBlocked r s G P E v τ,insert v q.chosen,R⟩
  else
    ⟨q.edges,q.blocked,q.chosen,R⟩

noncomputable def stSweep {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ ζ : ℝ) (judge : Fin n → Prop → Prop) : STStage n :=
  (List.finRange n).foldl (stStageStep r s G P τ ζ judge) (stEmptyStage n)

noncomputable def stFrames {n : ℕ} (r : ℕ) (G : STGraph n) (τ ζ : ℝ)
    (judge : ℕ → Fin n → Prop → Prop) :
    List ℕ → STGraph n → List (ℕ × STStage n)
  | [],_ => []
  | s::ss,P =>
    let out := stSweep r s G P τ ζ (judge s)
    (s,out) :: stFrames r G τ ζ judge ss out.edges

def stStages (r : ℕ) : List ℕ := (List.range' 1 (r-1)).reverse

def stGetFrame {n : ℕ} (ss : List (ℕ × STStage n)) (s : ℕ) : STStage n :=
  (ss.lookup s).getD (stEmptyStage n)

noncomputable def stGammaLow {n : ℕ} (G : STGraph n) (ζ : ℝ) (q : STStage n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => {v} ∈ q.blocked ∧ ζ*stAverageDegree G ≤ (stDegree G {v} : ℝ)

noncomputable def stPrune {n : ℕ} (r : ℕ) (G : STGraph n)
    (I : Finset (Fin n)) (τ ζ : ℝ) : Fin r → Finset (Fin n) :=
  let passes := stFrames r G τ ζ (fun _ v eligible => v ∈ I ∧ eligible) (stStages r) G
  fun s => if s.val = 0 then I ∩ stGammaLow G ζ (stGetFrame passes 1)
    else (stGetFrame passes s).chosen

noncomputable def stBuild {n : ℕ} (r : ℕ) (G : STGraph n)
    (T : Fin r → Finset (Fin n)) (τ ζ : ℝ) : Finset (Fin n) :=
  let passes := stFrames r G τ ζ
    (fun s v _ => ∃ j : Fin r, j.val = s ∧ v ∈ T j) (stStages r) G
  (Finset.univ \ (stGammaLow G ζ (stGetFrame passes 1) ∪
    Finset.univ.biUnion (fun s : Fin r => (stGetFrame passes (s.val+1)).removed))) ∪
    Finset.univ.biUnion T

def claim_51 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → ∀ G : STGraph n, stUniform r G →
    ∀ (I : Finset (Fin n)) (τ ζ : ℝ), 0 < τ → 0 < ζ →
      I ⊆ stBuild r G (stPrune r G I τ ζ) τ ζ

def claim_52 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → ∀ G : STGraph n, stUniform r G → stSimple G →
    ∀ (T : Fin r → Finset (Fin n)) (τ ζ : ℝ), 0 < τ → 0 < ζ →
      ∀ w : Fin n,
        stBuild r G T τ ζ ∩ stPrefix w =
        stBuild r G (fun s => T s ∩ stPrefix w) τ ζ ∩ stPrefix w

noncomputable def stDag {n : ℕ} (G : STGraph n) (I : Finset (Fin n)) (b : ℝ) : Prop :=
  ∀ S ⊆ I, ((stInduced G S).card : ℝ) ≤ b*S.card

def claim_39 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G →
      ∀ τ ζ : ℝ, 0 < τ → 0 < ζ → stCodegree r G τ ≤ ζ →
        ∃ C : (Fin r → Finset (Fin n)) → Finset (Fin n),
          (∀ I : Finset (Fin n),
            (stIndependent G I ∨
              stDag G I ⌊τ^(r-1)*ζ*(G.card:ℝ)/n⌋ ∨
              (stInduced G I).card ≤ 2*r*τ^r*G.card/ζ) →
            ∃ T : Fin r → Finset (Fin n),
              (∀ s, T s ⊆ I) ∧ I ⊆ C T ∧
              (∀ s, stDegreeMeasure G (T s) ≤ 2*τ/ζ) ∧
              (∀ s, (T s).card ≤ 2*τ*n/ζ^2) ∧
              stDegreeMeasure G (C T) ≤ 1-1/(r.factorial:ℝ)+4*ζ+2*r*τ/ζ) ∧
          (stSimple G → ∀ T w, C T ∩ stPrefix w = C (fun s => T s ∩ stPrefix w) ∩ stPrefix w)

private lemma stStep_chosen {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (judge : Fin n → Prop → Prop) (q : STStage n) (v u : Fin n) :
    u ∈ (stStageStep r s G P τ ζ judge q v).chosen ↔
      u ∈ q.chosen ∨ (u = v ∧ judge v (stAtThreshold r s G v
        (stCandidateEdges s P q.blocked v) τ ζ)) := by
  classical
  by_cases h : judge v (stAtThreshold r s G v (stCandidateEdges s P q.blocked v) τ ζ)
  · simp [stStageStep,h,or_comm]
  · simp [stStageStep,h]

private lemma stSweep_congr {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J K : Fin n → Prop → Prop) (xs : List (Fin n)) (q : STStage n)
    (hc : ∀ v ∈ xs, ∀ eligible, J v eligible ↔ K v eligible) :
    xs.foldl (stStageStep r s G P τ ζ J) q =
      xs.foldl (stStageStep r s G P τ ζ K) q := by
  induction xs generalizing q with
  | nil => rfl
  | cons v vs ih =>
    have h : stStageStep r s G P τ ζ J q v = stStageStep r s G P τ ζ K q v := by
      classical
      simp only [stStageStep,propext (hc v (by simp) _)]
    simp only [List.foldl_cons,h]
    exact ih _ (fun u hu => hc u (List.mem_cons_of_mem v hu))

private lemma stFold_chosen_bounds {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (xs : List (Fin n)) (q : STStage n) (v : Fin n) :
    (v ∈ q.chosen → v ∈ (xs.foldl (stStageStep r s G P τ ζ J) q).chosen) ∧
    (v ∈ (xs.foldl (stStageStep r s G P τ ζ J) q).chosen → v ∈ q.chosen ∨ v ∈ xs) := by
  induction xs generalizing q with
  | nil => simp
  | cons u xs ih =>
    simp only [List.foldl_cons]
    specialize ih (stStageStep r s G P τ ζ J q u)
    constructor
    · exact fun hv => ih.1 ((stStep_chosen r s G P τ ζ J q u v).mpr (.inl hv))
    · intro hv
      rcases ih.2 hv with he | he
      · rcases (stStep_chosen r s G P τ ζ J q u v).mp he with he | ⟨rfl,_⟩
        · exact .inl he
        · exact .inr (by simp)
      · exact .inr (List.mem_cons_of_mem _ he)

private lemma stFold_replay {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (xs : List (Fin n)) (q : STStage n)
    (hd : xs.Nodup) (hdis : ∀ v ∈ xs, v ∉ q.chosen) :
    let target := xs.foldl (stStageStep r s G P τ ζ J) q
    xs.foldl (stStageStep r s G P τ ζ (fun v _ => v ∈ target.chosen)) q = target := by
  induction xs generalizing q with
  | nil => rfl
  | cons v vs ih =>
    dsimp only
    let next := stStageStep r s G P τ ζ J q v
    let result := vs.foldl (stStageStep r s G P τ ζ J) next
    have hv : v ∉ q.chosen := hdis v (by simp)
    have hv' : v ∉ vs := (List.nodup_cons.mp hd).1
    have hchosen : v ∈ result.chosen ↔ J v (stAtThreshold r s G v
        (stCandidateEdges s P q.blocked v) τ ζ) := by
      have hb := stFold_chosen_bounds r s G P τ ζ J vs next v
      change _ ↔ _
      constructor
      · intro he
        have hnext := (hb.2 he).resolve_right hv'
        exact ((stStep_chosen r s G P τ ζ J q v v).mp hnext).resolve_left hv |>.2
      · intro hj
        exact hb.1 ((stStep_chosen r s G P τ ζ J q v v).mpr (.inr ⟨rfl,hj⟩))
    have he : stStageStep r s G P τ ζ
        (fun v _ => v ∈ result.chosen) q v = next := by
      classical
      simp only [stStageStep,next,propext hchosen]
    change vs.foldl (stStageStep r s G P τ ζ (fun u _ => u ∈ result.chosen))
      (stStageStep r s G P τ ζ (fun u _ => u ∈ result.chosen) q v) = result
    rw [he]
    apply ih next (List.nodup_cons.mp hd).2
    intro u hu hn
    rcases (stStep_chosen r s G P τ ζ J q v u).mp hn with hq | ⟨rfl,_⟩
    · exact hdis u (List.mem_cons_of_mem v hu) hq
    · exact hv' hu

private lemma stSweep_replay {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J K : Fin n → Prop → Prop)
    (h : ∀ v prop, K v prop ↔ v ∈ (stSweep r s G P τ ζ J).chosen) :
    stSweep r s G P τ ζ K = stSweep r s G P τ ζ J := by
  unfold stSweep
  have h' := stFold_replay r s G P τ ζ J (List.finRange n) (stEmptyStage n)
    (List.nodup_finRange n) (by intro v hv; simp [stEmptyStage])
  have he := stSweep_congr r s G P τ ζ K
    (fun v _ => v ∈ (stSweep r s G P τ ζ J).chosen) (List.finRange n) (stEmptyStage n)
    (fun v _ p => h v p)
  exact he.trans h'

private lemma stFrames_replay {n : ℕ} (r : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J K : ℕ → Fin n → Prop → Prop) (ss : List ℕ) (hs : ss.Nodup)
    (hk : ∀ s ∈ ss, ∀ v prop,
       K s v prop ↔ v ∈ (stGetFrame (stFrames r G τ ζ J ss P) s).chosen) :
    stFrames r G τ ζ K ss P = stFrames r G τ ζ J ss P := by
  induction ss generalizing P with
  | nil => rfl
  | cons s ss ih =>
    have he : stSweep r s G P τ ζ (K s) = stSweep r s G P τ ζ (J s) := by
      apply stSweep_replay
      intro v p
      simpa [stFrames,stGetFrame] using hk s (by simp) v p
    simp only [stFrames,he]
    congr 1
    apply ih _ (List.nodup_cons.mp hs).2
    intro t ht v p
    have hne : t ≠ s := fun eq => (List.nodup_cons.mp hs).1 (eq ▸ ht)
    simpa [stFrames,stGetFrame,List.lookup_cons,beq_false_of_ne hne] using
      hk t (List.mem_cons_of_mem s ht) v p

private lemma stMembership_preserved {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (I : Finset (Fin n)) (xs : List (Fin n)) (q : STStage n)
    (h : ∀ v ∈ I, v ∈ q.removed → v ∈ q.chosen) :
    let res := xs.foldl (stStageStep r s G P τ ζ (fun v eligible => v ∈ I ∧ eligible)) q
    ∀ v ∈ I, v ∈ res.removed → v ∈ res.chosen := by
  induction xs generalizing q with
  | nil => exact h
  | cons u xs ih =>
    simp only [List.foldl_cons]
    apply ih
    intro v hv
    classical
    by_cases hu : stAtThreshold r s G u (stCandidateEdges s P q.blocked u) τ ζ <;>
      by_cases hi : u ∈ I
    · simp only [stStageStep,hu,hi,true_and,ite_true,Finset.mem_insert]
      rintro (rfl | hh)
      · exact .inl rfl
      · exact .inr (h _ hv hh)
    · simp only [stStageStep,hu,hi,false_and,ite_false,ite_true,Finset.mem_insert]
      rintro (rfl | hh)
      · exact (hi hv).elim
      · exact h _ hv hh
    · simpa [stStageStep,hu,hi] using h v hv
    · simpa [stStageStep,hu,hi] using h v hv

private lemma stFrames_membership {n : ℕ} (r : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (I : Finset (Fin n)) (ss : List ℕ) (s : ℕ) :
    let q := stGetFrame (stFrames r G τ ζ (fun _ v eligible => v ∈ I ∧ eligible) ss P) s
    ∀ v ∈ I, v ∈ q.removed → v ∈ q.chosen := by
  induction ss generalizing P with
  | nil => simp [stGetFrame,stFrames,stEmptyStage]
  | cons t ts ih =>
    by_cases he : s = t
    · subst t
      simp only [stFrames,stGetFrame,List.lookup_cons_self,Option.getD_some,stSweep]
      apply stMembership_preserved
      simp [stEmptyStage]
    · simpa [stGetFrame,stFrames,List.lookup_cons,beq_false_of_ne he] using
      ih (stSweep r t G P τ ζ (fun v p => v ∈ I ∧ p)).edges

private lemma stGetFrame_empty {n : ℕ} (r : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : ℕ → Fin n → Prop → Prop) (ss : List ℕ) (s : ℕ) (hn : s ∉ ss) :
    stGetFrame (stFrames r G τ ζ J ss P) s = stEmptyStage n := by
  induction ss generalizing P with
  | nil => rfl
  | cons t ts ih =>
    have he : s ≠ t := fun eq => hn (by simp [eq])
    simpa [stGetFrame,stFrames,List.lookup_cons,beq_false_of_ne he] using
      ih (stSweep r t G P τ ζ (J t)).edges (fun ht => hn (List.mem_cons_of_mem t ht))

theorem prove_claim_51 : claim_51 := by
  classical
  intro n r hr G _ I τ ζ _ _
  let J (_ : ℕ) (v : Fin n) (eligible : Prop) := v ∈ I ∧ eligible
  let ss := stStages r
  let frames := stFrames r G τ ζ J ss G
  let T := stPrune r G I τ ζ
  let K (s : ℕ) (v : Fin n) (_ : Prop) := ∃ j : Fin r, j.val = s ∧ v ∈ T j
  have hs : ss.Nodup := by simp [ss,stStages,List.nodup_range']
  have hmem (s : ℕ) (hm : s ∈ ss) : 0 < s ∧ s < r := by
    simp only [ss,stStages,List.mem_reverse,List.mem_range'] at hm
    omega
  have hmatch : stFrames r G τ ζ K ss G = frames := by
    apply stFrames_replay _ _ _ _ _ J K ss hs
    intro s hm v prop
    obtain ⟨h₀,h₁⟩ := hmem s hm
    change (∃ j : Fin r, j.val = s ∧ v ∈ T j) ↔ v ∈ (stGetFrame frames s).chosen
    constructor
    · rintro ⟨j,he,hj⟩
      simpa [T,stPrune,he,h₀.ne',frames,ss,J] using hj
    · intro hv
      refine ⟨⟨s,h₁⟩,rfl,?_⟩
      simpa [T,stPrune,h₀.ne',frames,ss,J] using hv
  intro v hv
  by_cases hin : ∃ j, v ∈ T j
  · obtain ⟨j,hj⟩ := hin
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩)
  have hΓ : v ∉ stGammaLow G ζ (stGetFrame frames 1) := by
    intro hg
    apply hin
    refine ⟨⟨0,by omega⟩,?_⟩
    exact Finset.mem_inter.mpr ⟨hv,hg⟩
  have hR (j : Fin r) : v ∉ (stGetFrame frames (j.val+1)).removed := by
    by_cases hm : j.val+1 ∈ ss
    · intro h
      apply hin
      refine ⟨⟨j.val+1,(hmem _ hm).2⟩,?_⟩
      have hc := stFrames_membership r G G τ ζ I ss (j.val+1) v hv h
      simpa [T,stPrune,frames,ss,J] using hc
    · rw [show stGetFrame frames (j.val+1) = stEmptyStage n from
          stGetFrame_empty r G G τ ζ J ss (j.val+1) hm]
      simp [stEmptyStage]
  change v ∈ (Finset.univ \ (stGammaLow G ζ
      (stGetFrame (stFrames r G τ ζ K ss G) 1) ∪
      Finset.univ.biUnion (fun s : Fin r => (stGetFrame (stFrames r G τ ζ K ss G) (s.val+1)).removed)))
      ∪ Finset.univ.biUnion T
  rw [hmatch]
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun bad => by
    rcases Finset.mem_union.mp bad with hg | hu
    · exact hΓ hg
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hu
      exact hR j hj⟩)

private lemma stDegree_add {n : ℕ} (G H : STGraph n) (S : Finset (Fin n)) :
    stDegree (G+H) S = stDegree G S + stDegree H S := by
  simp [stDegree]

private lemma stCandidateDegree_le {n : ℕ} (s : ℕ) (P : STGraph n)
    (B : Finset (Finset (Fin n))) (v : Fin n) (σ : Finset (Fin n)) :
    stDegree (stCandidateEdges s P B v) σ ≤ stDegree P (insert v σ) := by
  unfold stDegree stCandidateEdges
  rw [Multiset.filter_map,Multiset.card_map]
  apply Multiset.card_le_card
  rw [Multiset.filter_filter]
  apply Multiset.monotone_filter_right
  intro e he
  exact Finset.insert_subset_iff.mpr ⟨he.2.1,he.1.trans (Finset.erase_subset v e)⟩

private lemma stPositiveCandidate {n : ℕ} (s : ℕ) (P : STGraph n)
    (B : Finset (Finset (Fin n))) (v : Fin n) (σ : Finset (Fin n))
    (h : 0 < stDegree (stCandidateEdges s P B v) σ) :
    σ ∉ B ∧ ∀ u ∈ σ, v < u := by
  unfold stDegree stCandidateEdges at h
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp h
  obtain ⟨src,hsrc,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp he).1
  have hs := (Multiset.mem_filter.mp hsrc).2
  have hsub := (Multiset.mem_filter.mp he).2
  exact ⟨fun hb => hs.2.2.2 σ hb hsub,fun u hu => hs.2.2.1 u (hsub hu)⟩

noncomputable def stDegreeCap {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ : ℝ) (σ : Finset (Fin n)) : ℝ :=
  if σ.card = 1 then τ^(r-s)*(stDegree G σ : ℝ) else (2:ℝ)^s*τ*(stDegree P σ : ℝ)

noncomputable def stNextDegree {n : ℕ} (P : STGraph n) (σ : Finset (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup fun v =>
    if v ∈ σ then 0 else stDegree P (insert v σ)

private lemma stInBlocked {n : ℕ} (r s : ℕ) (G P E : STGraph n)
    (v : Fin n) (τ : ℝ) (σ : Finset (Fin n))
    (hσ : σ.Nonempty) (hv : ∀ u ∈ σ, v < u)
    (hd : stDegreeCap r s G P τ σ < (stDegree E σ : ℝ)) :
    σ ∈ stNewBlocked r s G P E v τ := by
  classical
  unfold stNewBlocked
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hv,?_⟩
  by_cases hc : σ.card = 1
  · obtain ⟨u,rfl⟩ := Finset.card_eq_one.mp hc
    refine .inl ⟨u,rfl,?_⟩
    simpa [stDegreeCap,hc] using hd
  · have hcard := hσ.card_pos
    exact .inr ⟨by omega,by simpa [stDegreeCap,hc] using hd⟩

private lemma stStageBounds {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ ζ : ℝ) (ht : 0 < τ) (judge : Fin n → Prop → Prop)
    (xs : List (Fin n)) (hs : xs.Pairwise (· < ·)) (q : STStage n)
    (hbound : ∀ σ : Finset (Fin n), σ.Nonempty →
        (stDegree q.edges σ : ℝ) ≤ stDegreeCap r s G P τ σ + (stNextDegree P σ : ℝ))
    (hblock : ∀ v ∈ xs, ∀ σ : Finset (Fin n), σ.Nonempty → (∀ u ∈ σ, v < u) →
      stDegreeCap r s G P τ σ < (stDegree q.edges σ : ℝ) → σ ∈ q.blocked) :
    ∀ σ : Finset (Fin n), σ.Nonempty →
      (stDegree (xs.foldl (stStageStep r s G P τ ζ judge) q).edges σ : ℝ) ≤
        stDegreeCap r s G P τ σ + (stNextDegree P σ : ℝ) := by
  classical
  induction xs generalizing q with
  | nil => exact hbound
  | cons v vs ih =>
    let F := stCandidateEdges s P q.blocked v
    simp only [List.foldl_cons]
    apply ih (List.pairwise_cons.mp hs).2
    · intro σ hσ
      by_cases he : judge v (stAtThreshold r s G v F τ ζ)
      · have hcalc : (stStageStep r s G P τ ζ judge q v).edges = q.edges+F := by
          have he' := he
          dsimp [F] at he'
          simp [stStageStep,F,he']
        rw [hcalc,stDegree_add,Nat.cast_add]
        by_cases hz : stDegree F σ = 0
        · simpa [hz] using hbound σ hσ
        · obtain ⟨hnb,hv⟩ := stPositiveCandidate s P q.blocked v σ (Nat.pos_of_ne_zero hz)
          have hq : (stDegree q.edges σ : ℝ) ≤ stDegreeCap r s G P τ σ :=
            le_of_not_gt (fun hgt => hnb (hblock v (by simp) σ hσ hv hgt))
          have hnot : v ∉ σ := fun hv' => (lt_irrefl v) (hv v hv')
          have hd : stDegree F σ ≤ stNextDegree P σ := by
            refine (stCandidateDegree_le s P q.blocked v σ).trans ?_
            simpa [hnot,stNextDegree] using
              (Finset.le_sup (f := fun u => if u ∈ σ then 0 else stDegree P (insert u σ))
                (Finset.mem_univ v))
          exact add_le_add hq (by exact_mod_cast hd)
      · simpa [stStageStep,F,he] using hbound σ hσ
    · intro w hw σ hσ htail hd
      by_cases he : judge v (stAtThreshold r s G v F τ ζ)
      · have hlt := (List.pairwise_cons.mp hs).1 w hw
        have hnew : σ ∈ stNewBlocked r s G P (q.edges+F) v τ := by
          apply stInBlocked _ _ _ _ _ _ _ _ hσ (fun u hu => hlt.trans (htail u hu))
          simpa [stStageStep,F,he] using hd
        simpa [stStageStep,F,he] using
          (Finset.mem_union_right q.blocked hnew)
      · have hq : σ ∈ q.blocked := hblock w (List.mem_cons_of_mem v hw) σ hσ htail
          (by simpa [stStageStep,F,he] using hd)
        simpa [stStageStep,F,he] using hq

private lemma stSweep_degree_bound {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ ζ : ℝ) (ht : 0 < τ) (J : Fin n → Prop → Prop)
    (σ : Finset (Fin n)) (hσ : σ.Nonempty) :
    (stDegree (stSweep r s G P τ ζ J).edges σ : ℝ) ≤
      stDegreeCap r s G P τ σ + (stNextDegree P σ : ℝ) := by
  have hp : (List.finRange n).Pairwise (· < ·) := by
    simpa [List.sortedLT_iff_pairwise] using List.sortedLT_finRange n
  apply stStageBounds r s G P τ ζ ht J _ hp _ _ _ σ hσ
  · intro S _
    unfold stDegreeCap
    split <;> simp only [stEmptyStage,stDegree,Multiset.filter_zero,Multiset.card_zero,Nat.cast_zero] <;> positivity
  · intro v hv S hS hvs he
    unfold stDegreeCap at he
    split at he <;>
      simp only [stEmptyStage,stDegree,Multiset.filter_zero,Multiset.card_zero,Nat.cast_zero] at he
    · exact (not_lt_of_ge (by positivity : 0 ≤ τ^(r-s)*(stDegree G S : ℝ)) he).elim
    · exact (not_lt_of_ge (by positivity : 0 ≤ (2:ℝ)^s*τ*(stDegree P S : ℝ)) he).elim

private lemma stNext_le_max {n : ℕ} (P : STGraph n) (σ : Finset (Fin n))
    (u : Fin n) (hu : u ∈ σ) : stNextDegree P σ ≤ stMaximumDegree P u (σ.card+1) := by
  classical
  apply Finset.sup_le
  intro v _
  by_cases hv : v ∈ σ
  · simp [hv]
  · simp only [hv,if_false]
    apply Finset.le_sup
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_insert_of_notMem hv⟩,Finset.mem_insert_of_mem hu⟩

noncomputable def stIteratedGraph {n : ℕ} (r : ℕ) (G : STGraph n)
    (τ ζ : ℝ) (J : ℕ → Fin n → Prop → Prop) : ℕ → STGraph n
  | 0 => G
  | d+1 =>
    (stSweep r (r-(d+1)) G (stIteratedGraph r G τ ζ J d) τ ζ (J (r-(d+1)))).edges

private lemma stMaximum_step {n : ℕ} (r s j : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (ht : 0 < τ) (J : Fin n → Prop → Prop) (u : Fin n) (hj : 2 ≤ j) :
    let Q := (stSweep r s G P τ ζ J).edges
    (stMaximumDegree Q u j : ℝ) ≤
      (2:ℝ)^s * τ * (stMaximumDegree P u j : ℝ) + (stMaximumDegree P u (j+1) : ℝ) := by
  classical
  dsimp only
  let X := (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => u ∈ S))
  by_cases hX : X.Nonempty
  · obtain ⟨S,hS,hmax⟩ := Finset.exists_mem_eq_sup X hX
      (stDegree (stSweep r s G P τ ζ J).edges)
    change ((X.sup (stDegree (stSweep r s G P τ ζ J).edges) : ℕ) : ℝ) ≤ _
    rw [hmax]
    have h'S := Finset.mem_filter.mp hS
    have hjS := (Finset.mem_powersetCard.mp h'S.1).2
    have hpn : S.Nonempty := Finset.card_pos.mp (by omega)
    have hc : S.card ≠ 1 := by omega
    have hP : stDegree P S ≤ stMaximumDegree P u j := Finset.le_sup hS
    have hnd : stNextDegree P S ≤ stMaximumDegree P u (j+1) := by
      rw [← hjS]
      exact stNext_le_max P S u h'S.2
    have hb := stSweep_degree_bound r s G P τ ζ ht J S hpn
    rw [stDegreeCap,if_neg hc] at hb
    exact hb.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP) (by positivity))
      (Nat.cast_le.mpr hnd))
  · change ((X.sup (stDegree (stSweep r s G P τ ζ J).edges) : ℕ) : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hX,Finset.sup_empty]
    change (0 : ℝ) ≤ _
    positivity

private lemma stIteratedMaximumSum {n r : ℕ} (G : STGraph n) (τ ζ : ℝ)
    (ht : 0 < τ) (hN : 0 < (n:ℝ)*stAverageDegree G)
    (J : ℕ → Fin n → Prop → Prop) (d j : ℕ) (hj : 2 ≤ j) (hjr : j ≤ r-d) :
    ∑ v, (stMaximumDegree (stIteratedGraph r G τ ζ J d) v j : ℝ) ≤
      stRecurrence (stCodegreeTerm G τ) (r-d) j d * τ^(d+j-1) * ((n:ℝ)*stAverageDegree G) := by
  induction d generalizing j with
  | zero =>
    simp only [stIteratedGraph,stRecurrence,Nat.sub_zero,zero_add,stCodegreeTerm]
    have h : τ^(j-1) * ((n:ℝ)*stAverageDegree G) ≠ 0 := by positivity
    rw [mul_assoc,div_mul_cancel₀ _ h]
  | succ d ih =>
    let s := r-(d+1)
    have hs : s+1 = r-d := by dsimp [s]; omega
    rw [stIteratedGraph]
    have hA := ih j hj (by omega)
    have hB := ih (j+1) (by omega) (by omega)
    rw [← hs] at hA hB
    calc
      _ ≤ ∑ v, ((2:ℝ)^s*τ*(stMaximumDegree (stIteratedGraph r G τ ζ J d) v j : ℝ) +
          (stMaximumDegree (stIteratedGraph r G τ ζ J d) v (j+1) : ℝ)) :=
        Finset.sum_le_sum fun v _ => stMaximum_step r s j G _ τ ζ ht (J s) v hj
      _ ≤ (2:ℝ)^s*τ*(stRecurrence (stCodegreeTerm G τ) (s+1) j d * τ^(d+j-1) * ((n:ℝ)*stAverageDegree G)) +
          stRecurrence (stCodegreeTerm G τ) (s+1) (j+1) d * τ^(d+(j+1)-1) * ((n:ℝ)*stAverageDegree G) := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) hB
      _ = _ := by
        change _ = stRecurrence (stCodegreeTerm G τ) s j (d+1) * τ^(d+1+j-1) * ((n:ℝ)*stAverageDegree G)
        rw [stRecurrence,show d+1+j-1 = d+(j+1)-1 by omega]
        rw [show d+(j+1)-1 = d+j-1+1 by omega,pow_succ]
        ring

inductive STAlgorithmMode (n r : ℕ) where
  | prune : Finset (Fin n) → STAlgorithmMode n r
  | build : (Fin r → Finset (Fin n)) → STAlgorithmMode n r

def stDecideMode {n r : ℕ} (m : STAlgorithmMode n r) (s : ℕ) (v : Fin n) (eligible : Prop) : Prop :=
  match m with
  | .prune I => v ∈ I ∧ eligible
  | .build T => ∃ j : Fin r, j.val = s ∧ v ∈ T j

def claim_54 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r →
    ∀ G : STGraph n, 0 < G.card → stUniform r G → ∀ τ ζ : ℝ, 0 < τ → 0 < ζ →
      ∀ mode : STAlgorithmMode n r, ∀ s : ℕ, 1 ≤ s → s ≤ r →
        ∀ U : Finset (Fin n),
        (∑ v ∈ U, (stDegree (stIteratedGraph r G τ ζ (stDecideMode mode) (r-s)) {v} : ℝ)) ≤
          (stDegreeMeasure G U + (4:ℝ)^(1-(s:ℤ))*stCodegree r G τ)*τ^(r-s)*((n:ℝ)*stAverageDegree G)

theorem prove_claim_54 : claim_54 := by
  classical
  intro n r hn hr G hcard hG τ ζ hτ _ mode s hs hsr U
  let J := stDecideMode mode
  let N := (n:ℝ)*stAverageDegree G
  have hN : 0 < N := by
    dsimp [N]
    rw [stMass G hn hG]
    positivity
  by_cases hsr' : s = r
  · subst s
    rw [Nat.sub_self,stIteratedGraph,pow_zero,mul_one,add_mul]
    have he : stDegreeMeasure G U*((n:ℝ)*stAverageDegree G) =
        ∑ v ∈ U, (stDegree G {v} : ℝ) := div_mul_cancel₀ _ hN.ne'
    rw [he]
    have hg : 0 ≤ stCodegree r G τ := by
      unfold stCodegree stCodegreeTerm
      have he : 0 ≤ (n:ℝ)*stAverageDegree G := hN.le
      positivity
    exact le_add_of_nonneg_right (by positivity)
  let d := r-(s+1)
  have hd : r-s = d+1 := by dsimp [d]; omega
  have hs' : r-d = s+1 := by dsimp [d]; omega
  let P := stIteratedGraph r G τ ζ J d
  have hsum : ∑ v, (stMaximumDegree P v 2 : ℝ) ≤
      (4:ℝ)^(1-(s:ℤ))*stCodegree r G τ * τ^(r-s)*N := by
    have ha := stIteratedMaximumSum G τ ζ hτ hN J d 2 (by decide) (by rw [hs']; omega)
    rw [hs'] at ha
    have hb := prove_claim_53 n r hn G hG hcard τ hτ (s+1) (by omega) (by omega)
    have hc := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ τ^(d+2-1))) hN.le
    have hd₁ : d+2-1 = r-s := by dsimp [d]; omega
    have hd₂ : 2-((s+1:ℕ):ℤ) = 1-(s:ℤ) := by push_cast; ring
    rw [hd₁,hd₂] at hc
    rw [hd₁] at ha
    exact ha.trans hc
  have hv (v : Fin n) :
      (stDegree (stIteratedGraph r G τ ζ J (r-s)) {v} : ℝ) ≤
        τ^(r-s)*(stDegree G {v} : ℝ) + (stMaximumDegree P v 2 : ℝ) := by
    have h : r-(d+1) = s := by omega
    rw [hd,stIteratedGraph,h]
    have hb := stSweep_degree_bound r s G P τ ζ hτ (J s) {v} (by simp)
    have hmax : stNextDegree P {v} ≤ stMaximumDegree P v 2 := by
      simpa using stNext_le_max P {v} v (Finset.mem_singleton_self _)
    simp only [stDegreeCap,Finset.card_singleton,ite_true] at hb
    rw [hd] at hb
    exact hb.trans (add_le_add le_rfl (Nat.cast_le.mpr hmax))
  have hu : (∑ v ∈ U, (stMaximumDegree P v 2 : ℝ)) ≤
      ∑ v, (stMaximumDegree P v 2 : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intro v hv hn; exact Nat.cast_nonneg _)
  have he : stDegreeMeasure G U * N = ∑ v ∈ U, (stDegree G {v} : ℝ) :=
    div_mul_cancel₀ _ hN.ne'
  calc
    _ ≤ ∑ v ∈ U, (τ^(r-s)*(stDegree G {v} : ℝ) + (stMaximumDegree P v 2 : ℝ)) :=
      Finset.sum_le_sum fun v _ => hv v
    _ ≤ τ^(r-s) * (stDegreeMeasure G U*N) +
        (4:ℝ)^(1-(s:ℤ))*stCodegree r G τ * τ^(r-s)*N := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,he]
      exact add_le_add le_rfl (hu.trans hsum)
    _ = _ := by dsimp [N]; ring

private lemma stCandidate_uniform {n : ℕ} (s : ℕ) (P : STGraph n)
    (B : Finset (Finset (Fin n))) (v : Fin n) :
    stUniform s (stCandidateEdges s P B v) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp he
  exact (Multiset.mem_filter.mp hf).2.2.1

private lemma stSweep_uniform {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) :
    stUniform s (stSweep r s G P τ ζ J).edges := by
  classical
  have h (xs : List (Fin n)) (q : STStage n) (hq : stUniform s q.edges) :
      stUniform s (xs.foldl (stStageStep r s G P τ ζ J) q).edges := by
    induction xs generalizing q with
    | nil => exact hq
    | cons v xs ih =>
      rw [List.foldl_cons]
      apply ih
      unfold stStageStep
      dsimp only
      split
      · intro e he
        rcases Multiset.mem_add.mp he with h | h
        · exact hq e h
        · exact stCandidate_uniform _ _ _ _ e h
      · exact hq
  apply h
  simp [stUniform,stEmptyStage]

private lemma stPruneSweep_weight {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (I : Finset (Fin n)) :
    let Q := stSweep r s G P τ ζ (fun v e => v ∈ I ∧ e)
    ζ*τ^(r-s-1)*(∑ v ∈ Q.chosen, (stDegree G {v} : ℝ)) ≤ (Q.edges.card : ℝ) := by
  classical
  let J (v : Fin n) (eligible : Prop) := v ∈ I ∧ eligible
  let w (v : Fin n) := ζ*τ^(r-s-1)*(stDegree G {v} : ℝ)
  have h (xs : List (Fin n)) (q : STStage n) (hn : xs.Nodup)
      (hdis : ∀ v ∈ xs, v ∉ q.chosen)
      (hq : (∑ v ∈ q.chosen,w v) ≤ (q.edges.card : ℝ)) :
      let out := xs.foldl (stStageStep r s G P τ ζ J) q
      (∑ v ∈ out.chosen,w v) ≤ (out.edges.card : ℝ) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons v vs ih =>
      simp only [List.foldl_cons]
      apply ih _ (List.nodup_cons.mp hn).2
      · intro u hu hbad
        rcases (stStep_chosen r s G P τ ζ J q v u).mp hbad with h | ⟨rfl,_⟩
        · exact hdis u (List.mem_cons_of_mem v hu) h
        · exact (List.nodup_cons.mp hn).1 hu
      · let F := stCandidateEdges s P q.blocked v
        by_cases he : J v (stAtThreshold r s G v F τ ζ)
        · have hw : w v ≤ (F.card : ℝ) := he.2.2
          have hv : v ∉ q.chosen := hdis v (by simp)
          have he' : J v (stAtThreshold r s G v (stCandidateEdges s P q.blocked v) τ ζ) := he
          simpa [stStageStep,he',F,Finset.sum_insert hv,Multiset.card_add,Nat.cast_add,add_comm] using
            add_le_add hw hq
        · have he' : ¬ J v (stAtThreshold r s G v (stCandidateEdges s P q.blocked v) τ ζ) := he
          simpa [stStageStep,he'] using hq
  dsimp only
  rw [Finset.mul_sum]
  exact h (List.finRange n) (stEmptyStage n) (List.nodup_finRange n)
    (by intro v _; simp [stEmptyStage]) (by simp [stEmptyStage])

private lemma stStages_membership (r s : ℕ) : s ∈ stStages r ↔ 1 ≤ s ∧ s < r := by
  simp only [stStages,List.mem_reverse,List.mem_range'_1]
  omega

private lemma stFrames_match {n : ℕ} (r : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : ℕ → Fin n → Prop → Prop) (s d : ℕ) (hs : 1 ≤ s) (hr : s+d+1 = r)
    (hP : P = stIteratedGraph r G τ ζ J d) :
    ∀ t, 1 ≤ t → t ≤ s →
      stGetFrame (stFrames r G τ ζ J ((List.range' 1 s).reverse) P) t =
        stSweep r t G (stIteratedGraph r G τ ζ J (r-(t+1))) τ ζ (J t) := by
  induction s generalizing d P with
  | zero => omega
  | succ s ih =>
    intro t ht hts
    have h₁ : r-(s+1+1) = d := by omega
    have h₂ : r-(d+1) = s+1 := by omega
    have hlist : (List.range' 1 (s+1)).reverse = (s+1)::(List.range' 1 s).reverse := by
      rw [List.range'_concat, List.reverse_append]
      simp only [List.reverse_singleton,List.singleton_append, Nat.one_mul, Nat.add_comm 1]
    rw [hlist]
    by_cases he : t = s+1
    · subst t
      simp [stFrames,stGetFrame,h₁,hP]
    · have hp : (stSweep r (s+1) G P τ ζ (J (s+1))).edges =
          stIteratedGraph r G τ ζ J (d+1) := by simp [stIteratedGraph,h₂,hP]
      simpa [stFrames,stGetFrame,List.lookup_cons,beq_false_of_ne he] using
        ih _ _ (by omega) (by omega) hp t ht (by omega)

private lemma stFrame_sweep {n : ℕ} (r : ℕ) (G : STGraph n) (τ ζ : ℝ)
    (J : ℕ → Fin n → Prop → Prop) (s : ℕ) (hs : 1 ≤ s) (hr : s < r) :
    stGetFrame (stFrames r G τ ζ J (stStages r) G) s =
      stSweep r s G (stIteratedGraph r G τ ζ J (r-(s+1))) τ ζ (J s) :=
  stFrames_match r G G τ ζ J (r-1) 0 (by omega) (by omega) rfl s hs (by omega)

def claim_55 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card → stUniform r G →
    ∀ (I : Finset (Fin n)) (τ ζ : ℝ), 0 < τ → 0 < ζ →
      ∀ s : Fin r, 1 ≤ s.val →
        stDegreeMeasure G (stPrune r G I τ ζ s) ≤ τ/ζ*(1+stCodegree r G τ)

theorem prove_claim_55 : claim_55 := by
  classical
  intro n r hn hr G hcard hG I τ ζ hτ hζ s hs
  let J := stDecideMode (STAlgorithmMode.prune (r := r) I)
  let P := stIteratedGraph r G τ ζ J (r-(s.val+1))
  let Q := stSweep r s G P τ ζ (J s)
  let N := (n:ℝ)*stAverageDegree G
  let delta := stCodegree r G τ
  have hN : 0 < N := by dsimp [N]; rw [stMass G hn hG]; positivity
  have hd : 0 ≤ delta := by
    have hnd := hN.le
    dsimp [delta,stCodegree,stCodegreeTerm,N] at hnd ⊢
    positivity
  have hstep : (stPrune r G I τ ζ s) = Q.chosen := by
    unfold stPrune
    simp only [show s.val ≠ 0 by omega,ite_false]
    exact congrArg STStage.chosen (stFrame_sweep r G τ ζ J s hs s.isLt)
  rw [hstep]
  have hweight := stPruneSweep_weight r s G P τ ζ I
  have hcalc : stDegreeMeasure G Q.chosen * N = ∑ v ∈ Q.chosen, (stDegree G {v} : ℝ) :=
    div_mul_cancel₀ _ hN.ne'
  change ζ*τ^(r-s.val-1)*(∑ v ∈ Q.chosen, (stDegree G {v} : ℝ)) ≤ (Q.edges.card : ℝ) at hweight
  rw [← hcalc] at hweight
  have hu := stSweep_uniform r s G P τ ζ (J s)
  have hcount : (Q.edges.card : ℝ) ≤ ∑ v : Fin n, (stDegree Q.edges {v} : ℝ) := by
    exact_mod_cast (show Q.edges.card ≤ ∑ v : Fin n, stDegree Q.edges {v} by
      rw [stUniformCount Q.edges hu]
      simpa using Nat.mul_le_mul_right Q.edges.card hs)
  have h52 := prove_claim_54 n r hn hr G hcard hG τ ζ hτ hζ
      (STAlgorithmMode.prune I) s hs (Nat.le_of_lt s.isLt) Finset.univ
  have hindex : r-s.val = (r-(s.val+1))+1 := by omega
  have hstage : stIteratedGraph r G τ ζ J (r-s.val) = Q.edges := by
    rw [hindex,stIteratedGraph]
    have he : r-(r-(s.val+1)+1) = s.val := by omega
    rw [he]
  rw [hstage] at h52
  rw [(prove_claim_35 n r hn (by omega) G hcard hG).1] at h52
  have ht : (4:ℝ)^(1-(s.val:ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      (by omega : (1:ℤ)-(s.val:ℤ) ≤ 0)
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (le_rfl : (1:ℝ) ≤ 1) (mul_le_of_le_one_left hd ht))
      (by positivity : 0 ≤ τ^(r-s.val))) hN.le
  have hUpper := hweight.trans (hcount.trans (h52.trans h₁))
  have hp := pow_pos hτ (r-s.val-1)
  have hpow : τ^(r-s.val) = τ^(r-s.val-1)*τ := by
    conv_lhs => rw [show r-s.val = (r-s.val-1)+1 by omega]
    exact pow_succ _ _
  rw [hpow] at hUpper
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hζ).mpr
  have hfinal : (stDegreeMeasure G Q.chosen*ζ)*(τ^(r-s.val-1)*N) ≤
      (τ*(1+delta))*(τ^(r-s.val-1)*N) := by
    convert hUpper using 1 <;> ring
  exact le_of_mul_le_mul_right hfinal (mul_pos hp hN)

private def stRoot {n : ℕ} (v : Fin n) (e : Finset (Fin n)) : Prop :=
  v ∈ e ∧ ∀ u ∈ e, v ≤ u

private lemma stRoot_unique {n : ℕ} {v w : Fin n} {e : Finset (Fin n)}
    (hv : stRoot v e) (hw : stRoot w e) : v = w :=
  le_antisymm (hv.2 _ hw.1) (hw.2 _ hv.1)

private noncomputable def stBudget {n : ℕ} (P : STGraph n) (U : Finset (Fin n))
    (xs : List (Fin n)) : STGraph n := by
  classical
  exact P.filter (fun e => e ⊆ U ∧ ∃ v ∈ xs, stRoot v e)

private lemma stBudget_cons {n : ℕ} (P : STGraph n) (U : Finset (Fin n))
    (v : Fin n) (vs : List (Fin n)) (hv : v ∉ vs) :
    (stBudget P U (v::vs)).card = (stBudget P U [v]).card + (stBudget P U vs).card := by
  classical
  let p (e : Finset (Fin n)) := e ⊆ U ∧ stRoot v e
  let q (e : Finset (Fin n)) := e ⊆ U ∧ ∃ w ∈ vs, stRoot w e
  have hp : stBudget P U [v] = P.filter p := by
    unfold stBudget p
    apply Multiset.filter_congr
    intro e _
    simp
  have hq : stBudget P U vs = P.filter q := rfl
  have hz : P.filter (fun e => p e ∧ q e) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    rintro e _ ⟨⟨_,hp'⟩,_,w,hw,hq'⟩
    exact hv (stRoot_unique hp' hq' ▸ hw)
  have hu : P.filter (fun e => p e ∨ q e) = stBudget P U (v::vs) := by
    unfold stBudget
    apply Multiset.filter_congr
    intro e _
    simp only [p,q,List.mem_cons,exists_eq_or_imp]
    tauto
  rw [hp,hq,←Multiset.card_add,Multiset.filter_add_filter,hz,hu,add_zero]

private lemma stCandidateInduced_le {n : ℕ} (s : ℕ) (P : STGraph n)
    (U : Finset (Fin n)) (B : Finset (Finset (Fin n))) (v : Fin n) (hv : v ∈ U) :
    (stInduced (stCandidateEdges s P B v) U).card ≤ (stBudget P U [v]).card := by
  classical
  unfold stInduced stCandidateEdges stBudget
  rw [Multiset.filter_map,Multiset.card_map,Multiset.filter_filter]
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  rintro e ⟨hsub,he,_,htail,_⟩
  refine ⟨?_,⟨v,by simp,⟨he,?_⟩⟩⟩
  · intro u hu
    by_cases h : u = v
    · exact h ▸ hv
    · exact hsub (Finset.mem_erase.mpr ⟨h,hu⟩)
  · intro u hu
    by_cases h : u = v
    · exact h ▸ le_rfl
    · exact (htail u (Finset.mem_erase.mpr ⟨h,hu⟩)).le

private lemma stFold_induced_le {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ ζ : ℝ) (J : Fin n → Prop → Prop) (U : Finset (Fin n))
    (xs : List (Fin n)) (q : STStage n) (hxs : xs.Nodup)
    (hall : (xs.foldl (stStageStep r s G P τ ζ J) q).chosen ⊆ U) :
    (stInduced (xs.foldl (stStageStep r s G P τ ζ J) q).edges U).card ≤
      (stInduced q.edges U).card+(stBudget P U xs).card := by
  classical
  induction xs generalizing q with
  | nil => simp [stBudget]
  | cons v vs ih =>
    simp only [List.foldl_cons] at hall ⊢
    let Q := stStageStep r s G P τ ζ J q v
    have h := ih Q (List.nodup_cons.mp hxs).2 hall
    apply h.trans
    rw [stBudget_cons P U v vs (List.nodup_cons.mp hxs).1,← add_assoc]
    apply Nat.add_le_add_right
    let F := stCandidateEdges s P q.blocked v
    by_cases he : J v (stAtThreshold r s G v (stCandidateEdges s P q.blocked v) τ ζ)
    · have hv : v ∈ Q.chosen := (stStep_chosen r s G P τ ζ J q v v).mpr (.inr ⟨rfl,he⟩)
      have hvU := hall ((stFold_chosen_bounds r s G P τ ζ J vs Q v).1 hv)
      have hQ : Q.edges = q.edges+F := by simp [Q,stStageStep,he,F]
      change (stInduced Q.edges U).card ≤ _
      rw [hQ,stInduced,Multiset.filter_add,Multiset.card_add]
      exact Nat.add_le_add_left (stCandidateInduced_le s P U q.blocked v hvU) _
    · have hQ : Q.edges = q.edges := by simp [Q,stStageStep,he]
      change (stInduced Q.edges U).card ≤ _
      rw [hQ]
      exact Nat.le_add_right _ _

private lemma stSweep_induced_le {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ ζ : ℝ) (J : Fin n → Prop → Prop) (U : Finset (Fin n))
    (hU : (stSweep r s G P τ ζ J).chosen ⊆ U) :
    (stInduced (stSweep r s G P τ ζ J).edges U).card ≤ (stInduced P U).card := by
  classical
  have h := stFold_induced_le r s G P τ ζ J U (List.finRange n) (stEmptyStage n)
    (List.nodup_finRange n) hU
  have hb : stBudget P U (List.finRange n) ≤ stInduced P U := by
    unfold stBudget stInduced
    exact Multiset.monotone_filter_right _ (fun _ he => he.1)
  exact (by simpa [stSweep,stEmptyStage,stInduced] using h :
    (stInduced (stSweep r s G P τ ζ J).edges U).card ≤
      (stBudget P U (List.finRange n)).card).trans (Multiset.card_le_card hb)

private lemma stSweep_prune_vertices {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (I : Finset (Fin n)) (v : Fin n)
    (hv : v ∈ (stSweep r s G P τ ζ (fun u p => u ∈ I ∧ p)).chosen) :
    v ∈ I ∧ ζ*stAverageDegree G ≤ (stDegree G {v} : ℝ) := by
  classical
  have h (xs : List (Fin n)) (q : STStage n) (hq : ∀ u ∈ q.chosen, u ∈ I ∧
      ζ*stAverageDegree G ≤ (stDegree G {u} : ℝ)) :
      ∀ u ∈ (xs.foldl (stStageStep r s G P τ ζ (fun u p => u ∈ I ∧ p)) q).chosen,
        u ∈ I ∧ ζ*stAverageDegree G ≤ (stDegree G {u} : ℝ) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons u xs ih =>
      rw [List.foldl_cons]
      apply ih
      intro w hmem
      rcases (stStep_chosen r s G P τ ζ (fun u p => u ∈ I ∧ p) q u w).mp hmem with
        hq' | ⟨rfl,hp⟩
      · exact hq w hq'
      · exact ⟨hp.1,hp.2.1⟩
  exact h (List.finRange n) (stEmptyStage n) (by simp [stEmptyStage]) v hv

private lemma stSweep_blocked_degree {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (v : Fin n) (hv : {v} ∈ (stSweep r s G P τ ζ J).blocked) :
    τ^(r-s)*(stDegree G {v} : ℝ) < (stDegree (stSweep r s G P τ ζ J).edges {v} : ℝ) := by
  classical
  have h (xs : List (Fin n)) (q : STStage n) (hq : ∀ u : Fin n, {u} ∈ q.blocked →
      τ^(r-s)*(stDegree G {u} : ℝ) < (stDegree q.edges {u} : ℝ)) :
      ∀ u : Fin n, {u} ∈ (xs.foldl (stStageStep r s G P τ ζ J) q).blocked →
        τ^(r-s)*(stDegree G {u} : ℝ) < (stDegree (xs.foldl (stStageStep r s G P τ ζ J) q).edges {u} : ℝ) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons u xs ih =>
      rw [List.foldl_cons]
      apply ih
      intro w hmem
      by_cases he : J u (stAtThreshold r s G u (stCandidateEdges s P q.blocked u) τ ζ)
      · simp only [stStageStep,he,ite_true] at hmem ⊢
        rcases Finset.mem_union.mp hmem with old | new
        · rw [stDegree_add,Nat.cast_add]
          exact (hq _ old).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
        · unfold stNewBlocked at new
          rcases (Finset.mem_filter.mp new).2.2 with ⟨z,hsame,hd⟩ | ⟨hz,_⟩
          · simpa only [Finset.singleton_inj.mp hsame] using hd
          · simp at hz
      · simp only [stStageStep,he,ite_false] at hmem ⊢
        exact hq _ hmem
  exact h (List.finRange n) (stEmptyStage n) (by simp [stEmptyStage]) v hv

private lemma stPruneFrame_vertices {n : ℕ} (r : ℕ) (G : STGraph n) (τ ζ : ℝ)
    (I : Finset (Fin n)) (j : Fin r) (v : Fin n) (hv : v ∈ stPrune r G I τ ζ j) :
    v ∈ I ∧ ζ*stAverageDegree G ≤ (stDegree G {v} : ℝ) := by
  unfold stPrune at hv
  split at hv
  · exact ⟨(Finset.mem_inter.mp hv).1,(Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2.2⟩
  · rename_i hj
    rw [stFrame_sweep r G τ ζ _ j (by omega) j.isLt] at hv
    exact stSweep_prune_vertices _ _ _ _ _ _ _ _ hv

private lemma stPruneIterated_induced {n r : ℕ} (G : STGraph n) (τ ζ : ℝ)
    (I U : Finset (Fin n)) (hU : ∀ j, stPrune r G I τ ζ j ⊆ U)
    (d : ℕ) (hd : d < r) :
    (stInduced (stIteratedGraph r G τ ζ (stDecideMode (STAlgorithmMode.prune (r := r) I)) d) U).card ≤
      (stInduced G U).card := by
  induction d with
  | zero => simp [stIteratedGraph]
  | succ d ih =>
    rw [stIteratedGraph]
    apply le_trans (stSweep_induced_le r (r-(d+1)) G _ τ ζ _ U _) (ih (by omega))
    let s : Fin r := ⟨r-(d+1),by omega⟩
    have h := hU s
    have hs : 1 ≤ s.val := by dsimp [s]; omega
    unfold stPrune at h
    simp only [show s.val ≠ 0 by omega,ite_false] at h
    rw [stFrame_sweep r G τ ζ _ s hs s.isLt] at h
    have hd' : r-(s.val+1)=d := by dsimp [s]; omega
    rw [hd'] at h
    exact h

private lemma stSingletonDegree {n : ℕ} (P : STGraph n) (hP : stUniform 1 P)
    (S : Finset (Fin n)) : ∑ v ∈ S, stDegree P {v} = (stInduced P S).card := by
  rw [stDoubleCount]
  induction P using Multiset.induction_on with
  | empty => simp [stInduced]
  | cons e P ih =>
    obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp (hP e (by simp))
    have hh := ih (fun f hf => hP f (by simp [hf]))
    by_cases hv : v ∈ S
    · simp [stInduced,Finset.singleton_inter_of_mem hv,hv,hh,Nat.add_comm]
    · simp [stInduced,Finset.singleton_inter_of_notMem hv,hv,hh]

private lemma stDegreeMeasure_biUnion {n r : ℕ} (G : STGraph n) (N : ℝ)
    (hN : 0 < N) (h : N = n*stAverageDegree G) (T : Fin r → Finset (Fin n)) :
    stDegreeMeasure G (Finset.univ.biUnion T) ≤ ∑ j, stDegreeMeasure G (T j) := by
  classical
  let f (S : Finset (Fin n)) := ∑ v ∈ S, (stDegree G {v} : ℝ)
  have ff : ∀ S U, f (S ∪ U) ≤ f S+f U := by
    intro S U
    have h0 : 0 ≤ f (S∩U) := Finset.sum_nonneg (by intro v hv; positivity)
    have he : f (S∪U)+f (S∩U) = f S+f U := Finset.sum_union_inter
    linarith only [he,h0]
  have hs : f (Finset.univ.biUnion T) ≤ ∑ j, f (T j) := by
    rw [← Finset.sup_eq_biUnion]
    exact Finset.apply_sup_le_sum (f := f) (by simp [f]) (fun {S U} => ff S U) Finset.univ
  unfold stDegreeMeasure
  rw [←h]
  simp only [div_eq_mul_inv,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hs (by positivity)

def claim_56 : Prop :=
  ∀ (n r : ℕ), 0 < n → ∀ hr : 2 ≤ r, ∀ G : STGraph n, 0 < G.card → stUniform r G →
    ∀ (I : Finset (Fin n)) (τ ζ : ℝ), 0 < τ → 0 < ζ →
      letI : NeZero r := ⟨by omega⟩
      let T₀ := stPrune r G I τ ζ (0 : Fin r)
      ∀ b : ℝ,
        ((stInduced G I).card ≤ b*n → b ≤ 2*τ^r*stAverageDegree G/ζ →
          stDegreeMeasure G T₀ ≤ 2*τ/ζ) ∧
        (stDag G I b → b ≤ ζ*τ^(r-1)*stAverageDegree G/r →
          stDegreeMeasure G T₀ ≤ τ/ζ*(1+stCodegree r G τ))

theorem prove_claim_56 : claim_56 := by
  classical
  intro n r hn hr G hcard hG I τ ζ hτ hζ
  dsimp only
  intro b
  letI : NeZero r := ⟨by omega⟩
  let z : Fin r := 0
  let J := stDecideMode (STAlgorithmMode.prune (r := r) I)
  let P := stSweep r 1 G (stIteratedGraph r G τ ζ J (r-2)) τ ζ (J 1)
  let T := stPrune r G I τ ζ
  let U := Finset.univ.biUnion T
  let N := (n:ℝ)*stAverageDegree G
  have hN : 0 < N := by dsimp [N]; rw [stMass G hn hG]; positivity
  have hd : 0 < stAverageDegree G := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have Hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
  have hT (j : Fin r) : T j ⊆ U :=
    fun v hv => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hv⟩
  have hU : U ⊆ I := by
    intro v hv
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
    exact (stPruneFrame_vertices r G τ ζ I j v hj).1
  have hUdegree (v : Fin n) (hv : v ∈ U) : ζ*stAverageDegree G ≤ (stDegree G {v} : ℝ) := by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hv
    exact (stPruneFrame_vertices r G τ ζ I j v hj).2
  have hframe : stGetFrame (stFrames r G τ ζ J (stStages r) G) 1 = P :=
    stFrame_sweep r G τ ζ J 1 (by omega) (by omega)
  have hP : stIteratedGraph r G τ ζ J (r-1) = P.edges := by
    have he : r-1 = (r-2)+1 := by omega
    rw [he,stIteratedGraph,show r-(r-2+1) = 1 by omega]
  have hb (v : Fin n) (hv : v ∈ T z) : τ^(r-1)*(stDegree G {v} : ℝ) ≤ (stDegree P.edges {v} : ℝ) := by
    change v ∈ I ∩ stGammaLow G ζ (stGetFrame (stFrames r G τ ζ J (stStages r) G) 1) at hv
    rw [hframe] at hv
    have hv' := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2.1
    exact (stSweep_blocked_degree r 1 G (stIteratedGraph r G τ ζ J (r-2)) τ ζ (J 1) v hv').le
  have hvertices := Finset.sum_le_sum (fun v hv => hb v hv)
  rw [← Finset.mul_sum] at hvertices
  have hmass : stDegreeMeasure G (T z)*N = ∑ v ∈ T z, (stDegree G {v} : ℝ) :=
    div_mul_cancel₀ _ hN.ne'
  rw [← hmass] at hvertices
  have hPone : stUniform 1 P.edges := stSweep_uniform r 1 G _ τ ζ (J 1)
  have hsum : (∑ v ∈ T z, (stDegree P.edges {v} : ℝ)) =
      ((stInduced P.edges (T z)).card : ℝ) := by exact_mod_cast stSingletonDegree P.edges hPone (T z)
  rw [hsum] at hvertices
  have hmono {W X : Finset (Fin n)} (hWX : W ⊆ X) (E : STGraph n) :
      (stInduced E W).card ≤ (stInduced E X).card := by
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ (fun _ he => he.trans hWX))
  have hproj : (stInduced P.edges U).card ≤ (stInduced G U).card := by
    rw [←hP]
    exact stPruneIterated_induced G τ ζ I U hT (r-1) (by omega)
  have hbound : τ^(r-1)*(stDegreeMeasure G (T z)*N) ≤ ((stInduced G U).card : ℝ) :=
    hvertices.trans (Nat.cast_le.mpr ((hmono (hT z) P.edges).trans hproj))
  have hp : 0 < τ^(r-1) := pow_pos hτ _
  constructor
  · intro hI hsmall
    have hE : ((stInduced G U).card : ℝ) ≤ (2*τ^r*stAverageDegree G/ζ)*n :=
      (Nat.cast_le.mpr (hmono hU G)).trans (hI.trans (mul_le_mul_of_nonneg_right hsmall hnR.le))
    have he : (2*τ^r*stAverageDegree G/ζ)*n = (2*τ/ζ)*(τ^(r-1)*N) := by
      have hpow : τ^r = τ^(r-1)*τ := by
        conv_lhs => rw [show r = (r-1)+1 by omega, pow_succ]
      rw [hpow]
      dsimp [N]
      ring
    rw [he] at hE
    exact le_of_mul_le_mul_right (by simpa [mul_assoc,mul_left_comm,mul_comm] using hbound.trans hE) (mul_pos hp hN)
  · intro hdag hb'
    have hcardU : (U.card : ℝ)*(ζ*stAverageDegree G) ≤ ∑ v ∈ U, (stDegree G {v} : ℝ) := by
      simpa using Finset.sum_le_sum (fun v hv => hUdegree v hv)
    have hB : (stInduced G U).card ≤
        (ζ*τ^(r-1)*stAverageDegree G/r)*(U.card : ℝ) :=
      (hdag U hU).trans (mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg _))
    have hcoeff : 0 ≤ τ^(r-1)/(r:ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcardU hcoeff
    have he : stDegreeMeasure G U * N = ∑ v ∈ U, (stDegree G {v} : ℝ) :=
      div_mul_cancel₀ _ hN.ne'
    rw [←he] at hmul
    have hsub : τ^(r-1)*(stDegreeMeasure G (T z)*N) ≤
        τ^(r-1)/(r:ℝ)*(stDegreeMeasure G U*N) := by
      apply hbound.trans
      apply hB.trans_eq _ |>.trans hmul
      ring
    have hfrac : stDegreeMeasure G (T z) ≤ stDegreeMeasure G U/r := by
      apply le_of_mul_le_mul_right _ (mul_pos hp hN)
      convert hsub using 1 <;> ring
    have hrf := (le_div_iff₀ Hr).mp hfrac
    rw [mul_comm] at hrf
    have hj := stDegreeMeasure_biUnion G N hN rfl T
    let bound := τ/ζ*(1+stCodegree r G τ)
    have hrest : ∑ j ∈ (Finset.univ : Finset (Fin r)).erase z, stDegreeMeasure G (T j) ≤
        ((r:ℝ)-1)*bound := by
      have hlocal : ∀ j ∈ (Finset.univ : Finset (Fin r)).erase z, stDegreeMeasure G (T j) ≤ bound := by
        intro j hj
        have hj₀ := (Finset.mem_erase.mp hj).1
        have hpos : 1 ≤ j.val := by
          by_contra! he'
          apply hj₀
          apply Fin.ext
          change j.val = 0
          omega
        exact prove_claim_55 n r hn hr G hcard hG I τ ζ hτ hζ j hpos
      have hs := Finset.sum_le_sum hlocal
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ z),
        Finset.card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at hs
      exact hs
    have hadd : (∑ j, stDegreeMeasure G (T j)) =
      stDegreeMeasure G (T z) +
        ∑ j ∈ (Finset.univ : Finset (Fin r)).erase z, stDegreeMeasure G (T j) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
    have h4 := hrf.trans hj
    rw [hadd] at h4
    have heq : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
    change stDegreeMeasure G (T z) ≤ bound
    apply le_of_mul_le_mul_right _ heq
    linarith only [hrest,h4]

private lemma stDegree_linear_le_one {n : ℕ} (G : STGraph n) (hG : stSimple G)
    (S : Finset (Fin n)) (hS : 2 ≤ S.card) : stDegree G S ≤ 1 := by
  classical
  have hnodup : (G.filter (fun e => S ⊆ e)).Nodup := hG.1.filter _
  let W := (G.filter (fun e => S ⊆ e)).toFinset
  have hc : W.card = stDegree G S := by
    exact Multiset.toFinset_card_of_nodup hnodup
  by_contra! he
  obtain ⟨e,f,heW,hfW,hn⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < W.card)
  rw [Multiset.mem_toFinset,Multiset.mem_filter] at heW hfW
  have hs := Finset.card_le_card (Finset.subset_inter heW.2 hfW.2)
  have hh := hG.2 e heW.1 f hfW.1 hn
  omega

private lemma stMaximum_linear_le_one {n : ℕ} (G : STGraph n) (hG : stSimple G)
    (v : Fin n) (j : ℕ) (hj : 2 ≤ j) : stMaximumDegree G v j ≤ 1 := by
  classical
  unfold stMaximumDegree
  apply Finset.sup_le
  intro S h
  exact stDegree_linear_le_one G hG S (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2]; exact hj)

private lemma stMaximum_of_nonisolated {n r : ℕ} (G : STGraph n) (hG : stUniform r G)
    (v : Fin n) (j : ℕ) (hpos : 0 < j) (hle : j ≤ r) (h : 0 < stDegree G {v}) :
    1 ≤ stMaximumDegree G v j := by
  classical
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp h
  have hE := Multiset.mem_filter.mp he
  have hv := Finset.singleton_subset_iff.mp hE.2
  have hr := hG e hE.1
  have hcard : j-1 ≤ (e.erase v).card := by rw [Finset.card_erase_of_mem hv,hr]; omega
  obtain ⟨S,hSe,hSc⟩ := Finset.exists_subset_card_eq hcard
  have hSr : (insert v S).card = j := by
    rw [Finset.card_insert_of_notMem (fun hh => Finset.notMem_erase v e (hSe hh)),hSc]
    omega
  have hS : insert v S ∈ ((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun S => v ∈ S) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hSr⟩,Finset.mem_insert_self _ _⟩
  have hE' : e ∈ G.filter (fun f => insert v S ⊆ f) :=
    Multiset.mem_filter.mpr ⟨hE.1,Finset.insert_subset_iff.mpr ⟨hv,hSe.trans (Finset.erase_subset _ _)⟩⟩
  have hc : 1 ≤ stDegree G (insert v S) := (Multiset.card_pos_iff_exists_mem.mpr ⟨e,hE'⟩ : 0 < _)
  exact hc.trans (Finset.le_sup hS)

def claim_32 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card →
    stUniform r G → stSimple G → ∀ τ : ℝ, 0 < τ →
      ∀ j : ℕ, 2 ≤ j → j ≤ r →
        stCodegreeTerm G τ j ≤ τ ^ ((1:ℤ)-(j:ℤ))/stAverageDegree G

theorem prove_claim_32 : claim_32 := by
  intro n r hn hr G hcard hG hsimple τ hτ j hj hjr
  have hN : 0 < (n : ℝ)*stAverageDegree G := by
    rw [stMass G hn hG]
    positivity
  have hd := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  have hnat : ∑ v : Fin n, (stMaximumDegree G v j : ℝ) ≤ n := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (f := fun v => (stMaximumDegree G v j : ℝ))
      (g := fun _ => 1) (fun v _ => Nat.cast_le.mpr (stMaximum_linear_le_one G hsimple v j hj))
    simpa using h
  have hpow : τ ^ ((1:ℤ)-(j:ℤ)) = (τ^(j-1))⁻¹ := by
    have he : (1:ℤ)-(j:ℤ) = -((j-1:ℕ):ℤ) := by omega
    rw [he, zpow_neg, zpow_natCast]
  rw [stCodegreeTerm,hpow]
  apply (div_le_iff₀ (mul_pos (pow_pos hτ _) hN)).mpr
  apply hnat.trans_eq
  field_simp

def claim_30 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card →
    stUniform r G → (∀ v : Fin n, 0 < stDegree G {v}) →
    ∀ τ : ℝ, 0 < τ → ∀ j : ℕ, 2 ≤ j → j ≤ r →
      τ ^ ((1:ℤ)-(j:ℤ))/stAverageDegree G ≤ stCodegreeTerm G τ j

theorem prove_claim_30 : claim_30 := by
  intro n r hn hr G hcard hG hnon τ hτ j hj hjr
  have hN : 0 < (n : ℝ)*stAverageDegree G := by
    rw [stMass G hn hG]
    positivity
  have hd := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  have hnat : (n : ℝ) ≤ ∑ v : Fin n, (stMaximumDegree G v j : ℝ) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (f := fun _ => 1)
      (g := fun v => (stMaximumDegree G v j : ℝ))
      (fun v _ => Nat.cast_le.mpr (stMaximum_of_nonisolated G hG v j (by omega) hjr (hnon v)))
    simpa using h
  have hpow : τ ^ ((1:ℤ)-(j:ℤ)) = (τ^(j-1))⁻¹ := by
    have he : (1:ℤ)-(j:ℤ) = -((j-1:ℕ):ℤ) := by omega
    rw [he,zpow_neg,zpow_natCast]
  rw [stCodegreeTerm,hpow]
  apply (le_div_iff₀ (mul_pos (pow_pos hτ _) hN)).mpr
  have he : (τ^(j-1))⁻¹ / stAverageDegree G * (τ^(j-1)*(n*stAverageDegree G)) = n := by
    field_simp
  rwa [he]

private lemma stUniformTwo_simple {n : ℕ} (G : STGraph n) (hG : stUniform 2 G)
    (hn : G.Nodup) : stSimple G := by
  refine ⟨hn,fun e he f hf hne => ?_⟩
  have h1 := hG e he
  have h2 := hG f hf
  have hsub : e ∩ f ⊆ e := Finset.inter_subset_left
  have hne' : e∩f ≠ e := by
    intro h
    apply hne
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    rw [← h]
    exact Finset.inter_subset_right
  have hlt := Finset.card_lt_card (lt_of_le_of_ne hsub hne')
  omega

def claim_29 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : STGraph n, 0 < G.card →
    stUniform 2 G → G.Nodup → ∀ τ : ℝ, 0 < τ →
      (∀ v, stMaximumDegree G v 2 = 0 ∨ stMaximumDegree G v 2 = 1) ∧
      stCodegree 2 G τ = stCodegreeTerm G τ 2 ∧ stCodegree 2 G τ ≤ 1/(τ*stAverageDegree G)

theorem prove_claim_29 : claim_29 := by
  intro n hn G hcard hG hN τ hτ
  have hsimple := stUniformTwo_simple G hG hN
  have h₂ : stCodegree 2 G τ = stCodegreeTerm G τ 2 := by
    norm_num [stCodegree,stTriangular]
  refine ⟨fun v => ?_,h₂,?_⟩
  · have h := stMaximum_linear_le_one G hsimple v 2 le_rfl
    omega
  · rw [h₂]
    have h := prove_claim_32 n 2 hn (by decide) G hcard hG hsimple τ hτ 2 le_rfl le_rfl
    norm_num at h
    simpa [one_div,mul_inv_rev,mul_comm,div_eq_mul_inv] using h

def claim_28 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card → stUniform r G →
    (∃ a : ℕ → ℝ, (∀ j < r-1, 0 < a j) ∧
      ∀ τ : ℝ, 0 < τ → stCodegree r G τ =
        ∑ j ∈ Finset.range (r-1), a j*(1/τ)^(j+1)) ∧
    StrictAntiOn (stCodegree r G) (Set.Ioi 0) ∧
    ∀ A : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ τ : ℝ, 0 < τ → τ < ε → A < stCodegree r G τ

theorem prove_claim_28 : claim_28 := by
  classical
  intro n r hn hr G hGe hG
  let N := (n:ℝ)*stAverageDegree G
  have hN : 0 < N := by
    dsimp [N]
    rw [stMass G hn hG]
    positivity
  obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hGe
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < e.card from (hG e he) ▸ by omega)
  have hnon : 0 < stDegree G {v} := Multiset.card_pos_iff_exists_mem.mpr
    ⟨e, Multiset.mem_filter.mpr ⟨he, Finset.singleton_subset_iff.mpr hv⟩⟩
  let a (j : ℕ) : ℝ := (2:ℝ)^(stTriangular r-1)*((2:ℝ)^(-stTriangular (j+1))*
    ((∑ u : Fin n, (stMaximumDegree G u (j+2) : ℝ))/N))
  have ha (j : ℕ) (hj : j < r-1) : 0 < a j := by
    have hmax := stMaximum_of_nonisolated G hG v (j+2) (by omega) (by omega) hnon
    have h1 : 1 ≤ (stMaximumDegree G v (j+2) : ℝ) := by exact_mod_cast hmax
    have hsum : 0 < ∑ u : Fin n, (stMaximumDegree G u (j+2) : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h1)
        (Finset.single_le_sum (f := fun u => (stMaximumDegree G u (j+2) : ℝ))
          (fun u _ => by positivity) (Finset.mem_univ v))
    dsimp [a]
    positivity
  have hformula (τ : ℝ) (hτ : 0 < τ) :
      stCodegree r G τ = ∑ j ∈ Finset.range (r-1), a j*(1/τ)^(j+1) := by
    rw [stCodegree, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold stCodegreeTerm
    rw [one_div_pow, show j+2-1 = j+1 by omega]
    change (2:ℝ)^(stTriangular r-1)*((2:ℝ)^(-stTriangular (j+1))*
      ((∑ u : Fin n, (stMaximumDegree G u (j+2) : ℝ))/(τ^(j+1)*N))) = _
    dsimp [a]
    field_simp
  refine ⟨⟨a, ha, hformula⟩, ?_, ?_⟩
  · intro p hp q hq hpq
    change 0 < p at hp
    change 0 < q at hq
    rw [hformula p hp, hformula q hq]
    have ha' (j : ℕ) (hj : j ∈ Finset.range (r-1)) :
        a j*(1/q)^(j+1) < a j*(1/p)^(j+1) := by
      apply mul_lt_mul_of_pos_left _ (ha j (Finset.mem_range.mp hj))
      exact pow_lt_pow_left₀ (one_div_lt_one_div_of_lt hp hpq) (by positivity) (by omega)
    exact Finset.sum_lt_sum (fun j hj => (ha' j hj).le)
      ⟨0, Finset.mem_range.mpr (by omega), ha' 0 (Finset.mem_range.mpr (by omega))⟩
  · intro A
    have h0 : 0 < a 0 := ha 0 (by omega)
    let ε := a 0/(|A|+1)
    refine ⟨ε, by dsimp [ε]; positivity, ?_⟩
    intro τ hτ hlt
    rw [hformula τ hτ]
    have hlt' : τ*(|A|+1) < a 0 := (lt_div_iff₀ (by positivity)).mp hlt
    have hmain : A < a 0*(1/τ)^1 := by
      rw [pow_one, mul_one_div]
      apply (lt_div_iff₀ hτ).mpr
      have hA := le_abs_self A
      nlinarith [mul_le_mul_of_nonneg_left hA hτ.le]
    exact hmain.trans_le
      (Finset.single_le_sum (f := fun j => a j*(1/τ)^(j+1))
        (fun j hj => mul_nonneg (ha j (Finset.mem_range.mp hj)).le (by positivity))
        (show 0 ∈ Finset.range (r-1) from Finset.mem_range.mpr (by omega)))

def claim_58 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card → stUniform r G →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ τ : ℝ, T ≤ τ → stCodegree r G τ < ε

theorem prove_claim_58 : claim_58 := by
  intro n r hn hr G he hG ε hε
  obtain ⟨⟨a, ha, hf⟩, _, _⟩ := prove_claim_28 n r hn hr G he hG
  let S := ∑ j ∈ Finset.range (r-1), a j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j hj => (ha j (Finset.mem_range.mp hj)).le
  let T := 1+S/ε
  have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (div_nonneg hS hε.le)
  refine ⟨T, zero_lt_one.trans_le hT, ?_⟩
  intro τ ht
  have hτ : 0 < τ := zero_lt_one.trans_le (hT.trans ht)
  have hle : 1/τ ≤ 1 := (div_le_iff₀ hτ).mpr (by simpa using hT.trans ht)
  rw [hf τ hτ]
  have hb : (∑ j ∈ Finset.range (r-1), a j*(1/τ)^(j+1)) ≤ S/τ := by
    rw [show S/τ = S*τ⁻¹ from div_eq_mul_inv _ _, show S = ∑ j ∈ Finset.range (r-1), a j from rfl,
      Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    have hp : (1/τ)^(j+1) ≤ (1:ℝ)/τ := by
      rw [pow_succ]
      simpa using (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hle) (by positivity : 0 ≤ (1:ℝ)/τ))
    simpa [one_div] using mul_le_mul_of_nonneg_left hp (ha j (Finset.mem_range.mp hj)).le
  have hbound : S/τ < ε := by
    have hh : S/ε < τ := (lt_add_of_pos_left _ zero_lt_one).trans_le ht
    have hmul := (div_lt_iff₀ hε).mp hh
    exact (div_lt_iff₀ hτ).mpr (by simpa [mul_comm] using hmul)
  exact hb.trans_lt hbound

private lemma stMaximum_isolated_zero {n : ℕ} (G : STGraph n) (v : Fin n) (j : ℕ)
    (hv : stDegree G {v} = 0) : stMaximumDegree G v j = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro σ hσ
  rw [← hv]
  have hmem : {v} ⊆ σ := Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hσ).2
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  exact fun e he => hmem.trans he

def claim_33 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, stSimple G → stUniform r G →
    0 < G.card → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ j : ℕ, 2 ≤ j → j ≤ r →
      stCodegreeTerm G τ j ≤ stCodegreeTerm G τ r

theorem prove_claim_33 : claim_33 := by
  intro n r hn hr G hS hG he τ hτ hτ₁ j hj hjr
  let N := (n:ℝ)*stAverageDegree G
  have hN : 0 < N := by dsimp [N]; rw [stMass G hn hG]; positivity
  have heq (u : Fin n) : stMaximumDegree G u j = stMaximumDegree G u r := by
    by_cases h : 0 < stDegree G {u}
    · have hjl := stMaximum_linear_le_one G hS u j hj
      have hrl := stMaximum_linear_le_one G hS u r hr
      have hja := stMaximum_of_nonisolated G hG u j (by omega) hjr h
      have hra := stMaximum_of_nonisolated G hG u r (by omega) le_rfl h
      omega
    · have hz : stDegree G {u} = 0 := by omega
      rw [stMaximum_isolated_zero G u j hz, stMaximum_isolated_zero G u r hz]
  unfold stCodegreeTerm
  simp only [heq]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hτ.le hτ₁ (Nat.sub_le_sub_right hjr 1)) hN.le

def claim_31 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card → stUniform r G →
    (∀ v : Fin n, 0 < stDegree G {v}) → ∀ τ : ℝ, 0 < τ → stCodegree r G τ ≤ 1 →
      (stAverageDegree G)^(-1/((r:ℝ)-1)) ≤ τ

theorem prove_claim_31 : claim_31 := by
  intro n r hn hr G hG hU hnz τ hτ hδ
  let d := stAverageDegree G
  have hN : 0 < (n:ℝ)*d := by dsimp [d]; rw [stMass G hn hU]; positivity
  have hd : 0 < d := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  have hterm (j : ℕ) : 0 ≤ stCodegreeTerm G τ j := by unfold stCodegreeTerm; positivity
  have hR : stCodegreeTerm G τ r ≤ stCodegree r G τ := by
    have hindex : r-2 ∈ Finset.range (r-1) := Finset.mem_range.mpr (by omega)
    have hsum := Finset.single_le_sum (f := fun j =>
      (2:ℝ)^(-stTriangular (j+1))*stCodegreeTerm G τ (j+2))
      (fun j _ => mul_nonneg (by positivity) (hterm (j+2))) hindex
    unfold stCodegree
    have hcoeff : (2:ℝ)^(stTriangular r-1)*(2:ℝ)^(-stTriangular (r-2+1)) ≥ 1 := by
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      have htri := stTriangular_succ (r-1)
      rw [show r-1+1 = r by omega] at htri
      have hs : 0 ≤ ((r-1:ℕ):ℤ)-1 := by omega
      rw [htri, show r-2+1 = r-1 by omega]
      have he : stTriangular (r-1)+((r-1:ℕ):ℤ)-1+-stTriangular (r-1) = ((r-1:ℕ):ℤ)-1 := by ring
      rw [he]
      simpa using zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
    have hsum' := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2:ℝ)^(stTriangular r-1))
    rw [← mul_assoc, show r-2+2 = r by omega] at hsum'
    exact (le_mul_of_one_le_left (hterm r) hcoeff).trans hsum'
  have hb := (prove_claim_30 n r hn hr G hG hU hnz τ hτ r hr le_rfl).trans
    (hR.trans hδ)
  change τ^((1:ℤ)-(r:ℤ))/d ≤ 1 at hb
  rw [show (1:ℤ)-(r:ℤ) = -((r-1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast] at hb
  have hp : 0 < τ^(r-1) := pow_pos hτ _
  have hbd : 1/d ≤ τ^(r-1) := by
    have h := (div_le_iff₀ hd).mp hb
    have h₁ : (1:ℝ) ≤ d*τ^(r-1) := by
      simpa [one_div] using (div_le_iff₀ hp).mp (by simpa [one_div] using h : 1/τ^(r-1) ≤ d)
    exact (div_le_iff₀ hd).mpr (by simpa [mul_comm] using h₁)
  have hcast : ((r-1 : ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr' : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show (1:ℕ) < r by omega))
  have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 1/d) hbd (by positivity : 0 ≤ 1/((r:ℝ)-1))
  rw [one_div, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, hcast,
    show ((r:ℝ)-1)*(1/((r:ℝ)-1)) = 1 by rw [one_div, mul_inv_cancel₀ hr'.ne'],
    Real.rpow_one] at h
  simpa [d, neg_div] using h

def stSidon (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a+b = c+d → ({a,b} : Finset ℕ) = {c,d}

def claim_21 : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → stSidon S →
    S.card ≤ ⌈Real.sqrt (2*(n:ℝ))⌉₊

private lemma stSidon_diffInj (S : Finset ℕ) (hs : stSidon S)
    (a b c d : ℕ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : b < a) (hcd : d < c) (h : a-b = c-d) : (a,b) = (c,d) := by
  have hpair := hs a ha d hd c hc b hb (by omega)
  have hm : a ∈ ({c,b} : Finset ℕ) := hpair ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with rfl | hm
  · congr 1
    omega
  · have he := Finset.mem_singleton.mp hm
    omega

theorem prove_claim_21 : claim_21 := by
  classical
  intro n S hN hS
  let P := (S ×ˢ S).filter (fun p => p.2 < p.1)
  let Q := (S ×ˢ S).filter (fun p => p.1 < p.2)
  let D := (S ×ˢ S).filter (fun p => p.1 = p.2)
  have hpq : P.card = Q.card := by
    have he : P.image Prod.swap = Q := by
      ext ⟨i,j⟩
      simp [P, Q, Finset.mem_image, and_left_comm, and_assoc]
      tauto
    rw [←he,Finset.card_image_of_injective _ Prod.swap_injective]
  have hd : D.card = S.card := by
    have he : S.image (fun u => (u,u)) = D := by
      ext ⟨i,j⟩
      simp [D,Finset.mem_image]
      aesop
    rw [←he,Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have hparts : P.card + Q.card + D.card = S.card*S.card := by
    rw [← Finset.card_product]
    have hPQ : Disjoint P Q := Finset.disjoint_left.mpr (by
      intro x hp hq
      exact not_lt_of_gt (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
    have hD : Disjoint (P ∪ Q) D := Finset.disjoint_left.mpr (by
      intro x hx hd'
      have h := (Finset.mem_filter.mp hd').2
      rcases Finset.mem_union.mp hx with hp|hq
      · have h₁ := (Finset.mem_filter.mp hp).2
        omega
      · have h₁ := (Finset.mem_filter.mp hq).2
        omega)
    rw [← Finset.card_union_of_disjoint hPQ,←Finset.card_union_of_disjoint hD]
    congr 1
    ext x
    simp only [P, Q, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · tauto
    · intro hx
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inl ⟨hx, h⟩)
  have hPN : P.card ≤ n-1 := by
    have hi : Set.InjOn (fun p : ℕ×ℕ => p.1-p.2) (P : Set (ℕ×ℕ)) := by
      rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
      obtain ⟨hab,ba⟩ := Finset.mem_filter.mp ha
      obtain ⟨hcd,dc⟩ := Finset.mem_filter.mp hc
      exact stSidon_diffInj S hS a b c d (Finset.mem_product.mp hab).1
        (Finset.mem_product.mp hab).2 (Finset.mem_product.mp hcd).1 (Finset.mem_product.mp hcd).2 ba dc h
    have hrange : P.image (fun p => p.1-p.2) ⊆ Finset.Icc 1 (n-1) := by
      intro y hy
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hij
      have hi := Finset.mem_Icc.mp (hN (Finset.mem_product.mp hp).1)
      have hj := Finset.mem_Icc.mp (hN (Finset.mem_product.mp hp).2)
      apply Finset.mem_Icc.mpr
      omega
    have hc := Finset.card_le_card hrange
    rw [Finset.card_image_of_injOn hi,Nat.card_Icc] at hc
    omega
  by_contra! hfail
  let k := S.card
  have hk : Real.sqrt (2*(n:ℝ)) ≤ (k:ℝ)-1 := by
    have h := Nat.le_ceil (Real.sqrt (2*(n:ℝ)))
    have h' : (⌈Real.sqrt (2*(n:ℝ))⌉₊ : ℝ)+1 ≤ (k:ℝ) := by
      exact_mod_cast (show ⌈Real.sqrt (2*(n:ℝ))⌉₊ + 1 ≤ k from hfail)
    linarith
  have hkpos : 0 < (k:ℝ) := by
    have h : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hfail
    exact_mod_cast h
  have hr : (k:ℝ)*k ≤ 2*(n:ℝ)+(k:ℝ) := by
    have h : k*k = 2*P.card+k := by rw [← hparts,← hpq,hd]; ring
    have hPN' := hPN.trans (Nat.sub_le _ _)
    exact_mod_cast (h.trans_le (by omega : 2*P.card+k ≤ 2*n+k))
  have hn₀ : 0 ≤ 2*(n:ℝ) := by positivity
  have hsqs := Real.sq_sqrt hn₀
  have hns : n ≠ 0 := by
    intro h
    subst n
    have he : S = ∅ := Finset.subset_empty.mp (by simpa using hN)
    simp [he] at hfail
  have hroot : 0 < Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos_of_pos (by positivity)
  have hx := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ (k:ℝ)-1+Real.sqrt (2*(n:ℝ)) by linarith)
  nlinarith only [hx,hsqs,hr,hk,hroot]

private def stLinear {n : ℕ} (P : STGraph n) : Prop :=
  ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1

private def stOrigin {n : ℕ} (P : STGraph n) (v : Fin n) (f : Finset (Fin n)) : Prop :=
  v ∉ f ∧ (∀ u ∈ f, v < u) ∧ insert v f ∈ P

private structure STVisited {n : ℕ} (P : STGraph n) (seen : List (Fin n))
    (q : STStage n) : Prop where
  origin : ∀ f ∈ q.edges, ∃ v ∈ seen, stOrigin P v f
  blocked : ∀ σ ∈ q.blocked, σ.Nonempty ∧ ∃ f ∈ q.edges, σ ⊆ f

private lemma stOrigin_root {n : ℕ} {P : STGraph n} {v : Fin n} {f : Finset (Fin n)}
    (h : stOrigin P v f) : stRoot v (insert v f) := by
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hm
  · exact le_rfl
  · exact (h.2.1 u hm).le

private lemma stCandidate_origin {n : ℕ} {s : ℕ} {P : STGraph n}
    {B : Finset (Finset (Fin n))} {v : Fin n} {f : Finset (Fin n)}
    (h : f ∈ stCandidateEdges s P B v) : stOrigin P v f := by
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨hm, hv, _, htail, _⟩ := Multiset.mem_filter.mp he
  exact ⟨Finset.notMem_erase _ _, htail, by rwa [Finset.insert_erase hv]⟩

private lemma stDegree_exists {n : ℕ} {P : STGraph n} {σ : Finset (Fin n)}
    (h : 0 < stDegree P σ) : ∃ f ∈ P, σ ⊆ f := by
  change 0 < (P.filter (fun f => σ ⊆ f)).card at h
  obtain ⟨f, hf⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨f, Multiset.mem_filter.mp hf⟩

private lemma stVisited_empty {n : ℕ} (P : STGraph n) :
    STVisited P [] (stEmptyStage n) := by
  constructor <;> simp [stEmptyStage]

private lemma stVisited_step {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (seen : List (Fin n)) (q : STStage n) (v : Fin n)
    (hτ : 0 < τ) (h : STVisited P seen q) :
    STVisited P (v :: seen) (stStageStep r s G P τ ζ J q v) := by
  classical
  unfold stStageStep
  dsimp only
  split
  · constructor
    · intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · obtain ⟨u, hu, ho⟩ := h.origin f hf
        exact ⟨u, List.mem_cons_of_mem _ hu, ho⟩
      · exact ⟨v, by simp, stCandidate_origin hf⟩
    · intro σ hσ
      rcases Finset.mem_union.mp hσ with hσ | hσ
      · obtain ⟨hn, f, hf, hs⟩ := h.blocked σ hσ
        exact ⟨hn, f, Multiset.mem_add.mpr (Or.inl hf), hs⟩
      · have htest := (Finset.mem_filter.mp hσ).2.2
        have this : σ.Nonempty ∧ 0 < (stDegree (q.edges + stCandidateEdges s P q.blocked v) σ : ℝ) := by
          rcases htest with ⟨u, rfl, hl⟩ | ⟨hc, hl⟩
          · exact ⟨Finset.singleton_nonempty _, lt_of_le_of_lt (by positivity) hl⟩
          · exact ⟨Finset.card_pos.mp (by omega), lt_of_le_of_lt (by positivity) hl⟩
        obtain ⟨f, hf, hs⟩ := stDegree_exists (by exact_mod_cast this.2)
        exact ⟨this.1, f, hf, hs⟩
  · constructor
    · intro f hf
      obtain ⟨u, hu, ho⟩ := h.origin f hf
      exact ⟨u, List.mem_cons_of_mem _ hu, ho⟩
    · exact h.blocked

private lemma stOrigin_share {n : ℕ} {P : STGraph n} (hP : stLinear P)
    {u v : Fin n} {f g σ : Finset (Fin n)}
    (hf : stOrigin P u f) (hg : stOrigin P v g) (hσ : 1 < σ.card)
    (hsf : σ ⊆ f) (hsg : σ ⊆ g) : u = v ∧ f = g := by
  have he : insert u f = insert v g := by
    by_contra hn
    have hb := hP _ hf.2.2 _ hg.2.2 hn
    have hc := Finset.card_le_card (s := σ) (t := insert u f ∩ insert v g) (by
      intro i hi
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_insert_of_mem (hsf hi), Finset.mem_insert_of_mem (hsg hi)⟩)
    omega
  have hv : u = v := stRoot_unique (stOrigin_root hf) (by rw [he]; exact stOrigin_root hg)
  subst v
  have hm := congrArg (fun a : Finset (Fin n) => a.erase u) he
  exact ⟨rfl, by simpa [Finset.erase_insert hf.1, Finset.erase_insert hg.1] using hm⟩

private lemma stVisited_linear {n : ℕ} {P : STGraph n} {seen : List (Fin n)}
    {q : STStage n} (hP : stLinear P) (h : STVisited P seen q) : stLinear q.edges := by
  intro f hf g hg hfg
  by_contra! hn
  obtain ⟨u, _, hu⟩ := h.origin f hf
  obtain ⟨v, _, hv⟩ := h.origin g hg
  exact hfg (stOrigin_share hP hu hv hn Finset.inter_subset_left Finset.inter_subset_right).2

private lemma stCandidate_singleton {n : ℕ} {P : STGraph n} {seen : List (Fin n)}
    {q : STStage n} (hP : stLinear P) (h : STVisited P seen q)
    (s : ℕ) (v : Fin n) (hv : v ∉ seen) :
    stCandidateEdges s P q.blocked v =
      stCandidateEdges s P (q.blocked.filter fun σ => σ.card = 1) v := by
  unfold stCandidateEdges
  congr 1
  apply Multiset.filter_congr
  intro e he
  constructor
  · rintro ⟨hev, hc, ht, hb⟩
    exact ⟨hev, hc, ht, fun σ hσ => hb σ (Finset.mem_filter.mp hσ).1⟩
  · rintro ⟨hev, hc, ht, hb⟩
    refine ⟨hev, hc, ht, ?_⟩
    intro σ hσ hsub
    obtain ⟨hn, f, hf, hsf⟩ := h.blocked σ hσ
    by_cases hcσ : σ.card = 1
    · exact hb σ (Finset.mem_filter.mpr ⟨hσ, hcσ⟩) hsub
    · obtain ⟨u, hu, ho⟩ := h.origin f hf
      have hh : stOrigin P v (e.erase v) :=
        ⟨Finset.notMem_erase _ _, ht, by rwa [Finset.insert_erase hev]⟩
      have hcσ' : 1 < σ.card := by have := Finset.card_pos.mpr hn; omega
      have huv := (stOrigin_share hP ho hh hcσ' hsf hsub).1
      exact hv (huv ▸ hu)

private def stMeet {n : ℕ} (w : Fin n) (P : STGraph n) : STGraph n :=
  P.filter fun e => (e ∩ stPrefix w).Nonempty

private def stSameSingles {n : ℕ} (q q' : STStage n) : Prop :=
  ∀ u : Fin n, {u} ∈ q.blocked ↔ {u} ∈ q'.blocked

private structure STPrefixState {n : ℕ} (w : Fin n) (q q' : STStage n) : Prop where
  edges : stMeet w q.edges = stMeet w q'.edges
  blocked : ∀ u ≤ w, {u} ∈ q.blocked ↔ {u} ∈ q'.blocked
  removed : ∀ u ≤ w, u ∈ q.removed ↔ u ∈ q'.removed

private lemma stPrefix_mem {n : ℕ} (v w : Fin n) : v ∈ stPrefix w ↔ v ≤ w := by
  simp [stPrefix]

private lemma stCandidate_meet {n : ℕ} (s : ℕ) (P : STGraph n)
    (B : Finset (Finset (Fin n))) (v w : Fin n) (hv : v ≤ w) :
    stCandidateEdges s P B v = stCandidateEdges s (stMeet w P) B v := by
  unfold stCandidateEdges stMeet
  rw [Multiset.filter_filter]
  congr 1
  apply Multiset.filter_congr
  intro e _
  constructor
  · intro he
    exact ⟨he, ⟨v, Finset.mem_inter.mpr ⟨he.1, (stPrefix_mem v w).mpr hv⟩⟩⟩
  · exact And.left

private lemma stCandidate_late {n : ℕ} (s : ℕ) (P : STGraph n)
    (B : Finset (Finset (Fin n))) (v w : Fin n) (hv : w < v) :
    stMeet w (stCandidateEdges s P B v) = 0 := by
  apply Multiset.filter_eq_nil.mpr
  intro e he he'
  obtain ⟨u, hu⟩ := he'
  have hu' := (stCandidate_origin he).2.1 u (Finset.mem_inter.mp hu).1
  exact (not_lt_of_ge ((stPrefix_mem u w).mp (Finset.mem_inter.mp hu).2)) (hv.trans hu')

private lemma stSingletonFilter_congr {n : ℕ} {q q' : STStage n}
    (h : stSameSingles q q') :
    q.blocked.filter (fun σ => σ.card = 1) = q'.blocked.filter (fun σ => σ.card = 1) := by
  ext σ
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hm, hc⟩
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨(h u).mp hm, hc⟩
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨(h u).mpr hm, hc⟩

private lemma stNewBlocked_single {n : ℕ} (r s : ℕ) (G P E : STGraph n)
    (v u : Fin n) (τ : ℝ) :
    {u} ∈ stNewBlocked r s G P E v τ ↔
      v < u ∧ τ^(r-s)*(stDegree G {u} : ℝ) < (stDegree E {u} : ℝ) := by
  simp [stNewBlocked]

private lemma stStep_early {n : ℕ} (r s : ℕ) (G P P' : STGraph n) (τ ζ : ℝ)
    (J J' : Fin n → Prop → Prop) (seen : List (Fin n)) (q q' : STStage n)
    (v w : Fin n) (hseen : v ∉ seen) (hvw : v ≤ w)
    (hP : stLinear P) (hP' : stLinear P') (hm : stMeet w P = stMeet w P')
    (hx : STVisited P seen q) (hx' : STVisited P' seen q')
    (he : q.edges = q'.edges) (hb : stSameSingles q q')
    (hr : ∀ u ≤ w, u ∈ q.removed ↔ u ∈ q'.removed)
    (hJ : ∀ p, J v p ↔ J' v p) :
    let out := stStageStep r s G P τ ζ J q v
    let out' := stStageStep r s G P' τ ζ J' q' v
    out.edges = out'.edges ∧ stSameSingles out out' ∧
      ∀ u ≤ w, u ∈ out.removed ↔ u ∈ out'.removed := by
  classical
  have hF : stCandidateEdges s P q.blocked v = stCandidateEdges s P' q'.blocked v := by
    rw [stCandidate_singleton hP hx s v hseen, stCandidate_singleton hP' hx' s v hseen,
      stSingletonFilter_congr hb, stCandidate_meet s P _ v w hvw, hm,
      ← stCandidate_meet s P' _ v w hvw]
  unfold stStageStep
  simp only [hF, hJ _]
  split
  · refine ⟨by simp [he], ?_, ?_⟩
    · intro u
      simp only [Finset.mem_union, stNewBlocked_single, he, hb u]
    · intro u hu
      split <;> simp [hr u hu]
  · refine ⟨he, hb, ?_⟩
    intro u hu
    split <;> simp [hr u hu]

private lemma stStep_late {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (q : STStage n) (v w : Fin n) (hv : w < v) :
    let out := stStageStep r s G P τ ζ J q v
    stMeet w out.edges = stMeet w q.edges ∧
      (∀ u ≤ w, {u} ∈ out.blocked ↔ {u} ∈ q.blocked) ∧
      (∀ u ≤ w, u ∈ out.removed ↔ u ∈ q.removed) := by
  classical
  unfold stStageStep
  dsimp only
  split
  · refine ⟨?_, ?_, ?_⟩
    · change stMeet w (q.edges + stCandidateEdges s P q.blocked v) = _
      simp only [stMeet, Multiset.filter_add]
      change stMeet w q.edges + stMeet w (stCandidateEdges s P q.blocked v) = stMeet w q.edges
      rw [stCandidate_late s P q.blocked v w hv, add_zero]
    · intro u hu
      have h := not_lt_of_ge (hu.trans hv.le)
      simp [stNewBlocked_single, h]
    · intro u hu
      have h : u ≠ v := (lt_of_le_of_lt hu hv).ne
      split <;> simp [h]
  · refine ⟨rfl, fun _ _ => Iff.rfl, ?_⟩
    intro u hu
    have h : u ≠ v := (lt_of_le_of_lt hu hv).ne
    split <;> simp [h]

private lemma stFold_prefix {n : ℕ} (r s : ℕ) (G P P' : STGraph n) (τ ζ : ℝ)
    (J J' : Fin n → Prop → Prop) (w : Fin n)
    (hP : stLinear P) (hP' : stLinear P') (hm : stMeet w P = stMeet w P')
    (hτ : 0 < τ) (hJ : ∀ v ≤ w, ∀ p, J v p ↔ J' v p)
    (xs seen : List (Fin n)) (q q' : STStage n) (hord : xs.Pairwise (· < ·))
    (hseen : ∀ v ∈ xs, v ∉ seen)
    (hx : STVisited P seen q) (hx' : STVisited P' seen q')
    (hp : STPrefixState w q q')
    (hearly : (∃ v ∈ xs, v ≤ w) → q.edges = q'.edges ∧ stSameSingles q q') :
    STPrefixState w
        (xs.foldl (stStageStep r s G P τ ζ J) q)
        (xs.foldl (stStageStep r s G P' τ ζ J') q') ∧
      STVisited P (xs.reverse ++ seen) (xs.foldl (stStageStep r s G P τ ζ J) q) ∧
      STVisited P' (xs.reverse ++ seen) (xs.foldl (stStageStep r s G P' τ ζ J') q') := by
  induction xs generalizing seen q q' with
  | nil => exact ⟨hp, by simpa using hx, by simpa using hx'⟩
  | cons v vs ih =>
    let out := stStageStep r s G P τ ζ J q v
    let out' := stStageStep r s G P' τ ζ J' q' v
    obtain ⟨hlt, hord'⟩ := List.pairwise_cons.mp hord
    have hnv : v ∉ seen := hseen v (by simp)
    have hseen' (u : Fin n) (hu : u ∈ vs) : u ∉ v :: seen := by
      simp only [List.mem_cons, not_or]
      exact ⟨(hlt u hu).ne', hseen u (List.mem_cons_of_mem _ hu)⟩
    have ha := stVisited_step r s G P τ ζ J seen q v hτ hx
    have ha' := stVisited_step r s G P' τ ζ J' seen q' v hτ hx'
    have hs : STPrefixState w out out' ∧
        ((∃ u ∈ vs, u ≤ w) → out.edges = out'.edges ∧ stSameSingles out out') := by
      by_cases hv : v ≤ w
      · obtain ⟨he, hb⟩ := hearly ⟨v, by simp, hv⟩
        obtain ⟨he', hb', hr'⟩ := stStep_early r s G P P' τ ζ J J' seen q q'
            v w hnv hv hP hP' hm hx hx' he hb hp.removed (hJ v hv)
        exact ⟨⟨congrArg (stMeet w) he', fun u _ => hb' u, hr'⟩, fun _ => ⟨he', hb'⟩⟩
      · have hv' := lt_of_not_ge hv
        obtain ⟨he, hb, hr⟩ := stStep_late r s G P τ ζ J q v w hv'
        obtain ⟨he', hb', hr'⟩ := stStep_late r s G P' τ ζ J' q' v w hv'
        refine ⟨⟨he.trans (hp.edges.trans he'.symm), ?_, ?_⟩, ?_⟩
        · exact fun u hu => (hb u hu).trans ((hp.blocked u hu).trans (hb' u hu).symm)
        · exact fun u hu => (hr u hu).trans ((hp.removed u hu).trans (hr' u hu).symm)
        · rintro ⟨u, hu, huw⟩
          exact (hv ((hlt u hu).le.trans huw)).elim
    have h := ih (v :: seen) out out' hord' hseen' ha ha' hs.1 hs.2
    simpa [List.reverse_cons, List.append_assoc, out, out'] using h

private lemma stSweep_prefix {n : ℕ} (r s : ℕ) (G P P' : STGraph n) (τ ζ : ℝ)
    (J J' : Fin n → Prop → Prop) (w : Fin n)
    (hP : stLinear P) (hP' : stLinear P') (hm : stMeet w P = stMeet w P')
    (hτ : 0 < τ) (hJ : ∀ v ≤ w, ∀ p, J v p ↔ J' v p) :
    let out := stSweep r s G P τ ζ J
    let out' := stSweep r s G P' τ ζ J'
    STPrefixState w out out' ∧ stLinear out.edges ∧ stLinear out'.edges := by
  have ⟨hp, ha, ha'⟩ := stFold_prefix r s G P P' τ ζ J J' w hP hP' hm hτ hJ
    (List.finRange n) [] (stEmptyStage n) (stEmptyStage n) (List.pairwise_lt_finRange n)
    (by simp) (stVisited_empty P) (stVisited_empty P')
    ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩ (fun _ => ⟨rfl, fun _ => Iff.rfl⟩)
  exact ⟨hp, stVisited_linear hP ha, stVisited_linear hP' ha'⟩

private lemma stFrames_prefix {n : ℕ} (r : ℕ) (G : STGraph n) (τ ζ : ℝ)
    (J J' : ℕ → Fin n → Prop → Prop) (w : Fin n) (hτ : 0 < τ)
    (hJ : ∀ s v, v ≤ w → ∀ p, J s v p ↔ J' s v p)
    (ss : List ℕ) (P P' : STGraph n) (hP : stLinear P) (hP' : stLinear P')
    (hm : stMeet w P = stMeet w P') (k : ℕ) :
    STPrefixState w (stGetFrame (stFrames r G τ ζ J ss P) k)
      (stGetFrame (stFrames r G τ ζ J' ss P') k) := by
  induction ss generalizing P P' with
  | nil => exact ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | cons s ss ih =>
    obtain ⟨hp, hl, hl'⟩ := stSweep_prefix r s G P P' τ ζ (J s) (J' s)
      w hP hP' hm hτ (hJ s)
    by_cases h : k = s
    · subst k
      simpa [stFrames, stGetFrame] using hp
    · have h' : (k == s) = false := beq_eq_false_iff_ne.mpr h
      simpa [stFrames, stGetFrame, List.lookup_cons, h'] using ih _ _ hl hl' hp.edges

theorem prove_claim_52 : claim_52 := by
  classical
  intro n r _ G _ hG T τ ζ hτ _ w
  let J (s : ℕ) (v : Fin n) (_ : Prop) : Prop := ∃ j : Fin r, j.val = s ∧ v ∈ T j
  let J' (s : ℕ) (v : Fin n) (_ : Prop) : Prop :=
    ∃ j : Fin r, j.val = s ∧ v ∈ T j ∩ stPrefix w
  have hJ (s : ℕ) (v : Fin n) (hv : v ≤ w) (p : Prop) : J s v p ↔ J' s v p := by
    simp [J, J', (stPrefix_mem v w).mpr hv]
  let F := stFrames r G τ ζ J (stStages r) G
  let F' := stFrames r G τ ζ J' (stStages r) G
  have h (k : ℕ) : STPrefixState w (stGetFrame F k) (stGetFrame F' k) :=
    stFrames_prefix r G τ ζ J J' w hτ hJ _ G G hG.2 hG.2 rfl k
  ext u
  simp only [Finset.mem_inter]
  by_cases hu : u ∈ stPrefix w
  · have huw := (stPrefix_mem u w).mp hu
    have hB := (h 1).blocked u huw
    have hR (j : Fin r) := (h (j.val+1)).removed u huw
    change (u ∈ (Finset.univ \ (stGammaLow G ζ (stGetFrame F 1) ∪
        Finset.univ.biUnion (fun j : Fin r => (stGetFrame F (j.val+1)).removed))) ∪
        Finset.univ.biUnion T ∧ u ∈ stPrefix w) ↔
      (u ∈ (Finset.univ \ (stGammaLow G ζ (stGetFrame F' 1) ∪
        Finset.univ.biUnion (fun j : Fin r => (stGetFrame F' (j.val+1)).removed))) ∪
        Finset.univ.biUnion (fun j : Fin r => T j ∩ stPrefix w) ∧ u ∈ stPrefix w)
    simp [stGammaLow, hB, hR, hu]
  · simp [hu]

private noncomputable def stEdgeCount {n : ℕ} (G : STGraph n) (S : Finset (Fin n)) : ℝ :=
  (stInduced G S).card

private noncomputable def stShrink (r : ℕ) : ℝ := 1 - 1 / (2 * (r.factorial : ℝ))

def claim_60 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, stUniform r G →
    ∀ τ : ℝ, 0 < τ → τ < 1/2 → stCodegree r G τ ≤ 1 / (12 * (r.factorial : ℝ)) →
      ∃ F : Finset (Finset (Fin n)), ∃ C : (Fin r → Finset (Fin n)) → Finset (Fin n),
        (∀ I : Finset (Fin n),
          (stIndependent G I ∨ stDag G I ⌊τ^(r-1)*G.card/(12*(r.factorial : ℝ)*n)⌋ ∨
            stEdgeCount G I ≤ 24*(r.factorial : ℝ)*r*τ^r*G.card) →
          ∃ T : Fin r → Finset (Fin n), (∀ i, T i ⊆ I ∧ (T i).card ≤ 288*(r.factorial : ℝ)^2*τ*n) ∧
            I ⊆ C T ∧ C T ∈ F) ∧
        (F.card : ℝ) ≤ Real.exp (288*(r.factorial : ℝ)^2*r*n*τ*Real.log (1/τ)) ∧
        (∀ S ∈ F, stEdgeCount G S ≤ stShrink r * G.card)

def claim_40 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 0 < n → ∀ G : STGraph n, stUniform r G →
      ∀ ε τ : ℝ, 0 < ε → ε < 1/2 → 0 < τ → τ < 1/2 →
        stCodegree r G τ ≤ ε/(12*(r.factorial : ℝ)) →
        ∃ s : ℕ, ∃ C : (Fin s → Finset (Fin n)) → Finset (Fin n),
          (s : ℝ) ≤ c*Real.log (1/ε) ∧
          let K := (Finset.univ : Finset (Fin s → Finset (Fin n))).filter
            fun T => ∀ i, ((T i).card : ℝ) ≤ c*τ*n
          let F := K.image C
          (∀ I : Finset (Fin n),
            (stIndependent G I ∨ stDag G I ⌊ε*τ^(r-1)*G.card/(12*(r.factorial : ℝ)*n)⌋ ∨
              stEdgeCount G I ≤ 24*ε*(r.factorial : ℝ)*r*τ^r*G.card) →
            ∃ T ∈ K, (∀ i, T i ⊆ I) ∧ I ⊆ C T ∧ C T ∈ F) ∧
          (∀ S ∈ F, stEdgeCount G S ≤ ε*G.card) ∧
          (F.card : ℝ) ≤ Real.exp (c*Real.log (1/ε)*n*τ*Real.log (1/τ))

private noncomputable def stEligibleSets {n : ℕ} (G : STGraph n) (m : ℝ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun U => m ≤ stEdgeCount G U)

private noncomputable def stMaximumReal {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  sSup (f '' (S : Set α))

def claim_61 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, stUniform r G →
    ∀ e₀ : ℝ, 0 < e₀ → e₀ ≤ G.card →
      ∀ τ : Finset (Fin n) → ℝ,
        (∀ U ∈ stEligibleSets G e₀, 0 < τ U ∧ τ U < 1/2 ∧
          stCodegree r (stInduced G U) (τ U) ≤ 1/(12*(r.factorial : ℝ))) →
        let f (m : ℝ) := stMaximumReal (stEligibleSets G m)
          (fun U => -(U.card : ℝ)*τ U*Real.log (τ U))
        let τstar := stMaximumReal (stEligibleSets G e₀) τ
        let k := Real.log (e₀/G.card) / Real.log (stShrink r)
        ∃ F : Finset (Finset (Fin n)), ∃ C : List (Finset (Fin n)) → Finset (Fin n),
          (∀ I : Finset (Fin n),
            (stIndependent G I ∨
              ∀ U ∈ stEligibleSets G e₀,
                stDag G I ⌊(τ U)^(r-1)*stEdgeCount G U/(12*(r.factorial : ℝ)*U.card)⌋ ∨
                stEdgeCount G I ≤ 24*(r.factorial : ℝ)*r*(τ U)^r*stEdgeCount G U) →
            ∃ T : List (Finset (Fin n)), (∀ t ∈ T, t ⊆ I ∧ (t.card : ℝ) ≤ 288*(r.factorial : ℝ)^2*τstar*n) ∧
              (T.length : ℝ) ≤ (k+1)*r ∧ I ⊆ C T ∧ C T ∈ F) ∧
          (∀ S ∈ F, stEdgeCount G S ≤ e₀) ∧
          (F.card : ℝ) ≤ Real.exp (288*(r.factorial : ℝ)^2*r*
            ∑ i ∈ Finset.range ⌈k⌉₊, f (e₀/(stShrink r)^i))

private def stCompleteGraph (n : ℕ) : STGraph n :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).val

private lemma stComplete_uniform (n : ℕ) : stUniform 2 (stCompleteGraph n) := by
  intro e he
  exact (Finset.mem_powersetCard.mp (show e ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 from he)).2

private lemma stComplete_nodup (n : ℕ) : (stCompleteGraph n).Nodup := Finset.nodup _

private lemma stComplete_edges : (stCompleteGraph 401).card = 80200 := by
  change ((Finset.univ : Finset (Fin 401)).powersetCard 2).card = 80200
  norm_num [Finset.card_powersetCard, Nat.choose_two_right]

private lemma stInduced_univ {n : ℕ} (G : STGraph n) : stInduced G Finset.univ = G := by
  simp [stInduced]

private lemma stEdgeCount_univ {n : ℕ} (G : STGraph n) : stEdgeCount G Finset.univ = G.card := by
  simp [stEdgeCount, stInduced_univ]

private lemma stComplete_sub_codegree (U : Finset (Fin 401))
    (hU : 40100 ≤ stEdgeCount (stCompleteGraph 401) U) :
    stCodegree 2 (stInduced (stCompleteGraph 401) U) (1/4) ≤ 1/24 := by
  let G := stInduced (stCompleteGraph 401) U
  have hGU : (40100 : ℝ) ≤ G.card := hU
  have hp : 0 < G.card := by exact_mod_cast (show 0 < (G.card : ℝ) from by linarith)
  have hG : stUniform 2 G :=
    fun e he => stComplete_uniform 401 e (Multiset.mem_filter.mp he).1
  have hs : stSimple G := stUniformTwo_simple G hG ((stComplete_nodup 401).filter _)
  have hsum : (∑ v : Fin 401, (stMaximumDegree G v 2 : ℝ)) ≤ 401 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 401)))
      (f := fun v => (stMaximumDegree G v 2 : ℝ)) (g := fun _ => 1)
      (fun v _ => Nat.cast_le.mpr (stMaximum_linear_le_one G hs v 2 le_rfl))
    simpa using h
  have hmass := stMass G (by decide : 0 < 401) hG
  have hden : 0 < (1/4 : ℝ)*(2*G.card) := by positivity
  change stCodegree 2 G (1/4) ≤ 1/24
  have he := (prove_claim_29 401 (by decide) G hp hG hs.1
    (1/4) (by norm_num)).2.1
  rw [he, stCodegreeTerm, hmass]
  norm_num only [Nat.reduceSubDiff, pow_one]
  exact (div_le_iff₀ hden).mpr (by linarith)

private lemma stComplete_codegree :
    stCodegree 2 (stCompleteGraph 401) (1/4) ≤ (1:ℝ)/96 := by
  let G := stCompleteGraph 401
  have hc : G.card = 80200 := stComplete_edges
  have hG : stUniform 2 G := stComplete_uniform 401
  have havg : stAverageDegree G = 400 := by
    have h := stMass G (by decide : 0 < 401) hG
    rw [hc] at h
    norm_num at h
    linarith
  have h := (prove_claim_29 401 (by decide) G (by rw [hc]; decide)
    hG (stComplete_nodup 401) (1/4) (by norm_num)).2.2
  rw [havg] at h
  exact h.trans (by norm_num)

theorem refute_claim_60 : ¬ claim_60 := by
  intro h
  let G := stCompleteGraph 401
  have hc : G.card = 80200 := stComplete_edges
  obtain ⟨F, C, ha, _, hb⟩ := h 401 2 (by decide) (by decide) G (stComplete_uniform 401)
    (1/4) (by norm_num) (by norm_num) (stComplete_codegree.trans (by norm_num))
  have hd : stEdgeCount G Finset.univ ≤ 24*(Nat.factorial 2 : ℝ)*2*(1/4 : ℝ)^2*G.card := by
    rw [stEdgeCount_univ, hc]
    norm_num
  obtain ⟨T, _, hT, hC⟩ := ha Finset.univ (Or.inr (Or.inr hd))
  have he : C T = Finset.univ := Finset.univ_subset_iff.mp hT
  have hx := hb (C T) hC
  rw [he, stEdgeCount_univ, hc] at hx
  norm_num [stShrink] at hx

theorem refute_claim_40 : ¬ claim_40 := by
  intro h
  let G := stCompleteGraph 401
  have hc : G.card = 80200 := stComplete_edges
  obtain ⟨c, _, h⟩ := h 2 (by decide)
  obtain ⟨s, C, _, ha, hb, _⟩ := h 401 (by decide) G (stComplete_uniform 401)
    (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (stComplete_codegree.trans (by norm_num))
  have hd : stEdgeCount G Finset.univ ≤ 24*(1/4 : ℝ)*(Nat.factorial 2 : ℝ)*2*(1/4 : ℝ)^2*G.card := by
    rw [stEdgeCount_univ, hc]
    norm_num
  obtain ⟨T, _, _, hT, hC⟩ := ha Finset.univ (Or.inr (Or.inr hd))
  have he : C T = Finset.univ := Finset.univ_subset_iff.mp hT
  have hx := hb (C T) hC
  rw [he, stEdgeCount_univ, hc] at hx
  norm_num at hx

theorem refute_claim_61 : ¬ claim_61 := by
  intro h
  let G := stCompleteGraph 401
  have hc : G.card = 80200 := stComplete_edges
  obtain ⟨F, C, ha, hb, _⟩ := h 401 2 (by decide) (by decide) G (stComplete_uniform 401)
    40100 (by norm_num) (by rw [hc]; norm_num) (fun _ => 1/4) (by
      intro U hU
      have hU' : 40100 ≤ stEdgeCount G U := (Finset.mem_filter.mp hU).2
      exact ⟨by norm_num, by norm_num, (stComplete_sub_codegree U hU').trans (by norm_num)⟩)
  have hd : ∀ U ∈ stEligibleSets G 40100,
      stEdgeCount G Finset.univ ≤ 24*(Nat.factorial 2 : ℝ)*2*(1/4 : ℝ)^2*stEdgeCount G U := by
    intro U hU
    have hU' : 40100 ≤ stEdgeCount G U := (Finset.mem_filter.mp hU).2
    rw [stEdgeCount_univ, hc]
    norm_num
    linarith
  obtain ⟨T, _, _, hT, hC⟩ := ha Finset.univ (Or.inr (fun U hU => Or.inr (hd U hU)))
  have he : C T = Finset.univ := Finset.univ_subset_iff.mp hT
  have hx := hb (C T) hC
  rw [he, stEdgeCount_univ, hc] at hx
  norm_num at hx

abbrev STBlockVertex (m k : ℕ) := Fin m × Bool × Fin k × Bool

def stPairedBlocksAdj {m k : ℕ} (v w : STBlockVertex m k) : Prop :=
  v.1 = w.1 ∧
    (v.2.1 ≠ w.2.1 ∨ v.2.2.1 = w.2.2.1 ∧ v.2.2.2 ≠ w.2.2.2)

private noncomputable def stBlockNeighbors {m k : ℕ}
    (v : STBlockVertex m k) : Finset (STBlockVertex m k) := by
  classical
  exact Finset.univ.filter (stPairedBlocksAdj v)

private def stBlockIndependent {m k : ℕ} (S : Finset (STBlockVertex m k)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ¬ stPairedBlocksAdj v w

private def stBlockMaximal {m k : ℕ} (S : Finset (STBlockVertex m k)) : Prop :=
  stBlockIndependent S ∧
    (∀ U : Finset (STBlockVertex m k), S ⊆ U → stBlockIndependent U → U ⊆ S)

def claim_2 : Prop := by
  classical
  exact ∀ (m k : ℕ), 0 < k →
    (∀ v : STBlockVertex m k, (stBlockNeighbors v).card = 2*k+1) ∧
    (2^(Fintype.card (STBlockVertex m k)/4) ≤
      ((Finset.univ : Finset (Finset (STBlockVertex m k))).filter stBlockMaximal).card)

private lemma stBlockNeighbors_card {m k : ℕ} (v : STBlockVertex m k) :
    (stBlockNeighbors v).card = 2*k+1 := by
  classical
  rcases v with ⟨j, b, i, a⟩
  let opposite (p : Fin k × Bool) : STBlockVertex m k := (j, !b, p.1, p.2)
  let pair : STBlockVertex m k := (j, b, i, !a)
  have hinj : Function.Injective opposite := by
    intro x y h
    exact congrArg (fun w : STBlockVertex m k => w.2.2) h
  have hpair : pair ∉ (Finset.univ : Finset (Fin k × Bool)).image opposite := by
    simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    intro p h
    have hb := congrArg (fun w : STBlockVertex m k => w.2.1) h
    change (!b) = b at hb
    cases b <;> simp at hb
  have he : stBlockNeighbors (j, b, i, a) =
      insert pair ((Finset.univ : Finset (Fin k × Bool)).image opposite) := by
    ext w
    rcases w with ⟨j', b', i', a'⟩
    simp only [stBlockNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
      stPairedBlocksAdj, Finset.mem_insert, Finset.mem_image, pair, opposite, Prod.mk.injEq]
    cases b <;> cases b' <;> cases a <;> cases a' <;> simp [Prod.exists] <;> aesop
  rw [he, Finset.card_insert_of_notMem hpair, Finset.card_image_of_injective _ hinj]
  simp [Fintype.card_prod, Nat.mul_comm]

private noncomputable def stChosenSide {m k : ℕ}
    (f : (Fin m × Fin k) → Bool) : Finset (STBlockVertex m k) :=
  Finset.univ.filter (fun v => v.2.1 = false ∧ v.2.2.2 = f (v.1, v.2.2.1))

private lemma stChosenSide_maximal {m k : ℕ}
    (f : (Fin m × Fin k) → Bool) : stBlockMaximal (stChosenSide f) := by
  classical
  have hmem (v : STBlockVertex m k) :
      v ∈ stChosenSide f ↔ v.2.1 = false ∧ v.2.2.2 = f (v.1, v.2.2.1) := by
    simp [stChosenSide]
  refine ⟨?_, ?_⟩
  · intro v hv w hw h
    obtain ⟨hb, ha⟩ := (hmem v).mp hv
    obtain ⟨hb', ha'⟩ := (hmem w).mp hw
    obtain ⟨hj, h⟩ := h
    rcases h with hne | ⟨hi, hne⟩
    · exact hne (hb.trans hb'.symm)
    · exact hne (ha.trans ((congrArg f (Prod.ext hj hi)).trans ha'.symm))
  · intro U hU hin v hv
    by_contra hn
    let w : STBlockVertex m k := (v.1, false, v.2.2.1, f (v.1, v.2.2.1))
    have hw : w ∈ stChosenSide f := (hmem w).mpr ⟨rfl, rfl⟩
    apply hin v hv w (hU hw)
    refine ⟨rfl, ?_⟩
    by_cases h : v.2.1 = false
    · exact Or.inr ⟨rfl, fun he => hn ((hmem v).mpr ⟨h, he⟩)⟩
    · exact Or.inl h

private lemma stChosenSide_injective {m k : ℕ} :
    Function.Injective (stChosenSide (m := m) (k := k)) := by
  classical
  intro f g h
  funext x
  have hm : ((x.1, false, x.2, f x) : STBlockVertex m k) ∈ stChosenSide f := by
    simp [stChosenSide]
  rw [h] at hm
  simpa [stChosenSide] using hm

theorem prove_claim_2 : claim_2 := by
  classical
  intro m k _
  refine ⟨stBlockNeighbors_card, ?_⟩
  let Q := (Finset.univ : Finset ((Fin m × Fin k) → Bool)).image stChosenSide
  have hQ : Q ⊆ (Finset.univ : Finset (Finset (STBlockVertex m k))).filter stBlockMaximal := by
    intro S hS
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stChosenSide_maximal f⟩
  have hbound := Finset.card_le_card hQ
  have he : Q.card = 2^(m*k) := by
    rw [Finset.card_image_of_injective _ stChosenSide_injective]
    simp [Fintype.card_prod]
  have hn : Fintype.card (STBlockVertex m k)/4 = m*k := by
    simp [STBlockVertex, Fintype.card_prod, show m*(2*(k*2)) = m*k*4 by ring]
  rw [he] at hbound
  rw [hn]
  exact hbound

private lemma stSweep_visited {n : ℕ} (r s : ℕ) (G P : STGraph n)
    (τ ζ : ℝ) (J : Fin n → Prop → Prop) (hτ : 0 < τ) :
    STVisited P (List.finRange n).reverse (stSweep r s G P τ ζ J) := by
  have h (xs seen : List (Fin n)) (q : STStage n) (hq : STVisited P seen q) :
      STVisited P (xs.reverse ++ seen) (xs.foldl (stStageStep r s G P τ ζ J) q) := by
    induction xs generalizing seen q with
    | nil => simpa using hq
    | cons x xs ih =>
      simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
        ih (x::seen) (stStageStep r s G P τ ζ J q x) (stVisited_step r s G P τ ζ J seen q x hτ hq)
  simpa [stSweep] using h (List.finRange n) [] (stEmptyStage n) (stVisited_empty P)

def claim_50 : Prop :=
  ∀ n r : ℕ, 2 ≤ r → ∀ G : STGraph n, stUniform r G →
    ∀ (I : Finset (Fin n)) (τ ζ : ℝ), 0 < τ → 0 < ζ → stIndependent G I →
      let J := stDecideMode (STAlgorithmMode.prune (r := r) I)
      let Q := stGetFrame (stFrames r G τ ζ J (stStages r) G) 1
      ∀ v ∈ I, {v} ∉ Q.edges ∧ {v} ∉ Q.blocked

theorem prove_claim_50 : claim_50 := by
  classical
  intro n r hr G _ I τ ζ hτ _ hI
  dsimp only
  let J := stDecideMode (STAlgorithmMode.prune (r := r) I)
  let P := stIteratedGraph r G τ ζ J (r-2)
  let Q := stSweep r 1 G P τ ζ (J 1)
  rw [stFrame_sweep r G τ ζ J 1 (by decide) (by omega)]
  change ∀ v ∈ I, {v} ∉ Q.edges ∧ {v} ∉ Q.blocked
  have hsub (j : Fin r) : stPrune r G I τ ζ j ⊆ I :=
    fun v hv => (stPruneFrame_vertices r G τ ζ I j v hv).1
  have hcard := stPruneIterated_induced G τ ζ I I hsub (r-1) (by omega)
  have hG0 : stInduced G I = 0 := Multiset.filter_eq_nil.mpr hI
  have hstage : stIteratedGraph r G τ ζ J (r-1) = Q.edges := by
    rw [show r-1 = (r-2)+1 by omega, stIteratedGraph, show r-(r-2+1) = 1 by omega]
  change (stInduced (stIteratedGraph r G τ ζ J (r-1)) I).card ≤ (stInduced G I).card at hcard
  rw [hstage, hG0, Multiset.card_zero] at hcard
  have h0 : stInduced Q.edges I = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  intro v hv
  have hE : {v} ∉ Q.edges := fun he => Multiset.filter_eq_nil.mp h0 _ he
    (Finset.singleton_subset_iff.mpr hv)
  refine ⟨hE, ?_⟩
  intro hb
  have hVisit := stSweep_visited r 1 G P τ ζ (J 1) hτ
  obtain ⟨_, e, he, hse⟩ := hVisit.blocked {v} hb
  have hcardE := stSweep_uniform r 1 G P τ ζ (J 1) e he
  have he' := Finset.eq_of_subset_of_card_le hse (by simp [hcardE])
  exact hE (he' ▸ he)

private def stCrossAdj {a b : ℕ} : (Fin a ⊕ Fin b) → (Fin a ⊕ Fin b) → Prop
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True

private noncomputable def stCrossDegree {a b : ℕ} (v : Fin a ⊕ Fin b) : ℕ := by
  classical
  exact (Finset.univ.filter (stCrossAdj v)).card

private noncomputable def stCrossAverage (a b : ℕ) : ℝ :=
  (∑ v : Fin a ⊕ Fin b, (stCrossDegree v : ℝ))/(a+b)

def claim_34 : Prop :=
  (∀ d n : ℕ, 0 < d → d ≤ n →
    ∀ C : Finset (Finset (Fin d ⊕ Fin (n-d))),
      (∀ I : Finset (Fin d ⊕ Fin (n-d)),
        (∀ v ∈ I, ∀ w ∈ I, ¬ stCrossAdj v w) → ∃ S ∈ C, I ⊆ S) →
        ∃ S ∈ C, n-d ≤ S.card) ∧
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, d ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
    |stCrossAverage d (n-d)-2*d| < ε

private lemma stCrossDegree_left {a b : ℕ} (v : Fin a) : stCrossDegree (Sum.inl v : Fin a ⊕ Fin b) = b := by
  classical
  have h : (Finset.univ : Finset (Fin a ⊕ Fin b)).filter (stCrossAdj (Sum.inl v)) =
      (Finset.univ : Finset (Fin b)).map Function.Embedding.inr := by
    ext x
    cases x <;> simp [stCrossAdj]
  simp [stCrossDegree, h]

private lemma stCrossDegree_right {a b : ℕ} (v : Fin b) : stCrossDegree (Sum.inr v : Fin a ⊕ Fin b) = a := by
  classical
  have h : (Finset.univ : Finset (Fin a ⊕ Fin b)).filter (stCrossAdj (Sum.inr v)) =
      (Finset.univ : Finset (Fin a)).map Function.Embedding.inl := by
    ext x
    cases x <;> simp [stCrossAdj]
  simp [stCrossDegree, h]

private lemma stCrossAverage_eq (a b : ℕ) : stCrossAverage a b = 2*(a:ℝ)*b/(a+b) := by
  unfold stCrossAverage
  rw [Fintype.sum_sum_type]
  simp [stCrossDegree_left, stCrossDegree_right]
  ring

theorem prove_claim_34 : claim_34 := by
  classical
  constructor
  · intro d n _ _ C hc
    let I := (Finset.univ : Finset (Fin (n-d))).map
      (Function.Embedding.inr : Fin (n-d) ↪ Fin d ⊕ Fin (n-d))
    have hi : ∀ v ∈ I, ∀ w ∈ I, ¬ stCrossAdj v w := by
      intro v hv w hw
      obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨w', _, rfl⟩ := Finset.mem_map.mp hw
      simp [stCrossAdj]
    obtain ⟨S, hS, hsub⟩ := hc I hi
    exact ⟨S, hS, by simpa [I] using Finset.card_le_card hsub⟩
  · intro d hd ε hε
    let z : ℝ := 2*(d:ℝ)^2/ε
    refine ⟨max d (⌈z⌉₊+1), le_max_left _ _, ?_⟩
    intro n hn
    have hdn : d ≤ n := (le_max_left _ _).trans hn
    have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have hnR : 0 < (n:ℝ) := Nat.cast_pos.mpr (hd.trans_le hdn)
    have hz : z < n :=
      (Nat.le_ceil z).trans_lt (by exact_mod_cast (show ⌈z⌉₊ < n from
        lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)))
    have hEq : stCrossAverage d (n-d)-2*d = -(2*(d:ℝ)^2/n) := by
      rw [stCrossAverage_eq, Nat.cast_sub hdn]
      rw [show (d:ℝ)+((n:ℝ)-d) = n by ring]
      field_simp [hnR.ne']
      ring
    rw [hEq, abs_neg, abs_of_nonneg (by positivity)]
    have hz' : 2*(d:ℝ)^2 < (n:ℝ)*ε := (div_lt_iff₀ hε).mp hz
    exact (div_lt_iff₀ hnR).mpr (by simpa [mul_comm] using hz')

private lemma stStep_blocked_mono {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (q : STStage n) (v : Fin n) :
    q.blocked ⊆ (stStageStep r s G P τ ζ J q v).blocked := by
  classical
  unfold stStageStep
  dsimp only
  split
  · exact Finset.subset_union_left
  · exact Finset.Subset.rfl

private lemma stStep_removed_mono {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (q : STStage n) (v : Fin n) :
    q.removed ⊆ (stStageStep r s G P τ ζ J q v).removed := by
  classical
  unfold stStageStep
  dsimp only
  split <;> split
  all_goals first | exact Finset.subset_insert _ _ | exact Finset.Subset.rfl

private lemma stFold_mono_fields {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (xs : List (Fin n)) (q : STStage n) :
    let Q := xs.foldl (stStageStep r s G P τ ζ J) q
    q.blocked ⊆ Q.blocked ∧ q.removed ⊆ Q.removed := by
  induction xs generalizing q with
  | nil => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | cons v xs ih =>
    exact ⟨(stStep_blocked_mono r s G P τ ζ J q v).trans (ih _).1,
      (stStep_removed_mono r s G P τ ζ J q v).trans (ih _).2⟩

private lemma stCandidate_blocked_antitone {n : ℕ} (s : ℕ) (P : STGraph n)
    (B B' : Finset (Finset (Fin n))) (v : Fin n) (h : B ⊆ B') :
    (stCandidateEdges s P B' v).card ≤ (stCandidateEdges s P B v).card := by
  unfold stCandidateEdges
  rw [Multiset.card_map, Multiset.card_map]
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  rintro e ⟨hv, hc, ht, hb⟩
  exact ⟨hv, hc, ht, fun σ hσ => hb σ (h hσ)⟩

private lemma stSweep_final_candidates {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (v : Fin n) (hv : ζ*stAverageDegree G ≤ stDegree G {v})
    (h : v ∉ (stSweep r s G P τ ζ J).removed) :
    ((stCandidateEdges s P (stSweep r s G P τ ζ J).blocked v).card : ℝ) <
      ζ*τ^(r-s-1)*(stDegree G {v} : ℝ) := by
  classical
  obtain ⟨xs, ys, hxy⟩ := List.mem_iff_append.mp (List.mem_finRange v)
  let q := xs.foldl (stStageStep r s G P τ ζ J) (stEmptyStage n)
  let q' := stStageStep r s G P τ ζ J q v
  let Q := ys.foldl (stStageStep r s G P τ ζ J) q'
  have hQ : stSweep r s G P τ ζ J = Q := by simp [stSweep, hxy, Q, q', q]
  have hmono := stFold_mono_fields r s G P τ ζ J ys q'
  rw [hQ] at h
  have hn : v ∉ q'.removed := fun hh => h (hmono.2 hh)
  have hn' : ¬ stAtThreshold r s G v (stCandidateEdges s P q.blocked v) τ ζ := by
    intro hx
    apply hn
    unfold q' stStageStep
    dsimp only
    split <;> simp [hx]
  have hQmono : q.blocked ⊆ Q.blocked := (stStep_blocked_mono r s G P τ ζ J q v).trans hmono.1
  rw [hQ]
  apply lt_of_le_of_lt (Nat.cast_le.mpr (stCandidate_blocked_antitone s P _ _ v hQmono))
  exact lt_of_not_ge (fun hbad => hn' ⟨hv, hbad⟩)

private lemma stSweep_blocked_cap {n : ℕ} (r s : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (σ : Finset (Fin n))
    (hσ : σ ∈ (stSweep r s G P τ ζ J).blocked) :
    stDegreeCap r s G P τ σ < (stDegree (stSweep r s G P τ ζ J).edges σ : ℝ) := by
  classical
  have h (xs : List (Fin n)) (q : STStage n) (hq : σ ∈ q.blocked →
      stDegreeCap r s G P τ σ < (stDegree q.edges σ : ℝ)) :
      σ ∈ (xs.foldl (stStageStep r s G P τ ζ J) q).blocked →
      stDegreeCap r s G P τ σ < (stDegree (xs.foldl (stStageStep r s G P τ ζ J) q).edges σ : ℝ) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons u xs ih =>
      rw [List.foldl_cons]
      apply ih
      intro hm
      by_cases he : J u (stAtThreshold r s G u (stCandidateEdges s P q.blocked u) τ ζ)
      · simp only [stStageStep, he, ite_true] at hm ⊢
        rcases Finset.mem_union.mp hm with old | new
        · rw [stDegree_add, Nat.cast_add]
          exact (hq old).trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
        · unfold stNewBlocked at new
          rcases (Finset.mem_filter.mp new).2.2 with ⟨z,rfl,hd⟩ | ⟨hz,hd⟩
          · simpa [stDegreeCap] using hd
          · simpa [stDegreeCap, show σ.card ≠ 1 by omega] using hd
      · simp only [stStageStep, he, ite_false] at hm ⊢
        exact hq hm
  exact h (List.finRange n) (stEmptyStage n) (by simp [stEmptyStage]) hσ

private noncomputable def stRootEdges {n : ℕ} (P : STGraph n) (v : Fin n) : STGraph n := by
  classical
  exact P.filter (stRoot v)

private lemma stRootExists {n : ℕ} (f : Finset (Fin n)) (hf : f.Nonempty) :
    ∃ v : Fin n, stRoot v f := by
  exact ⟨f.min' hf, Finset.min'_mem f hf, fun u hu => Finset.min'_le f u hu⟩

private lemma stSumRootCard {n : ℕ} (P : STGraph n) (S : Finset (Fin n))
    (hP : ∀ e ∈ P, ∃ v ∈ S, stRoot v e) :
    ∑ v ∈ S, (stRootEdges P v).card = P.card := by
  classical
  induction P using Multiset.induction_on with
  | empty => simp [stRootEdges]
  | cons e P ih =>
    obtain ⟨v, hv, hv'⟩ := hP e (by simp)
    have hcase (u : Fin n) : stRoot u e ↔ u = v := ⟨fun hu => stRoot_unique hu hv', fun h => h ▸ hv'⟩
    have he (u : Fin n) : (stRootEdges (e ::ₘ P) u).card =
        (stRootEdges P u).card + if u = v then 1 else 0 := by
      by_cases hu : u = v <;> simp [stRootEdges, Multiset.filter_cons, hcase, hu, Nat.add_comm]
    simp only [he, Finset.sum_add_distrib]
    rw [ih (fun e he => hP e (by simp [he]))]
    simp [hv, Nat.add_comm]

private lemma stRoot_unblocked_bound {n : ℕ} (s : ℕ) (P Q : STGraph n)
    (B : Finset (Finset (Fin n))) (v : Fin n) (hPQ : Q ≤ P) (hP : stUniform (s+1) P)
    (hB : ∀ e ∈ Q, ∀ σ ∈ B, ¬ σ ⊆ e.erase v) :
    (stRootEdges Q v).card ≤ (stCandidateEdges s P B v).card := by
  classical
  unfold stCandidateEdges stRootEdges
  rw [Multiset.card_map]
  apply Multiset.card_le_card
  have heq : Q.filter (stRoot v) = Q.filter (fun e => v ∈ e ∧ (e.erase v).card = s ∧
        (∀ u ∈ e.erase v, v < u) ∧ ∀ σ ∈ B, ¬ σ ⊆ e.erase v) := by
    apply Multiset.filter_congr
    intro e he
    constructor
    · intro hv
      refine ⟨hv.1, ?_, ?_, hB e he⟩
      · rw [Finset.card_erase_of_mem hv.1, hP e (Multiset.mem_of_le hPQ he)]
        omega
      · intro u hu
        obtain ⟨huv, hue⟩ := Finset.mem_erase.mp hu
        exact lt_of_le_of_ne (hv.2 u hue) huv.symm
    · rintro ⟨hv, _, ht, _⟩
      refine ⟨hv, ?_⟩
      intro u hu
      by_cases h : u = v
      · exact h ▸ le_rfl
      · exact (ht u (Finset.mem_erase.mpr ⟨h, hu⟩)).le
  rw [heq]
  exact Multiset.filter_le_filter _ hPQ

private noncomputable def stEdgesX {n : ℕ} (P : STGraph n)
    (L A : Finset (Fin n)) : STGraph n :=
  P.filter (fun e => (e ∩ L).Nonempty ∧ 2 ≤ (e \ A).card)

private noncomputable def stEdgesY {n : ℕ} (P : STGraph n)
    (L : Finset (Fin n)) : STGraph n :=
  P.filter (fun e => Disjoint e L)

private lemma stPartitionEdge {n : ℕ} (e L A : Finset (Fin n)) (hLA : L ⊆ A) :
    (e ∩ L).card+(e ∩ (A \ L)).card+(e \ A).card = e.card := by
  classical
  have hd₁ : Disjoint (e ∩ L) (e ∩ (A \ L)) := Finset.disjoint_left.mpr (by
    intro v h₁ h₂
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h₂).2).2 (Finset.mem_inter.mp h₁).2)
  have hd₂ : Disjoint (e ∩ L ∪ e ∩ (A \ L)) (e \ A) := Finset.disjoint_left.mpr (by
    intro v h₁ h₂
    have h : v ∉ A := (Finset.mem_sdiff.mp h₂).2
    rcases Finset.mem_union.mp h₁ with h₁ | h₁
    · exact h (hLA (Finset.mem_inter.mp h₁).2)
    · exact h (Finset.mem_sdiff.mp (Finset.mem_inter.mp h₁).2).1)
  rw [← Finset.card_union_of_disjoint hd₁, ← Finset.card_union_of_disjoint hd₂]
  congr 1
  ext v
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

private lemma stCountStages {n s : ℕ} (P : STGraph n) (hP : stUniform s P)
    (hs : 2 ≤ s) (L A : Finset (Fin n)) (hLA : L ⊆ A) :
    (∑ v ∈ A \ L, (stDegree P {v} : ℝ)) ≤
      ((s:ℝ)-1)*(∑ v ∈ L, (stDegree P {v} : ℝ)) -
      2*(stEdgesX P L A).card + s*(stEdgesY P L).card := by
  classical
  simp only [← Nat.cast_sum, stDoubleCount]
  induction P using Multiset.induction_on with
  | empty => simp [stEdgesX, stEdgesY]
  | cons e P ih =>
    have he := hP e (by simp)
    have ih' := ih (fun f hf => hP f (by simp [hf]))
    have hc := stPartitionEdge e L A hLA
    have hc' : ((e ∩ L).card : ℝ)+(e ∩ (A \ L)).card+(e \ A).card = s := by
      exact_mod_cast (hc.trans he)
    have hsingle :
        ((e ∩ (A \ L)).card : ℝ) ≤ ((s:ℝ)-1)*(e ∩ L).card -
          2*(if (e ∩ L).Nonempty ∧ 2 ≤ (e \ A).card then 1 else 0) +
          (s:ℝ)*(if Disjoint e L then 1 else 0) := by
      by_cases hL : (e ∩ L).Nonempty
      · have hd : ¬ Disjoint e L := by
          intro hd
          rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at hL
          exact Finset.not_nonempty_empty hL
        have hk : 1 ≤ ((e ∩ L).card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hL)
        have hsR : (2:ℝ) ≤ s := by exact_mod_cast hs
        have hmul := mul_nonneg (show 0 ≤ (s:ℝ)-1 by linarith) (sub_nonneg.mpr hk)
        by_cases hx : 2 ≤ (e \ A).card
        · have hx' : (2:ℝ) ≤ (e \ A).card := by exact_mod_cast hx
          simp [hL, hd, hx]
          nlinarith
        · have hx' : 0 ≤ ((e \ A).card : ℝ) := by positivity
          simp [hL, hd, hx]
          nlinarith
      · have h0 := Finset.not_nonempty_iff_eq_empty.mp hL
        have hd := Finset.disjoint_iff_inter_eq_empty.mpr h0
        simp [hL, hd, h0]
        have hx' : 0 ≤ ((e \ A).card : ℝ) := by positivity
        simp [h0] at hc'
        linarith
    simp only [stEdgesX, stEdgesY, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
      Multiset.filter_cons] at ih' ⊢
    by_cases hX : (e ∩ L).Nonempty ∧ 2 ≤ (e \ A).card <;>
      by_cases hY : Disjoint e L <;>
      simp only [hX, hY, true_and, false_and, and_false, ite_true, ite_false, Multiset.card_add,
        Multiset.card_singleton, Multiset.card_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
        zero_add] at hsingle ⊢ <;> linarith

private lemma stHypergraphUnionBound {n : ℕ} (P : STGraph n)
    (S : Finset (Finset (Fin n))) :
    (P.filter (fun e => ∃ σ ∈ S, σ ⊆ e)).card ≤ ∑ σ ∈ S, stDegree P σ := by
  classical
  induction P using Multiset.induction_on with
  | empty => simp [stDegree]
  | cons e P ih =>
    have hr (σ : Finset (Fin n)) : stDegree (e ::ₘ P) σ =
        stDegree P σ + if σ ⊆ e then 1 else 0 := by
      by_cases h : σ ⊆ e <;> simp [stDegree, Multiset.filter_cons, h, Nat.add_comm]
    simp only [hr, Finset.sum_add_distrib, Multiset.filter_cons]
    split
    · rename_i h
      obtain ⟨σ, hσ, hs⟩ := h
      have h1 : 1 ≤ ∑ b ∈ S, if b ⊆ e then 1 else 0 := by
        simpa [hs] using (Finset.single_le_sum (f := fun b => if b ⊆ e then (1:ℕ) else 0)
          (fun b _ => Nat.zero_le _) hσ)
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega
    · simpa only [Multiset.card_add, Multiset.card_zero, zero_add] using
        ih.trans (Nat.le_add_right _ _)

private lemma stSubsetCount {n : ℕ} (S : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    (S.filter fun σ => σ ⊆ e).card ≤ 2^e.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_le_card fun σ h => Finset.mem_powerset.mpr (Finset.mem_filter.mp h).2

private lemma stSumCodegree {n : ℕ} (P : STGraph n) (S : Finset (Finset (Fin n))) :
    ∑ σ ∈ S, stDegree P σ = (P.map fun e => (S.filter fun σ => σ ⊆ e).card).sum := by
  classical
  induction P using Multiset.induction_on with
  | empty => simp [stDegree]
  | cons e P ih =>
    have he (σ : Finset (Fin n)) : stDegree (e ::ₘ P) σ =
        stDegree P σ + if σ ⊆ e then 1 else 0 := by
      by_cases h : σ ⊆ e <;> simp [stDegree, Multiset.filter_cons, h, Nat.add_comm]
    simp only [he, Finset.sum_add_distrib, Multiset.map_cons, Multiset.sum_cons]
    rw [ih, add_comm]
    congr 1
    rw [← Finset.sum_filter]
    simp

private noncomputable def stLowDegree {n : ℕ} (G : STGraph n) (ζ : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (stDegree G {v} : ℝ) < ζ*stAverageDegree G)

private noncomputable def stStageSingletons {n : ℕ} (q : STStage n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => {v} ∈ q.blocked)

private noncomputable def stPartitionBase {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) : Finset (Fin n) :=
  stLowDegree G ζ ∪ stStageSingletons (Q 1) ∪
    (Finset.univ : Finset (Fin r)).biUnion (fun j => (Q (j.val+1)).removed)

private noncomputable def stPartitionPrefix {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) (s : ℕ) : Finset (Fin n) := by
  classical
  exact if r ≤ s then Finset.univ else stPartitionBase r G ζ Q ∪
    (Finset.range (s+1)).biUnion (fun j => stStageSingletons (Q j))

private lemma stPartitionPrefix_top {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) : stPartitionPrefix r G ζ Q r = Finset.univ := by
  simp [stPartitionPrefix]

private lemma stPartitionPrefix_mono {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) : Monotone (stPartitionPrefix r G ζ Q) := by
  classical
  intro i j hij
  by_cases hj : r ≤ j
  · simp [stPartitionPrefix, hj]
  · have hi : ¬ r ≤ i := fun h => hj (h.trans hij)
    simp only [stPartitionPrefix, hi, hj, ite_false]
    apply Finset.union_subset_union_right
    intro v hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr ((Finset.mem_range.mp hs).trans_le (by omega)), hvs⟩

private lemma stPartitionPrefix_one {n : ℕ} (r : ℕ) (hr : 2 ≤ r) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) (hzero : Q 0 = stEmptyStage n) :
    stPartitionPrefix r G ζ Q 1 = stPartitionBase r G ζ Q := by
  classical
  simp only [stPartitionPrefix, show ¬ r ≤ 1 by omega, ite_false]
  apply Finset.union_eq_left.mpr
  intro v hv
  obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hv
  have hs' : s < 2 := Finset.mem_range.mp hs
  have hcases : s = 0 ∨ s = 1 := by omega
  rcases hcases with rfl | rfl
  · simp [hzero, stStageSingletons, stEmptyStage] at hv
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)

private lemma stPartitionPrefix_contains {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) (s : ℕ) :
    stPartitionBase r G ζ Q ⊆ stPartitionPrefix r G ζ Q s ∧
    stStageSingletons (Q s) ⊆ stPartitionPrefix r G ζ Q s := by
  classical
  unfold stPartitionPrefix
  split
  · exact ⟨Finset.subset_univ _, Finset.subset_univ _⟩
  · refine ⟨Finset.subset_union_left, ?_⟩
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, by simp, hv⟩)

private lemma stPartitionPrefix_new {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) (s : ℕ) (hs : 0 < s) (hsr : s < r) {v : Fin n}
    (hv : v ∈ stPartitionPrefix r G ζ Q s \ stPartitionPrefix r G ζ Q (s-1)) :
    {v} ∈ (Q s).blocked := by
  classical
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hv
  simp only [stPartitionPrefix, show ¬ r ≤ s by omega, ite_false] at h₁
  rcases Finset.mem_union.mp h₁ with hbase | hnew
  · exact (h₂ ((stPartitionPrefix_contains r G ζ Q _).1 hbase)).elim
  · obtain ⟨j, hj, hjv⟩ := Finset.mem_biUnion.mp hnew
    have hj' := Finset.mem_range.mp hj
    by_cases h : j = s
    · subst j
      exact (Finset.mem_filter.mp hjv).2
    · have hjs : j ≤ s-1 := by omega
      exact (h₂ ((stPartitionPrefix_mono r G ζ Q hjs)
        ((stPartitionPrefix_contains r G ζ Q j).2 hjv))).elim

private lemma stPartitionRemaining {n : ℕ} (r : ℕ) (G : STGraph n) (ζ : ℝ)
    (Q : ℕ → STStage n) (s j : ℕ) (hj : 1 ≤ j) (hjr : j ≤ r) {v : Fin n}
    (hv : v ∉ stPartitionPrefix r G ζ Q s) :
    ζ*stAverageDegree G ≤ stDegree G {v} ∧ v ∉ (Q j).removed := by
  classical
  have hb : v ∉ stPartitionBase r G ζ Q := fun h =>
    hv ((stPartitionPrefix_contains r G ζ Q _).1 h)
  refine ⟨?_, ?_⟩
  · by_contra! h
    exact hb (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  · intro h
    let i : Fin r := ⟨j-1, by omega⟩
    have he : i.val+1 = j := by dsimp [i]; omega
    apply hb
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by rwa [he]⟩)

private lemma stDegreeMeasure_add_cap {n : ℕ} (G : STGraph n) (hN : 0 < (n:ℝ)*stAverageDegree G)
    (S U : Finset (Fin n)) :
    stDegreeMeasure G (S ∪ U) ≤ stDegreeMeasure G S+stDegreeMeasure G U := by
  rw [stDegreeMeasure, stDegreeMeasure, stDegreeMeasure, ← add_div]
  apply (div_le_div_iff_of_pos_right hN).mpr
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := U) (f := fun v => (stDegree G {v} : ℝ))
  have h₀ : 0 ≤ ∑ v ∈ S ∩ U, (stDegree G {v} : ℝ) := Finset.sum_nonneg (by intros; positivity)
  linarith

private lemma stDegreeMeasure_mono {n : ℕ} (G : STGraph n) (hN : 0 < (n:ℝ)*stAverageDegree G) :
    Monotone (stDegreeMeasure G) := by
  intro S U hSU
  apply (div_le_div_iff_of_pos_right hN).mpr
  exact Finset.sum_le_sum_of_subset_of_nonneg hSU (by intros; positivity)

private lemma stLowDegree_measure {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (hN : 0 < (n:ℝ)*stAverageDegree G) (hζ : 0 < ζ) :
    stDegreeMeasure G (stLowDegree G ζ) ≤ ζ := by
  apply (div_le_iff₀ hN).mpr
  have hd := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  calc
    _ ≤ ∑ _v ∈ stLowDegree G ζ, ζ*stAverageDegree G := Finset.sum_le_sum fun v hv =>
      (Finset.mem_filter.mp hv).2.le
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h : ((stLowDegree G ζ).card : ℝ) ≤ n := by
        exact_mod_cast (show (stLowDegree G ζ).card ≤ n from by
          simpa using Finset.card_le_card (Finset.subset_univ (stLowDegree G ζ)))
      nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hζ.le hd.le)]

private lemma stBuild_partition {n r : ℕ} (G : STGraph n) (τ ζ : ℝ)
    (T : Fin r → Finset (Fin n)) :
    let Q := stGetFrame (stFrames r G τ ζ (stDecideMode (.build T)) (stStages r) G)
    stBuild r G T τ ζ ⊆
      (Finset.univ \ stPartitionBase r G ζ Q) ∪ stLowDegree G ζ ∪ Finset.univ.biUnion T := by
  classical
  dsimp only
  intro v hv
  unfold stBuild at hv
  rcases Finset.mem_union.mp hv with hv | hv
  · by_cases hlow : v ∈ stLowDegree G ζ
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hlow)
    · have ht := (Finset.mem_sdiff.mp hv).2
      have hd : ζ*stAverageDegree G ≤ stDegree G {v} := le_of_not_gt
        (fun h => hlow (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      refine Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩))
      intro hb
      rcases Finset.mem_union.mp hb with hb | hb
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact hlow hb
        · exact ht (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2, hd⟩))
      · exact ht (Finset.mem_union_right _ hb)
  · exact Finset.mem_union_right _ hv

private noncomputable def stTransferSubsets {n : ℕ} (J : Finset (Finset (Fin n)))
    (L : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  J.filter (fun σ => 2 ≤ σ.card ∧ Disjoint σ L)

private noncomputable def stEdgesZ {n : ℕ} (P : STGraph n)
    (L : Finset (Fin n)) (S : Finset (Finset (Fin n))) : STGraph n :=
  (stEdgesY P L).filter (fun e => ∃ σ ∈ S, σ ⊆ e)

private noncomputable def stEdgesRemainder {n : ℕ} (P : STGraph n)
    (L : Finset (Fin n)) (S : Finset (Finset (Fin n))) : STGraph n :=
  (stEdgesY P L).filter (fun e => ¬ ∃ σ ∈ S, σ ⊆ e)

private lemma stRemainder_card {n : ℕ} (P : STGraph n)
    (L : Finset (Fin n)) (S : Finset (Finset (Fin n))) :
    (stEdgesY P L).card = (stEdgesZ P L S).card+(stEdgesRemainder P L S).card := by
  classical
  rw [← Multiset.card_add]
  congr 1
  symm
  exact Multiset.filter_add_not _ _

private lemma stRemainder_no_blocked {n : ℕ} (P : STGraph n) (L : Finset (Fin n))
    (J : Finset (Finset (Fin n))) (hn : ∀ σ ∈ J, σ.Nonempty)
    (hL : ∀ v : Fin n, {v} ∈ J → v ∈ L)
    {e : Finset (Fin n)} (he : e ∈ stEdgesRemainder P L (stTransferSubsets J L)) :
    ∀ σ ∈ J, ¬ σ ⊆ e := by
  classical
  obtain ⟨hy, hnone⟩ := Multiset.mem_filter.mp he
  have hdisj := (Multiset.mem_filter.mp hy).2
  intro σ hσ hsub
  by_cases hs : σ.card = 1
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hs
    exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_singleton_self _)) (hL u hσ)
  · have h2 : 2 ≤ σ.card := by have := (hn σ hσ).card_pos; omega
    have hσ' : σ ∈ stTransferSubsets J L := Finset.mem_filter.mpr
      ⟨hσ, h2, hdisj.mono_left hsub⟩
    exact hnone ⟨σ, hσ', hsub⟩

private lemma stRemainder_bound {n : ℕ} (r t : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (hτ : 0 < τ) (hζ : 0 < ζ) (hP : stUniform (t+1) P)
    (L : Finset (Fin n))
    (hL : ∀ v : Fin n, {v} ∈ (stSweep r t G P τ ζ J).blocked → v ∈ L)
    (hM : ∀ v ∉ L, ζ*stAverageDegree G ≤ stDegree G {v} ∧
      v ∉ (stSweep r t G P τ ζ J).removed)
    (hN : 0 < (n:ℝ)*stAverageDegree G) :
    let S := stTransferSubsets (stSweep r t G P τ ζ J).blocked L
    ((stEdgesRemainder P L S).card : ℝ) ≤ ζ*τ^(r-t-1)*((n:ℝ)*stAverageDegree G) := by
  classical
  let B := (stSweep r t G P τ ζ J).blocked
  let W := stEdgesRemainder P L (stTransferSubsets B L)
  change (W.card : ℝ) ≤ _
  have hw : W ≤ P := (Multiset.filter_le _ _).trans (Multiset.filter_le _ _)
  have hd (e : Finset (Fin n)) (he : e ∈ W) : Disjoint e L :=
    (Multiset.mem_filter.mp (Multiset.mem_filter.mp he).1).2
  have hNBlock (σ : Finset (Fin n)) (hσ : σ ∈ B) : σ.Nonempty :=
    ((stSweep_visited r t G P τ ζ J hτ).blocked σ hσ).1
  let U := (Finset.univ : Finset (Fin n)) \ L
  have hSum : ∑ v ∈ U, (stRootEdges W v).card = W.card := by
    apply stSumRootCard
    intro e he
    have he' := hP e (Multiset.mem_of_le hw he)
    obtain ⟨v, hv⟩ := stRootExists e (Finset.card_pos.mp (by omega))
    exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hl => (Finset.disjoint_left.mp (hd e he)) hv.1 hl⟩, hv⟩
  have hcount (v : Fin n) (hv : v ∈ U) :
      ((stRootEdges W v).card : ℝ) ≤ ζ*τ^(r-t-1)*(stDegree G {v} : ℝ) := by
    have hh := hM v (Finset.mem_sdiff.mp hv).2
    apply le_of_lt
    apply lt_of_le_of_lt (Nat.cast_le.mpr (stRoot_unblocked_bound t P W B v hw hP ?_))
    · exact stSweep_final_candidates r t G P τ ζ J v hh.1 hh.2
    · intro e he σ hσ hse
      exact (stRemainder_no_blocked P L B hNBlock hL he σ hσ) (hse.trans (Finset.erase_subset _ _))
  rw [← hSum, Nat.cast_sum]
  calc
    _ ≤ ∑ v ∈ U, ζ*τ^(r-t-1)*(stDegree G {v}:ℝ) := Finset.sum_le_sum hcount
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ v : Fin n, (stDegree G {v}:ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
        _ = _ := by
          rw [show ((n:ℝ)*stAverageDegree G) = ∑ v : Fin n, (stDegree G {v}:ℝ) by
            unfold stAverageDegree
            have hnR : (n:ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hN; exact (lt_irrefl _ hN)
            rw [mul_comm, div_mul_cancel₀ _ hnR]]

private lemma stTransfer_none_at_one {n : ℕ} (r : ℕ) (G P : STGraph n) (τ ζ : ℝ)
    (J : Fin n → Prop → Prop) (hτ : 0 < τ) (L : Finset (Fin n)) :
    stTransferSubsets (stSweep r 1 G P τ ζ J).blocked L = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  obtain ⟨hb, hc, _⟩ := Finset.mem_filter.mp hσ
  obtain ⟨_, e, he, hsub⟩ := (stSweep_visited r 1 G P τ ζ J hτ).blocked σ hb
  have hh := stSweep_uniform r 1 G P τ ζ J e he
  have h := Finset.card_le_card hsub
  omega

private lemma stTransferCount {n t : ℕ} (P Q : STGraph n) (hQ : stUniform t Q)
    (O L : Finset (Fin n)) (S : Finset (Finset (Fin n))) (τ : ℝ) (hτ : 0 < τ)
    (hS : ∀ σ ∈ S, 2 ≤ σ.card ∧ Disjoint σ L)
    (hbound : ∀ σ ∈ S, (2:ℝ)^t*τ*stDegree P σ ≤ stDegree Q σ) :
    τ*((stEdgesZ P L S).card : ℝ) ≤ (stEdgesX Q O L).card+(stEdgesY Q O).card := by
  classical
  have hP₁ : (stEdgesZ P L S).card ≤ ∑ σ ∈ S, stDegree P σ := by
    apply (Multiset.card_le_card _).trans (stHypergraphUnionBound P S)
    exact Multiset.filter_le_filter _ (Multiset.filter_le _ _)
  let F := Q.filter (fun e => ∃ σ ∈ S, σ ⊆ e)
  have hF (e : Finset (Fin n)) (he : e ∈ F) : (e ∩ O).Nonempty ∧ 2 ≤ (e \ L).card ∨ Disjoint e O := by
    obtain ⟨_, σ, hσ, hσe⟩ := Multiset.mem_filter.mp he
    by_cases h : Disjoint e O
    · exact Or.inr h
    · refine Or.inl ⟨?_, ?_⟩
      · simpa [Finset.disjoint_iff_inter_eq_empty, Finset.nonempty_iff_ne_empty] using h
      · apply (hS σ hσ).1.trans
        apply Finset.card_le_card
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨hσe hv, fun h => Finset.disjoint_left.mp (hS σ hσ).2 hv h⟩
  have hQ₁ : ∑ σ ∈ S, stDegree Q σ ≤ 2^t*((stEdgesX Q O L).card+(stEdgesY Q O).card) := by
    rw [stSumCodegree]
    have heq : Q.map (fun e => (S.filter fun σ => σ ⊆ e).card) =
        F.map (fun e => (S.filter fun σ => σ ⊆ e).card) +
          (Q.filter (fun e => ¬ ∃ σ ∈ S, σ ⊆ e)).map (fun e => (S.filter fun σ => σ ⊆ e).card) := by
      rw [← Multiset.map_add]
      exact congrArg _ (Multiset.filter_add_not _ _).symm
    rw [heq, Multiset.sum_add]
    have hz : ((Q.filter (fun e => ¬ ∃ σ ∈ S, σ ⊆ e)).map
        (fun e => (S.filter fun σ => σ ⊆ e).card)).sum = 0 := by
      have h (U : STGraph n) (hu : ∀ e ∈ U, ¬ ∃ σ ∈ S, σ ⊆ e) :
          (U.map (fun e => (S.filter fun σ => σ ⊆ e).card)).sum = 0 := by
        induction U using Multiset.induction_on with
        | empty => simp
        | cons e U ih =>
          have he : (S.filter fun σ => σ ⊆ e) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
            fun σ hσ => hu e (by simp) ⟨σ, Finset.mem_filter.mp hσ⟩
          have hi := ih (fun f hf => hu f (by simp [hf]))
          simp [he, hi]
      exact h _ (fun e he => (Multiset.mem_filter.mp he).2)
    rw [hz, add_zero]
    have hcardF : F.card ≤ (stEdgesX Q O L).card+(stEdgesY Q O).card := by
      rw [← Multiset.card_add]
      apply Multiset.card_le_card
      unfold stEdgesX stEdgesY
      let x (e : Finset (Fin n)) := (e ∩ O).Nonempty ∧ 2 ≤ (e \ L).card
      let y (e : Finset (Fin n)) := Disjoint e O
      calc
        F ≤ Q.filter (fun e => x e ∨ y e) := by
          have h : F = F.filter (fun e => x e ∨ y e) := (Multiset.filter_eq_self.mpr hF).symm
          nth_rw 1 [h]
          exact Multiset.filter_le_filter _ (Multiset.filter_le _ _)
        _ ≤ Q.filter x+Q.filter y := by
          rw [Multiset.filter_add_filter]
          exact Multiset.le_add_right _ _
    have hsumLe (U : STGraph n) (hu : ∀ e ∈ U, (S.filter fun σ => σ ⊆ e).card ≤ 2^t) :
        (U.map fun e => (S.filter fun σ => σ ⊆ e).card).sum ≤ (U.map fun _ => 2^t).sum := by
      induction U using Multiset.induction_on with
      | empty => simp
      | cons e U ih =>
        simpa only [Multiset.map_cons, Multiset.sum_cons] using add_le_add
          (hu e (by simp)) (ih (fun f hf => hu f (by simp [hf])))
    calc
      _ ≤ (F.map fun _ => 2^t).sum := by
        apply hsumLe
        exact fun e he => (stSubsetCount S e).trans_eq
          (by rw [hQ e (Multiset.mem_filter.mp he).1])
      _ = F.card*2^t := by simp
      _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_right (2^t) hcardF
  have hZ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hP₁)
    (by positivity : 0 ≤ (2:ℝ)^t*τ)
  have hsum := Finset.sum_le_sum (s := S)
    (f := fun σ => (2:ℝ)^t*τ*stDegree P σ) (g := fun σ => (stDegree Q σ : ℝ)) hbound
  rw [← Finset.mul_sum] at hsum
  have hC : (∑ σ ∈ S, (stDegree Q σ : ℝ)) ≤ (2:ℝ)^t*((stEdgesX Q O L).card+(stEdgesY Q O).card) := by
    exact_mod_cast hQ₁
  rw [Nat.cast_sum] at hZ
  exact le_of_mul_le_mul_left (by simpa only [mul_assoc] using hZ.trans (hsum.trans hC)) (by positivity)

private noncomputable def stFactWeight (j : ℕ) : ℝ :=
  (j+1 : ℕ) / (4^(j+1)*(Nat.factorial (j+2) : ℝ))

private lemma stWeightBound (j : ℕ) :
    stFactWeight j ≤ (1/2 : ℝ)*(1/4)^(j+1) := by
  have hfact : (2 : ℝ)*(j+1) ≤ Nat.factorial (j+2) := by
    have hmajor : 2*(j+1) ≤ Nat.factorial (j+2) := by
      rw [Nat.factorial_succ]
      have h := Nat.self_le_factorial (j+1)
      have h' : 2 ≤ j+2 := by omega
      exact Nat.mul_le_mul h' h
    exact_mod_cast hmajor
  unfold stFactWeight
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show (1/2 : ℝ)*(1/4)^(j+1)*(4^(j+1)*(Nat.factorial (j+2) : ℝ)) =
      (Nat.factorial (j+2) : ℝ)/2 from by
        rw [div_pow]
        simp only [one_pow]
        field_simp]
  push_cast
  linarith

private lemma stWeightsSum (n : ℕ) : (∑ j ∈ Finset.range n, stFactWeight j) ≤ 1/4 := by
  have h (N : ℕ) : (∑ j ∈ Finset.range N, stFactWeight j) ≤
      (1/6 : ℝ)*(1-(1/4)^N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ (1/6 : ℝ)*(1-(1/4)^N)+(1/2)*(1/4)^(N+1) :=
          add_le_add ih (stWeightBound N)
        _ = _ := by rw [pow_succ]; ring
  have hn : 0 ≤ (1/4 : ℝ)^n := by positivity
  linarith [h n]

private lemma stFactorialsSum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 : ℝ)/(Nat.factorial j : ℝ)) ≤ 11/4 := by
  have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) n
  simp only [one_pow] at h
  exact h.trans (Real.exp_one_lt_d9.le.trans (by norm_num))

set_option maxHeartbeats 800000 in
private lemma stMeasureRecurrence (r : ℕ) (hr : 2 ≤ r) (A x y : ℕ → ℝ)
    (ζ δ : ℝ) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (hx : ∀ s, 2 ≤ s → s ≤ r → 0 ≤ x s) (hbase : y 2 ≤ ζ)
    (hy : ∀ s, 2 ≤ s → s < r → y (s+1) ≤ x s+y s+ζ)
    (hA : ∀ s, 2 ≤ s → s ≤ r →
      A s ≤ (s : ℝ)*A (s-1)-2*x s+s*y s+δ*(s-1)/(4^(s-1)*(s.factorial : ℝ))*s.factorial) :
    A r/(r.factorial : ℝ) ≤ A 1+11*ζ/4+δ/4 := by
  let w (s : ℕ) : ℝ := if s ≤ r then max (y s-(s-1 : ℕ)*ζ) 0 else 0
  have hW0 (s : ℕ) : 0 ≤ w s := by
    unfold w
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hW2 : w 2 = 0 := by
    simpa [w, hr, max_eq_right_iff, hbase]
  have hWY (s : ℕ) (hs : s ≤ r) : y s ≤ w s+(s-1 : ℕ)*ζ := by
    have h := le_max_left (y s-(s-1 : ℕ)*ζ) 0
    have hw : w s = max (y s-(s-1 : ℕ)*ζ) 0 := if_pos hs
    rw [hw]
    linarith
  have hWX (s : ℕ) (hs : 2 ≤ s) (hsr : s ≤ r) : w (s+1) ≤ w s+x s := by
    have hx' := hx s hs hsr
    by_cases h : s < r
    · have hy' := hy s hs h
      have hh := hWY s hsr
      have hs' : (s : ℝ) = ((s-1 : ℕ) : ℝ)+1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      change (if s+1 ≤ r then max (y (s+1)-((s+1-1 : ℕ):ℝ)*ζ) 0 else 0) ≤ _
      rw [if_pos (by omega : s+1 ≤ r)]
      apply max_le
      · simp only [Nat.add_sub_cancel]
        nlinarith [sub_eq_zero.mpr hs']
      · linarith [hW0 s]
    · have hh : ¬ s+1 ≤ r := by omega
      change (if s+1 ≤ r then max (y (s+1)-((s+1-1 : ℕ):ℝ)*ζ) 0 else 0) ≤ _
      rw [if_neg hh]
      linarith [hW0 s]
  let M (s : ℕ) := A s/(s.factorial : ℝ)+2*w (s+1)/s.factorial
  have step (j : ℕ) (hj : j+2 ≤ r) :
      M (j+2) ≤ M (j+1)+ζ/(j.factorial : ℝ)+δ*stFactWeight j := by
    let s := j+2
    have hS : (s.factorial : ℝ) = (s : ℝ)*((j+1).factorial : ℝ) := by
      rw [show s = j+1+1 from rfl, Nat.factorial_succ, Nat.cast_mul]
    have hJ : ((j+1).factorial : ℝ) = (j+1 : ℕ)*(j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hW := hWX s (by omega) hj
    have hWY' := hWY s hj
    have hAc := hA s (by omega) hj
    have hs : 2 ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
    have hw := mul_nonneg (sub_nonneg.mpr hs) (hW0 s)
    have hsm1 : s-1 = j+1 := by omega
    change A s/(s.factorial : ℝ)+2*w (s+1)/s.factorial ≤
      A (j+1)/((j+1).factorial : ℝ)+2*w (j+2)/(j+1).factorial +
        ζ/(j.factorial : ℝ)+δ*stFactWeight j
    rw [← add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [hsm1] at hAc hWY'
    rw [show (s : ℝ)-1 = ((j+1 : ℕ):ℝ) by dsimp [s]; push_cast; ring] at hAc
    have hz :
        (A (j+1)/((j+1).factorial : ℝ)+2*w (j+2)/(j+1).factorial+
          ζ/(j.factorial : ℝ)+δ*stFactWeight j)*s.factorial =
        (s : ℝ)*A (j+1)+2*(s : ℝ)*w s+(s : ℝ)*((j+1:ℕ):ℝ)*ζ+
          δ*stFactWeight j*s.factorial := by
      rw [hS, hJ]
      change _ = (s : ℝ)*A (j+1)+2*(s : ℝ)*w (j+2)+(s : ℝ)*((j+1:ℕ):ℝ)*ζ+_
      field_simp <;> ring
    rw [hz]
    have hAc' : A s ≤ (s : ℝ)*A (j+1)-2*x s+s*y s+
        δ*stFactWeight j*s.factorial := by simpa [stFactWeight,s,mul_div_assoc] using hAc
    nlinarith [mul_le_mul_of_nonneg_left hWY' (show 0 ≤ (s : ℝ) by positivity)]
  have hbound (N : ℕ) (hNr : N+1 ≤ r) :
      M (N+1) ≤ A 1+ζ*(∑ j ∈ Finset.range N, (1 : ℝ)/(j.factorial : ℝ))+
        δ*(∑ j ∈ Finset.range N, stFactWeight j) := by
    induction N with
    | zero => simp [M, hW2]
    | succ N ih =>
      have hi := ih (by omega)
      have hstep := step N (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        M (N+1+1) ≤ M (N+1)+ζ/(N.factorial : ℝ)+δ*stFactWeight N := hstep
        _ ≤ A 1+ζ*(∑ j ∈ Finset.range N, (1 : ℝ)/(j.factorial : ℝ))+
            δ*(∑ j ∈ Finset.range N, stFactWeight j)+ζ/(N.factorial : ℝ)+δ*stFactWeight N :=
          add_le_add (add_le_add hi le_rfl) le_rfl
        _ = _ := by
          rw [mul_add, mul_add]
          simp only [div_eq_mul_inv, one_mul]
          abel
  have hlast := hbound (r-1) (by omega)
  rw [show r-1+1 = r by omega] at hlast
  have hw := hW0 (r+1)
  have hm : A r/(r.factorial : ℝ) ≤ M r := by
    dsimp [M]
    have : 0 ≤ 2*w (r+1)/(r.factorial : ℝ) := by positivity
    linarith
  linarith [hm.trans hlast, mul_le_mul_of_nonneg_left (stFactorialsSum (r-1)) hζ,
    mul_le_mul_of_nonneg_left (stWeightsSum (r-1)) hδ]

def claim_57 : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card → stUniform r G →
    ∀ τ ζ : ℝ, 0 < τ → 0 < ζ → ∀ T : Fin r → Finset (Fin n),
      stDegreeMeasure G (stBuild r G T τ ζ) ≤ 1-1/(r.factorial:ℝ)+15*ζ/4+
        stCodegree r G τ/4+∑ s, stDegreeMeasure G (T s)

private lemma stTheorem34_from_measure (h55 : claim_57) : claim_39 := by
  classical
  intro n r hn hr G hGpos hG τ ζ hτ hζ hδ
  let d := stAverageDegree G
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrR : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hmass : (n:ℝ)*d = r*G.card := stMass G hn hG
  have hd : 0 < d := by
    apply pos_of_mul_pos_right _ hnR.le
    rw [hmass]
    positivity
  have hmassUniv := (prove_claim_35 n r hn (by omega) G hGpos hG).1
  let lim : ℝ := 1-1/(r.factorial:ℝ)+4*ζ+2*r*τ/ζ
  have hfac : (1:ℝ) ≤ (r.factorial:ℝ) := by exact_mod_cast (Nat.factorial_pos r)
  have hfrac : 1/(r.factorial:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hfac)
  by_cases hL : 1 ≤ lim
  · refine ⟨fun _ => Finset.univ, ?_, by simp⟩
    intro I _
    refine ⟨fun _ => ∅, by simp, Finset.subset_univ _, ?_, ?_, ?_⟩
    · intro s
      simpa [stDegreeMeasure] using (show 0 ≤ 2*τ/ζ by positivity)
    · intro s
      simpa using (show 0 ≤ 2*τ*n/ζ^2 by positivity)
    · simpa [lim, hmassUniv] using hL
  have hζ₁ : ζ ≤ 1 := by
    have hz : 0 ≤ 2*(r:ℝ)*τ/ζ := by positivity
    dsimp [lim] at hL
    push_neg at hL
    linarith
  have hδ₁ : stCodegree r G τ ≤ 1 := hδ.trans hζ₁
  letI : NeZero r := ⟨by omega⟩
  refine ⟨fun T => stBuild r G T τ ζ, ?_, fun hs T w =>
    prove_claim_52 n r hr G hG hs T τ ζ hτ hζ w⟩
  intro I hI
  let T := stPrune r G I τ ζ
  have hmeasure (j : Fin r) : stDegreeMeasure G (T j) ≤ 2*τ/ζ := by
    by_cases hj : j.val = 0
    · have hj' : j = 0 := Fin.ext (by simpa using hj)
      subst j
      rcases hI with hi | hi | hi
      · have he : stInduced G I = 0 := Multiset.filter_eq_nil.mpr hi
        have hm := (prove_claim_56 n r hn hr G hGpos hG I τ ζ hτ hζ 0).1
        apply hm
        · simp [he]
        · change 0 ≤ 2*τ^r*d/ζ
          positivity
      · let b : ℝ := (⌊τ^(r-1)*ζ*(G.card:ℝ)/n⌋ : ℤ)
        have hB : b ≤ ζ*τ^(r-1)*d/r := by
          have hb := Int.floor_le (τ^(r-1)*ζ*(G.card:ℝ)/n)
          have h' : τ^(r-1)*ζ*(G.card:ℝ)/n = ζ*τ^(r-1)*d/r := by
            apply (div_eq_div_iff hnR.ne' hrR.ne').mpr
            rw [mul_assoc, mul_assoc]
            nlinarith [congrArg (fun z : ℝ => ζ*τ^(r-1)*z) hmass]
          simpa [b,h'] using hb
        have h := (prove_claim_56 n r hn hr G hGpos hG I τ ζ hτ hζ b).2 hi hB
        exact h.trans (by
          calc
            _ ≤ τ/ζ*(1+1) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ₁) (by positivity)
            _ = _ := by ring)
      · let b := 2*τ^r*d/ζ
        have hB : (stInduced G I).card ≤ b*n := by
          refine hi.trans_eq ?_
          change 2*(r:ℝ)*τ^r*G.card/ζ = (2*τ^r*d/ζ)*n
          rw [show 2*(r:ℝ)*τ^r*G.card/ζ = 2*τ^r*((n:ℝ)*d)/ζ by rw [hmass]; ring]
          ring
        exact (prove_claim_56 n r hn hr G hGpos hG I τ ζ hτ hζ b).1 hB le_rfl
    · have h := prove_claim_55 n r hn hr G hGpos hG I τ ζ hτ hζ j (Nat.pos_of_ne_zero hj)
      exact h.trans (by
        calc
          _ ≤ τ/ζ*(1+1) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ₁) (by positivity)
          _ = _ := by ring)
  refine ⟨T, fun j v hv => (stPruneFrame_vertices r G τ ζ I j v hv).1,
    prove_claim_51 n r hr G hG I τ ζ hτ hζ, hmeasure, ?_, ?_⟩
  · intro j
    have hw : ((T j).card : ℝ)*(ζ*d) ≤ ∑ u ∈ T j, (stDegree G {u}:ℝ) := by
      simpa using Finset.sum_le_sum (s := T j)
        (f := fun _ => ζ*d) (g := fun u => (stDegree G {u}:ℝ))
        (fun u hu => (stPruneFrame_vertices r G τ ζ I j u hu).2)
    have hm : stDegreeMeasure G (T j)*(n*d) = ∑ u ∈ T j, (stDegree G {u}:ℝ) := by
      unfold stDegreeMeasure
      exact div_mul_cancel₀ _ (by positivity)
    have hh := hw.trans (hm.symm.trans_le (mul_le_mul_of_nonneg_right (hmeasure j) (by positivity)))
    have hbound : (2*τ*n/ζ^2)*(ζ*d) = 2*τ/ζ*(n*d) := by field_simp
    rw [← hbound] at hh
    exact le_of_mul_le_mul_right hh (mul_pos hζ hd)
  · have hS : (∑ j : Fin r, stDegreeMeasure G (T j)) ≤ 2*r*τ/ζ := by
      calc
        _ ≤ ∑ _ : Fin r, 2*τ/ζ := Finset.sum_le_sum fun j _ => hmeasure j
        _ = _ := by simp [nsmul_eq_mul]; ring
    have hB := h55 n r hn hr G hGpos hG τ ζ hτ hζ T
    linarith

set_option maxHeartbeats 1000000 in
theorem prove_claim_57 : claim_57 := by
  classical
  intro n r hn hr G he hG τ ζ hτ hζ T
  let J := stDecideMode (STAlgorithmMode.build T)
  let F := stFrames r G τ ζ J (stStages r) G
  let Q (s : ℕ) := stGetFrame F s
  let P (s : ℕ) := stIteratedGraph r G τ ζ J (r-s)
  let L (s : ℕ) := stPartitionPrefix r G ζ Q s
  let N := (n:ℝ)*stAverageDegree G
  let scale (s : ℕ) := τ^(r-s)*N
  let δ := stCodegree r G τ
  let X (s : ℕ) := stEdgesX (P s) (L (s-1)) (L s)
  let Y (s : ℕ) := stEdgesY (P s) (L (s-1))
  let S (s : ℕ) := stTransferSubsets (Q (s-1)).blocked (L (s-1))
  let Z (s : ℕ) := stEdgesZ (P s) (L (s-1)) (S s)
  let A (s : ℕ) := stDegreeMeasure G (L s)
  let x (s : ℕ) := ((X s).card : ℝ)/scale s
  let y (s : ℕ) := ((Y s).card : ℝ)/scale s
  have hN : 0 < N := by
    dsimp [N]
    rw [stMass G hn hG]
    positivity
  have hscale (s : ℕ) : 0 < scale s := by dsimp [scale]; positivity
  have hδ : 0 ≤ δ := by
    unfold δ stCodegree stCodegreeTerm
    change 0 ≤ (2:ℝ)^(stTriangular r-1) *
      ∑ j ∈ Finset.range (r-1), (2:ℝ)^(-stTriangular (j+1))*
        ((∑ v, (stMaximumDegree G v (j+2) : ℝ))/(τ^(j+2-1)*N))
    positivity
  have hQ (s : ℕ) (hs : 1 ≤ s) (hsr : s < r) :
      Q s = stSweep r s G (P (s+1)) τ ζ (J s) :=
    stFrame_sweep r G τ ζ J s hs hsr
  have hPQ (s : ℕ) (hs : 1 ≤ s) (hsr : s < r) : P s = (Q s).edges := by
    rw [hQ s hs hsr]
    unfold P
    rw [show r-s = (r-(s+1))+1 by omega, stIteratedGraph,
      show r-(r-(s+1)+1) = s by omega]
  have hPU (s : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) : stUniform s (P s) := by
    by_cases h : s = r
    · subst s
      simpa [P, stIteratedGraph] using hG
    · have hsr' : s < r := by omega
      rw [hPQ s hs hsr', hQ s hs hsr']
      exact stSweep_uniform r s G _ τ ζ (J s)
  have hL := stPartitionPrefix_mono r G ζ Q
  have hL1 : L 1 = stPartitionBase r G ζ Q := by
    exact stPartitionPrefix_one r hr G ζ Q (stGetFrame_empty r G G τ ζ J (stStages r) 0 (by
      rw [stStages_membership]
      omega))
  have hLr : L r = Finset.univ := stPartitionPrefix_top r G ζ Q
  have hA₁ : A r = 1 := by
    unfold A
    rw [hLr]
    exact (prove_claim_35 n r hn (by omega) G he hG).1
  have hx (s : ℕ) (_ : 2 ≤ s) (_ : s ≤ r) : 0 ≤ x s := by
    unfold x
    exact div_nonneg (Nat.cast_nonneg _) (hscale s).le
  have hY (s : ℕ) (hs : 2 ≤ s) (hsr : s ≤ r) :
      ((Y s).card : ℝ) ≤ ((Z s).card : ℝ)+ζ*scale s := by
    let t := s-1
    have hts : t+1 = s := by dsimp [t]; omega
    have hQt := hQ t (by omega) (by omega)
    have hU : stUniform (t+1) (P s) := hts ▸ hPU s (by omega) hsr
    have hbound := stRemainder_bound r t G (P s) τ ζ (J t) hτ hζ hU (L t)
      (by
        intro v hv
        exact (stPartitionPrefix_contains r G ζ Q t).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQt.symm ▸ (hts ▸ hv)⟩))
      (by
        intro v hv
        obtain ⟨hd, hrem⟩ := stPartitionRemaining r G ζ Q t t (by omega) (by omega) hv
        refine ⟨hd, ?_⟩
        rw [← hts, ← hQt]
        exact hrem)
      hN
    have hr' : r-t-1 = r-s := by dsimp [t]; omega
    rw [hts] at hQt
    rw [← hQt, hr'] at hbound
    have heq : ((Y s).card : ℝ) = (Z s).card + (stEdgesRemainder (P s) (L t) (S s)).card := by
      exact_mod_cast stRemainder_card (P s) (L t) (S s)
    change ((stEdgesRemainder (P s) (L t) (S s)).card : ℝ) ≤ _ at hbound
    rw [heq]
    apply add_le_add le_rfl
    simpa [scale, N, mul_assoc] using hbound
  have hy₂ : y 2 ≤ ζ := by
    have hZ₂ : (Z 2).card = 0 := by
      have hS₂ : S 2 = ∅ := by
        change stTransferSubsets (Q 1).blocked (L 1) = ∅
        rw [hQ 1 (by decide) (by omega)]
        exact stTransfer_none_at_one r G (P 2) τ ζ (J 1) hτ (L 1)
      simp [Z, hS₂, stEdgesZ]
    have h := hY 2 (by decide) hr
    rw [hZ₂, Nat.cast_zero, zero_add] at h
    exact (div_le_iff₀ (hscale 2)).mpr h
  have hy (s : ℕ) (hs : 2 ≤ s) (hsr : s < r) :
      y (s+1) ≤ x s+y s+ζ := by
    have hs' : (s+1)-1 = s := by omega
    have hT := stTransferCount (P (s+1)) (P s) (hPU s (by omega) hsr.le)
      (L (s-1)) (L s) (S (s+1)) τ hτ
      (by intro σ hσ; exact (Finset.mem_filter.mp hσ).2)
      (by
        intro σ hσ
        have hm := Finset.mem_filter.mp hσ
        have hm' := hm.1
        change σ ∈ (Q ((s+1)-1)).blocked at hm'
        rw [hs', hQ s (by omega) hsr] at hm'
        have hb := stSweep_blocked_cap r s G (P (s+1)) τ ζ (J s) σ hm'
        rw [stDegreeCap, if_neg (by have := hm.2.1; omega : σ.card ≠ 1)] at hb
        rw [hPQ s (by omega) hsr, hQ s (by omega) hsr]
        exact hb.le)
    change τ * ((stEdgesZ (P (s+1)) (L s) (S (s+1))).card : ℝ) ≤
      (X s).card+(Y s).card at hT
    have hZ : stEdgesZ (P (s+1)) (L s) (S (s+1)) = Z (s+1) := by simp [Z]
    rw [hZ] at hT
    have hh := hY (s+1) (by omega) (by omega)
    have hsc : scale s = scale (s+1)*τ := by
      unfold scale
      rw [show r-s = (r-(s+1))+1 by omega, pow_succ]
      ring
    change ((Y (s+1)).card : ℝ)/scale (s+1) ≤
      (X s).card/scale s+(Y s).card/scale s+ζ
    apply (div_le_iff₀ (hscale (s+1))).mpr
    calc
      _ ≤ ((Z (s+1)).card : ℝ)+ζ*scale (s+1) := hh
      _ ≤ _ := by
        rw [← add_div, hsc]
        have hEq : (((X s).card+(Y s).card : ℝ)/(scale (s+1)*τ)+ζ)*scale (s+1) =
            ((X s).card+(Y s).card : ℝ)/τ+ζ*scale (s+1) := by
          field_simp [(hscale (s+1)).ne', hτ.ne']
        rw [hEq]
        exact add_le_add ((le_div_iff₀ hτ).mpr (by simpa [mul_comm] using hT)) le_rfl
  have hA (s : ℕ) (hs : 2 ≤ s) (hsr : s ≤ r) :
      A s ≤ (s:ℝ)*A (s-1)-2*x s+s*y s+
        δ*((s:ℝ)-1)/(4^(s-1)*(s.factorial:ℝ))*s.factorial := by
    let D := L s \ L (s-1)
    have hm : L (s-1) ⊆ L s := hL (by omega)
    have hsplit : A s = A (s-1)+stDegreeMeasure G D := by
      have heq : L (s-1) ∪ D = L s := by
        ext v
        simp only [D, Finset.mem_union, Finset.mem_sdiff]
        exact ⟨fun h => h.elim (fun hv => hm hv) And.left,
          fun h => by by_cases hv : v ∈ L (s-1); exact Or.inl hv; exact Or.inr ⟨h,hv⟩⟩
      have hdisj : Disjoint (L (s-1)) D :=
        Finset.disjoint_left.mpr fun v hv hD => (Finset.mem_sdiff.mp hD).2 hv
      unfold A
      nth_rw 1 [← heq]
      unfold stDegreeMeasure
      rw [Finset.sum_union hdisj, add_div]
    have hlarge (v : Fin n) (hv : v ∈ D) :
        τ^(r-s)*(stDegree G {v} : ℝ) ≤ stDegree (P s) {v} := by
      by_cases h : s = r
      · subst s
        simp [P, stIteratedGraph]
      · have hsr' : s < r := by omega
        have hblock := stPartitionPrefix_new r G ζ Q s (by omega) hsr' hv
        rw [hQ s (by omega) hsr'] at hblock
        have hb := stSweep_blocked_degree r s G (P (s+1)) τ ζ (J s) v hblock
        rw [hPQ s (by omega) hsr', hQ s (by omega) hsr']
        exact hb.le
    have hD : stDegreeMeasure G D*scale s ≤ ∑ v ∈ D, (stDegree (P s) {v} : ℝ) := by
      calc
        _ = ∑ v ∈ D, τ^(r-s)*(stDegree G {v} : ℝ) := by
          rw [← Finset.mul_sum]
          change ((∑ v ∈ D, (stDegree G {v} : ℝ))/N)*(τ^(r-s)*N) =
            τ^(r-s)*(∑ v ∈ D, (stDegree G {v} : ℝ))
          rw [mul_comm (τ^(r-s)) N, ← mul_assoc, div_mul_cancel₀ _ hN.ne', mul_comm]
        _ ≤ _ := Finset.sum_le_sum hlarge
    have hC := stCountStages (P s) (hPU s (by omega) hsr) hs (L (s-1)) (L s) hm
    have hb := prove_claim_54 n r hn hr G he hG τ ζ hτ hζ
      (STAlgorithmMode.build T) s (by omega) hsr (L (s-1))
    change (∑ v ∈ L (s-1), (stDegree (P s) {v} : ℝ)) ≤
      (A (s-1) + (4:ℝ)^(1-(s:ℤ))*δ)*τ^(r-s)*N at hb
    rw [mul_assoc] at hb
    have hcast : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hD' := hD.trans (hC.trans (add_le_add
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hcast)) _) le_rfl))
    change stDegreeMeasure G D*scale s ≤
      ((s:ℝ)-1)*((A (s-1)+(4:ℝ)^(1-(s:ℤ))*δ)*scale s) -
        2*((X s).card : ℝ)+s*(Y s).card at hD'
    have hxd : x s*scale s = (X s).card := div_mul_cancel₀ _ (hscale s).ne'
    have hyd : y s*scale s = (Y s).card := div_mul_cancel₀ _ (hscale s).ne'
    rw [← hxd, ← hyd] at hD'
    have hu : stDegreeMeasure G D ≤ ((s:ℝ)-1)*(A (s-1)+(4:ℝ)^(1-(s:ℤ))*δ)-2*x s+s*y s := by
      apply le_of_mul_le_mul_right _ (hscale s)
      convert hD' using 1 <;> ring
    have hp : (4:ℝ)^(1-(s:ℤ)) = 1/(4^(s-1)) := by
      rw [show (1:ℤ)-(s:ℤ) = -((s-1:ℕ):ℤ) by omega, zpow_neg, zpow_natCast, one_div]
    rw [hp] at hu
    have hc : δ*((s:ℝ)-1)/(4^(s-1)*(s.factorial:ℝ))*s.factorial =
        ((s:ℝ)-1)*(1/(4^(s-1))*δ) := by
      field_simp
    rw [hsplit, hc]
    linarith
  have hfinal := stMeasureRecurrence r hr A x y ζ δ hζ.le hδ hx hy₂ hy hA
  rw [hA₁] at hfinal
  have hC : stDegreeMeasure G (Finset.univ \ L 1) = 1 - A 1 := by
    have h := Finset.sum_sdiff (s₁ := L 1) (s₂ := Finset.univ) (f := fun v => (stDegree G {v} : ℝ))
      (Finset.subset_univ (L 1))
    have hsum : stDegreeMeasure G (Finset.univ \ L 1)+A 1 = stDegreeMeasure G Finset.univ := by
      unfold A stDegreeMeasure
      rw [← add_div, h]
    have hm := (prove_claim_35 n r hn (by omega) G he hG).1
    linarith
  have hB := stBuild_partition G τ ζ T
  change stBuild r G T τ ζ ⊆
    (Finset.univ \ stPartitionBase r G ζ Q) ∪ stLowDegree G ζ ∪ Finset.univ.biUnion T at hB
  rw [← hL1] at hB
  have hm := stDegreeMeasure_mono G hN hB
  have hb := stDegreeMeasure_add_cap G hN ((Finset.univ \ L 1) ∪ stLowDegree G ζ) (Finset.univ.biUnion T)
  have hc := stDegreeMeasure_add_cap G hN (Finset.univ \ L 1) (stLowDegree G ζ)
  have hd := stLowDegree_measure G ζ hN hζ
  have hT := stDegreeMeasure_biUnion G N hN rfl T
  rw [hC] at hc
  change stDegreeMeasure G (stBuild r G T τ ζ) ≤
    1-1/(r.factorial:ℝ)+15*ζ/4+δ/4+∑ s, stDegreeMeasure G (T s)
  linarith

theorem prove_claim_39 : claim_39 := stTheorem34_from_measure prove_claim_57

abbrev STEdges (n : ℕ) := Finset (Finset (Fin n))

def stℓGraph {n : ℕ} (l : ℕ) (G : STEdges n) : Prop :=
  ∀ S ∈ G, S.card = l

private def stAllEdges (n l : ℕ) : STEdges n :=
  (Finset.univ : Finset (Fin n)).powersetCard l

def stCopyEdges {h n : ℕ} (H : STEdges h) (f : Fin h ↪ Fin n) : STEdges n :=
  H.map ⟨Finset.map f, Finset.map_injective f⟩

def stHFree {h n : ℕ} (H : STEdges h) (I : STEdges n) : Prop :=
  ∀ f : Fin h ↪ Fin n, ¬ stCopyEdges H f ⊆ I

private noncomputable def stCopyHypergraph {h : ℕ} (H : STEdges h) (n : ℕ) :
    Finset (STEdges n) := by
  classical
  exact (Finset.univ : Finset (Fin h ↪ Fin n)).image (stCopyEdges H)

private noncomputable def stCopiesIn {h n : ℕ} (H : STEdges h) (C : STEdges n) : ℕ := by
  classical
  let F := (Finset.univ : Finset (Fin h ↪ Fin n)).filter fun f => stCopyEdges H f ⊆ C
  exact (F.image (fun f => ((Finset.univ : Finset (Fin h)).map f, stCopyEdges H f))).card

private noncomputable def stHFreeFamily {h : ℕ} (H : STEdges h) (n l : ℕ) :
    Finset (STEdges n) := by
  classical
  exact (stAllEdges n l).powerset.filter (stHFree H)

private noncomputable def stExtremal {h : ℕ} (H : STEdges h) (n l : ℕ) : ℕ :=
  (stHFreeFamily H n l).sup Finset.card

private noncomputable def stTuran {h : ℕ} (H : STEdges h) (l : ℕ) : ℝ :=
  sInf (Set.range (fun m : ℕ => (stExtremal H (m+l) l : ℝ)/((m+l).choose l)))

private noncomputable def stMaximumDensity {h : ℕ} (H : STEdges h) (l : ℕ) : ℝ := by
  classical
  let F := H.powerset.filter fun S => 1 < S.card
  exact sSup ((fun S : STEdges h => (S.card - 1 : ℝ)/((S.biUnion id).card - l)) '' (F : Set (STEdges h)))

private lemma stChooseExcess (l : ℕ) (hl : 0 < l) (j : ℕ) :
    (Nat.choose (l+j) l : ℝ) - 1 = ∑ i ∈ Finset.range j, (Nat.choose (l+i) (l-1) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, Nat.choose_succ_left (l+j) l hl, Nat.cast_add, Finset.sum_range_succ, ← ih]
    ring

private lemma stChooseDensityMono (l : ℕ) (hl : 0 < l) :
    Monotone (fun j : ℕ => ((Nat.choose (l+(j+1)) l : ℝ)-1) / ((j+1 : ℕ) : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro j
  let m := j+1
  let A := fun i : ℕ => (Nat.choose (l+i) (l-1) : ℝ)
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.succ_pos j
  change ((Nat.choose (l+m) l : ℝ)-1)/(m:ℝ) ≤ ((Nat.choose (l+(m+1)) l : ℝ)-1)/((m+1:ℕ):ℝ)
  rw [stChooseExcess l hl m, stChooseExcess l hl (m+1)]
  conv_rhs => rw [Finset.sum_range_succ]
  change (∑ i ∈ Finset.range m, A i)/(m:ℝ) ≤
    ((∑ i ∈ Finset.range m, A i)+A m)/((m+1:ℕ):ℝ)
  rw [div_le_div_iff₀ hm (by positivity : (0:ℝ) < ((m+1:ℕ):ℝ))]
  have hs : (∑ i ∈ Finset.range m, A i) ≤ (m:ℝ)*A m := by
    calc
      _ ≤ ∑ _i ∈ Finset.range m, A m := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [A]
        exact_mod_cast Nat.choose_le_choose (l-1) (Nat.add_le_add_left (Finset.mem_range.mp hi).le l)
      _ = _ := by simp
  rw [Nat.cast_add, Nat.cast_one]
  nlinarith

def claim_11 : Prop :=
  ∀ h l : ℕ, 0 < l → l < h →
    (stMaximumDensity (stAllEdges h l) l)⁻¹ = ((h:ℝ)-l)/((h.choose l:ℝ)-1)

theorem prove_claim_11 : claim_11 := by
  classical
  intro h l hl hh
  let K := stAllEdges h l
  have hK : K.card = h.choose l := by simp [K,stAllEdges,Finset.card_powersetCard]
  have htwo : 1 < K.card := by
    rw [hK]
    have hm : l ≤ h-1 := by omega
    have hp := Nat.choose_pos (show l-1 ≤ h-1 by omega)
    have h₁ := Nat.choose_le_choose l hm
    rw [Nat.choose_self] at h₁
    have h' : h-1+1 = h := by omega
    rw [← h', Nat.choose_succ_left (h-1) l hl]
    omega
  let F := K.powerset.filter fun S => 1 < S.card
  let ρ := fun S : STEdges h => (S.card-1 : ℝ)/((S.biUnion id).card-l)
  have hb : BddAbove (ρ '' (F : Set (STEdges h))) := (F.finite_toSet.image ρ).bddAbove
  have hu : K.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin h)).erase v) (n := l-1) (by simp; omega)
    refine Finset.mem_biUnion.mpr ⟨insert v S, ?_, by simp⟩
    have hv : v ∉ S := fun hm => Finset.notMem_erase _ _ (hS hm)
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩
    rw [Finset.card_insert_of_notMem hv, hs]
    omega
  have hρ : ρ K ∈ ρ '' (F : Set (STEdges h)) :=
    ⟨K,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),htwo⟩,rfl⟩
  have he : stMaximumDensity K l = ρ K := by
    change sSup (ρ '' (F : Set (STEdges h))) = _
    apply le_antisymm _ (le_csSup hb hρ)
    apply csSup_le ⟨_,hρ⟩
    rintro _ ⟨S,hs,rfl⟩
    obtain ⟨hSK,hSC⟩ := Finset.mem_filter.mp (show S ∈ F from hs)
    let u := (S.biUnion id).card
    have hsub : S ⊆ (S.biUnion id).powersetCard l := by
      intro e he
      exact Finset.mem_powersetCard.mpr
        ⟨fun _ hv => Finset.mem_biUnion.mpr ⟨e,he,hv⟩,
          (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hSK he)).2⟩
    have hbound : S.card ≤ u.choose l := by
      simpa [u, Finset.card_powersetCard] using Finset.card_le_card hsub
    have hlu : l < u := by
      by_contra! h
      have hh' := Nat.choose_le_choose l h
      rw [Nat.choose_self] at hh'
      omega
    have huh : u ≤ h := by simpa [u] using Finset.card_le_univ (S.biUnion id)
    have hmono := stChooseDensityMono l hl (show u-l-1 ≤ h-l-1 by omega)
    have hu' : l+(u-l-1+1) = u := by omega
    have hh' : l+(h-l-1+1) = h := by omega
    have hrU : (↑(u-l-1) : ℝ)+1 = (u:ℝ)-l := by
      have heq : u-l-1+1 = u-l := by omega
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, heq, Nat.cast_sub hlu.le]
    have hrH : (↑(h-l-1) : ℝ)+1 = (h:ℝ)-l := by
      have heq : h-l-1+1 = h-l := by omega
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, heq, Nat.cast_sub hh.le]
    simp only [hu',hh',Nat.cast_add,Nat.cast_one,hrU,hrH] at hmono
    have hpos : (0:ℝ) < (u:ℝ)-l := sub_pos.mpr (by exact_mod_cast hlu)
    change (S.card-1 : ℝ)/((u:ℝ)-l) ≤ _
    simp only [ρ,hu,hK,Finset.card_univ,Fintype.card_fin]
    exact (div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hbound) _) hpos.le).trans hmono
  change (stMaximumDensity K l)⁻¹ = _
  simp only [he,ρ,hK,hu,Finset.card_univ,Fintype.card_fin,inv_div]

def claim_5 : Prop :=
  ∀ h n l : ℕ, ∀ H : STEdges h, stℓGraph l H → ∀ I : STEdges n, stℓGraph l I →
    (stHFree H I ↔ ∀ B ∈ stCopyHypergraph H n, ¬ B ⊆ I)

theorem prove_claim_5 : claim_5 := by
  classical
  intro h n l H _ I _
  unfold stHFree stCopyHypergraph
  constructor
  · intro hf B hB
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hB
    exact hf f
  · intro hf f
    exact hf (stCopyEdges H f) (Finset.mem_image_of_mem _ (Finset.mem_univ _))

def claim_6 : Prop :=
  ∀ h n l : ℕ, ∀ H : STEdges h, stℓGraph l H →
    (stHFreeFamily H n l).Nonempty →
      2^(stExtremal H n l) ≤ (stHFreeFamily H n l).card

private theorem stDownsetCard {α : Type*} [DecidableEq α] (Q : Finset (Finset α))
    (hQ : Q.Nonempty) (hsub : ∀ S ∈ Q, ∀ I ⊆ S, I ∈ Q) :
    2^(Q.sup Finset.card) ≤ Q.card := by
  obtain ⟨S, hS, hs⟩ := Finset.exists_mem_eq_sup _ hQ Finset.card
  have hi : S.powerset ⊆ Q := fun I hI => hsub S hS I (Finset.mem_powerset.mp hI)
  have hcard := Finset.card_le_card hi
  rwa [Finset.card_powerset, ← hs] at hcard

theorem prove_claim_6 : claim_6 := by
  classical
  intro h n l H _ hnon
  apply stDownsetCard _ hnon
  intro Q hQ I hi
  have hm := Finset.mem_filter.mp hQ
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hi.trans (Finset.mem_powerset.mp hm.1)),
    fun f hf => hm.2 f (hf.trans hi)⟩

def claim_7 : Prop :=
  ∀ h n l : ℕ, ∀ H : STEdges h, stℓGraph l H →
    ∀ F : Finset (STEdges n),
      (∀ I ∈ stHFreeFamily H n l, ∃ S ∈ F, I ⊆ S) →
      (stHFreeFamily H n l).card ≤ F.card*2^(F.sup Finset.card)

theorem prove_claim_7 : claim_7 := by
  classical
  intro h n l H _ F hf
  have hsub : stHFreeFamily H n l ⊆ F.biUnion Finset.powerset := by
    intro I hi
    obtain ⟨S, hS, hs⟩ := hf I hi
    exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_powerset.mpr hs⟩
  apply (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans _)
  calc
    _ ≤ ∑ U ∈ F, 2^(F.sup Finset.card) := by
      apply Finset.sum_le_sum
      intro U hU
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) (Finset.le_sup hU)
    _ = _ := by simp

def claim_4 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 2 ≤ H.card →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ N →
      ∃ F : Finset (STEdges N), ∃ Container : List (STEdges N) → STEdges N,
        (∀ C ∈ F, stℓGraph l C ∧ (stCopiesIn H C : ℝ) ≤ ε*(N:ℝ)^h ∧
          (C.card : ℝ) ≤ (stTuran H l+ε)*(N.choose l : ℝ)) ∧
        (F.card : ℝ) ≤ Real.exp (c*(N:ℝ)^((l:ℝ)-1/stMaximumDensity H l)*Real.log N) ∧
        (∀ I : STEdges N, stℓGraph l I → stHFree H I →
          ∃ T : List (STEdges N), (∀ S ∈ T, S ⊆ I) ∧ (T.length : ℝ) ≤ c ∧
            ((T.map Finset.card).sum : ℝ) ≤ c*(N:ℝ)^((l:ℝ)-1/stMaximumDensity H l) ∧
            I ⊆ Container T ∧ Container T ∈ F)

def claim_8 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 0 < H.card →
    ∃ error : ℕ → ℝ, Filter.Tendsto error Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop, ((stHFreeFamily H n l).card : ℝ) =
        (2:ℝ)^((stTuran H l+error n)*(n.choose l : ℝ))

private def stFourCycle : STEdges 4 := {{0,1}, {1,2}, {2,3}, {3,0}}

def claim_9 : Prop :=
  ∃ error : ℕ → ℝ, Filter.Tendsto error Filter.atTop (nhds 0) ∧
    ∀ᶠ n in Filter.atTop, ((stHFreeFamily stFourCycle n 2).card : ℝ) ≤
      (2:ℝ)^((300+error n)*(n:ℝ)^(3/2:ℝ))

private noncomputable def stInducedCopies {n : ℕ} (G : Finset (STEdges n)) (S : STEdges n) : ℕ :=
  (G.filter fun B => B ⊆ S).card

def claim_71 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 2 ≤ H.card →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ N →
      ∀ G : Finset (STEdges N), G ⊆ stCopyHypergraph H N → ε*(N:ℝ)^h ≤ (G.card : ℝ) →
      ∀ q : ℝ, (N:ℝ)^(-1/stMaximumDensity H l) ≤ q → q ≤ 1/c →
        ∃ F : Finset (STEdges N), ∃ C : List (STEdges N) → STEdges N,
          (∀ S ∈ F, stℓGraph l S ∧ (stInducedCopies G S : ℝ) ≤ ε*(N:ℝ)^h ∧
            (G = stCopyHypergraph H N → (S.card : ℝ) ≤ (stTuran H l+ε)*(N.choose l : ℝ))) ∧
          (F.card : ℝ) ≤ Real.exp (c*q*(N:ℝ)^l*Real.log N) ∧
          (∀ I : STEdges N, stℓGraph l I → (stInducedCopies G I : ℝ) < q^H.card*(N:ℝ)^h →
            ∃ T : List (STEdges N), (∀ S ∈ T, S ⊆ I) ∧ (T.length : ℝ) ≤ c ∧
              ((T.map Finset.card).sum : ℝ) ≤ c*q*(N:ℝ)^l ∧ I ⊆ C T ∧ C T ∈ F)

private noncomputable def stCopyCodegreeTerm {N : ℕ} (l r : ℕ) (G : Finset (STEdges N))
    (τ : ℝ) (j : ℕ) : ℝ :=
  (∑ v ∈ stAllEdges N l, (((((stAllEdges N l).powersetCard j).filter fun σ => v ∈ σ).sup
    (stInducedCopies G) : ℕ) : ℝ))/(τ^(j-1)*(r:ℝ)*G.card)

private noncomputable def stCopyCodegree {N : ℕ} (l r : ℕ) (G : Finset (STEdges N)) (τ : ℝ) : ℝ :=
  (2:ℝ)^(stTriangular r-1) *
    ∑ j ∈ Finset.range (r-1), (2:ℝ)^(-stTriangular (j+1))*stCopyCodegreeTerm l r G τ (j+2)

def claim_72 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 2 ≤ H.card →
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ G : Finset (STEdges N), G ⊆ stCopyHypergraph H N →
        ∀ α : ℝ, 0 < α → (G.card : ℝ) = α*(N:ℝ)^h →
          stCopyCodegree l H.card G (γ⁻¹*(N:ℝ)^(-1/stMaximumDensity H l)) ≤
            (2:ℝ)^(H.card^2)*(h.factorial:ℝ)*γ/α

def stLinearValue {F : Type} [Semiring F] {k r : ℕ}
    (A : Fin k → Fin r → F) (x : Fin r → F) : Fin k → F :=
  fun i => ∑ j, A i j*x j

def stSolutionFree {F : Type} [Semiring F] {k r : ℕ}
    (A : Fin k → Fin r → F) (b : Fin k → F) (I : Finset F) : Prop :=
  ∀ x : Fin r → F, (∀ j, x j ∈ I) → stLinearValue A x ≠ b

private noncomputable def stSolutionFreeFamily {F : Type} [Semiring F] {k r : ℕ}
    (A : Fin k → Fin r → F) (b : Fin k → F) (D : Finset F) : Finset (Finset F) := by
  classical
  exact D.powerset.filter (stSolutionFree A b)

private noncomputable def stLinearExtremal {F : Type} [Semiring F] {k r : ℕ}
    (A : Fin k → Fin r → F) (b : Fin k → F) (D : Finset F) : ℕ :=
  (stSolutionFreeFamily A b D).sup Finset.card

private def stAbundant {F : Type} [Semiring F] {k r : ℕ} (A : Fin k → Fin r → F) : Prop :=
  Function.Surjective (stLinearValue A) ∧
    ∀ i j : Fin r, i ≠ j → ∀ b : Fin k → F, ∃ x : Fin r → F,
      x i = 0 ∧ x j = 0 ∧ stLinearValue A x = b

private def stSublinear (f : ℕ → ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ => f n/n) Filter.atTop (nhds 0)

def claim_17 : Prop :=
  ∀ (F : Type) [CommRing F], ∀ k r : ℕ, 0 < r →
    ∀ (A : Fin k → Fin r → F) (b : Fin k → F) (D : Finset F),
      2^(stLinearExtremal A b D) ≤ (stSolutionFreeFamily A b D).card

theorem prove_claim_17 : claim_17 := by
  classical
  intro F _ k r hr A b D
  apply stDownsetCard
  · refine ⟨∅, Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    intro x hx
    exact (Finset.notMem_empty _ (hx ⟨0, hr⟩)).elim
  · intro S hS I hI
    have h := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hI.trans (Finset.mem_powerset.mp h.1)),
      fun x hx => h.2 x (fun j => hI (hx j))⟩

def claim_18 : Prop :=
  ∃ f : ℕ → ℝ, stSublinear f ∧
    ∀ (F : Type) [Field F] [Fintype F], ∀ k r : ℕ, 0 < r →
      ∀ (A : Fin k → Fin r → F) (b : Fin k → F), stAbundant A →
        ((stSolutionFreeFamily A b Finset.univ).card : ℝ) ≤
          (2:ℝ)^((stLinearExtremal A b Finset.univ : ℝ)+f (Fintype.card F))

def claim_19 : Prop :=
  ∀ k r : ℕ, 0 < r → ∀ A : Fin k → Fin r → ℤ,
    stAbundant (fun i j => (A i j : ℚ)) →
      ∃ g : ℕ → ℝ, stSublinear g ∧ ∀ N : ℕ, ∀ b : Fin k → ℤ,
        let D := Finset.Icc 1 (N : ℤ)
        ((stSolutionFreeFamily A b D).card : ℝ) ≤
          (2:ℝ)^((stLinearExtremal A b D : ℝ)+g N)

private def stSumFreeCoefficient (i : Fin 1) (j : Fin 3) : ℤ :=
  if j.val = 2 then -1 else 1

def claim_20 : Prop :=
  ∃ e : ℕ → ℝ, stSublinear e ∧ ∀ᶠ (n : ℕ) in Filter.atTop,
    let D := Finset.Icc 1 (n : ℤ)
    ((stSolutionFreeFamily stSumFreeCoefficient (fun _ => 0) D).card : ℝ) =
      (2:ℝ)^((n:ℝ)/2+e n)

abbrev STEdgeType (n l : ℕ) := {a : Finset (Fin n) // a.card = l}

private noncomputable def stAllowedColors {α : Type*} [DecidableEq α]
    (R B : Finset α) (a : α) : Finset Bool :=
  Finset.univ.filter (fun b => if b then a ∈ R else a ∈ B)

private noncomputable def stTemplateProbability {α : Type*} [DecidableEq α] [Fintype α]
    (R B : Finset α) (p : ℝ) : ℝ :=
  ∑ c ∈ Fintype.piFinset (stAllowedColors R B), ∏ a, if c a then p else 1-p

private noncomputable def stTemplateCost {α : Type*} [DecidableEq α] (R B : Finset α) (p : ℝ) : ℝ :=
  -((R \ B).card : ℝ)*Real.logb 2 p-((B \ R).card : ℝ)*Real.logb 2 (1-p)

def claim_13 : Prop :=
  ∀ n l : ℕ, ∀ R B : Finset (STEdgeType n l), R ∪ B = Finset.univ →
    ∀ p : ℝ, 0 < p → p < 1 →
      stTemplateProbability R B p = (2:ℝ)^(-stTemplateCost R B p)

theorem prove_claim_13 : claim_13 := by
  classical
  intro n l R B h p hp hlt
  unfold stTemplateProbability
  rw [← Finset.prod_univ_sum (κ := fun _ => Bool) (stAllowedColors R B)
    (fun _ b => if b then p else 1-p)]
  have hsum (a : STEdgeType n l) :
      (∑ b ∈ stAllowedColors R B a, if b then p else 1-p) =
        (if a ∈ R \ B then p else 1)*(if a ∈ B \ R then 1-p else 1) := by
    have hab : a ∈ R ∨ a ∈ B := Finset.mem_union.mp (by rw [h]; exact Finset.mem_univ _)
    simp only [stAllowedColors, Finset.sum_filter, Fintype.sum_bool, Finset.mem_sdiff]
    by_cases ha : a ∈ R <;> by_cases hb : a ∈ B <;> simp_all <;> ring
  simp only [hsum, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_const]
  have hlog (x : ℝ) (hx : 0 < x) (m : ℕ) : (2:ℝ)^((m:ℝ)*Real.logb 2 x) = x^m := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_natCast]
  rw [show -stTemplateCost R B p = ((R \ B).card : ℝ)*Real.logb 2 p +
      ((B \ R).card : ℝ)*Real.logb 2 (1-p) by unfold stTemplateCost; ring]
  rw [Real.rpow_add (by norm_num), hlog p hp, hlog (1-p) (by linarith)]

private def stOneBased (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun v => v.val+1, fun a b h => Fin.ext (by
    change a.val+1 = b.val+1 at h
    omega)⟩

private noncomputable def stSidonSets (n : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter
    (fun S => stSidon (S.map (stOneBased n)))

def claim_23 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ((stSidonSets n).card : ℝ) ≤ (2:ℝ)^(c*Real.sqrt n*Real.log n)

def claim_24 : Prop :=
  ∃ a b : ℕ → ℝ,
    Filter.Tendsto a Filter.atTop (nhds 0) ∧ Filter.Tendsto b Filter.atTop (nhds 0) ∧
    ∀ᶠ n in Filter.atTop,
      (2:ℝ)^((1.16+a n)*Real.sqrt n) ≤ ((stSidonSets n).card : ℝ) ∧
        ((stSidonSets n).card : ℝ) ≤ (2:ℝ)^((55+b n)*Real.sqrt n)

theorem prove_claim_23 : claim_23 := by
  classical
  refine ⟨12, by norm_num, 16, ?_⟩
  intro n hn
  let q := Real.sqrt n
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hq₂ : q^2 = n := Real.sq_sqrt hnp.le
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq4 : 4 ≤ q := by
    by_contra! ht
    nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 4+q by linarith)]
  let θ := 3/q
  have ht0 : 0 < θ := by dsimp [θ]; positivity
  have ht1 : θ ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hnq : (n:ℝ)*θ = 3*q := by
    dsimp [θ]
    field_simp
    rw [← hq₂]
  have hcard (S : Finset (Fin n)) (hS : S ∈ stSidonSets n) : (S.card : ℝ) ≤ 3*q := by
    have hA : S.map (stOneBased n) ⊆ Finset.Icc 1 n := by
      intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_Icc.mpr ⟨by change 1 ≤ v.val+1; omega, by change v.val+1 ≤ n; omega⟩
    have h := prove_claim_21 n (S.map (stOneBased n)) hA (Finset.mem_filter.mp hS).2
    rw [Finset.card_map] at h
    have hm : (S.card : ℝ) ≤ ⌈Real.sqrt (2*(n:ℝ))⌉₊ := by exact_mod_cast h
    have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2*(n:ℝ)))
    have hs : Real.sqrt (2*(n:ℝ)) ≤ 2*q := by
      have hs₂ := Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity)
      have hs₀ := Real.sqrt_nonneg (2*(n:ℝ))
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < Real.sqrt (2*(n:ℝ))+2*q by linarith)]
    linarith
  let W := ((Finset.univ : Finset (Fin n)).powerset.filter fun A => (A.card : ℝ) ≤ 3*q)
  have hsub : stSidonSets n ⊆ W := fun S hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcard S hS⟩
  have hW : (W.card : ℝ) ≤ Real.exp (3*q*(1+Real.log (1/θ))) := by
    simpa [W, hnq] using (powerSumBound (α := Fin n) θ ht0.le ht1)
  have hnq' : q ≤ n := by nlinarith
  have hr : 1/θ ≤ n := by
    dsimp [θ]
    rw [one_div_div]
    exact (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have hlog := Real.log_le_log (by positivity : 0 < 1/θ) hr
  have hlogn : 1 ≤ Real.log n := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_three]
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hW.trans ?_)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  calc
    3*q*(1+Real.log (1/θ)) ≤ 6*q*Real.log n := by
      have hmul := mul_le_mul_of_nonneg_left (show 1+Real.log (1/θ) ≤ 2*Real.log n from by linarith)
        (show 0 ≤ 3*q by positivity)
      linarith
    _ ≤ Real.log 2*(12*q*Real.log n) := by
      have hmul := mul_le_mul_of_nonneg_right hlog2 (show 0 ≤ 12*q*Real.log n by positivity)
      linarith

open scoped Topology

private lemma stQuadraticPairs {F : Type} [Field F] (a b c d : F)
    (hs : a+b=c+d) (hp : a*b=c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have h : (c-a)*(c-b) = 0 := by linear_combination hp-c*hs
  rcases mul_eq_zero.mp h with h | h
  · have he := sub_eq_zero.mp h
    left
    exact ⟨he.symm, by rw [he] at hs; exact add_left_cancel hs⟩
  · have he := sub_eq_zero.mp h
    right
    exact ⟨by rw [he,add_comm a b] at hs; exact add_left_cancel hs, he.symm⟩

private lemma stOddSidonPrime (p : ℕ) (hp : p.Prime) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (p^2) ∧ stSidon S ∧ S.card = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p 2
  letI : Fintype K := Fintype.ofFinite K
  let i : ZMod p →+* K := algebraMap (ZMod p) K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let θ := (g : K)
  have hD : orderOf g = p^2-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
    exact congrArg (fun n : ℕ => n-1) (GaloisField.card p 2 (by decide))
  have hp2 : 2 ≤ p := hp.two_le
  have hpSq : p < p^2 := by nlinarith
  have hnot (a : ZMod p) : θ ≠ i a := by
    intro h
    have ha : a ≠ 0 := fun h0 => Units.ne_zero g (by simpa [h0,θ] using h)
    have hu : g^(p-1) = 1 := by
      apply Units.ext
      change θ^(p-1) = 1
      rw [h, ← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
    have hdiv := orderOf_dvd_of_pow_eq_one hu
    rw [hD] at hdiv
    have hle := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
    omega
  have hθ (a b : ZMod p) (h : i a*θ+i b = 0) : a = 0 := by
    by_contra hn
    have hi : i a ≠ 0 := fun ha => hn (i.injective (by simpa only [map_zero] using ha))
    apply hnot (-b/a)
    rw [map_div₀, map_neg, eq_div_iff hi]
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left h
  have hx (a : ZMod p) : ∃ x : ℕ, x < p^2-1 ∧ θ^x = θ+i a := by
    have hne : θ+i a ≠ 0 := fun h => hnot (-a) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h)
    let u : Kˣ := Units.mk0 (θ+i a) hne
    obtain ⟨k,hk⟩ := (mem_powers_iff_mem_zpowers.mpr (hg u))
    refine ⟨k % (p^2-1), Nat.mod_lt _ (by omega), ?_⟩
    rw [← hD]
    have he : g^(k % orderOf g) = u := (pow_mod_orderOf g k).trans hk
    exact congrArg (fun v : Kˣ => (v:K)) he
  choose f hf hval using hx
  let F (a : ZMod p) := f a+1
  have hi : Function.Injective F := by
    intro a b h
    have h' : f a = f b := by dsimp [F] at h; omega
    apply i.injective
    exact add_left_cancel ((hval a).symm.trans (h' ▸ hval b))
  let S := (Finset.univ : Finset (ZMod p)).image F
  refine ⟨S, ?_, ?_, by simp [S, Finset.card_image_of_injective _ hi]⟩
  · intro n hn
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr (by dsimp [F]; have := hf a; omega)
  · intro w hw x hx y hy z hz hsum
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hz
    have hsum' : f a+f b=f c+f d := by dsimp [F] at hsum; omega
    have he : (θ+i a)*(θ+i b) = (θ+i c)*(θ+i d) := by
      rw [← hval a, ← hval b, ← hval c, ← hval d, ← pow_add, ← pow_add, hsum']
    have he' : i (a+b-(c+d))*θ + i (a*b-c*d) = 0 := by
      rw [map_sub, map_add, map_add, map_sub, map_mul, map_mul]
      linear_combination he
    have h1 : a+b = c+d := sub_eq_zero.mp (hθ _ _ he')
    have h2 : a*b = c*d := by
      rw [h1, sub_self, map_zero, zero_mul, zero_add] at he'
      exact sub_eq_zero.mp (i.injective (by simpa using he'))
    rcases stQuadraticPairs a b c d h1 h2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · ext e; simp [or_comm]

private lemma stSidonTransferToFin (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 n) :
    ∃ U : Finset (Fin n), U.map (stOneBased n) = S := by
  classical
  let U := Finset.univ.filter (fun v : Fin n => v.val+1 ∈ S)
  refine ⟨U, ?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hu).2
  · intro hx
    have hn := Finset.mem_Icc.mp (hS hx)
    let v : Fin n := ⟨x-1,by omega⟩
    have hv : v.val+1 = x := by dsimp [v]; omega
    exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv.symm ▸ hx⟩,hv⟩

def claim_22 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (2:ℝ)^((1-ε)*Real.sqrt n) ≤ ((stSidonSets n).card : ℝ)

theorem prove_claim_22 : claim_22 := by
  classical
  intro ε hε
  obtain ⟨x₀,hx₀⟩ := Filter.eventually_atTop.mp (Nat.eventually_exists_prime_mem_Ioc_sub hε)
  refine ⟨⌈(|x₀|:ℝ)^2⌉₊, ?_⟩
  intro n hn
  have hn₀ : x₀ ≤ Real.sqrt n := by
    have h : |x₀|^2 ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    calc
      x₀ ≤ |x₀| := le_abs_self _
      _ = Real.sqrt (|x₀|^2) := by rw [Real.sqrt_sq_eq_abs,abs_abs]
      _ ≤ _ := Real.sqrt_le_sqrt h
  obtain ⟨p,hp,hpl,hpu⟩ := hx₀ _ hn₀
  obtain ⟨S,hS,hs,hc⟩ := stOddSidonPrime p hp
  have hf : p^2 ≤ n := by
    have h : (p:ℝ)^2 ≤ n := by
      have h₀ := Real.sqrt_nonneg (n:ℝ)
      have h₁ := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr hpu) (show 0 ≤ Real.sqrt n+(p:ℝ) by positivity)]
    exact_mod_cast h
  have hsub : S ⊆ Finset.Icc 1 n := fun x hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hS hx)).1,(Finset.mem_Icc.mp (hS hx)).2.trans hf⟩
  obtain ⟨U,hU⟩ := stSidonTransferToFin n S hsub
  have hup : U.powerset ⊆ stSidonSets n := by
    intro V hv
    have hVU := Finset.mem_powerset.mp hv
    have hvS : V.map (stOneBased n) ⊆ S := hU ▸ Finset.map_subset_map.mpr hVU
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    exact fun a ha b hb c hc d hd hh => hs a (hvS ha) b (hvS hb) c (hvS hc) d (hvS hd) hh
  have hcard := Finset.card_le_card hup
  have he : U.card = p := by rw [← hc, ← hU, Finset.card_map]
  rw [Finset.card_powerset,he] at hcard
  calc
    _ ≤ (2:ℝ)^(p:ℝ) := (Real.rpow_le_rpow_left_iff (by norm_num)).mpr hpl.le
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast hcard

structure STTemplate (n l : ℕ) where
  red : Finset (STEdgeType n l)
  blue : Finset (STEdgeType n l)

private def stTemplateEntire {n l : ℕ} (C : STTemplate n l) : Prop :=
  C.red ∪ C.blue = Finset.univ

private def stMappedEdge {h n l : ℕ} (f : Fin h ↪ Fin n)
    (σ : STEdgeType h l) : STEdgeType n l :=
  ⟨σ.val.map f, by rw [Finset.card_map]; exact σ.property⟩

private noncomputable def stGraphAsTemplate {n l : ℕ} (G : STEdges n) : STTemplate n l :=
  ⟨Finset.univ.filter fun e => e.val ∈ G, Finset.univ.filter fun e => e.val ∉ G⟩

private def stColoredCopy {h n l : ℕ} (H : STEdges h) (C : STTemplate n l) (f : Fin h ↪ Fin n) : Prop :=
  ∀ σ : STEdgeType h l,
    (σ.val ∈ H → stMappedEdge f σ ∈ C.red) ∧
    (σ.val ∉ H → stMappedEdge f σ ∈ C.blue)

private def stInducedHFree {h n l : ℕ} (H : STEdges h) (I : STEdges n) : Prop :=
  ∀ f : Fin h ↪ Fin n, ¬ stColoredCopy H (stGraphAsTemplate (l := l) I) f

private def stContainedInTemplate {n l : ℕ} (I : STEdges n) (C : STTemplate n l) : Prop :=
  ∀ σ : STEdgeType n l, (σ.val ∈ I → σ ∈ C.red) ∧ (σ.val ∉ I → σ ∈ C.blue)

private noncomputable def stColoredCopies {h n l : ℕ} (H : STEdges h) (C : STTemplate n l) : ℕ := by
  classical
  let F := (Finset.univ : Finset (Fin h ↪ Fin n)).filter (stColoredCopy H C)
  exact (F.image (fun f => ((Finset.univ : Finset (Fin h)).map f, stCopyEdges H f))).card

private noncomputable def stHex {h : ℕ} (H : STEdges h) (n l : ℕ) (p : ℝ) : ℝ :=
  sInf {x | ∃ C : STTemplate n l, stTemplateEntire C ∧
    (∀ f : Fin h ↪ Fin n, ¬ stColoredCopy H C f) ∧ x = stTemplateCost C.red C.blue p}

private noncomputable def stHp {h : ℕ} (H : STEdges h) (l : ℕ) (p : ℝ) : ℝ :=
  sSup (Set.range (fun j : ℕ => stHex H (j+l) l p/((j+l).choose l)))

private noncomputable def stRandomEdges {n l : ℕ} (c : STEdgeType n l → Bool) : STEdges n :=
  (Finset.univ.filter fun e => c e).map ⟨Subtype.val, Subtype.val_injective⟩

private noncomputable def stRandomEvent (n l : ℕ) (p : ℝ) (event : STEdges n → Prop) : ℝ := by
  classical
  exact ∑ c : STEdgeType n l → Bool, if event (stRandomEdges c) then
    (∏ a, if c a then p else 1-p) else 0

def claim_10 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 2 ≤ h.choose l →
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ F : Finset (STTemplate N l),
        (∀ I : STEdges N, stℓGraph l I → stInducedHFree (l := l) H I →
          ∃ C ∈ F, stContainedInTemplate I C) ∧
        (∀ C ∈ F, (stColoredCopies H C : ℝ) ≤ ε*(N:ℝ)^h) ∧
        (F.card : ℝ) ≤ Real.exp (c*(N:ℝ)^((l:ℝ)-((h:ℝ)-l)/((h.choose l:ℝ)-1))*Real.log N)

private def stFourPath : STEdges 4 := {{0,1}, {1,2}, {2,3}}

def claim_12 : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    (((stAllEdges n 2).powerset.filter (stInducedHFree (l := 2) stFourPath)).card : ℝ) ≤ (n:ℝ)^(C*n)

def claim_16 : Prop :=
  ∀ h l : ℕ, l ≤ h → ∀ H : STEdges h, stℓGraph l H →
    ∀ p : ℝ, 0 < p → p < 1 → ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        stRandomEvent n l p (stInducedHFree (l := l) H) =
          (2:ℝ)^(-(stHp H l p+e n)*(n.choose l : ℝ))

def claim_73 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 0 < H.card → ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, N₀ ≤ N → ∀ C : STEdges N,
      stℓGraph l C → (stCopiesIn H C : ℝ) ≤ η*(N:ℝ)^h →
        (C.card : ℝ) ≤ (stTuran H l+ε)*(N.choose l : ℝ)

def claim_74 : Prop :=
  ∀ h l : ℕ, l ≤ h → ∀ H : STEdges h, stℓGraph l H →
    ∀ ε p : ℝ, 0 < ε → ε < 1 → 0 < p → p < 1 →
      ∃ N₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, N₀ ≤ N → ∀ C : STTemplate N l,
        stTemplateEntire C → (stColoredCopies H C : ℝ) ≤ η*(N:ℝ)^h →
        (stHp H l p-ε)*(N.choose l : ℝ) ≤ stTemplateCost C.red C.blue p

def claim_26 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 2 ≤ H.card →
    ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → c*(N:ℝ)^(-1/stMaximumDensity H l) ≤ p →
        1-Real.exp (-γ^3*p*(N.choose l : ℝ)/512) <
          stRandomEvent N l p (fun G =>
            ∀ I ⊆ G, stHFree H I → (I.card : ℝ) ≤ (stTuran H l+γ)*p*(N.choose l:ℝ))

def claim_25 : Prop :=
  ∀ h l : ℕ, ∀ H : STEdges h, stℓGraph l H → 2 ≤ H.card →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      0 < stRandomEvent N l p (fun G =>
        ∃ I ⊆ G, stHFree H I ∧ (I.card : ℝ) = p*stExtremal H N l)

theorem refute_claim_25 : ¬ claim_25 := by
  classical
  intro h
  let H : STEdges 3 := {{0,1},{1,2}}
  have hH : stℓGraph 2 H := by
    intro e he
    have hm : e = ({0,1}:Finset (Fin 3)) ∨ e = {1,2} := by simpa [H] using he
    rcases hm with rfl | rfl <;> decide
  have hh : H.card = 2 := by decide
  obtain ⟨N₀,hN₀⟩ := h 3 2 H hH (by omega)
  let N := max 2 N₀
  have hN : 2 ≤ N := le_max_left _ _
  let v : Fin N := ⟨0,by omega⟩
  let w : Fin N := ⟨1,by omega⟩
  have hvw : v ≠ w := by intro he; have h := congrArg Fin.val he; change (0:ℕ) = 1 at h; omega
  let D : STEdges N := {{v,w}}
  have hDE : D ∈ stHFreeFamily H N 2 := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro e he
      obtain rfl := Finset.mem_singleton.mp he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem (by simpa using hvw),Finset.card_singleton]⟩
    · intro f hf
      have hc := Finset.card_le_card hf
      rw [stCopyEdges, Finset.card_map, hh, show D.card = 1 by simp [D]] at hc
      omega
  let k := stExtremal H N 2
  have hk : 1 ≤ k := by
    have hD : D.card = 1 := Finset.card_singleton _
    rw [← hD]
    exact Finset.le_sup (f := Finset.card) hDE
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  let p : ℝ := 1-1/(2*k)
  have hk0 : 0 < (k:ℝ) := zero_lt_one.trans_le hkR
  have hp : 0 < p := by
    have h : (1:ℝ)/(2*k) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [p]
    linarith
  have hlt : p < 1 := by
    have hdiv : (0:ℝ) < 1/(2*k) := by positivity
    dsimp [p]
    linarith
  have hpK : p*k = (k:ℝ)-1/2 := by
    dsimp [p]
    field_simp
  have hf (I : STEdges N) : (I.card : ℝ) ≠ p*k := by
    intro h
    rw [hpK] at h
    have hl : I.card < k := by exact_mod_cast (show (I.card:ℝ) < k by linarith)
    have hr : (I.card:ℝ)+1 ≤ k := by exact_mod_cast (show I.card+1 ≤ k by omega)
    linarith
  have hp0 := hN₀ N (le_max_right _ _) p hp hlt
  have hevent (G : STEdges N) :
      ¬ ∃ I ⊆ G, stHFree H I ∧ (I.card:ℝ) = p*stExtremal H N 2 := by
    rintro ⟨I,_,_,hi⟩
    exact hf I hi
  simp [stRandomEvent,hevent] at hp0

private noncomputable def stRandomSubsetEvent (n : ℕ) (p : ℝ) (event : Finset (Fin n) → Prop) : ℝ := by
  classical
  exact ∑ c : Fin n → Bool, if event (Finset.univ.filter fun i => c i) then
    (∏ i, if c i then p else 1-p) else 0

private def stHasProgression {n : ℕ} (l : ℕ) (A : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < l, ∃ v ∈ A, v.val+1 = a+d*i

def claim_27 : Prop :=
  ∀ l : ℕ, 3 ≤ l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ η : ℝ, 0 < η → ∃ n₀ : ℕ, ∀ N : ℕ, n₀ ≤ N →
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 → c*(N:ℝ)^(-1/((l:ℝ)-1)) ≤ p →
      1-η ≤ stRandomSubsetEvent N p (fun X =>
        ∀ A ⊆ X, (A.card : ℝ) = ε*X.card → stHasProgression l A)

private noncomputable def stRestrictTemplate {n m l : ℕ} (C : STTemplate m l)
    (f : Fin n ↪ Fin m) : STTemplate n l :=
  ⟨Finset.univ.filter (fun σ => stMappedEdge f σ ∈ C.red),
   Finset.univ.filter (fun σ => stMappedEdge f σ ∈ C.blue)⟩

private lemma stMappedEdge_inj {n m l : ℕ} (f : Fin n ↪ Fin m) :
    Function.Injective (stMappedEdge (l := l) f) := by
  intro a b h
  exact Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))

private lemma stMappedEdge_comp {h n m l : ℕ} (f : Fin h ↪ Fin n) (g : Fin n ↪ Fin m)
    (σ : STEdgeType h l) : stMappedEdge (f.trans g) σ = stMappedEdge g (stMappedEdge f σ) := by
  apply Subtype.ext
  exact (Finset.map_map f g σ.val).symm

private lemma stRestrict_admissible {h n m l : ℕ} (H : STEdges h) (C : STTemplate m l)
    (f : Fin n ↪ Fin m) (ht : stTemplateEntire C)
    (hH : ∀ g : Fin h ↪ Fin m, ¬ stColoredCopy H C g) :
    stTemplateEntire (stRestrictTemplate C f) ∧
      ∀ g : Fin h ↪ Fin n, ¬ stColoredCopy H (stRestrictTemplate C f) g := by
  classical
  constructor
  · unfold stTemplateEntire at *
    ext σ
    have h : stMappedEdge f σ ∈ C.red ∪ C.blue := ht.symm ▸ Finset.mem_univ _
    simp [stRestrictTemplate, Finset.mem_union.mp h]
  · intro g hg
    apply hH (g.trans f)
    intro σ
    obtain ⟨hr,hb⟩ := hg σ
    rw [stMappedEdge_comp]
    exact ⟨fun h => (Finset.mem_filter.mp (hr h)).2,
      fun h => (Finset.mem_filter.mp (hb h)).2⟩

private lemma stRestrict_count {n l : ℕ} (T : Finset (STEdgeType (n+1) l)) (v : Fin (n+1)) :
    ((Finset.univ : Finset (STEdgeType n l)).filter (fun σ => stMappedEdge v.succAboveEmb σ ∈ T)).card =
        (T.filter (fun σ => v ∉ σ.val)).card := by
  classical
  let f := v.succAboveEmb
  let R := (Finset.univ : Finset (STEdgeType n l)).filter (fun σ => stMappedEdge f σ ∈ T)
  change R.card = _
  have he : R.image (stMappedEdge f) = T.filter (fun σ => v ∉ σ.val) := by
    ext s
    constructor
    · intro hs
      obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hs
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ).2, ?_⟩
      intro h
      obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
      exact Fin.succAbove_ne v u hu
    · intro hs
      obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hs
      let U := (Finset.univ : Finset (Fin n)).filter (fun u => f u ∈ s.val)
      have hU : U.map f = s.val := by
        ext a
        constructor
        · intro ha
          obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
          exact (Finset.mem_filter.mp hi).2
        · intro ha
          have hav : a ≠ v := fun h => hn (h ▸ ha)
          obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hav
          have hi' : f i = a := hi
          exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'.symm ▸ ha⟩,hi'⟩
      have hl : U.card = l := by rw [← Finset.card_map f, hU, s.property]
      let σ : STEdgeType n l := ⟨U,hl⟩
      have hσ : stMappedEdge f σ = s := Subtype.ext hU
      exact Finset.mem_image.mpr ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hσ.symm ▸ hs⟩,hσ⟩
  rw [← he, Finset.card_image_of_injective _ (stMappedEdge_inj f)]

private lemma stDeleteCountSum {n l : ℕ} (T : Finset (STEdgeType (n+1) l)) :
    ∑ v : Fin (n+1), (T.filter (fun σ => v ∉ σ.val)).card = T.card*(n+1-l) := by
  classical
  have h (v : Fin (n+1)) : (T.filter (fun σ => v ∉ σ.val)).card =
      ∑ σ ∈ T, if v ∉ σ.val then 1 else 0 := by rw [← Finset.sum_filter]; simp
  simp only [h]
  rw [Finset.sum_comm]
  have hh (σ : STEdgeType (n+1) l) : (∑ v : Fin (n+1), if v ∉ σ.val then (1:ℕ) else 0) = n+1-l := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [show (Finset.univ.filter (fun v => v ∉ σ.val)) = Finset.univ \ σ.val by ext v; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, σ.property]
  simp only [hh, Finset.sum_const, smul_eq_mul]

private lemma stDeleteCostSum {n l : ℕ} (C : STTemplate (n+1) l) (p : ℝ) :
    (∑ v : Fin (n+1), stTemplateCost (stRestrictTemplate C v.succAboveEmb).red
      (stRestrictTemplate C v.succAboveEmb).blue p) = ((n+1-l : ℕ):ℝ)*stTemplateCost C.red C.blue p := by
  classical
  have hred (v : Fin (n+1)) :
      ((stRestrictTemplate C v.succAboveEmb).red \ (stRestrictTemplate C v.succAboveEmb).blue).card =
      ((C.red \ C.blue).filter (fun σ => v ∉ σ.val)).card := by
    rw [← stRestrict_count]
    congr 1
    ext σ
    simp [stRestrictTemplate]
  have hblue (v : Fin (n+1)) :
      ((stRestrictTemplate C v.succAboveEmb).blue \ (stRestrictTemplate C v.succAboveEmb).red).card =
      ((C.blue \ C.red).filter (fun σ => v ∉ σ.val)).card := by
    rw [← stRestrict_count]
    congr 1
    ext σ
    simp [stRestrictTemplate]
  simp only [stTemplateCost,hred,hblue,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_neg_distrib]
  rw [← Nat.cast_sum, ← Nat.cast_sum, stDeleteCountSum, stDeleteCountSum, Nat.cast_mul, Nat.cast_mul]
  ring

def claim_14 : Prop :=
  ∀ h l : ℕ, l ≤ h → ∀ H : STEdges h, stℓGraph l H →
    ∀ p : ℝ, 0 < p → p < 1 → ∀ n : ℕ, l ≤ n →
      ((n+1 : ℝ)-l)*stHex H (n+1) l p ≥ (n+1 : ℝ)*stHex H n l p

theorem prove_claim_14 : claim_14 := by
  classical
  intro h l hl H hH p hp hlt n hn
  let W (m : ℕ) := {x : ℝ | ∃ C : STTemplate m l, stTemplateEntire C ∧
    (∀ f : Fin h ↪ Fin m, ¬ stColoredCopy H C f) ∧ x = stTemplateCost C.red C.blue p}
  have hcost (m : ℕ) : BddBelow (W m) := by
    refine ⟨0,?_⟩
    rintro z ⟨C,_,_,rfl⟩
    have hR := Real.logb_nonpos (b := 2) (by norm_num) hp.le hlt.le
    have hB := Real.logb_nonpos (b := 2) (by norm_num) (by linarith : 0 ≤ 1-p) (by linarith : 1-p ≤ 1)
    unfold stTemplateCost
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (C.red \ C.blue).card) hR,
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (C.blue \ C.red).card) hB]
  have hnon (m : ℕ) : (W m).Nonempty := by
    have hV : Nonempty (STEdgeType h l) := by
      obtain ⟨σ, hσ, hc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin h))) (by simpa using hl)
      exact ⟨⟨σ,hc⟩⟩
    by_cases he : H.Nonempty
    · obtain ⟨σ,hσ⟩ := he
      let e : STEdgeType h l := ⟨σ,hH σ hσ⟩
      refine ⟨_, ⟨∅,Finset.univ⟩, by simp [stTemplateEntire], ?_, rfl⟩
      intro f hf
      exact Finset.notMem_empty _ ((hf e).1 hσ)
    · let e := Classical.choice hV
      refine ⟨_, ⟨Finset.univ,∅⟩, by simp [stTemplateEntire], ?_, rfl⟩
      intro f hf
      exact Finset.notMem_empty _ ((hf e).2 (fun hm => he ⟨_,hm⟩))
  have hr : 0 < (n+1 : ℝ)-l := by
    have h : (l:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [mul_comm ((n+1 : ℝ)-l)]
  apply (div_le_iff₀ hr).mp
  change (n+1 : ℝ)*stHex H n l p/((n+1 : ℝ)-l) ≤ sInf (W (n+1))
  apply le_csInf (hnon _)
  rintro z ⟨C,hC,hHf,rfl⟩
  apply (div_le_iff₀ hr).mpr
  have hb (v : Fin (n+1)) : stHex H n l p ≤
      stTemplateCost (stRestrictTemplate C v.succAboveEmb).red (stRestrictTemplate C v.succAboveEmb).blue p := by
    have hh := stRestrict_admissible H C v.succAboveEmb hC hHf
    exact csInf_le (hcost n) ⟨_, hh.1, hh.2, rfl⟩
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1)))) (fun v _ => hb v)
  rw [stDeleteCostSum] at hs
  simpa [Nat.cast_sub (show l ≤ n+1 by omega), nsmul_eq_mul, mul_comm] using hs

def claim_15 : Prop :=
  ∀ h l : ℕ, l ≤ h → ∀ H : STEdges h, stℓGraph l H →
    ∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto (fun j : ℕ => stHex H (j+l) l p / ((j+l).choose l))
        Filter.atTop (nhds (stHp H l p))

theorem prove_claim_15 : claim_15 := by
  classical
  intro h l hl H hH p hp hlt
  let f (j : ℕ) := stHex H (j+l) l p / ((j+l).choose l : ℝ)
  change Filter.Tendsto f Filter.atTop (nhds (⨆ j, f j))
  apply tendsto_atTop_ciSup
  · apply monotone_nat_of_le_succ
    intro j
    let n := j+l
    have hn : l ≤ n := Nat.le_add_left _ _
    have hN : l ≤ n+1 := by omega
    have h1 : (0:ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hn
    have h2 : (0:ℝ) < (n+1).choose l := by exact_mod_cast Nat.choose_pos hN
    have hn1 : (0:ℝ) < n+1 := by positivity
    have hch := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_mul_succ_eq n l)
    push_cast [Nat.cast_sub hN] at hch
    have hav := prove_claim_14 h l hl H hH p hp hlt n hn
    have hdiv := (div_le_div_iff₀ h1 h2).mpr (show
        stHex H n l p * ((n+1).choose l : ℝ) ≤ stHex H (n+1) l p * (n.choose l : ℝ) by
      apply le_of_mul_le_mul_right _ hn1
      calc
        _ = ((n+1).choose l : ℝ) * ((n+1 : ℝ)*stHex H n l p) := by ring
        _ ≤ ((n+1).choose l : ℝ) * (((n+1 : ℝ)-l)*stHex H (n+1) l p) :=
          mul_le_mul_of_nonneg_left hav h2.le
        _ = _ := by linear_combination stHex H (n+1) l p * (-hch))
    simpa [f,n,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hdiv
  · refine ⟨max (-Real.logb 2 p) (-Real.logb 2 (1-p)), ?_⟩
    rintro _ ⟨j,rfl⟩
    let n := j+l
    have hn : l ≤ n := Nat.le_add_left _ _
    have hpos : (0:ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos hn
    have hCard : Fintype.card (STEdgeType n l) = n.choose l := by
      simp [STEdgeType, Fintype.card_subtype, Finset.powersetCard]
    let W := {x : ℝ | ∃ C : STTemplate n l, stTemplateEntire C ∧
      (∀ f : Fin h ↪ Fin n, ¬ stColoredCopy H C f) ∧ x = stTemplateCost C.red C.blue p}
    have hcost : BddBelow W := by
      refine ⟨0,?_⟩
      rintro z ⟨C,_,_,rfl⟩
      have hR := Real.logb_nonpos (b := 2) (by norm_num) hp.le hlt.le
      have hB := Real.logb_nonpos (b := 2) (by norm_num) (by linarith : 0 ≤ 1-p) (by linarith : 1-p ≤ 1)
      unfold stTemplateCost
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (C.red \ C.blue).card) hR,
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (C.blue \ C.red).card) hB]
    change stHex H n l p / (n.choose l : ℝ) ≤ _
    apply (div_le_iff₀ hpos).mpr
    change sInf W ≤ _
    by_cases he : H.Nonempty
    · obtain ⟨σ,hσ⟩ := he
      let e : STEdgeType h l := ⟨σ,hH σ hσ⟩
      have hm : stTemplateCost (∅ : Finset (STEdgeType n l)) Finset.univ p ∈ W := by
        refine ⟨⟨∅,Finset.univ⟩, by simp [stTemplateEntire], ?_, rfl⟩
        intro f hf
        exact Finset.notMem_empty _ ((hf e).1 hσ)
      apply (csInf_le hcost hm).trans
      simpa [stTemplateCost,hCard,mul_comm,neg_mul] using
        mul_le_mul_of_nonneg_right (le_max_right (-Real.logb 2 p) (-Real.logb 2 (1-p))) hpos.le
    · obtain ⟨σ,_,hc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin h))) (by simpa using hl)
      let e : STEdgeType h l := ⟨σ,hc⟩
      have hm : stTemplateCost (Finset.univ : Finset (STEdgeType n l)) ∅ p ∈ W := by
        refine ⟨⟨Finset.univ,∅⟩, by simp [stTemplateEntire], ?_, rfl⟩
        intro f hf
        exact Finset.notMem_empty _ ((hf e).2 (fun hm => he ⟨_,hm⟩))
      apply (csInf_le hcost hm).trans
      simpa [stTemplateCost,hCard,mul_comm,neg_mul] using
        mul_le_mul_of_nonneg_right (le_max_left (-Real.logb 2 p) (-Real.logb 2 (1-p))) hpos.le

private def stPartite {n : ℕ} (I : STEdges n) (k : ℕ) : Prop :=
  ∃ c : Fin n → Fin k, ∀ e ∈ I, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → c u ≠ c v

private noncomputable def stChromNumber {n : ℕ} (G : STEdges n) : ℕ :=
  sInf {k : ℕ | stPartite G k}

def claim_75 : Prop :=
  ∀ h : ℕ, ∀ H : STEdges h, stℓGraph 2 H → 0 < stTuran H 2 →
    ∀ γ : ℝ, 0 < γ → γ < 1 →
      ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ p : ℝ, 0 ≤ p → p ≤ 1 → c*(N:ℝ)^(-1/stMaximumDensity H 2) ≤ p →
          let E (G : STEdges N) := ∃ I ⊆ G, stHFree H I ∧
            (1-1/((stChromNumber H : ℝ)-1)-ε)*p*(N.choose 2:ℝ) ≤ (I.card : ℝ) ∧
            ¬ ∃ S ⊆ I, stPartite S (stChromNumber H-1) ∧ ((I \ S).card : ℝ) ≤ γ*p*(N.choose 2)
          stRandomEvent N 2 p E ≤ Real.exp (-ε^2*p*(N.choose 2:ℝ))

abbrev STBipartiteLayers (h n : ℕ) := Finset (Finset (Fin h × Fin n))

private def stCrossPairEdges {h n : ℕ} (G : STBipartiteLayers h n)
    (i j : Fin h) (A B : Finset (Fin n)) : ℕ :=
  ((A ×ˢ B).filter fun ab => ({(i,ab.1),(j,ab.2)} : Finset (Fin h × Fin n)) ∈ G).card

private noncomputable def stCrossPairDensity {h n : ℕ} (G : STBipartiteLayers h n)
    (i j : Fin h) (A B : Finset (Fin n)) : ℝ :=
  (stCrossPairEdges G i j A B : ℝ)/(A.card*B.card)

private def stLayersRegular {h n : ℕ} (H : STEdges h) (G : STBipartiteLayers h n)
    (η p : ℝ) : Prop :=
  ∀ i j : Fin h, i < j → ({i,j} : Finset (Fin h)) ∈ H →
    ∀ A B : Finset (Fin n), η*n ≤ (A.card : ℝ) → η*n ≤ (B.card : ℝ) →
      |stCrossPairDensity G i j A B-stCrossPairDensity G i j Finset.univ Finset.univ| ≤ η*p

private noncomputable def stCanonicalCopies {h n : ℕ} (H : STEdges h)
    (G : STBipartiteLayers h n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin h → Fin n)).filter fun f =>
    ∀ i j : Fin h, i < j → ({i,j} : Finset (Fin h)) ∈ H →
      ({(i,f i),(j,f j)} : Finset (Fin h × Fin n)) ∈ G).card

private noncomputable def stLayerFamily {h : ℕ} (H : STEdges h) (n M : ℕ) :
    Finset (STBipartiteLayers h n) := by
  classical
  exact (Finset.univ : Finset (STBipartiteLayers h n)).filter (fun G =>
    (∀ e ∈ G, ∃ i j : Fin h, i < j ∧ ({i,j}: Finset (Fin h)) ∈ H ∧
      ∃ u v : Fin n, e = {(i,u),(j,v)}) ∧
    (∀ i j : Fin h, i < j → ({i,j}:Finset (Fin h)) ∈ H →
      stCrossPairEdges G i j Finset.univ Finset.univ = M))

private noncomputable def stUniformEvent {α : Type*} [DecidableEq α] (S : Finset α)
    (E : α → Prop) : ℝ := by
  classical
  exact ((S.filter E).card : ℝ)/S.card

def claim_76 : Prop :=
  ∀ h : ℕ, ∀ H : STEdges h, stℓGraph 2 H → 2 ≤ H.card → ∀ α : ℝ, 0 < α →
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ M : ℕ, M ≤ n^2 → c*(n:ℝ)^(2-1/stMaximumDensity H 2) ≤ M →
        let p : ℝ := (M:ℝ)/(n:ℝ)^2
        stUniformEvent (stLayerFamily H n M) (fun G =>
          stLayersRegular H G (1/c) p ∧ (stCanonicalCopies H G : ℝ) ≤ 1/c*(n:ℝ)^h*p^H.card) ≤ α^M

def claim_77 : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∀ s : ℕ, 1 ≤ s → ∃ φ : ℝ, 0 < φ ∧
    ∀ n : ℕ, 0 < n → ∀ F : Finset (Finset (Fin n)),
      ∀ t p d : ℝ, 1 ≤ t → φ*t/n ≤ p → p ≤ 1 → ν*n/2 ≤ d → d ≤ n →
        ∀ T : Finset (Fin n) → List (Finset (Fin n)), ∀ D : List (Finset (Fin n)) → Finset (Fin n),
          (∀ I ∈ F, (∀ U ∈ T I, U ⊆ I) ∧ (T I).length ≤ s ∧
            (((T I).map Finset.card).sum : ℝ) ≤ t ∧ ((D (T I)).card : ℝ) ≤ d) →
          stRandomSubsetEvent n p (fun X => ∃ I ∈ F, I ⊆ X ∧
            (1+ν)*p*d < ((D (T I) ∩ X).card : ℝ)) ≤ Real.exp (-ν^2*p*d/32)

private def stMonochromatic {n : ℕ} (f : Fin n → ℕ) (e : Finset (Fin n)) : Prop :=
  ∃ j : ℕ, ∀ v ∈ e, f v = j

private def stChoosable {n : ℕ} (G : STGraph n) (k : ℕ) : Prop :=
  ∀ L : Fin n → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ f : Fin n → ℕ, (∀ v, f v ∈ L v) ∧ ∀ e ∈ G, ¬ stMonochromatic f e

private noncomputable def stChoiceNumber {n : ℕ} (G : STGraph n) : ℕ :=
  sInf {k : ℕ | stChoosable G k}

private def stRegular {n : ℕ} (G : STGraph n) : Prop :=
  ∀ v : Fin n, (stDegree G {v} : ℝ) = stAverageDegree G

def claim_3 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧
    ∀ n : ℕ, ∀ G : STGraph n, stUniform r G → stSimple G → D ≤ stAverageDegree G →
      (1/((r:ℝ)-1)^2-ε)*Real.logb r (stAverageDegree G) ≤ stChoiceNumber G ∧
      (stRegular G → (1/((r:ℝ)-1)-ε)*Real.logb r (stAverageDegree G) ≤ stChoiceNumber G)

private noncomputable def stPrefixTupleImage {n t : ℕ} (F : Finset (Finset (Fin n)))
    (g : (Fin t → {C : Finset (Fin n) // C ∈ F}) → Fin n) (v : Fin n) :
    Finset (Fin t → Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin t → {C : Finset (Fin n) // C ∈ F})).filter
    (fun Cs => g Cs = v)).image (fun Cs i => (Cs i).val ∩ stPrefix v)

private def stPrefixContainerStatement (graphCondition : ∀ n, STGraph n → Prop) : Prop :=
  ∀ n r : ℕ, 0 < n → 2 ≤ r → ∀ G : STGraph n, 0 < G.card → stUniform r G → graphCondition n G →
    Antitone (fun v : Fin n => stDegree G {v}) →
    ∀ ζ τ : ℝ, 0 < ζ → ζ ≤ 1/(12*(r.factorial:ℝ)) →
      0 < τ → stCodegree r G τ ≤ ζ → τ ≤ ζ^2/r →
      ∀ k : Fin n, stDegreeMeasure G (stPrefix k) ≤ ζ/(2*(r.factorial:ℝ)) →
        ∀ t : ℕ, 0 < t →
          ∃ F : Finset (Finset (Fin n)),
            ∃ g : (Fin t → {C : Finset (Fin n) // C ∈ F}) → Fin n,
              (∀ Cs, k ≤ g Cs) ∧
              (∀ I : Finset (Fin n), (stIndependent G I ∨
                stDag G I ⌊τ^(r-1)*ζ*(G.card:ℝ)/n⌋ ∨
                ((stInduced G I).card : ℝ) ≤ 2*r*τ^r*G.card/ζ) → ∃ C ∈ F, I ⊆ C) ∧
              (∀ v, ((stPrefixTupleImage F g v).card : ℝ) ≤
                Real.exp (r*ζ⁻¹^2*(v.val+1 : ℝ)*t*τ*Real.log (1/τ))) ∧
              (∀ Cs, stAveragePrefix (fun i => (Cs i).val) (g Cs) ≤
                (1-1/(r.factorial : ℝ)+8*ζ)*((g Cs).val+1 : ℝ))

def claim_43 : Prop :=
  stPrefixContainerStatement (fun _ G => stSimple G)

def claim_78 : Prop :=
  stPrefixContainerStatement (fun _ _ => True)

private def stAutomorphism {n : ℕ} (G : STGraph n) (f : Equiv.Perm (Fin n)) : Prop :=
  G.map (Finset.map f.toEmbedding) = G

private def stVertexAndEdgeTransitive {n : ℕ} (G : STGraph n) : Prop :=
  (∀ u v : Fin n, ∃ f, stAutomorphism G f ∧ f u = v) ∧
  (∀ e ∈ G, ∀ d ∈ G, ∃ f, stAutomorphism G f ∧ e.map f.toEmbedding = d)

private def stInternallyGenerated {n : ℕ} (G : STGraph n) (F : Finset (Finset (Fin n)))
    (C : Finset (Fin n) → Finset (Fin n)) (T : Finset (Finset (Fin n))) : Prop :=
  T.image C = F ∧ ∀ I : Finset (Fin n), stIndependent G I → ∃ S ∈ T, S ⊆ I ∧ I ⊆ C S

private noncomputable def stOptimalityConclusion {n : ℕ} (G : STGraph n)
    (F : Finset (Finset (Fin n))) (γ t : ℝ) : Prop :=
  Real.exp (γ*n*t) ≤ (F.card : ℝ) ∧
    (∀ C : Finset (Fin n) → Finset (Fin n), ∀ T : Finset (Finset (Fin n)),
      stInternallyGenerated G F C T →
        (∃ S ∈ T, γ*t*n ≤ (S.card : ℝ)) ∧ Real.exp (γ*t*n*Real.log (1/t)) ≤ (T.card : ℝ))

def claim_45 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ c : ℝ, 0 < c → ∃ γ : ℝ, 0 < γ ∧
    ∀ n : ℕ, 0 < n → ∀ G : STGraph n, 0 < G.card → stUniform r G →
      ∀ F : Finset (Finset (Fin n)),
        (∀ I : Finset (Fin n), stIndependent G I → ∃ C ∈ F, I ⊆ C) →
        (∀ C ∈ F, (C.card : ℝ) ≤ (1-c)*n) →
          stOptimalityConclusion G F γ ((stAverageDegree G)^(-1/((r:ℝ)-1))) ∧
          (stVertexAndEdgeTransitive G → ∀ τ : ℝ, 0 < τ → 1 ≤ stCodegree r G τ →
            stOptimalityConclusion G F γ τ)

private def stIncompatibleLists {n t : ℕ} (F : Finset (Finset (Fin n)))
    (L : Fin n → Finset (Fin t)) : Prop :=
  ∀ Cs : Fin t → {C : Finset (Fin n) // C ∈ F},
    ¬ ∃ f : Fin n → Fin t, ∀ u, f u ∈ L u ∧ u ∈ (Cs (f u)).val

def claim_64 : Prop :=
  ∀ ε c : ℝ, 0 < ε → ε < 1 → 0 < c → c < 1 →
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      let l := ⌊(1-ε)*Real.log k/Real.log (1/c)⌋₊
      let t := ⌊2*(l:ℝ)^2/c⌋₊
      ∀ n : ℕ, k < n → ∀ F : Finset (Finset (Fin n)),
        ∀ g : (Fin t → {C : Finset (Fin n) // C ∈ F}) → Fin n,
          (∀ Cs, k ≤ (g Cs).val+1) →
          (∀ Cs, stAveragePrefix (fun i => (Cs i).val) (g Cs) ≤ (1-c)*((g Cs).val+1 : ℝ)) →
          (∀ v, ((stPrefixTupleImage F g v).card : ℝ) ≤ Real.exp ((v.val+1 : ℝ)*t/k)) →
          ∃ L : Fin n → Finset (Fin t), (∀ u, (L u).card = l) ∧ stIncompatibleLists F L

private def stDrawingPlanar {n : ℕ} (V : Finset (Fin n)) (G : STGraph n) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Set.InjOn p (V : Set (Fin n)) ∧
    ∃ draw : Finset (Fin n) → Set.Icc (0:ℝ) 1 → ℝ × ℝ,
      (∀ e ∈ G, e ⊆ V →
        Continuous (draw e) ∧ Function.Injective (draw e) ∧
        {draw e ⟨0,by norm_num⟩, draw e ⟨1,by norm_num⟩} = p '' (e : Set (Fin n)) ∧
        ∀ u ∈ V, u ∉ e → p u ∉ Set.range (draw e)) ∧
      (∀ e ∈ G, ∀ g ∈ G, e ⊆ V → g ⊆ V → e ≠ g →
        Set.range (draw e) ∩ Set.range (draw g) ⊆ p '' ((e ∩ g : Finset (Fin n)) : Set (Fin n)))

def claim_70 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 1 < D ∧ ∀ n : ℕ, ∀ G : STGraph n,
    stUniform 2 G → G.Nodup → D ≤ stAverageDegree G →
      ∃ l : ℕ, |(l : ℝ)/Real.logb 2 (stAverageDegree G)-1| ≤ ε ∧
        ∃ L : Fin n → Finset ℕ, (∀ u, (L u).card = l) ∧
          ¬ ∃ f : Fin n → ℕ, (∀ u, f u ∈ L u) ∧
            ∀ j : ℕ, stDrawingPlanar (Finset.univ.filter fun u => f u = j) G

def claim_65 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ∃ η D : ℝ, 0 < η ∧ 1 < D ∧
    ∀ n : ℕ, ∀ G : STGraph n, stUniform r G → G.Nodup → stRegular G → D ≤ stAverageDegree G →
      (∀ v : Fin n, ∀ j : ℕ, 2 ≤ j → j ≤ r →
        (stMaximumDegree G v j : ℝ) ≤ (stAverageDegree G)^(((r:ℝ)-j)/((r:ℝ)-1)+η)) →
      (1/((r:ℝ)-1)-ε)*Real.logb r (stAverageDegree G) ≤ stChoiceNumber G

private def stPartiteEdge {r m : ℕ} (f : Fin r → Fin m) : Finset (Fin r × Fin m) :=
  Finset.univ.image (fun i => (i,f i))

private lemma stPartiteEdge_mem {r m : ℕ} (f : Fin r → Fin m) (i : Fin r) (v : Fin m) :
    (i,v) ∈ stPartiteEdge f ↔ f i = v := by
  simp [stPartiteEdge]

private noncomputable def stCompletePartiteFamily (r m : ℕ) : Finset (Finset (Fin r × Fin m)) :=
  Finset.univ.image stPartiteEdge

private lemma stPartiteEdge_inj (r m : ℕ) :
    Function.Injective (stPartiteEdge (r := r) (m := m)) := by
  intro f g h
  funext i
  have hh := (stPartiteEdge_mem f i (f i)).mpr rfl
  rw [h] at hh
  exact ((stPartiteEdge_mem g i (f i)).mp hh).symm

private noncomputable def stPartiteDegree {r m : ℕ} (σ : Finset (Fin r × Fin m)) : ℕ :=
  ((stCompletePartiteFamily r m).filter fun e => σ ⊆ e).card

private noncomputable def stPartiteCodegreeMax {r m : ℕ} (v : Fin r × Fin m) (j : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin r × Fin m)).powersetCard j).filter
    fun σ => v ∈ σ).sup stPartiteDegree

def claim_67 : Prop :=
  ∀ r m : ℕ, 2 ≤ r → 0 < m →
    (∀ e ∈ stCompletePartiteFamily r m, e.card = r) ∧
    (∀ v : Fin r × Fin m, stPartiteDegree {v} = m^(r-1)) ∧
    (∀ v : Fin r × Fin m, ∀ j : ℕ, 1 ≤ j → j ≤ r → stPartiteCodegreeMax v j = m^(r-j))

private lemma stPartiteDegree_cards {r m : ℕ} (σ : Finset (Fin r × Fin m)) :
    stPartiteDegree σ = ((Finset.univ : Finset (Fin r → Fin m)).filter
      (fun f => ∀ x ∈ σ, f x.1 = x.2)).card := by
  classical
  let U := (Finset.univ : Finset (Fin r → Fin m)).filter fun f => ∀ x ∈ σ, f x.1 = x.2
  have he : (stCompletePartiteFamily r m).filter (fun e => σ ⊆ e) = U.image stPartiteEdge := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hx, hσ⟩
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun v hv => (stPartiteEdge_mem f v.1 v.2).mp (hσ hv)⟩, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        fun v hv => (stPartiteEdge_mem f v.1 v.2).mpr ((Finset.mem_filter.mp hf).2 v hv)⟩
  unfold stPartiteDegree
  rw [he, Finset.card_image_of_injective _ (stPartiteEdge_inj r m)]

private lemma stFixedPartiteDegree {r m : ℕ} (f : Fin r → Fin m) (S : Finset (Fin r)) :
    stPartiteDegree (S.image fun i => (i,f i)) = m^(r-S.card) := by
  classical
  rw [stPartiteDegree_cards]
  let T (i : Fin r) : Finset (Fin m) := if i ∈ S then {f i} else Finset.univ
  have h : ((Finset.univ : Finset (Fin r → Fin m)).filter
      (fun g => ∀ x ∈ S.image (fun i => (i,f i)), g x.1 = x.2)) = Fintype.piFinset T := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hg i
      by_cases hi : i ∈ S
      · simpa [T,hi] using hg (i,f i) (Finset.mem_image_of_mem _ hi)
      · simp [T,hi]
    · intro hg v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      simpa [T,hi] using hg i
  rw [h, Fintype.card_piFinset]
  have hcard (i : Fin r) : (T i).card = if i ∈ S then 1 else m := by
    by_cases hi : i ∈ S <;> simp [T,hi]
  simp only [hcard]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter (fun i : Fin r => i ∉ S)).card = r-S.card := by
    rw [show (Finset.univ.filter (fun i : Fin r => i ∉ S)) = Finset.univ \ S by ext i; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  simp [hc]

private lemma stPartiteDegree_upper {r m : ℕ} (σ : Finset (Fin r × Fin m)) :
    stPartiteDegree σ ≤ m^(r-σ.card) := by
  classical
  by_cases hh : ∃ f : Fin r → Fin m, ∀ x ∈ σ, f x.1 = x.2
  · obtain ⟨f, hf⟩ := hh
    let S := σ.image Prod.fst
    have he : S.image (fun i => (i,f i)) = σ := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨j,w⟩, hw, rfl⟩ := Finset.mem_image.mp hi
        have hfw : f j = w := hf (j,w) hw
        rwa [hfw]
      · intro hx
        exact Finset.mem_image.mpr ⟨x.1, Finset.mem_image_of_mem _ hx, Prod.ext rfl (hf x hx)⟩
    have hi : Function.Injective (fun i => (i,f i)) := fun _ _ h => congrArg Prod.fst h
    rw [← he, stFixedPartiteDegree, Finset.card_image_of_injective _ hi]
  · rw [stPartiteDegree_cards]
    have hz : (Finset.univ : Finset (Fin r → Fin m)).filter
        (fun f => ∀ x ∈ σ, f x.1 = x.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun f hf => hh ⟨f, (Finset.mem_filter.mp hf).2⟩
    rw [hz, Finset.card_empty]
    exact Nat.zero_le _

theorem prove_claim_67 : claim_67 := by
  classical
  intro r m hr hm
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    unfold stPartiteEdge
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  · intro v
    let f : Fin r → Fin m := fun _ => v.2
    have hσ : ({v.1} : Finset (Fin r)).image (fun i => (i,f i)) = {v} := by simp [f]
    simpa using hσ ▸ stFixedPartiteDegree f {v.1}
  · intro v j hj hjr
    apply le_antisymm
    · apply Finset.sup_le
      intro σ hσ
      simpa [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hσ).1).2] using stPartiteDegree_upper σ
    · have hh : j-1 ≤ ((Finset.univ : Finset (Fin r)).erase v.1).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hh
      let U := insert v.1 S
      let f : Fin r → Fin m := fun _ => v.2
      let σ := U.image (fun i => (i,f i))
      have hi : Function.Injective (fun i => (i,f i)) := fun _ _ h => congrArg Prod.fst h
      have hU : U.card = j := by
        unfold U
        rw [Finset.card_insert_of_notMem (fun h => Finset.notMem_erase _ _ (hS h)), hcard]
        omega
      have hs : σ ∈ ((Finset.univ : Finset (Fin r × Fin m)).powersetCard j).filter (fun e => v ∈ e) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ hi, hU]
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
      simpa [σ, stFixedPartiteDegree, hU, stPartiteCodegreeMax] using (Finset.le_sup (f := stPartiteDegree) hs)

private noncomputable def stBadPartitePalettes {r q : ℕ} (S : Finset (Fin q)) (i : Fin r) :
    Finset (Fin q → Fin r) := by
  classical
  exact Finset.univ.filter (fun f => ∀ j ∈ S, f j = i)

private lemma stBadPartitePalettes_card {r q : ℕ} (S : Finset (Fin q)) (i : Fin r) :
    (stBadPartitePalettes S i).card = r^(q-S.card) := by
  classical
  let T (j : Fin q) : Finset (Fin r) := if j ∈ S then {i} else Finset.univ
  have h : stBadPartitePalettes S i = Fintype.piFinset T := by
    ext f
    simp only [stBadPartitePalettes, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf j
      by_cases hj : j ∈ S
      · simpa [T, hj] using hf j hj
      · simp [T, hj]
    · intro hf j hj
      simpa [T, hj] using hf j
  rw [h, Fintype.card_piFinset]
  have hcard (j : Fin q) : (T j).card = if j ∈ S then 1 else r := by
    by_cases hi : j ∈ S <;> simp [T,hi]
  simp only [hcard]
  rw [Finset.prod_ite]
  have hc : (Finset.univ.filter (fun i : Fin q => i ∉ S)).card = q-S.card := by
    rw [show (Finset.univ.filter (fun i : Fin q => i ∉ S)) = Finset.univ \ S by ext i; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  simp [hc]

def claim_66 : Prop :=
  ∀ r m : ℕ, 2 ≤ r → 0 < m → ∃ k : ℕ, (k : ℝ) ≤ 2+Real.logb r m ∧
    ∀ q : ℕ, ∀ L : (Fin r × Fin m) → Finset (Fin q), (∀ v, (L v).card = k) →
      ∃ c : (Fin r × Fin m) → Fin q, (∀ v, c v ∈ L v) ∧
        ∀ e ∈ stCompletePartiteFamily r m, ¬ ∃ j : Fin q, ∀ v ∈ e, c v = j

private lemma stPartiteGreedyPalette {r m q k : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    (hk : r*m < r^k) (L : (Fin r × Fin m) → Finset (Fin q)) (hL : ∀ v, (L v).card = k) :
    ∃ c : (Fin r × Fin m) → Fin q, (∀ v, c v ∈ L v) ∧
      ∀ e ∈ stCompletePartiteFamily r m, ¬ ∃ j : Fin q, ∀ v ∈ e, c v = j := by
  classical
  let B (v : Fin r × Fin m) := stBadPartitePalettes (L v) v.1
  let V := (Finset.univ : Finset (Fin r × Fin m))
  have hq : k ≤ q := by
    let v : Fin r × Fin m := (⟨0,by omega⟩,⟨0,hm⟩)
    simpa [hL v] using Finset.card_le_card (Finset.subset_univ (L v))
  have hB : (V.biUnion B).card < (Finset.univ : Finset (Fin q → Fin r)).card := by
    calc
      _ ≤ ∑ v ∈ V, (B v).card := Finset.card_biUnion_le
      _ = (r*m)*r^(q-k) := by
        simp [V, B, stBadPartitePalettes_card, hL, Fintype.card_prod]
      _ < r^q := by
        have hp : 0 < r^(q-k) := by positivity
        have hh := Nat.mul_lt_mul_of_pos_right hk hp
        rwa [← pow_add, show k+(q-k) = q by omega] at hh
      _ = _ := by simp
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  have avail (v : Fin r × Fin m) : ∃ j ∈ L v, p j ≠ v.1 := by
    by_contra! h
    exact hp (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
  choose c hc hchoice using avail
  refine ⟨c, hc, ?_⟩
  intro e he hmono
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,hj⟩ := hmono
  have hmemb : (p j, f (p j)) ∈ stPartiteEdge f := (stPartiteEdge_mem _ _ _).mpr rfl
  exact hchoice (p j, f (p j)) (by rw [hj _ hmemb])

theorem prove_claim_66 : claim_66 := by
  classical
  intro r m hr hm
  have hrR : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hr0 : (0:ℝ) < r := by linarith
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let x := 1+Real.logb r m
  have hx : 0 ≤ x := by
    dsimp [x]
    have hc : 0 ≤ Real.logb r m := Real.logb_nonneg hrR (by exact_mod_cast hm)
    linarith
  let k := ⌊x⌋₊+1
  have hklo : x < (k:ℝ) := by
    simpa [k] using (Nat.lt_floor_add_one x)
  have hkhi : (k:ℝ) ≤ 2+Real.logb r m := by
    have h := Nat.floor_le hx
    simp only [k, Nat.cast_add, Nat.cast_one]
    dsimp [x] at h
    linarith
  refine ⟨k,hkhi,fun q L hL => stPartiteGreedyPalette hr hm ?_ L hL⟩
  have h := (Real.rpow_lt_rpow_left_iff hrR).mpr hklo
  dsimp only [x] at h
  rw [Real.rpow_natCast, Real.rpow_add hr0, Real.rpow_one,
    Real.rpow_logb hr0 (ne_of_gt hrR) hmR] at h
  exact_mod_cast h

def claim_44 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∃ n : ℕ, ∃ G : STGraph n, 0 < n ∧ 0 < G.card ∧ stUniform r G ∧
      ∃ I : Finset (Fin n), stIndependent G I ∧ stDegreeMeasure G I = 1-1/(r:ℝ) ∧
        ∀ C, I ⊆ C → 1-1/(r:ℝ) ≤ stDegreeMeasure G C

theorem prove_claim_44 : claim_44 := by
  classical
  intro r hr
  let v : Fin r := ⟨0,by omega⟩
  let G : STGraph r := {(Finset.univ : Finset (Fin r))}
  let I : Finset (Fin r) := Finset.univ.erase v
  have hG : stUniform r G := by intro e he; simpa [G] using congrArg Finset.card (Multiset.mem_singleton.mp he)
  have hn : 0 < r := by omega
  have hcard : 0 < G.card := by simp [G]
  have hN : 0 < (r:ℝ)*stAverageDegree G := by rw [stMass G hn hG]; positivity
  have hdeg (u : Fin r) : stDegree G {u} = 1 := by
    simp [stDegree,G,Multiset.filter_singleton]
  have havg : stAverageDegree G = 1 := by simp [stAverageDegree, hdeg, div_self (by positivity : (r:ℝ) ≠ 0)]
  have hI : stIndependent G I := by
    intro e he hs
    have h : e = Finset.univ := Multiset.mem_singleton.mp he
    exact Finset.notMem_erase v Finset.univ (hs (h ▸ Finset.mem_univ v))
  have hm : stDegreeMeasure G I = 1-1/(r:ℝ) := by
    rw [(prove_claim_35 r r hn hn G hcard hG).2 (fun u => by simp [havg,hdeg])]
    rw [show I.card = r-1 by simp [I, Finset.card_erase_of_mem (Finset.mem_univ _)]]
    rw [Nat.cast_sub (by omega)]
    field_simp
    norm_num
  exact ⟨r, G, hn, hcard, hG, I, hI, hm,
    fun C h => hm ▸ stDegreeMeasure_mono G hN h⟩

private abbrev STBipartiteVertex (m d : ℕ) := Σ _ : Fin m, Bool × Fin d

private def stBipartiteBlockAdj {m d : ℕ} (u v : STBipartiteVertex m d) : Prop :=
  u.1 = v.1 ∧ u.2.1 ≠ v.2.1

private def stBipartiteSide (d : ℕ) (b : Bool) : Finset (Bool × Fin d) :=
  Finset.univ.map ⟨fun i => (b,i), fun _ _ h => congrArg Prod.snd h⟩

private lemma stBipartiteSide_mem {d : ℕ} (b : Bool) (v : Bool × Fin d) :
    v ∈ stBipartiteSide d b ↔ v.1 = b := by
  rcases v with ⟨b',i⟩
  unfold stBipartiteSide
  constructor
  · intro h
    obtain ⟨j,_,he⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst he).symm
  · intro h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Prod.ext h.symm rfl⟩

private def stBipartiteComponentSets (d : ℕ) : Finset (Finset (Bool × Fin d)) :=
  (stBipartiteSide d false).powerset ∪ (stBipartiteSide d true).powerset

private lemma stBipartiteComponent_count (d : ℕ) :
    (stBipartiteComponentSets d).card = 2^(d+1)-1 := by
  have he : (stBipartiteSide d false).powerset ∩ (stBipartiteSide d true).powerset = {∅} := by
    ext A
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · intro h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h₁ := (stBipartiteSide_mem false v).mp (h.1 hv)
      have h₂ := (stBipartiteSide_mem true v).mp (h.2 hv)
      exact Bool.false_ne_true (h₁.symm.trans h₂)
    · rintro rfl
      exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  have h := Finset.card_union_add_card_inter (s := (stBipartiteSide d false).powerset)
    (t := (stBipartiteSide d true).powerset)
  rw [he] at h
  have hc (b : Bool) : (stBipartiteSide d b).card = d := by
    simp [stBipartiteSide]
  simp only [Finset.card_singleton, Finset.card_powerset, hc] at h
  unfold stBipartiteComponentSets
  rw [pow_succ]
  omega

private noncomputable def stBipartiteIndSets (m d : ℕ) : Finset (Finset (STBipartiteVertex m d)) := by
  classical
  exact Finset.univ.filter fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ stBipartiteBlockAdj u v

def claim_1 : Prop :=
  ∀ (m d : ℕ), 0 < d → (stBipartiteIndSets m d).card = (2^(d+1)-1)^m

theorem prove_claim_1 : claim_1 := by
  classical
  intro m d _
  let F := Fintype.piFinset (fun _ : Fin m => stBipartiteComponentSets d)
  let join (U : Fin m → Finset (Bool × Fin d)) : Finset (STBipartiteVertex m d) :=
    Finset.univ.sigma U
  let split (S : Finset (STBipartiteVertex m d)) (i : Fin m) : Finset (Bool × Fin d) :=
    (Finset.univ : Finset (Bool × Fin d)).filter fun v => (Sigma.mk i v : STBipartiteVertex m d) ∈ S
  have hjoin (S : Finset (STBipartiteVertex m d)) : join (split S) = S := by
    ext ⟨i,v⟩
    simp [join,split]
  have hinj : Function.Injective join := by
    intro U W h
    funext i
    ext v
    have hv : (Sigma.mk i v : STBipartiteVertex m d) ∈ join U ↔
        (Sigma.mk i v : STBipartiteVertex m d) ∈ join W := by rw [h]
    simpa [join] using hv
  have heq : stBipartiteIndSets m d = F.image join := by
    ext S
    simp only [stBipartiteIndSets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨split S, Fintype.mem_piFinset.mpr ?_, hjoin S⟩
      intro i
      by_cases hleft : ∃ v ∈ split S i, v.1 = false
      · obtain ⟨v,hv,hb⟩ := hleft
        apply Finset.mem_union_left
        apply Finset.mem_powerset.mpr
        intro w hw
        apply (stBipartiteSide_mem false w).mpr
        have hva := (Finset.mem_filter.mp hv).2
        have hwa := (Finset.mem_filter.mp hw).2
        have he := h (Sigma.mk i v) hva (Sigma.mk i w) hwa
        have eq : v.1 = w.1 := by
          by_contra hn
          exact he ⟨rfl,hn⟩
        exact eq.symm.trans hb
      · apply Finset.mem_union_right
        apply Finset.mem_powerset.mpr
        intro w hw
        have h : w.1 ≠ false := fun hm => hleft ⟨w,hw,hm⟩
        exact (stBipartiteSide_mem true w).mpr (Bool.eq_true_of_ne_false h)
    · rintro ⟨U,hU,rfl⟩ ⟨i,v⟩ hv ⟨j,w⟩ hw ⟨hij,hvw⟩
      change i = j at hij
      subst j
      have hUi := Fintype.mem_piFinset.mp hU i
      have hv' : v ∈ U i := by simpa [join] using hv
      have hw' : w ∈ U i := by simpa [join] using hw
      rcases Finset.mem_union.mp hUi with hl | hr
      · have h₁ := (stBipartiteSide_mem false v).mp (Finset.mem_powerset.mp hl hv')
        have h₂ := (stBipartiteSide_mem false w).mp (Finset.mem_powerset.mp hl hw')
        exact hvw (h₁.trans h₂.symm)
      · have h₁ := (stBipartiteSide_mem true v).mp (Finset.mem_powerset.mp hr hv')
        have h₂ := (stBipartiteSide_mem true w).mp (Finset.mem_powerset.mp hr hw')
        exact hvw (h₁.trans h₂.symm)
  rw [heq, Finset.card_image_of_injective _ hinj]
  unfold F
  rw [Fintype.card_piFinset]
  simp [stBipartiteComponent_count]

private def stPartiteCoordinate {r p : ℕ} (hrp : r ≤ p) (i : Fin r) : Fin p :=
  ⟨i.val, i.isLt.trans_le hrp⟩

private def stAffinePartite {r p : ℕ} [NeZero p] (hrp : r ≤ p)
    (u : ZMod p × ZMod p) (i : Fin r) : Fin p :=
  (ZMod.finEquiv p).symm (u.1*ZMod.finEquiv p (stPartiteCoordinate hrp i)+u.2)

private lemma stAffinePartite_eq_of_two {r p : ℕ} [Fact p.Prime] (hrp : r ≤ p)
    (u v : ZMod p × ZMod p) (i j : Fin r) (hij : i ≠ j)
    (hi : stAffinePartite hrp u i = stAffinePartite hrp v i)
    (hj : stAffinePartite hrp u j = stAffinePartite hrp v j) :
    u = v := by
  have hi' := (ZMod.finEquiv p).symm.injective hi
  have hj' := (ZMod.finEquiv p).symm.injective hj
  have hc : ZMod.finEquiv p (stPartiteCoordinate hrp i) ≠
      ZMod.finEquiv p (stPartiteCoordinate hrp j) := by
    intro h
    exact hij (Fin.ext (congrArg (fun x : Fin p => x.val) ((ZMod.finEquiv p).injective h)))
  have hp :
      (u.1-v.1)*(ZMod.finEquiv p (stPartiteCoordinate hrp i)-
          ZMod.finEquiv p (stPartiteCoordinate hrp j)) = 0 := by
    linear_combination hi'-hj'
  have hfirst : u.1 = v.1 := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hc))
  exact Prod.ext hfirst (by rw [hfirst] at hi'; exact add_left_cancel hi')

private noncomputable def stAffinePartiteEdges {r p : ℕ} [Fact p.Prime] (hrp : r ≤ p) :
    Finset (Finset (Fin r × Fin p)) :=
  Finset.univ.image (fun u => stPartiteEdge (stAffinePartite hrp u))

private lemma stAffinePartite_inj {r p : ℕ} [Fact p.Prime] (hr : 2 ≤ r) (hrp : r ≤ p) :
    Function.Injective (fun u => stPartiteEdge (stAffinePartite hrp u)) := by
  intro u v h
  have he := stPartiteEdge_inj r p h
  exact stAffinePartite_eq_of_two hrp u v ⟨0,by omega⟩ ⟨1,by omega⟩
    (by
      intro h'
      have hh := congrArg (fun x : Fin r => x.val) h'
      change (0:ℕ) = 1 at hh
      omega) (congrFun he _) (congrFun he _)

private lemma stAffinePartite_subset {r p : ℕ} [Fact p.Prime] (hrp : r ≤ p) :
    stAffinePartiteEdges hrp ⊆ stCompletePartiteFamily r p := by
  intro e he
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private lemma stAffinePartite_simple {r p : ℕ} [Fact p.Prime] (hrp : r ≤ p)
    (e g : Finset (Fin r × Fin p)) (he : e ∈ stAffinePartiteEdges hrp)
    (hg : g ∈ stAffinePartiteEdges hrp) (hne : e ≠ g) : (e ∩ g).card ≤ 1 := by
  classical
  by_contra! hcard
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hcard
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hg
  have haa := Finset.mem_inter.mp ha
  have hbb := Finset.mem_inter.mp hb
  have h₁ := (stPartiteEdge_mem (stAffinePartite hrp u) a.1 a.2).mp haa.1
  have h₂ := (stPartiteEdge_mem (stAffinePartite hrp u) b.1 b.2).mp hbb.1
  have hfst : a.1 ≠ b.1 := by
    intro h
    exact hab (Prod.ext h (h₁.symm.trans ((congrArg (stAffinePartite hrp u) h).trans h₂)))
  have h₃ := (stPartiteEdge_mem (stAffinePartite hrp v) a.1 a.2).mp haa.2
  have h₄ := (stPartiteEdge_mem (stAffinePartite hrp v) b.1 b.2).mp hbb.2
  exact hne (congrArg (fun t => stPartiteEdge (stAffinePartite hrp t))
    (stAffinePartite_eq_of_two hrp u v a.1 b.1 hfst (h₁.trans h₃.symm) (h₂.trans h₄.symm)))

private lemma stAffinePartite_degree {r p : ℕ} [Fact p.Prime] (hr : 2 ≤ r) (hrp : r ≤ p)
    (w : Fin r × Fin p) : ((stAffinePartiteEdges hrp).filter (fun e => w ∈ e)).card = p := by
  classical
  let aEdge (a : ZMod p) := stPartiteEdge (stAffinePartite hrp
    (a, ZMod.finEquiv p w.2 - a*ZMod.finEquiv p (stPartiteCoordinate hrp w.1)))
  have hinj : Function.Injective aEdge := by
    intro a b h
    exact congrArg Prod.fst (stAffinePartite_inj hr hrp h)
  have he : (stAffinePartiteEdges hrp).filter (fun e => w ∈ e) = Finset.univ.image aEdge := by
    ext e
    constructor
    · intro he
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp he
      obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp h₁
      have h := (stPartiteEdge_mem (stAffinePartite hrp (a,b)) w.1 w.2).mp h₂
      have hb : b = ZMod.finEquiv p w.2-a*ZMod.finEquiv p (stPartiteCoordinate hrp w.1) := by
        have heq := congrArg (ZMod.finEquiv p) h
        simp only [stAffinePartite, Equiv.apply_symm_apply, RingEquiv.apply_symm_apply] at heq
        exact eq_sub_of_add_eq (by simpa [add_comm] using heq)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [aEdge, ← hb]⟩
    · intro he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      apply (stPartiteEdge_mem _ w.1 w.2).mpr
      apply (ZMod.finEquiv p).injective
      simp [aEdge, stAffinePartite]
  rw [he, Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

def claim_69 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 0 < m ∧
    ∃ F : Finset (Finset (Fin r × Fin m)), F ⊆ stCompletePartiteFamily r m ∧
      (∀ e ∈ F, ∀ g ∈ F, e ≠ g → (e ∩ g).card ≤ 1) ∧
      (∀ w : Fin r × Fin m, (F.filter (fun e => w ∈ e)).card = m) ∧
      ∃ k : ℕ, (k:ℝ) ≤ 2+Real.logb r m ∧
        ∀ q : ℕ, ∀ L : (Fin r × Fin m) → Finset (Fin q), (∀ v, (L v).card = k) →
          ∃ c : (Fin r × Fin m) → Fin q, (∀ v, c v ∈ L v) ∧
            ∀ e ∈ F, ¬ ∃ j : Fin q, ∀ v ∈ e, c v = j

theorem prove_claim_69 : claim_69 := by
  classical
  intro r hr M
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max r M)
  letI : Fact (Nat.Prime p) := ⟨hprime⟩
  have hpr : r ≤ p := (le_max_left _ _).trans hp
  let F := stAffinePartiteEdges hpr
  refine ⟨p,(le_max_right _ _).trans hp,hprime.pos,F,stAffinePartite_subset hpr,
    fun e he g hg hne => stAffinePartite_simple hpr e g he hg hne,
    stAffinePartite_degree hr hpr,?_⟩
  obtain ⟨k,hk,hc⟩ := prove_claim_66 r p hr hprime.pos
  refine ⟨k,hk,fun q L hL => ?_⟩
  obtain ⟨c,hgood,hprop⟩ := hc q L hL
  exact ⟨c,hgood,fun e he => hprop e (stAffinePartite_subset hpr he)⟩

def claim_68 : Prop :=
  ∀ r m : ℕ, 2 ≤ r → 0 < m →
    ∃ F : Finset (Finset (Fin r × Fin m)), F ⊆ stCompletePartiteFamily r m ∧
      (∀ e ∈ F, ∀ g ∈ F, e ≠ g → (e ∩ g).card ≤ 1) ∧
      (∀ w : Fin r × Fin m, (F.filter (fun e => w ∈ e)).card = m)

theorem refute_claim_68 : ¬ claim_68 := by
  classical
  intro h
  obtain ⟨F,hsub,hlin,hd⟩ := h 17 2 (by decide) (by decide)
  let A (i : Fin 17) := F.filter (fun e => (i, (0:Fin 2)) ∈ e)
  let B := F.filter (fun e => ((0:Fin 17),(1:Fin 2)) ∈ e)
  have hcover : A 0 ∪ B = F := by
    apply Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    intro e he
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp (hsub he)
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h01 (f 0) with h0 | h1
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨he,(stPartiteEdge_mem _ _ _).mpr h0⟩)
    · exact Finset.mem_union_right (A 0) (Finset.mem_filter.mpr ⟨he,(stPartiteEdge_mem _ _ _).mpr h1⟩)
  have hdis : Disjoint (A 0) B := by
    apply Finset.disjoint_left.mpr
    intro e he hg
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp (hsub (Finset.mem_filter.mp he).1)
    have h0 := (stPartiteEdge_mem f 0 0).mp (Finset.mem_filter.mp he).2
    have h1 := (stPartiteEdge_mem f 0 1).mp (Finset.mem_filter.mp hg).2
    exact (by decide : (0:Fin 2) ≠ 1) (h0.symm.trans h1)
  have hF : F.card = 4 := by
    rw [← hcover, Finset.card_union_of_disjoint hdis, hd (0,0), hd (0,1)]
  let f (i : Fin 17) : {s // s ∈ F.powerset} :=
    ⟨A i, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    have heq : A i = A j := congrArg Subtype.val hij
    obtain ⟨e,g,he,hg,hne⟩ := Finset.one_lt_card_iff.mp (show 1 < (A i).card by
      change 1 < (F.filter _).card
      rw [hd (i,0)]
      decide)
    have hej : e ∈ A j := heq ▸ he
    have hgj : g ∈ A j := heq ▸ hg
    have hh := hlin e (Finset.mem_filter.mp he).1 g (Finset.mem_filter.mp hg).1 hne
    have hc : 1 < (e ∩ g).card := by
      refine Finset.one_lt_card_iff.mpr ⟨(i,0),(j,0),?_,?_,fun h => hn (congrArg Prod.fst h)⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2,(Finset.mem_filter.mp hg).2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hej).2,(Finset.mem_filter.mp hgj).2⟩
    omega
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powerset, hF] at hcard
  norm_num at hcard

private structure STGraphSweep (n : ℕ) where
  gamma : Finset (Fin n)
  chosen : Finset (Fin n)
  removed : Finset (Fin n)

private def stGraphSweepEmpty (n : ℕ) : STGraphSweep n := ⟨∅, ∅, ∅⟩

private noncomputable def stGraphCandidates {n : ℕ} (G : STGraph n) (B : Finset (Fin n))
    (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => v < w ∧ ({v,w} : Finset (Fin n)) ∈ G ∧ w ∉ B)

private noncomputable def stGraphSweepStep {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (J : Fin n → Prop → Prop) (q : STGraphSweep n) (v : Fin n) : STGraphSweep n := by
  classical
  let F := stGraphCandidates G q.gamma v
  let pass := ζ*(stDegree G {v} : ℝ) ≤ F.card
  let removed := if pass then insert v q.removed else q.removed
  exact if J v pass then ⟨q.gamma ∪ F, insert v q.chosen, removed⟩ else
    ⟨q.gamma, q.chosen, removed⟩

private noncomputable def stGraphSweep {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (J : Fin n → Prop → Prop) : STGraphSweep n :=
  (List.finRange n).foldl (stGraphSweepStep G ζ J) (stGraphSweepEmpty n)

private noncomputable def stGraphContainer {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (T : Finset (Fin n)) : Finset (Fin n) :=
  let b := stGraphSweep G ζ (fun v _ => v ∈ T)
  ((Finset.univ \ b.removed) ∪ T) \ b.gamma

private lemma stGraphStep_chosen {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (J : Fin n → Prop → Prop) (q : STGraphSweep n) (v u : Fin n) :
    u ∈ (stGraphSweepStep G ζ J q v).chosen ↔ u ∈ q.chosen ∨
      (u = v ∧ J v (ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card)) := by
  classical
  by_cases h : J v (ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card)
  · simp [stGraphSweepStep, h, or_comm]
  · simp [stGraphSweepStep, h]

private lemma stGraphFold_chosen_bounds {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (J : Fin n → Prop → Prop) (xs : List (Fin n)) (q : STGraphSweep n) (v : Fin n) :
    let out := xs.foldl (stGraphSweepStep G ζ J) q
    (v ∈ q.chosen → v ∈ out.chosen) ∧ (v ∈ out.chosen → v ∈ q.chosen ∨ v ∈ xs) := by
  induction xs generalizing q with
  | nil => simp
  | cons u xs ih =>
    refine ⟨fun hv => (ih _).1 ((stGraphStep_chosen G ζ J q u v).mpr (Or.inl hv)), ?_⟩
    intro hv
    rcases (ih (stGraphSweepStep G ζ J q u)).2 hv with h | h
    · rcases (stGraphStep_chosen G ζ J q u v).mp h with h | ⟨rfl,_⟩
      · exact Or.inl h
      · exact Or.inr (by simp)
    · exact Or.inr (List.mem_cons_of_mem _ h)

private lemma stGraphFold_replay {n : ℕ} (G : STGraph n) (ζ : ℝ) (J : Fin n → Prop → Prop)
    (xs : List (Fin n)) (q : STGraphSweep n) (hd : xs.Nodup)
    (hdis : ∀ v ∈ xs, v ∉ q.chosen) :
    let result := xs.foldl (stGraphSweepStep G ζ J) q
    xs.foldl (stGraphSweepStep G ζ (fun v _ => v ∈ result.chosen)) q = result := by
  induction xs generalizing q with
  | nil => rfl
  | cons v vs ih =>
    let next := stGraphSweepStep G ζ J q v
    let out := vs.foldl (stGraphSweepStep G ζ J) next
    have hv := hdis v (by simp)
    have hvs := (List.nodup_cons.mp hd).1
    have hchosen : v ∈ out.chosen ↔ J v
        (ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card) := by
      have h := stGraphFold_chosen_bounds G ζ J vs next v
      constructor
      · intro hm
        exact ((stGraphStep_chosen G ζ J q v v).mp ((h.2 hm).resolve_right hvs)).resolve_left hv |>.2
      · intro hp
        exact h.1 ((stGraphStep_chosen G ζ J q v v).mpr (Or.inr ⟨rfl,hp⟩))
    have he : stGraphSweepStep G ζ (fun u _ => u ∈ out.chosen) q v = next := by
      classical
      simp only [stGraphSweepStep, next, propext hchosen]
    change vs.foldl (stGraphSweepStep G ζ (fun u _ => u ∈ out.chosen))
      (stGraphSweepStep G ζ (fun u _ => u ∈ out.chosen) q v) = out
    rw [he]
    apply ih next (List.nodup_cons.mp hd).2
    intro u hu hn
    rcases (stGraphStep_chosen G ζ J q v u).mp hn with hq | ⟨rfl,_⟩
    · exact hdis u (List.mem_cons_of_mem _ hu) hq
    · exact hvs hu

private lemma stGraphPrune_bounds {n : ℕ} (G : STGraph n) (ζ : ℝ) (I : Finset (Fin n)) :
    let p := stGraphSweep G ζ (fun v pass => v ∈ I ∧ pass)
    p.chosen ⊆ I ∧ (∀ v ∈ I, v ∈ p.removed → v ∈ p.chosen) ∧
      (∀ w ∈ p.gamma, ∃ v ∈ p.chosen, ({v,w} : Finset (Fin n)) ∈ G) ∧
      ζ*(∑ v ∈ p.chosen, (stDegree G {v} : ℝ)) ≤ p.gamma.card := by
  classical
  let J (v : Fin n) (pass : Prop) := v ∈ I ∧ pass
  let w (v : Fin n) := ζ*(stDegree G {v} : ℝ)
  let Inv (q : STGraphSweep n) : Prop := q.chosen ⊆ I ∧ (∀ v ∈ I, v ∈ q.removed → v ∈ q.chosen) ∧
    (∀ u ∈ q.gamma, ∃ v ∈ q.chosen, ({v,u} : Finset (Fin n)) ∈ G) ∧
    (∑ v ∈ q.chosen, w v) ≤ q.gamma.card
  have h (xs : List (Fin n)) (q : STGraphSweep n) (hn : xs.Nodup)
      (hdis : ∀ v ∈ xs, v ∉ q.chosen) (hq : Inv q) :
      Inv (xs.foldl (stGraphSweepStep G ζ J) q) := by
    induction xs generalizing q with
    | nil => exact hq
    | cons v xs ih =>
      rw [List.foldl_cons]
      apply ih _ (List.nodup_cons.mp hn).2
      · intro u hu hb
        rcases (stGraphStep_chosen G ζ J q v u).mp hb with h | ⟨rfl,_⟩
        · exact hdis u (List.mem_cons_of_mem _ hu) h
        · exact (List.nodup_cons.mp hn).1 hu
      · let F := stGraphCandidates G q.gamma v
        have hv := hdis v (by simp)
        have hcom : Disjoint q.gamma F := Finset.disjoint_left.mpr (by
          intro u hu hF
          exact (Finset.mem_filter.mp hF).2.2.2 hu)
        obtain ⟨hI,hr,hg,hw⟩ := hq
        by_cases he : ζ*(stDegree G {v} : ℝ) ≤ F.card <;> by_cases hvI : v ∈ I
        · change Inv (stGraphSweepStep G ζ J q v)
          have hp : ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card := he
          simp only [stGraphSweepStep,J,hp,hvI,true_and,ite_true,Inv]
          refine ⟨Finset.insert_subset_iff.mpr ⟨hvI,hI⟩, ?_, ?_, ?_⟩
          · intro u hu hb
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hr u hu hb)
          · intro u hu
            rcases Finset.mem_union.mp hu with h | h
            · obtain ⟨a,ha,hoe⟩ := hg u h
              exact ⟨a, Finset.mem_insert_of_mem ha, hoe⟩
            · exact ⟨v, Finset.mem_insert_self _ _, (Finset.mem_filter.mp h).2.2.1⟩
          · rw [Finset.sum_insert hv, Finset.card_union_of_disjoint hcom, Nat.cast_add]
            linarith only [hw, (show w v ≤ F.card from he)]
        · have hp : ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card := he
          simp only [stGraphSweepStep,J,hp,hvI, false_and,ite_false,ite_true,Inv]
          refine ⟨hI, ?_, hg, hw⟩
          intro u hu hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact (hvI hu).elim
          · exact hr u hu hb
        · have hp : ¬ ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card := he
          simpa only [stGraphSweepStep,J,hp,false_and,and_false,ite_false] using
            (show Inv q from ⟨hI,hr,hg,hw⟩)
        · have hp : ¬ ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card := he
          simpa only [stGraphSweepStep,J,hp,false_and,and_false,ite_false] using
            (show Inv q from ⟨hI,hr,hg,hw⟩)
  have hrun := h (List.finRange n) (stGraphSweepEmpty n) (List.nodup_finRange n)
    (by intro v _; simp [stGraphSweepEmpty]) (by simp [Inv,stGraphSweepEmpty])
  simpa only [Inv,w,Finset.mul_sum, stGraphSweep,J] using hrun

def claim_46 : Prop :=
  ∀ n : ℕ, ∀ G : STGraph n, stUniform 2 G → ∀ ζ : ℝ, 0 < ζ →
    ∀ I : Finset (Fin n), stIndependent G I →
      let p := stGraphSweep G ζ (fun v pass => v ∈ I ∧ pass)
      p.chosen ⊆ I ∧ I ⊆ stGraphContainer G ζ p.chosen

theorem prove_claim_46 : claim_46 := by
  classical
  intro n G hG ζ hζ I hI
  dsimp only
  let J (v : Fin n) (pass : Prop) := v ∈ I ∧ pass
  let p := stGraphSweep G ζ J
  have hr : stGraphSweep G ζ (fun v _ => v ∈ p.chosen) = p :=
    stGraphFold_replay G ζ J (List.finRange n) (stGraphSweepEmpty n)
      (List.nodup_finRange n) (by intro v _; simp [stGraphSweepEmpty])
  obtain ⟨ht,hrem,hgamma,_⟩ := stGraphPrune_bounds G ζ I
  refine ⟨ht, fun v hv => ?_⟩
  change v ∈ stGraphContainer G ζ p.chosen
  unfold stGraphContainer
  rw [hr]
  refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
  · by_cases hd : v ∈ p.removed
    · exact Finset.mem_union_right _ (hrem v hv hd)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hd⟩)
  · intro hm
    obtain ⟨u,hu,he⟩ := hgamma v hm
    exact hI _ he (Finset.insert_subset_iff.mpr ⟨ht hu,Finset.singleton_subset_iff.mpr hv⟩)

def claim_47 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : STGraph n, 0 < G.card → stUniform 2 G →
    ∀ ζ : ℝ, 0 < ζ → ∀ I : Finset (Fin n),
      let p := stGraphSweep G ζ (fun v pass => v ∈ I ∧ pass)
      stDegreeMeasure G p.chosen ≤ 1/(ζ*stAverageDegree G)

theorem prove_claim_47 : claim_47 := by
  intro n hn G hcard hG ζ hζ I
  dsimp only
  have hN : 0 < (n:ℝ)*stAverageDegree G := by rw [stMass G hn hG]; positivity
  have hd := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  let p := stGraphSweep G ζ (fun v pass => v ∈ I ∧ pass)
  have hc : (p.gamma.card : ℝ) ≤ n := by
    exact_mod_cast (show p.gamma.card ≤ n from by
      simpa using Finset.card_le_card (Finset.subset_univ p.gamma))
  have hb := (stGraphPrune_bounds G ζ I).2.2.2
  unfold stDegreeMeasure
  apply (div_le_iff₀ hN).mpr
  have he : (1/(ζ*stAverageDegree G))*((n:ℝ)*stAverageDegree G) = n/ζ := by
    field_simp [hζ.ne',hd.ne']
  rw [he]
  exact (le_div_iff₀ hζ).mpr (by
    simpa [mul_comm] using hb.trans hc)

private lemma stGraphFinalCandidates {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (J : Fin n → Prop → Prop) (v : Fin n) (hv : v ∉ (stGraphSweep G ζ J).removed) :
    ((stGraphCandidates G (stGraphSweep G ζ J).gamma v).card : ℝ) < ζ*(stDegree G {v} : ℝ) := by
  classical
  have hstep (q : STGraphSweep n) (u : Fin n) :
      q.gamma ⊆ (stGraphSweepStep G ζ J q u).gamma ∧
      q.removed ⊆ (stGraphSweepStep G ζ J q u).removed := by
    unfold stGraphSweepStep
    dsimp only
    split
    · exact ⟨Finset.subset_union_left, by split; exact Finset.subset_insert _ _; exact Finset.Subset.rfl⟩
    · exact ⟨Finset.Subset.rfl, by split; exact Finset.subset_insert _ _; exact Finset.Subset.rfl⟩
  have hfold (xs : List (Fin n)) (q : STGraphSweep n) :
      q.gamma ⊆ (xs.foldl (stGraphSweepStep G ζ J) q).gamma ∧
      q.removed ⊆ (xs.foldl (stGraphSweepStep G ζ J) q).removed := by
    induction xs generalizing q with
    | nil => exact ⟨Finset.Subset.rfl,Finset.Subset.rfl⟩
    | cons u us ih => exact ⟨(hstep q u).1.trans (ih _).1, (hstep q u).2.trans (ih _).2⟩
  obtain ⟨xs,ys,hxy⟩ := List.mem_iff_append.mp (List.mem_finRange v)
  let q := xs.foldl (stGraphSweepStep G ζ J) (stGraphSweepEmpty n)
  let q' := stGraphSweepStep G ζ J q v
  let out := ys.foldl (stGraphSweepStep G ζ J) q'
  have hout : stGraphSweep G ζ J = out := by simp [stGraphSweep,hxy,out,q',q]
  have hg : q.gamma ⊆ out.gamma := (hstep q v).1.trans (hfold ys q').1
  rw [hout] at hv ⊢
  have hp : ¬ ζ*(stDegree G {v} : ℝ) ≤ (stGraphCandidates G q.gamma v).card := by
    intro h
    apply hv
    apply (hfold ys q').2
    unfold q' stGraphSweepStep
    dsimp only
    split <;> simp [h]
  apply lt_of_le_of_lt _ (lt_of_not_ge hp)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hv,he,hn⟩ := (Finset.mem_filter.mp hw).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,he,fun hb => hn (hg hb)⟩

private lemma stGraphExampleEdgeBound {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (J : Fin n → Prop → Prop) (hG : stUniform 2 G) (hs : G.Nodup) (hζ : 0 < ζ) :
    let p := stGraphSweep G ζ J
    let U := (Finset.univ \ p.removed) \ p.gamma
    ((stInduced G U).card : ℝ) ≤ ζ*((n:ℝ)*stAverageDegree G) := by
  classical
  let p := stGraphSweep G ζ J
  let U := (Finset.univ \ p.removed) \ p.gamma
  let P := stInduced G U
  change (P.card : ℝ) ≤ _
  have hP (e : Finset (Fin n)) (he : e ∈ P) : e ∈ G ∧ e ⊆ U := Multiset.mem_filter.mp he
  have hsum : ∑ v ∈ U, (stRootEdges P v).card = P.card := by
    apply stSumRootCard
    intro e he
    have hc := hG e (hP e he).1
    obtain ⟨v, hv⟩ := stRootExists e (Finset.card_pos.mp (by omega))
    exact ⟨v, (hP e he).2 hv.1, hv⟩
  have hcap (v : Fin n) (hv : v ∈ U) :
      ((stRootEdges P v).card : ℝ) ≤ ζ*(stDegree G {v}:ℝ) := by
    let F := stGraphCandidates G p.gamma v
    have hn : v ∉ p.removed := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
    have hf := stGraphFinalCandidates G ζ J v hn
    apply le_of_lt
    apply lt_of_le_of_lt _ hf
    apply Nat.cast_le.mpr
    have hnodup : (stRootEdges P v).Nodup := (hs.filter _).filter _
    rw [← Multiset.toFinset_card_of_nodup hnodup]
    have hsub : (stRootEdges P v).toFinset ⊆ F.image (fun w => ({v,w}:Finset (Fin n))) := by
      intro e he
      rw [Multiset.mem_toFinset] at he
      obtain ⟨heP,hev⟩ := Multiset.mem_filter.mp he
      have hc := hG e (hP e heP).1
      have hcard : (e.erase v).card = 1 := by rw [Finset.card_erase_of_mem hev.1, hc]
      obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hcard
      have hwe : w ∈ e.erase v := hw ▸ Finset.mem_singleton_self _
      have hwe' := Finset.mem_erase.mp hwe
      have heq : ({v,w}:Finset (Fin n)) = e := by rw [← hw, Finset.insert_erase hev.1]
      have hwF : w ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne (hev.2 w hwe'.2) hwe'.1.symm, heq.symm ▸ (hP e heP).1,
        (Finset.mem_sdiff.mp ((hP e heP).2 hwe'.2)).2⟩
      exact Finset.mem_image.mpr ⟨w,hwF,heq⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [← hsum,Nat.cast_sum]
  refine (Finset.sum_le_sum hcap).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hζ.le
  calc
    _ ≤ ∑ v : Fin n, (stDegree G {v}:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = _ := by
      by_cases hn : n = 0
      · subst n
        simp
      · rw [stAverageDegree, mul_comm, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

def claim_48 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : STGraph n, 0 < G.card → stUniform 2 G → G.Nodup →
    ∀ ζ : ℝ, 0 < ζ → ∀ I : Finset (Fin n), stIndependent G I →
      let p := stGraphSweep G ζ (fun v pass => v ∈ I ∧ pass)
      stDegreeMeasure G (stGraphContainer G ζ p.chosen) ≤ 1/2+ζ+1/(ζ*stAverageDegree G)

theorem prove_claim_48 : claim_48 := by
  classical
  intro n hn G he hG hs ζ hζ I hI
  dsimp only
  let J (v : Fin n) (pass : Prop) := v ∈ I ∧ pass
  let p := stGraphSweep G ζ J
  let U := (Finset.univ \ p.removed) \ p.gamma
  have hN : 0 < (n:ℝ)*stAverageDegree G := by rw [stMass G hn hG]; positivity
  have hr : stGraphSweep G ζ (fun v _ => v ∈ p.chosen) = p :=
    stGraphFold_replay G ζ J (List.finRange n) (stGraphSweepEmpty n)
      (List.nodup_finRange n) (by intro v _; simp [stGraphSweepEmpty])
  have hU : stDegreeMeasure G U ≤ 1/2+ζ := by
    have h := (prove_claim_41 n 2 hn (by decide) G he hG U).trans
      (stGraphExampleEdgeBound G ζ J hG hs hζ)
    rw [mul_assoc] at h
    have hb := le_of_mul_le_mul_right h hN
    linarith
  have hsub : stGraphContainer G ζ p.chosen ⊆ U ∪ p.chosen := by
    intro u hu
    unfold stGraphContainer at hu
    rw [hr] at hu
    rw [Finset.mem_sdiff] at hu
    rcases Finset.mem_union.mp hu.1 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hu.2⟩)
    · exact Finset.mem_union_right _ h
  calc
    _ ≤ stDegreeMeasure G U+stDegreeMeasure G p.chosen :=
      (stDegreeMeasure_mono G hN hsub).trans (stDegreeMeasure_add_cap G hN U p.chosen)
    _ ≤ _ := add_le_add hU (prove_claim_47 n hn G he hG ζ hζ I)

private noncomputable def stGraphSmallDegree {n : ℕ} (G : STGraph n) (ζ : ℝ) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => (stDegree G {v} : ℝ) < ζ*stAverageDegree G)

private noncomputable def stGraphRestrictedContainer {n : ℕ} (G : STGraph n) (ζ : ℝ)
    (T : Finset (Fin n)) : Finset (Fin n) :=
  let b := stGraphSweep G ζ (fun v _ => v ∈ T)
  ((Finset.univ \ b.removed) ∪ stGraphSmallDegree G ζ ∪ T) \ b.gamma

def claim_49 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ G : STGraph n, 0 < G.card → stUniform 2 G → G.Nodup →
    ∀ ζ : ℝ, 0 < ζ → ∀ I : Finset (Fin n), stIndependent G I →
      let p := stGraphSweep G ζ (fun v pass => v ∈ I \ stGraphSmallDegree G ζ ∧ pass)
      I ⊆ stGraphRestrictedContainer G ζ p.chosen ∧
      stDegreeMeasure G (stGraphRestrictedContainer G ζ p.chosen) ≤ 1/2+2*ζ+1/(ζ*stAverageDegree G) ∧
      (p.chosen.card : ℝ) ≤ n/(ζ^2*stAverageDegree G)

theorem prove_claim_49 : claim_49 := by
  classical
  intro n hn G he hG hs ζ hζ I hI
  let L := stGraphSmallDegree G ζ
  let I' := I \ L
  let J (v : Fin n) (pass : Prop) := v ∈ I' ∧ pass
  let p := stGraphSweep G ζ J
  let U := (Finset.univ \ p.removed) \ p.gamma
  let d := stAverageDegree G
  have hN : 0 < (n:ℝ)*d := by dsimp [d]; rw [stMass G hn hG]; positivity
  have hd := pos_of_mul_pos_right hN (Nat.cast_nonneg n)
  have hr : stGraphSweep G ζ (fun v _ => v ∈ p.chosen) = p :=
    stGraphFold_replay G ζ J (List.finRange n) (stGraphSweepEmpty n)
      (List.nodup_finRange n) (by intro v _; simp [stGraphSweepEmpty])
  obtain ⟨ht,hrem,hgamma,hw⟩ := stGraphPrune_bounds G ζ I'
  change I ⊆ stGraphRestrictedContainer G ζ p.chosen ∧ _ ∧ _
  refine ⟨?_,?_,?_⟩
  · intro v hv
    unfold stGraphRestrictedContainer
    rw [hr]
    refine Finset.mem_sdiff.mpr ⟨?_,?_⟩
    · by_cases hL : v ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
      · by_cases hm : v ∈ p.removed
        · exact Finset.mem_union_right _ (hrem v (Finset.mem_sdiff.mpr ⟨hv,hL⟩) hm)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hm⟩))
    · intro hm
      obtain ⟨u,hu,hedge⟩ := hgamma v hm
      exact hI _ hedge (Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_sdiff.mp (ht hu)).1,Finset.singleton_subset_iff.mpr hv⟩)
  · have hU : stDegreeMeasure G U ≤ 1/2+ζ := by
      have h := (prove_claim_41 n 2 hn (by decide) G he hG U).trans
        (stGraphExampleEdgeBound G ζ J hG hs hζ)
      rw [mul_assoc] at h
      have hb := le_of_mul_le_mul_right h hN
      linarith
    have hL : stDegreeMeasure G L ≤ ζ := by
      apply (div_le_iff₀ hN).mpr
      calc
        _ ≤ ∑ _v ∈ L, ζ*d := by
          apply Finset.sum_le_sum
          intro v hv
          exact (Finset.mem_filter.mp hv).2.le
        _ ≤ _ := by
          have hc : (L.card : ℝ) ≤ n := by
            exact_mod_cast (show L.card ≤ n by simpa using Finset.card_le_univ L)
          simp only [Finset.sum_const, nsmul_eq_mul]
          nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hζ.le hd.le)]
    have hsub : stGraphRestrictedContainer G ζ p.chosen ⊆ (U ∪ L) ∪ p.chosen := by
      intro v hv
      unfold stGraphRestrictedContainer at hv
      rw [hr] at hv
      obtain ⟨hm,hng⟩ := Finset.mem_sdiff.mp hv
      rcases Finset.mem_union.mp hm with hl | ht
      · apply Finset.mem_union_left
        rcases Finset.mem_union.mp hl with hu | hl
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,hng⟩)
        · exact Finset.mem_union_right _ hl
      · exact Finset.mem_union_right _ ht
    have hT := prove_claim_47 n hn G he hG ζ hζ I'
    dsimp only at hT
    have hh := (stDegreeMeasure_mono G hN hsub).trans (stDegreeMeasure_add_cap G hN (U ∪ L) p.chosen)
    have hUL := stDegreeMeasure_add_cap G hN U L
    linarith
  · have hb : (p.chosen.card : ℝ)*(ζ*d) ≤ ∑ v ∈ p.chosen, (stDegree G {v}:ℝ) := by
      calc
        _ = ∑ _v ∈ p.chosen, ζ*d := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro v hv
          have hL := (Finset.mem_sdiff.mp (ht hv)).2
          apply le_of_not_gt
          intro hl
          exact hL (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)
    have hc : (p.gamma.card : ℝ) ≤ n := by
      exact_mod_cast (show p.gamma.card ≤ n by simpa using Finset.card_le_univ p.gamma)
    apply (le_div_iff₀ (show 0 < ζ^2*d by positivity)).mpr
    nlinarith only [hw,hc,mul_le_mul_of_nonneg_left hb hζ.le]

end Audit.A4248
