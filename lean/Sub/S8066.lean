import Mathlib
import Audit.A2686

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8066

open Audit.A2686 Finset Real MeasureTheory
open scoped Classical ENNReal
variable {n r t R : ℕ}

-- Proposition (Hoeffding-Azuma) as printed in 2306.04007v5, lines
-- 467-470: the hypothesis bounds the absolute increment.
-- A single fair sign has a unit increment and a lower tail of 1/2.
noncomputable def coin : Measure Bool :=
  (1/2:ℝ≥0∞) • Measure.dirac false + (1/2:ℝ≥0∞) • Measure.dirac true
def value (b : Bool) : ℝ := if b then 1 else -1
def revealed : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq j := if j=0 then ⊥ else inferInstance
  mono' := by
    intro i j ij
    by_cases e : i=0
    · simp [e]
    · simp [e,show j≠0 by omega]
  le' := by intro i;split <;> simp

theorem refute_claim_5 : ¬ Audit.A2686.claim_5 := by
  intro printed
  have : IsProbabilityMeasure coin := ⟨by simpa [coin] using (ENNReal.add_halves 1)⟩
  let Z := fun i => coin[value | revealed i]
  have mart : Martingale Z revealed coin := martingale_condExp _ _ _
  have mean : (∫ b, value b ∂coin) = 0 := by
    rw [coin,integral_add_measure,integral_smul_measure,integral_smul_measure,
      integral_dirac,integral_dirac]
    · simp [value]
    · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
    · exact (integrable_dirac (by simp)).smul_measure (by finiteness)
  have zero : Z 0 = fun _ => 0 := by
    unfold Z
    rw [show revealed 0=⊥ by simp [revealed],condExp_bot,mean]
  have one : Z 1 = value := by
    have int : Integrable value coin := by exact Integrable.of_finite
    unfold Z
    rw [show revealed 1=(inferInstance : MeasurableSpace Bool) by simp [revealed]]
    exact condExp_of_stronglyMeasurable le_rfl
      (measurable_of_finite value).stronglyMeasurable int
  have bound := printed coin revealed Z mart mart.integrable
    (fun _ _ => by simp [zero]) 1 (fun _ => 1) 1 zero_le_one (fun _ => zero_lt_one)
    (fun b i hi => by
      have : i=0 := by omega
      subst i;cases b <;> norm_num [zero,one,value])
  have sub : ({false} : Set Bool) ⊆ {b | Z 1 b-Z 0 b ≤ -1} := by
    simp [zero,one,value]
  have le := (measure_mono (μ:=coin) sub).trans bound
  norm_num [coin,Measure.dirac_apply] at le
  have small : exp (-2) < 1/2 := by
    rw [exp_neg,←one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp 2])
  have r := ENNReal.toReal_mono (by finiteness) le
  norm_num [ENNReal.toReal_ofReal (exp_pos _).le] at r
  linarith

variable {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {α : ℝ}

noncomputable def near (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :=
  S.filter (G.Adj x)

theorem degreeSum (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ x∈S, (near G S x).card) = 2*ecount G S := by
  let f := fun x y => if x < y ∧ x∈S ∧ y∈S ∧ G.Adj x y then (1:ℕ) else 0
  have eq : ecount G S = ∑ x, ∑ y, f x y := by
    unfold ecount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Fintype.sum_prod_type]
  have point (x y) : (if x∈S ∧ y∈S ∧ G.Adj x y then (1:ℕ) else 0)=f x y+f y x := by
    rcases lt_trichotomy x y with h|h|h
    · simp [f,h,h.not_gt]
    · subst y;simp [f]
    · simp [f,h,h.not_gt,G.adj_comm (u:=x) (v:=y),and_left_comm]
  have row (x) : (if x∈S then (near G S x).card else 0)=∑ y, (f x y+f y x) := by
    simp_rw [←point]
    by_cases h : x∈S
    · rw [ite_eq_left h,near]
      simp [h]
      congr 1
      ext y;simp
    · simp [h]
  have sum := sum_congr (s₁:=univ) rfl (fun x _ => row x)
  rw [←sum_filter,filter_mem_eq_inter,univ_inter] at sum
  rw [sum,eq,two_mul]
  simp_rw [sum_add_distrib]
  exact congrArg (_+·) sum_comm

noncomputable def after (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :=
  (S.erase x) \ near G S x

theorem high (density : ∀ U : Finset (Fin n), R ≤ U.card →
    α * (U.card:ℝ)^2 ≤ 2*(ecount G U:ℝ))
    (ne : S.Nonempty) (large : R ≤ S.card) :
    ∃ x∈S, α*S.card ≤ (near G S x).card := by
  obtain ⟨x,hx,big⟩ := exists_max_image S (fun x => (near G S x).card) ne
  have e := sum_le_sum big
  rw [degreeSum,sum_const,smul_eq_mul] at e
  have eq : 2*(ecount G S:ℝ) ≤ (S.card:ℝ)*(near G S x).card := by exact_mod_cast e
  refine ⟨x,hx,?_⟩
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr ne) : 0<(S.card:ℝ))
  linarith [density _ large]

theorem afterSize (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (after G S x).card + (near G S x).card ≤ S.card := by
  rw [←card_union_of_disjoint (show Disjoint (after G S x) (near G S x) from sdiff_disjoint)]
  exact card_le_card (union_subset (sdiff_subset.trans (erase_subset _ _)) (filter_subset _ _))

theorem pick (density : ∀ U : Finset (Fin n), R ≤ U.card →
    α * (U.card:ℝ)^2 ≤ 2*(ecount G U:ℝ)) (pa : 0 ≤ α)
    (bound : exp (-α*((r+1:ℕ):ℝ))*S.card ≤ R)
    (ne : S.Nonempty) :
    ∃ x∈S, exp (-α*r)*(after G S x).card ≤ R := by
  rcases le_or_gt R S.card with large|small
  · obtain ⟨x,hx,big⟩ := high density ne large
    have sizes : ((after G S x).card:ℝ)+(near G S x).card ≤ S.card :=
      by exact_mod_cast afterSize G S x
    have step : ((after G S x).card:ℝ) ≤ exp (-α)*S.card := by
      linarith [mul_le_mul_of_nonneg_right (add_one_le_exp (-α)) (Nat.cast_nonneg S.card)]
    refine ⟨x,hx,?_⟩
    apply le_trans (mul_le_mul_of_nonneg_left step (exp_pos _).le)
    rw [←mul_assoc,←exp_add,show -α*r+-α= -α*((r+1:ℕ):ℝ) by push_cast;ring]
    exact bound
  · obtain ⟨x,hx⟩ := ne
    have size := afterSize G S x
    refine ⟨x,hx,?_⟩
    apply le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pa)
        (Nat.cast_nonneg _))))
    exact Nat.cast_le.mpr (by omega)

noncomputable def sets (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (t : ℕ) :=
  (S.powersetCard t).filter (fun U : Finset (Fin n) => G.IsIndepSet (U : Set (Fin n)))

theorem inSets : T∈sets G S t ↔ T ⊆ S ∧ T.card=t ∧
    G.IsIndepSet (T : Set (Fin n)) := by
  simp [sets,and_assoc]

theorem basic (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (t : ℕ) :
    (sets G S t).card ≤ Nat.choose S.card t :=
  (card_filter_le _ _).trans_eq (card_powersetCard _ _)

-- Split by membership of a fixed high-degree vertex. The containing
-- branch has a smaller vertex set and one fewer required selection.
theorem splitCount (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) (t : ℕ) :
    (sets G S (t+1)).card ≤ (sets G (S.erase x) (t+1)).card + (sets G (after G S x) t).card := by
  let omitX := sets G (S.erase x) (t+1)
  let useX := (sets G (after G S x) t).image (insert x)
  have sub : sets G S (t+1) ⊆ omitX∪useX := by
    intro U hU
    obtain ⟨sub,card,free⟩ := inSets.mp hU
    by_cases mem : x∈U
    · apply mem_union_right
      refine mem_image.mpr ⟨U.erase x,?_,insert_erase mem⟩
      refine inSets.mpr ⟨?_,by rw [card_erase_of_mem mem,card];omega,?_⟩
      · intro y hy
        obtain ⟨ne,uy⟩ := mem_erase.mp hy
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,sub uy⟩,fun yy =>
          free mem uy ne.symm (mem_filter.mp yy).2⟩
      · intro a ha b hb ne
        exact free (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne
    · apply mem_union_left
      refine inSets.mpr ⟨?_,card,free⟩
      exact fun y hy => mem_erase.mpr ⟨fun eq => mem (eq ▸ hy),sub hy⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem countBound (density : ∀ U : Finset (Fin n), R ≤ U.card →
    α * (U.card:ℝ)^2 ≤ 2*(ecount G U:ℝ)) (pa : 0 ≤ α)
    (bound : exp (-α*(r:ℝ))*S.card ≤ R) (rt : r ≤ t) :
    (sets G S t).card ≤ Nat.choose S.card r * Nat.choose R (t-r) := by
  induction S using Finset.strongInductionOn generalizing r t with
  | _ S ih =>
    cases r with
    | zero =>
      simp at bound ⊢
      exact (basic _ _ _).trans (Nat.choose_le_choose _ bound)
    | succ r =>
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
      by_cases empty : S=∅
      · have no : sets G S (t+1)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro U hU
          have e := inSets.mp hU
          have := card_le_card e.1
          rw [empty,card_empty] at this
          omega
        simp [no]
      have ne := nonempty_iff_ne_empty.mpr empty
      obtain ⟨x,hx,small⟩ := pick density pa bound ne
      have s1 := erase_ssubset hx
      have s2 : after G S x ⊆ S.erase x := sdiff_subset
      have lt : after G S x ⊂ S := Finset.ssubset_of_subset_of_ssubset s2 s1
      have omitBd := ih _ s1
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (erase_subset x S)))
          (exp_pos _).le).trans bound) rt
      have useBd := ih _ lt small (by omega : r ≤ t)
      have le := (splitCount G S x t).trans (Nat.add_le_add omitBd
        (useBd.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose r (card_le_card s2)))))
      rw [card_erase_of_mem hx,Nat.succ_sub_succ_eq_sub] at le
      rw [Nat.choose_succ_right _ _ (card_pos.mpr ne),add_mul,Nat.succ_sub_succ_eq_sub,add_comm]
      exact le

theorem prove_claim_6 : Audit.A2686.claim_6 := by
  intro n G r R t α pa _ upper density rt
  have bound := countBound (S:=univ) density pa (r:=r) (by simpa using upper) rt
  rw [card_univ,Fintype.card_fin] at bound
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply le_trans _ bound
  apply card_le_card
  intro U h
  obtain ⟨_,e⟩ := mem_filter.mp h
  exact inSets.mpr ⟨subset_univ _,e.1,e.2⟩

end Sub.S8066
