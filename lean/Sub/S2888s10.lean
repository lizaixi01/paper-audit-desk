import Mathlib
import Audit.A2888
import Audit.A2888s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2888s10

open scoped BigOperators
open Audit.A2888s10

private lemma reportedVal_nonneg {n : ℕ} {s : Fin n} (a : Profile n s) (i : Buyer n s) :
    0 ≤ ReportedVal a i := by
  unfold ReportedVal
  cases h : a i with
  | none => exact le_rfl
  | some x => exact x.1.2

private lemma nonnull_setReport_iff {n : ℕ} {s : Fin n} (b : Profile n s)
    (i : Buyer n s) (R : Finset (Fin n)) (w₁ w₂ : Val) (j : Buyer n s) :
    Nonnull (SetReport b i w₁ R) j ↔ Nonnull (SetReport b i w₂ R) j := by
  unfold Nonnull SetReport
  by_cases hji : j = i
  · rw [ite_eq_left hji, ite_eq_left hji]
    exact ⟨fun _ => ⟨(w₂, R), rfl⟩, fun _ => ⟨(w₁, R), rfl⟩⟩
  · rw [ite_eq_right hji, ite_eq_right hji]

private lemma reportedVal_setReport_self {n : ℕ} {s : Fin n} (b : Profile n s)
    (i : Buyer n s) (w : Val) (R : Finset (Fin n)) :
    ReportedVal (SetReport b i w R) i = w.1 := by
  unfold ReportedVal SetReport
  rw [ite_eq_left rfl]

private lemma reportedVal_setReport_ne {n : ℕ} {s : Fin n} (b : Profile n s)
    (i j : Buyer n s) (w : Val) (R : Finset (Fin n)) (hji : j ≠ i) :
    ReportedVal (SetReport b i w R) j = ReportedVal b j := by
  unfold ReportedVal SetReport
  rw [ite_eq_right hji]

private lemma step_setReport_iff {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (b : Profile n s) (i : Buyer n s) (R : Finset (Fin n)) (w₁ w₂ : Val) (x y : Fin n) :
    Step r (SetReport b i w₁ R) x y ↔ Step r (SetReport b i w₂ R) x y := by
  unfold Step SetReport
  refine or_congr Iff.rfl (exists_congr fun hx => ?_)
  by_cases hxi : (⟨x, hx⟩ : Buyer n s) = i
  · rw [ite_eq_left hxi, ite_eq_left hxi]
    constructor
    · rintro ⟨_, R', h', hy⟩
      have hR : R = R' := congrArg Prod.snd (Option.some.inj h')
      rw [← hR] at hy
      exact ⟨w₂, R, rfl, hy⟩
    · rintro ⟨_, R', h', hy⟩
      have hR : R = R' := congrArg Prod.snd (Option.some.inj h')
      rw [← hR] at hy
      exact ⟨w₁, R, rfl, hy⟩
  · rw [ite_eq_right hxi, ite_eq_right hxi]

private lemma reflTransGen_mono {α : Type*} {p q : α → α → Prop}
    (hpq : ∀ u v, p u v → q u v) {x y : α}
    (h : Relation.ReflTransGen p x y) : Relation.ReflTransGen q x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hpq _ _ hbc)

private lemma reach_setReport_iff {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (b : Profile n s) (i : Buyer n s) (R : Finset (Fin n)) (w₁ w₂ : Val) (x y : Fin n) :
    Reach r (SetReport b i w₁ R) x y ↔ Reach r (SetReport b i w₂ R) x y :=
  ⟨reflTransGen_mono fun u v h => (step_setReport_iff r b i R w₁ w₂ u v).mp h,
   reflTransGen_mono fun u v h => (step_setReport_iff r b i R w₁ w₂ u v).mpr h⟩

private lemma reachWithout_setReport_iff {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (b : Profile n s) (i : Buyer n s) (R : Finset (Fin n)) (w₁ w₂ : Val) (k x y : Fin n) :
    ReachWithout r (SetReport b i w₁ R) k x y ↔
      ReachWithout r (SetReport b i w₂ R) k x y :=
  ⟨reflTransGen_mono fun u v ⟨hu, hv, hs⟩ =>
      ⟨hu, hv, (step_setReport_iff r b i R w₁ w₂ u v).mp hs⟩,
   reflTransGen_mono fun u v ⟨hu, hv, hs⟩ =>
      ⟨hu, hv, (step_setReport_iff r b i R w₁ w₂ u v).mpr hs⟩⟩

private lemma feasible_setReport_imp {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (b : Profile n s) (i : Buyer n s) (R : Finset (Fin n)) (w₁ w₂ : Val) :
    Feasible r (SetReport b i w₁ R) → Feasible r (SetReport b i w₂ R) := by
  rintro ⟨hv, hr⟩
  refine ⟨fun j w' R' hj => ?_, fun j hj => ?_⟩
  · unfold SetReport at hj
    by_cases hji : j = i
    · rw [ite_eq_left hji] at hj
      have hR : R = R' := congrArg Prod.snd (Option.some.inj hj)
      rw [← hR, hji]
      exact hv i w₁ R (by unfold SetReport; rw [ite_eq_left rfl])
    · rw [ite_eq_right hji] at hj
      exact hv j w' R' (by unfold SetReport; rw [ite_eq_right hji]; exact hj)
  · exact (reach_setReport_iff r b i R w₁ w₂ s j.1).mp
      (hr j ((nonnull_setReport_iff b i R w₁ w₂ j).mpr hj))

private lemma feasible_setReport_iff {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (b : Profile n s) (i : Buyer n s) (R : Finset (Fin n)) (w₁ w₂ : Val) :
    Feasible r (SetReport b i w₁ R) ↔ Feasible r (SetReport b i w₂ R) :=
  ⟨feasible_setReport_imp r b i R w₁ w₂, feasible_setReport_imp r b i R w₂ w₁⟩

private lemma step_source_ne_of_not_nonnull {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) (hni : ¬ Nonnull a i) {u z : Fin n}
    (h_step : Step r a u z) : u ≠ i.1 := by
  intro hu_eq
  rcases h_step with ⟨hus, _⟩ | ⟨hu, w, R, hau, _⟩
  · exact i.2 (hu_eq.symm.trans hus)
  · have hb : (⟨u, hu⟩ : Buyer n s) = i := Subtype.ext hu_eq
    rw [hb] at hau
    exact hni ⟨(w, R), hau⟩

private lemma reachWithout_of_not_nonnull {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) (hni : ¬ Nonnull a i)
    {y : Fin n} (h_reach : Reach r a s y) :
    y ≠ i.1 → ReachWithout r a i.1 s y := by
  induction h_reach with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | tail _ h_step ih =>
    intro hzi
    have hui := step_source_ne_of_not_nonnull r a i hni h_step
    exact Relation.ReflTransGen.tail (ih hui) ⟨hui, hzi, h_step⟩

private lemma step_removeD_of_reachWithout {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) {u z : Fin n}
    (h_su : ReachWithout r a i.1 s u) (hui : u ≠ i.1) (h_step : Step r a u z) :
    Step r (RemoveD r a i) u z := by
  rcases h_step with ⟨hus, hyr⟩ | ⟨hu, w, R, hau, hyR⟩
  · exact Or.inl ⟨hus, hyr⟩
  · refine Or.inr ⟨hu, w, R, ?_, hyR⟩
    let u' : Buyer n s := ⟨u, hu⟩
    have hnD : ¬ InD r a i u' := by
      rintro (hu'_eq | ⟨_, _, _, hn_rw⟩)
      · exact hui (congrArg Subtype.val hu'_eq)
      · exact hn_rw h_su
    dsimp only [RemoveD]
    rw [ite_eq_right hnD]
    exact hau

private lemma reach_removeD_of_reachWithout {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) {y : Fin n}
    (h_rw : ReachWithout r a i.1 s y) : Reach r (RemoveD r a i) s y := by
  induction h_rw with
  | refl => exact Relation.ReflTransGen.refl
  | tail h_su h_step ih =>
    exact Relation.ReflTransGen.tail ih
      (step_removeD_of_reachWithout r a i h_su h_step.1 h_step.2.2)

private lemma feasible_removeD {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (a : Profile n s) (i : Buyer n s) (ha : Feasible r a) :
    Feasible r (RemoveD r a i) := by
  refine ⟨fun j w R hj => ?_, fun j hj => ?_⟩
  · unfold RemoveD at hj
    by_cases hD : InD r a i j
    · rw [ite_eq_left hD] at hj
      cases hj
    · rw [ite_eq_right hD] at hj
      exact ha.1 j w R hj
  · rcases hj with ⟨x, hx⟩
    unfold RemoveD at hx
    by_cases hD : InD r a i j
    · rw [ite_eq_left hD] at hx
      cases hx
    · rw [ite_eq_right hD] at hx
      have hja : Nonnull a j := ⟨x, hx⟩
      have hji : j ≠ i := fun h => hD (Or.inl h)
      have hnCrit : ¬ IsCritical r a i j := fun h => hD (Or.inr h)
      have h_rw : ReachWithout r a i.1 s j.1 := by
        by_cases hia : Nonnull a i
        · refine Classical.byContradiction fun hrw => ?_
          exact hnCrit ⟨hji.symm, hia, hja, hrw⟩
        · exact reachWithout_of_not_nonnull r a i hia (ha.2 j hja)
            (fun h => hji (Subtype.ext h))
      exact reach_removeD_of_reachWithout r a i h_rw

private lemma wOutside_setReport_eq {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (π : Alloc n s r) (b : Profile n s) (i : Buyer n s) (R : Finset (Fin n))
    (w₁ w₂ : Val)
    (hw₁ : Feasible r (SetReport b i w₁ R))
    (hw₂ : Feasible r (SetReport b i w₂ R)) :
    WOutside r π i ⟨SetReport b i w₁ R, hw₁⟩ =
      WOutside r π i ⟨SetReport b i w₂ R, hw₂⟩ := by
  have h_inD : ∀ j : Buyer n s,
      InD r (SetReport b i w₁ R) i j ↔ InD r (SetReport b i w₂ R) i j := by
    intro j
    unfold InD IsCritical
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (nonnull_setReport_iff b i R w₁ w₂ i) (and_congr
      (nonnull_setReport_iff b i R w₁ w₂ j) (not_congr
      (reachWithout_setReport_iff r b i R w₁ w₂ i.1 s j.1)))))
  have h_rem_eq : RemoveD r (SetReport b i w₁ R) i = RemoveD r (SetReport b i w₂ R) i := by
    funext j
    dsimp only [RemoveD]
    by_cases hj : InD r (SetReport b i w₁ R) i j
    · rw [ite_eq_left hj, ite_eq_left ((h_inD j).mp hj)]
    · have hji : j ≠ i := fun h => hj (Or.inl h)
      rw [ite_eq_right hj, ite_eq_right (fun h => hj ((h_inD j).mpr h))]
      unfold SetReport
      rw [ite_eq_right hji, ite_eq_right hji]
  have hr1 := feasible_removeD r (SetReport b i w₁ R) i hw₁
  have hr2 := feasible_removeD r (SetReport b i w₂ R) i hw₂
  have h_prof :
      RemoveDProfile r ⟨SetReport b i w₁ R, hw₁⟩ i =
        RemoveDProfile r ⟨SetReport b i w₂ R, hw₂⟩ i := by
    unfold RemoveDProfile
    dsimp only
    rw [dite_eq_left hr1, dite_eq_left hr2]
    exact Subtype.ext h_rem_eq
  unfold WOutside
  dsimp only
  rw [h_prof]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : InD r (SetReport b i w₁ R) i j
  · rw [ite_eq_left hj, ite_eq_left ((h_inD j).mp hj)]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj ((h_inD j).mpr h))]

private lemma sum_ite_one {n : ℕ} {s : Fin n} (i : Buyer n s) :
    (∑ m : Buyer n s, (if m = i then (1 : ℕ) else 0)) = 1 := by
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro m _ hmi
    rw [ite_eq_right hmi]
  · intro hi
    cases hi (Finset.mem_univ i)

private lemma allocFeasible_unique {n : ℕ} {s : Fin n} {r : Fin n → Finset (Fin n)}
    {π : Alloc n s r} (hπ : AllocFeasible r π) (a : FeasibleProfile n s r)
    (i k : Buyer n s) (hpi : π i a = true) (hki : k ≠ i) :
    π k a = false := by
  cases hpk : π k a
  · rfl
  · have hsum_le := (hπ a).1
    have h_pair :
        ∑ m : Buyer n s, ((if m = i then (1 : ℕ) else 0) + (if m = k then (1 : ℕ) else 0)) ≤
          ∑ m : Buyer n s, (if π m a then (1 : ℕ) else 0) := by
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hmi : m = i
      · have hmk : m ≠ k := fun h => hki (h.symm.trans hmi)
        rw [ite_eq_left hmi, ite_eq_right hmk, hmi, ite_eq_left hpi]
      · by_cases hmk : m = k
        · rw [ite_eq_right hmi, ite_eq_left hmk, hmk, ite_eq_left hpk]
        · rw [ite_eq_right hmi, ite_eq_right hmk]
          exact Nat.zero_le _
    rw [Finset.sum_add_distrib, sum_ite_one i, sum_ite_one k] at h_pair
    have h21 : (2 : ℕ) ≤ 1 := le_trans h_pair hsum_le
    cases Nat.not_succ_le_self 1 h21

private lemma welfare_eq_of_alloc {n : ℕ} {s : Fin n} {r : Fin n → Finset (Fin n)}
    {π : Alloc n s r} (hπ : AllocFeasible r π) (a : FeasibleProfile n s r)
    (i : Buyer n s) (hpi : π i a = true) :
    Welfare π a = ReportedVal a.1 i := by
  unfold Welfare
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left ((hπ a).2 i hpi), ite_eq_left hpi]
  · intro k _ hki
    have hpk := allocFeasible_unique hπ a i k hpi hki
    by_cases hkn : Nonnull a.1 k
    · rw [ite_eq_left hkn, ite_eq_right (fun h => Bool.false_ne_true (hpk.symm.trans h))]
    · rw [ite_eq_right hkn]
  · intro hi_nmem
    simp only [Finset.mem_univ,not_true_eq_false] at hi_nmem

private noncomputable def singleAlloc {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (j : Buyer n s) : Alloc n s r :=
  fun k p =>
    letI := Classical.propDecidable
    if k = j ∧ Nonnull p.1 j then true else false

private lemma singleAlloc_feasible {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (j : Buyer n s) : AllocFeasible r (singleAlloc r j) := by
  intro p
  refine ⟨?_, fun k hk => ?_⟩
  · have h_le :
        (∑ k : Buyer n s, if singleAlloc r j k p then (1 : ℕ) else 0) ≤
          ∑ k : Buyer n s, (if k = j then (1 : ℕ) else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hkj : k = j
      · rw [ite_eq_left hkj]
        by_cases h : singleAlloc r j k p = true
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact Nat.zero_le _
      · have hkf : singleAlloc r j k p = false := by
          unfold singleAlloc
          rw [ite_eq_right (fun h => hkj h.1)]
        rw [ite_eq_right hkj, ite_eq_right (fun h => Bool.false_ne_true (hkf.symm.trans h))]
    exact le_trans h_le (le_of_eq (sum_ite_one j))
  · unfold singleAlloc at hk
    by_cases h : k = j ∧ Nonnull p.1 j
    · rw [h.1]; exact h.2
    · rw [ite_eq_right h] at hk; cases hk

private lemma welfare_singleAlloc {n : ℕ} {s : Fin n} (r : Fin n → Finset (Fin n))
    (p : FeasibleProfile n s r) (j : Buyer n s) (hj : Nonnull p.1 j) :
    Welfare (singleAlloc r j) p = ReportedVal p.1 j := by
  refine welfare_eq_of_alloc (singleAlloc_feasible r j) p j ?_
  unfold singleAlloc
  rw [ite_eq_left ⟨rfl, hj⟩]

private lemma welfare_nonneg {n : ℕ} {s : Fin n} {r : Fin n → Finset (Fin n)}
    (π : Alloc n s r) (p : FeasibleProfile n s r) : 0 ≤ Welfare π p := by
  unfold Welfare
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hnn : Nonnull p.1 k
  · rw [ite_eq_left hnn]
    by_cases hpk : π k p = true
    · rw [ite_eq_left hpk]; exact reportedVal_nonneg p.1 k
    · rw [ite_eq_right hpk]
  · rw [ite_eq_right hnn]

private lemma welfare_le_of_not_alloc {n : ℕ} {s : Fin n} {r : Fin n → Finset (Fin n)}
    {π : Alloc n s r} (hπ : AllocFeasible r π) (p : FeasibleProfile n s r)
    (i : Buyer n s) (hpi_false : π i p = false)
    (M : ℝ) (hM0 : 0 ≤ M) (hMle : ∀ k, k ≠ i → Nonnull p.1 k → ReportedVal p.1 k ≤ M) :
    Welfare π p ≤ M := by
  by_cases hex : ∃ k : Buyer n s, π k p = true
  · rcases hex with ⟨k, hpk⟩
    have hki : k ≠ i := fun h => by rw [h, hpi_false] at hpk; cases hpk
    rw [welfare_eq_of_alloc hπ p k hpk]
    exact hMle k hki ((hπ p).2 k hpk)
  · have h_zero : Welfare π p = 0 := by
      unfold Welfare
      rw [Finset.sum_eq_zero]
      intro k _
      have hpk_ne : ¬ (π k p = true) := fun h => hex ⟨k, h⟩
      by_cases hnn : Nonnull p.1 k
      · rw [ite_eq_left hnn, ite_eq_right hpk_ne]
      · rw [ite_eq_right hnn]
    rw [h_zero]
    exact hM0

private lemma claim_10_to_claim_1 : Audit.A2888.claim_10 → Audit.A2888s10.claim_1 := by
  intro h10 n s r _ _ v _ π hπ i R b _ hFeas w hw
  let otherVal : Buyer n s → ℝ := fun j =>
    letI := Classical.propDecidable
    if j ≠ i ∧ Nonnull b j then ReportedVal b j else 0
  obtain ⟨j₀, _, hj₀max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Buyer n s)) otherVal ⟨i, Finset.mem_univ i⟩
  let M : ℝ := otherVal j₀
  have hM0 : 0 ≤ M := by
    have hi0 : otherVal i = 0 := by
      dsimp only [otherVal]
      rw [ite_eq_right (fun h => h.1 rfl)]
    rw [← hi0]
    exact hj₀max i (Finset.mem_univ i)
  have hMle : ∀ j : Buyer n s, j ≠ i → Nonnull b j → ReportedVal b j ≤ M := by
    intro j hji hjb
    have hj_eq : otherVal j = ReportedVal b j := by
      dsimp only [otherVal]
      rw [ite_eq_left ⟨hji, hjb⟩]
    rw [← hj_eq]
    exact hj₀max j (Finset.mem_univ j)
  have hMex : M = 0 ∨ ∃ j : Buyer n s, j ≠ i ∧ Nonnull b j ∧ M = ReportedVal b j := by
    by_cases h : j₀ ≠ i ∧ Nonnull b j₀
    · exact Or.inr ⟨j₀, h.1, h.2, by dsimp only [M, otherVal]; rw [ite_eq_left h]⟩
    · exact Or.inl (by dsimp only [M, otherVal]; rw [ite_eq_right h])
  have h_feas_t : ∀ (t : ℝ) (ht : 0 ≤ t), Feasible r (SetReport b i ⟨t, ht⟩ R) :=
    fun t ht => (feasible_setReport_iff r b i R (v i.1) ⟨t, ht⟩).mp hFeas
  let a : ℝ → ℝ := fun t =>
    letI := Classical.propDecidable
    if ht : 0 ≤ t then
      if π i ⟨SetReport b i ⟨t, ht⟩ R, h_feas_t t ht⟩ then 1 else 0
    else 0
  have ha01 : ∀ t, a t = 0 ∨ a t = 1 := by
    intro t
    dsimp only [a]
    by_cases ht : 0 ≤ t
    · rw [dite_eq_left ht]
      by_cases hpi : π i ⟨SetReport b i ⟨t, ht⟩ R, h_feas_t t ht⟩ = true
      · rw [ite_eq_left hpi]; exact Or.inr rfl
      · rw [ite_eq_right hpi]; exact Or.inl rfl
    · rw [dite_eq_right ht]; exact Or.inl rfl
  have ha1 : ∀ t, a t = 1 → M ≤ t := by
    intro t hat
    by_cases ht : 0 ≤ t
    · dsimp only [a] at hat
      rw [dite_eq_left ht] at hat
      by_cases hpi : π i ⟨SetReport b i ⟨t, ht⟩ R, h_feas_t t ht⟩ = true
      · rcases hMex with hM_zero | ⟨j, hji, hjb, hMj⟩
        · rw [hM_zero]; exact ht
        · let a_t : FeasibleProfile n s r := ⟨SetReport b i ⟨t, ht⟩ R, h_feas_t t ht⟩
          have hjb_t : Nonnull a_t.1 j := by
            rcases hjb with ⟨x, hx⟩
            refine ⟨x, ?_⟩
            dsimp only [a_t, SetReport]
            rw [ite_eq_right hji]
            exact hx
          have h_welf_single : Welfare (singleAlloc r j) a_t = M := by
            rw [welfare_singleAlloc r a_t j hjb_t, reportedVal_setReport_ne b i j ⟨t, ht⟩ R hji, hMj]
          have h_welf_pi : Welfare π a_t = t := by
            rw [welfare_eq_of_alloc hπ.1 a_t i hpi, reportedVal_setReport_self]
          rw [← h_welf_single, ← h_welf_pi]
          exact hπ.2 a_t (singleAlloc r j) (singleAlloc_feasible r j)
      · rw [ite_eq_right hpi] at hat; norm_num at hat
    · dsimp only [a] at hat; rw [dite_eq_right ht] at hat; norm_num at hat
  have haM : ∀ t, M < t → a t = 1 := by
    intro t hMt
    have ht : 0 ≤ t := le_trans hM0 (le_of_lt hMt)
    let a_t : FeasibleProfile n s r := ⟨SetReport b i ⟨t, ht⟩ R, h_feas_t t ht⟩
    have hpi : π i a_t = true := by
      cases hpi' : π i a_t
      · have h_welf_le : Welfare π a_t ≤ M := by
          refine welfare_le_of_not_alloc hπ.1 a_t i hpi' M hM0 fun k hki hk_nn => ?_
          rw [reportedVal_setReport_ne b i k ⟨t, ht⟩ R hki]
          rcases hk_nn with ⟨x, hx⟩
          dsimp only [a_t, SetReport] at hx
          rw [ite_eq_right hki] at hx
          exact hMle k hki ⟨x, hx⟩
        have hi_nn : Nonnull a_t.1 i := ⟨(⟨t, ht⟩, R), by dsimp only [a_t, SetReport]; rw [ite_eq_left rfl]⟩
        have h_welf_single : Welfare (singleAlloc r i) a_t = t := by
          rw [welfare_singleAlloc r a_t i hi_nn, reportedVal_setReport_self]
        have ht_le_M : t ≤ M :=
          le_trans (le_of_eq h_welf_single.symm)
            (le_trans (hπ.2 a_t (singleAlloc r i) (singleAlloc_feasible r i)) h_welf_le)
        cases lt_irrefl M (lt_of_lt_of_le hMt ht_le_M)
      · rfl
    dsimp only [a]
    rw [dite_eq_left ht, ite_eq_left hpi]
  let T : ℝ := WOutside r π i ⟨SetReport b i (v i.1) R, hFeas⟩
  have h_util_eq : ∀ (u : Val) (hu : Feasible r (SetReport b i u R)),
      Utility ((v i.1).1) π (VcgPayment r π) ⟨SetReport b i u R, hu⟩ i =
        max u.1 M + a u.1 * ((v i.1).1 - u.1) - T := by
    intro u hu
    let a_u : FeasibleProfile n s r := ⟨SetReport b i u R, hu⟩
    have h_nn : Nonnull a_u.1 i := ⟨(u, R), by dsimp only [a_u, SetReport]; rw [ite_eq_left rfl]⟩
    have h_rep : ReportedVal a_u.1 i = u.1 := reportedVal_setReport_self b i u R
    have h_wout : WOutside r π i a_u = T :=
      wOutside_setReport_eq r π b i R u (v i.1) hu hFeas
    cases hpi : π i a_u
    · have hpi_ne : ¬ (π i a_u = true) := fun h => Bool.false_ne_true (hpi.symm.trans h)
      have h_au0 : a u.1 = 0 := by
        dsimp only [a]
        rw [dite_eq_left u.2, ite_eq_right hpi_ne]
      have huM : u.1 ≤ M := by
        by_cases hMu : M < u.1
        · have h_abs : (0 : ℝ) = 1 := h_au0.symm.trans (haM u.1 hMu)
          norm_num at h_abs
        · exact not_lt.mp hMu
      have h_max : max u.1 M = M := max_eq_right huM
      have h_welf_le : Welfare π a_u ≤ M := by
        refine welfare_le_of_not_alloc hπ.1 a_u i hpi M hM0 fun k hki hk_nn => ?_
        rw [reportedVal_setReport_ne b i k u R hki]
        rcases hk_nn with ⟨x, hx⟩
        dsimp only [a_u, SetReport] at hx
        rw [ite_eq_right hki] at hx
        exact hMle k hki ⟨x, hx⟩
      have h_M_le_welf : M ≤ Welfare π a_u := by
        rcases hMex with hM_zero | ⟨j, hji, hjb, hMj⟩
        · rw [hM_zero]; exact welfare_nonneg π a_u
        · have hjb_u : Nonnull a_u.1 j := by
            rcases hjb with ⟨x, hx⟩
            refine ⟨x, ?_⟩
            dsimp only [a_u, SetReport]
            rw [ite_eq_right hji]
            exact hx
          have h_single : Welfare (singleAlloc r j) a_u = M := by
            rw [welfare_singleAlloc r a_u j hjb_u, reportedVal_setReport_ne b i j u R hji, hMj]
          rw [← h_single]
          exact hπ.2 a_u (singleAlloc r j) (singleAlloc_feasible r j)
      have h_welf : Welfare π a_u = M := le_antisymm h_welf_le h_M_le_welf
      unfold Utility VcgPayment
      dsimp only
      rw [ite_eq_left h_nn, h_wout, ite_eq_right hpi_ne, ite_eq_right hpi_ne, h_welf, h_au0, h_max]
      ring
    · have h_au1 : a u.1 = 1 := by
        dsimp only [a]
        rw [dite_eq_left u.2, ite_eq_left hpi]
      have hMu : M ≤ u.1 := ha1 u.1 h_au1
      have h_max : max u.1 M = u.1 := max_eq_left hMu
      have h_welf : Welfare π a_u = u.1 := by
        rw [welfare_eq_of_alloc hπ.1 a_u i hpi, h_rep]
      unfold Utility VcgPayment
      dsimp only
      rw [ite_eq_left h_nn, h_wout, ite_eq_left hpi, ite_eq_left hpi, h_welf, h_rep, h_au1, h_max]
      ring
  have h_ineq := h10 M T (v i.1).1 w.1 a ha01 ha1 haM
  rw [h_util_eq w hw, h_util_eq (v i.1) hFeas]
  exact h_ineq

private lemma claim_1_to_claim_10 : Audit.A2888s10.claim_1 → Audit.A2888.claim_10 := by
  intro h1 M T v x a ha01 ha1 haM
  let c : ℝ := max 0 (max (-M) (max (-v) (-x)))
  have h1c : -M ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2c : -v ≤ c :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h3c : -x ≤ c :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM'0 : 0 ≤ M + c := by linarith
  have hv'0 : 0 ≤ v + c := by linarith
  have hx'0 : 0 ≤ x + c := by linarith
  let M' : Val := ⟨M + c, hM'0⟩
  let v' : Val := ⟨v + c, hv'0⟩
  let x' : Val := ⟨x + c, hx'0⟩
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  let i₁ : Buyer 3 0 := ⟨1, h10⟩
  let i₂ : Buyer 3 0 := ⟨2, h20⟩
  have hi12 : i₁ ≠ i₂ := fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Subtype.val h)
  have h_buyer3 : ∀ k : Buyer 3 0, k = i₁ ∨ k = i₂ := by
    rintro ⟨⟨k, hklt⟩, hk0⟩
    have hk0' : k ≠ 0 := by
      intro h
      subst h
      exact hk0 (Fin.ext rfl)
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · exact Or.inl (Subtype.ext (Fin.ext rfl))
    · exact Or.inr (Subtype.ext (Fin.ext rfl))
  have huniv3 : ∀ (inst : Fintype (Buyer 3 0)), (@Finset.univ (Buyer 3 0) inst) = {i₁, i₂} := by
    intro inst; ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact h_buyer3 k
  have sum_buyer3 : ∀ (inst : Fintype (Buyer 3 0)), ∀ f : Buyer 3 0 → ℝ, (∑ k ∈ @Finset.univ (Buyer 3 0) inst, f k) = f i₁ + f i₂ := by
    intro inst f
    have hi1_nmem : i₁ ∉ ({i₂} : Finset (Buyer 3 0)) := by
      simp only [Finset.mem_singleton]
      exact hi12
    rw [huniv3, Finset.sum_insert hi1_nmem, Finset.sum_singleton]
  let r : Fin 3 → Finset (Fin 3) := fun k => Finset.univ.erase k
  have hr_sub : ∀ k : Fin 3, r k ⊆ Finset.univ.erase k := fun _ => Finset.Subset.rfl
  have hr_ne : ∀ k : Fin 3, (r k).Nonempty := by
    intro k
    by_cases hk : k = 0
    · exact ⟨1, Finset.mem_erase.mpr ⟨by rw [hk]; exact h10, Finset.mem_univ 1⟩⟩
    · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ 0⟩⟩
  let v_fn : Fin 3 → Val := fun k => if k = 0 then ⟨0, le_rfl⟩ else v'
  have hvs : (v_fn 0).1 = 0 := by
    dsimp only [v_fn]
    rw [ite_eq_left rfl]
  have hv_eq : v_fn i₁.1 = v' := by
    dsimp only [v_fn]
    rw [ite_eq_right i₁.2]
  have hv_val : (v_fn i₁.1).1 = v + c := by rw [hv_eq]
  let b : Profile 3 0 := fun k => if k = i₂ then some (M', ∅) else none
  have h_feas_u : ∀ u : Val, Feasible r (SetReport b i₁ u ∅) := by
    intro u
    refine ⟨fun j w' R' hj => ?_, fun j _ => ?_⟩
    · unfold SetReport at hj
      by_cases hji : j = i₁
      · rw [ite_eq_left hji] at hj
        have hR : (∅ : Finset (Fin 3)) = R' := congrArg Prod.snd (Option.some.inj hj)
        rw [← hR]
        exact Finset.empty_subset _
      · rw [ite_eq_right hji] at hj
        dsimp only [b] at hj
        by_cases hj2 : j = i₂
        · rw [ite_eq_left hj2] at hj
          have hR : (∅ : Finset (Fin 3)) = R' := congrArg Prod.snd (Option.some.inj hj)
          rw [← hR]
          exact Finset.empty_subset _
        · rw [ite_eq_right hj2] at hj
          cases hj
    · have h_step : Step r (SetReport b i₁ u ∅) 0 j.1 :=
        Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
      exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl h_step
  let π : Alloc 3 0 r := fun k p =>
    letI := Classical.propDecidable
    if Nonnull p.1 i₁ then
      if Nonnull p.1 i₂ then
        if ReportedVal p.1 i₂ < ReportedVal p.1 i₁ then
          if k = i₁ then true else false
        else if ReportedVal p.1 i₁ < ReportedVal p.1 i₂ then
          if k = i₂ then true else false
        else if a (ReportedVal p.1 i₁ - c) = 1 then
          if k = i₁ then true else false
        else
          if k = i₂ then true else false
      else
        if k = i₁ then true else false
    else if Nonnull p.1 i₂ then
      if k = i₂ then true else false
    else
      false
  have target_ok : ∀ (p : FeasibleProfile 3 0 r) (target : Buyer 3 0),
      Nonnull p.1 target → π target p = true → (∀ k, k ≠ target → π k p = false) →
      ((∑ k : Buyer 3 0, if π k p then (1 : ℕ) else 0) ≤ 1 ∧
        ∀ k, π k p = true → Nonnull p.1 k) ∧
      Welfare π p = ReportedVal p.1 target := by
    intro p target htarg ht_true ht_false
    refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
    · have h_sum1 : (∑ k : Buyer 3 0, if π k p then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single target]
        · rw [ite_eq_left ht_true]
        · intro k _ hkt
          rw [ite_eq_right (fun h => Bool.false_ne_true ((ht_false k hkt).symm.trans h))]
        · intro h
          cases h (Finset.mem_univ target)
      exact le_of_eq h_sum1
    · by_cases hkt : k = target
      · rw [hkt]; exact htarg
      · rw [ht_false k hkt] at hk; cases hk
    · unfold Welfare
      rw [Finset.sum_eq_single target]
      · rw [ite_eq_left htarg, ite_eq_left ht_true]
      · intro k _ hkt
        by_cases hkn : Nonnull p.1 k
        · rw [ite_eq_left hkn, ite_eq_right (fun h => Bool.false_ne_true ((ht_false k hkt).symm.trans h))]
        · rw [ite_eq_right hkn]
      · intro h
        simp only [Finset.mem_univ,not_true_eq_false] at h
  have hπ_prop : ∀ p : FeasibleProfile 3 0 r,
      ((∑ k : Buyer 3 0, if π k p then (1 : ℕ) else 0) ≤ 1 ∧
        ∀ k, π k p = true → Nonnull p.1 k) ∧
      (Nonnull p.1 i₁ → ReportedVal p.1 i₁ ≤ Welfare π p) ∧
      (Nonnull p.1 i₂ → ReportedVal p.1 i₂ ≤ Welfare π p) := by
    intro p
    by_cases h1n : Nonnull p.1 i₁
    · by_cases h2n : Nonnull p.1 i₂
      · by_cases h21 : ReportedVal p.1 i₂ < ReportedVal p.1 i₁
        · have ht := target_ok p i₁ h1n
            (by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_left h21, ite_eq_left rfl])
            (fun k hki => by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_left h21, ite_eq_right hki])
          exact ⟨ht.1, fun _ => le_of_eq ht.2.symm, fun _ => by rw [ht.2]; exact le_of_lt h21⟩
        · by_cases h12 : ReportedVal p.1 i₁ < ReportedVal p.1 i₂
          · have ht := target_ok p i₂ h2n
              (by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_right h21, ite_eq_left h12, ite_eq_left rfl])
              (fun k hki => by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_right h21, ite_eq_left h12, ite_eq_right hki])
            exact ⟨ht.1, fun _ => by rw [ht.2]; exact le_of_lt h12, fun _ => le_of_eq ht.2.symm⟩
          · have heq12 : ReportedVal p.1 i₁ = ReportedVal p.1 i₂ :=
              le_antisymm (not_lt.mp h21) (not_lt.mp h12)
            by_cases ha_eq : a (ReportedVal p.1 i₁ - c) = 1
            · have ht := target_ok p i₁ h1n
                (by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_right h21, ite_eq_right h12, ite_eq_left ha_eq, ite_eq_left rfl])
                (fun k hki => by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_right h21, ite_eq_right h12, ite_eq_left ha_eq, ite_eq_right hki])
              exact ⟨ht.1, fun _ => le_of_eq ht.2.symm, fun _ => le_of_eq (heq12.symm.trans ht.2.symm)⟩
            · have ht := target_ok p i₂ h2n
                (by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_right h21, ite_eq_right h12, ite_eq_right ha_eq, ite_eq_left rfl])
                (fun k hki => by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_left h2n, ite_eq_right h21, ite_eq_right h12, ite_eq_right ha_eq, ite_eq_right hki])
              exact ⟨ht.1, fun _ => le_of_eq (heq12.trans ht.2.symm), fun _ => le_of_eq ht.2.symm⟩
      · have ht := target_ok p i₁ h1n
          (by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_right h2n, ite_eq_left rfl])
          (fun k hki => by dsimp only [π]; rw [ite_eq_left h1n, ite_eq_right h2n, ite_eq_right hki])
        exact ⟨ht.1, fun _ => le_of_eq ht.2.symm, fun h => (h2n h).elim⟩
    · by_cases h2n : Nonnull p.1 i₂
      · have ht := target_ok p i₂ h2n
          (by dsimp only [π]; rw [ite_eq_right h1n, ite_eq_left h2n, ite_eq_left rfl])
          (fun k hki => by dsimp only [π]; rw [ite_eq_right h1n, ite_eq_left h2n, ite_eq_right hki])
        exact ⟨ht.1, fun h => (h1n h).elim, fun _ => le_of_eq ht.2.symm⟩
      · have h_all_false : ∀ k, π k p = false := fun k => by
          dsimp only [π]; rw [ite_eq_right h1n, ite_eq_right h2n]
        have h_sum0 : (∑ k : Buyer 3 0, if π k p then (1 : ℕ) else 0) = 0 := by
          rw [Finset.sum_eq_zero]
          intro k _
          rw [ite_eq_right (fun h => Bool.false_ne_true ((h_all_false k).symm.trans h))]
        refine ⟨⟨by rw [h_sum0]; exact Nat.zero_le 1,
            fun k hk => by rw [h_all_false k] at hk; cases hk⟩,
          fun h => (h1n h).elim, fun h => (h2n h).elim⟩
  have hπ_eff : EfficientAlloc r π := by
    refine ⟨fun p => (hπ_prop p).1, fun p π' hπ' => ?_⟩
    by_cases hex : ∃ k : Buyer 3 0, π' k p = true
    · rcases hex with ⟨k, hk⟩
      rw [welfare_eq_of_alloc hπ' p k hk]
      have hkn := (hπ' p).2 k hk
      rcases h_buyer3 k with rfl | rfl
      · exact (hπ_prop p).2.1 hkn
      · exact (hπ_prop p).2.2 hkn
    · have h0 : Welfare π' p = 0 := by
        unfold Welfare
        rw [Finset.sum_eq_zero]
        intro k _
        by_cases hkn : Nonnull p.1 k
        · rw [ite_eq_left hkn, ite_eq_right (fun h => hex ⟨k, h⟩)]
        · rw [ite_eq_right hkn]
      rw [h0]
      exact welfare_nonneg π p
  have h_util_shift : ∀ (t : ℝ) (ht : 0 ≤ t + c),
      Utility (v + c) π (VcgPayment r π) ⟨SetReport b i₁ ⟨t + c, ht⟩ ∅, h_feas_u ⟨t + c, ht⟩⟩ i₁ =
        max t M + a t * (v - t) - M := by
    intro t ht
    let u : Val := ⟨t + c, ht⟩
    let a_u : FeasibleProfile 3 0 r := ⟨SetReport b i₁ u ∅, h_feas_u u⟩
    have h_nn1 : Nonnull a_u.1 i₁ := ⟨(u, ∅), by dsimp only [a_u, SetReport]; rw [ite_eq_left rfl]⟩
    have h_nn2 : Nonnull a_u.1 i₂ := by
      refine ⟨(M', ∅), ?_⟩
      dsimp only [a_u, SetReport]
      rw [ite_eq_right hi12.symm]
      dsimp only [b]
      rw [ite_eq_left rfl]
    have h_rep1 : ReportedVal a_u.1 i₁ = t + c := reportedVal_setReport_self b i₁ u ∅
    have h_rep2 : ReportedVal a_u.1 i₂ = M + c := by
      rw [reportedVal_setReport_ne b i₁ i₂ u ∅ hi12.symm]
      unfold ReportedVal
      dsimp only [b]
      rw [ite_eq_left rfl]
    have h_inD1 : InD r a_u.1 i₁ i₁ := Or.inl rfl
    have h_inD2 : ¬ InD r a_u.1 i₁ i₂ := by
      rintro (h21 | ⟨_, _, _, hn_rw⟩)
      · exact hi12 h21.symm
      · have h_step02 : Step r a_u.1 0 i₂.1 :=
          Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨i₂.2, Finset.mem_univ i₂.1⟩⟩
        have h_rw02 : ReachWithout r a_u.1 i₁.1 0 i₂.1 :=
          Relation.ReflTransGen.tail Relation.ReflTransGen.refl
            ⟨i₁.2.symm, fun h => hi12.symm (Subtype.ext h), h_step02⟩
        exact hn_rw h_rw02
    have h_rem_feas := feasible_removeD r a_u.1 i₁ a_u.2
    let rem := RemoveDProfile r a_u i₁
    have h_rem1 : rem.1 i₁ = none := by
      dsimp only [rem]
      unfold RemoveDProfile

      rw [dite_eq_left h_rem_feas]
      dsimp only [RemoveD]
      rw [ite_eq_left h_inD1]
    have h_rem1_nn : ¬ Nonnull rem.1 i₁ := by
      rintro ⟨y, hy⟩
      rw [h_rem1] at hy
      cases hy
    have h_rem2 : rem.1 i₂ = some (M', ∅) := by
      dsimp only [rem]
      unfold RemoveDProfile

      rw [dite_eq_left h_rem_feas]
      dsimp only [RemoveD]
      rw [ite_eq_right h_inD2]
      dsimp only [a_u, SetReport]
      rw [ite_eq_right hi12.symm]
      dsimp only [b]
      rw [ite_eq_left rfl]
    have h_rem2_nn : Nonnull rem.1 i₂ := ⟨(M', ∅), h_rem2⟩
    have h_rem2_rep : ReportedVal rem.1 i₂ = M + c := by
      unfold ReportedVal
      rw [h_rem2]
    have h_pi2_rem : π i₂ rem = true := by
      dsimp only [π]
      rw [ite_eq_right h_rem1_nn, ite_eq_left h_rem2_nn, ite_eq_left rfl]
    have h_wout : WOutside r π i₁ a_u = M + c := by
      unfold WOutside
      dsimp only
      rw [sum_buyer3 _]
      rw [ite_eq_left h_inD1, ite_eq_right h_inD2, ite_eq_left h_rem2_nn, ite_eq_left h_pi2_rem, h_rem2_rep, zero_add]
    rcases ha01 t with hat | hat
    · have htM : t ≤ M := by
        by_cases hlt : M < t
        · have h01' : (0 : ℝ) = 1 := hat.symm.trans (haM t hlt)
          norm_num at h01'
        · exact not_lt.mp hlt
      have h_max : max t M = M := max_eq_right htM
      have h1_not_lt : ¬ (M + c < t + c) := by linarith
      have hpi1 : π i₁ a_u = false := by
        dsimp only [π]
        rw [ite_eq_left h_nn1, ite_eq_left h_nn2, h_rep1, h_rep2, ite_eq_right h1_not_lt]
        by_cases h2 : t + c < M + c
        · rw [ite_eq_left h2, ite_eq_right hi12]
        · rw [ite_eq_right h2]
          have hsub : t + c - c = t := by ring
          have hne1 : ¬ (a t = 1) := by rw [hat]; norm_num
          rw [hsub, ite_eq_right hne1, ite_eq_right hi12]
      have hpi2 : π i₂ a_u = true := by
        dsimp only [π]
        rw [ite_eq_left h_nn1, ite_eq_left h_nn2, h_rep1, h_rep2, ite_eq_right h1_not_lt]
        by_cases h2 : t + c < M + c
        · rw [ite_eq_left h2, ite_eq_left rfl]
        · rw [ite_eq_right h2]
          have hsub : t + c - c = t := by ring
          have hne1 : ¬ (a t = 1) := by rw [hat]; norm_num
          rw [hsub, ite_eq_right hne1, ite_eq_left rfl]
      have hpi1_ne : ¬ (π i₁ a_u = true) := fun h => Bool.false_ne_true (hpi1.symm.trans h)
      have h_welf : Welfare π a_u = M + c := by
        unfold Welfare

        rw [sum_buyer3 _, ite_eq_left h_nn1, ite_eq_right hpi1_ne, ite_eq_left h_nn2, ite_eq_left hpi2, h_rep2, zero_add]
      unfold Utility VcgPayment

      rw [ite_eq_left h_nn1, h_wout, ite_eq_right hpi1_ne, ite_eq_right hpi1_ne, h_welf, hat, h_max]
      ring
    · have hMt : M ≤ t := ha1 t hat
      have h_max : max t M = t := max_eq_left hMt
      have h2_not_lt : ¬ (t + c < M + c) := by linarith
      have hpi1 : π i₁ a_u = true := by
        dsimp only [π]
        rw [ite_eq_left h_nn1, ite_eq_left h_nn2, h_rep1, h_rep2]
        by_cases h1 : M + c < t + c
        · rw [ite_eq_left h1, ite_eq_left rfl]
        · rw [ite_eq_right h1, ite_eq_right h2_not_lt]
          have hsub : t + c - c = t := by ring
          rw [hsub, ite_eq_left hat, ite_eq_left rfl]
      have hpi2 : π i₂ a_u = false := by
        dsimp only [π]
        rw [ite_eq_left h_nn1, ite_eq_left h_nn2, h_rep1, h_rep2]
        by_cases h1 : M + c < t + c
        · rw [ite_eq_left h1, ite_eq_right hi12.symm]
        · rw [ite_eq_right h1, ite_eq_right h2_not_lt]
          have hsub : t + c - c = t := by ring
          rw [hsub, ite_eq_left hat, ite_eq_right hi12.symm]
      have hpi2_ne : ¬ (π i₂ a_u = true) := fun h => Bool.false_ne_true (hpi2.symm.trans h)
      have h_welf : Welfare π a_u = t + c := by
        unfold Welfare

        rw [sum_buyer3 _, ite_eq_left h_nn1, ite_eq_left hpi1, ite_eq_left h_nn2, ite_eq_right hpi2_ne, h_rep1, add_zero]
      unfold Utility VcgPayment

      rw [ite_eq_left h_nn1, h_wout, ite_eq_left hpi1, ite_eq_left hpi1, h_welf, h_rep1, hat, h_max]
      ring
  have hFeas : Feasible r (SetReport b i₁ (v_fn i₁.1) ∅) := by
    rw [hv_eq]
    exact h_feas_u v'
  have hw : Feasible r (SetReport b i₁ x' ∅) := h_feas_u x'
  have h_util :=
    h1 3 0 r hr_sub hr_ne v_fn hvs π hπ_eff i₁ ∅ b (Finset.empty_subset _) hFeas x' hw
  have h_prof_eq :
      (⟨SetReport b i₁ (v_fn i₁.1) ∅, hFeas⟩ : FeasibleProfile 3 0 r) =
        ⟨SetReport b i₁ v' ∅, h_feas_u v'⟩ :=
    Subtype.ext (congrArg (fun w => SetReport b i₁ w ∅) hv_eq)
  have h_lhs' :
      Utility ((v_fn i₁.1).1) π (VcgPayment r π) ⟨SetReport b i₁ x' ∅, hw⟩ i₁ =
        max x M + a x * (v - x) - M := by
    rw [hv_val]
    exact h_util_shift x hx'0
  have h_rhs' :
      Utility ((v_fn i₁.1).1) π (VcgPayment r π)
          ⟨SetReport b i₁ (v_fn i₁.1) ∅, hFeas⟩ i₁ =
        max v M + a v * (v - v) - M := by
    rw [hv_val, h_prof_eq]
    exact h_util_shift v hv'0
  have h_util' : max x M + a x * (v - x) - M ≤ max v M + a v * (v - v) - M := by
    rw [h_lhs', h_rhs'] at h_util
    exact h_util
  have h_lhs_shift :
      max x M + a x * (v - x) - T = (max x M + a x * (v - x) - M) + (M - T) := by ring
  have h_rhs_shift :
      max v M + a v * (v - v) - T = (max v M + a v * (v - v) - M) + (M - T) := by ring
  rw [h_lhs_shift, h_rhs_shift]
  exact add_le_add_left h_util' (M - T)

theorem solution : Audit.A2888.claim_10 ↔ Audit.A2888s10.claim_1 :=
  ⟨claim_10_to_claim_1, claim_1_to_claim_10⟩

end Sub.S2888s10
