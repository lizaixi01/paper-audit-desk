import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Pairwise
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Count
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Dedup
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11408

open MeasureTheory
open scoped ENNReal

def front {A : Type*} [DecidableEq A] (nb : A → Finset A) : List A → Finset A
  | [] => ∅
  | b :: l => insert b (front nb l \ nb b)

def state {A T : Type*} (step : A → T → T) (z : T) : List A → T
  | [] => z
  | b :: l => step b (state step z l)

def Exec {A T : Type*} (bad : A → T → Prop) (step : A → T → T) (z : T) :
    List A → Prop
  | [] => True
  | b :: l => Exec bad step z l ∧ bad b (state step z l)

def Comm {A T : Type*} (nb : A → Finset A) (bad : A → T → Prop) (step : A → T → T) :
    Prop :=
  (∀ a b z, step a (step b z) = step b (step a z)) ∧
  (∀ a b z, b ∉ nb a → (bad a (step b z) ↔ bad a z))

def bump {A I : Type*} [DecidableEq I] (v : A → Finset I) (a : A) (z : I → ℕ) (i : I) :
    ℕ :=
  if i ∈ v a then z i + 1 else z i

open scoped ENNReal

noncomputable def cap {A : Type*} (x : A → ℝ) (S : Finset A) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ a ∈ S, (1 - x a)⁻¹)

theorem cap_prod_lower {A : Type*} {x : A → ℝ}
    (hx : ∀ a, 0 < x a ∧ x a < 1) (S : Finset A) :
    1 ≤ ∏ a ∈ S, (1 - x a)⁻¹ :=
  Finset.one_le_prod₀ fun a _ =>
    (one_le_inv₀ (sub_pos.mpr (hx a).2)).mpr (sub_le_self _ (hx a).1.le)

theorem one_le_cap {A : Type*} {x : A → ℝ}
    (hx : ∀ a, 0 < x a ∧ x a < 1) (S : Finset A) : 1 ≤ cap x S := by
  simpa only [ENNReal.ofReal_one, cap] using ENNReal.ofReal_le_ofReal (cap_prod_lower hx S)

theorem cap_singleton {A : Type*} {x : A → ℝ}
    (hx : ∀ a, 0 < x a ∧ x a < 1) (b : A) :
    cap x {b} = 1 + ENNReal.ofReal (x b / (1 - x b)) := by
  have h := sub_pos.mpr (hx b).2
  have heq : (1 - x b)⁻¹ = 1 + x b / (1 - x b) := by
    rw [one_add_div h.ne', sub_add_cancel, one_div]
  rw [cap, Finset.prod_singleton, heq, ENNReal.ofReal_add zero_le_one
    (div_nonneg (hx b).1.le h.le), ENNReal.ofReal_one]

theorem cap_union_le {A : Type*} [DecidableEq A] {x : A → ℝ}
    (hx : ∀ a, 0 < x a ∧ x a < 1) (S T : Finset A) :
    cap x (S ∪ T) ≤ cap x S * cap x T := by
  unfold cap
  rw [← ENNReal.ofReal_mul (zero_le_one.trans (cap_prod_lower hx S))]
  apply ENNReal.ofReal_le_ofReal
  rw [← Finset.prod_union_inter]
  exact le_mul_of_one_le_right (zero_le_one.trans (cap_prod_lower hx _)) (cap_prod_lower hx _)

theorem cap_neighborhood {A : Type*} [DecidableEq A] {x : A → ℝ}
    (hx : ∀ a, 0 < x a ∧ x a < 1) {T : Finset A} {b : A} (hb : b ∈ T) :
    ENNReal.ofReal (x b * ∏ c ∈ T.erase b, (1 - x c)) * cap x T =
      ENNReal.ofReal (x b / (1 - x b)) := by
  have hc : (∏ c ∈ T.erase b, (1 - x c)) * (∏ c ∈ T.erase b, (1 - x c)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun c _ => mul_inv_cancel₀ (sub_pos.mpr (hx c).2).ne'
  rw [cap, ← ENNReal.ofReal_mul' (zero_le_one.trans (cap_prod_lower hx T)),
    ← Finset.prod_erase_mul T (fun a => (1 - x a)⁻¹) hb, ← mul_assoc, mul_assoc (x b), hc,
    mul_one, div_eq_mul_inv]

theorem cap_step {A : Type*} [DecidableEq A] {x : A → ℝ} {nb : A → Finset A}
    {p : A → ℝ≥0∞} (hx : ∀ a, 0 < x a ∧ x a < 1) (hn : ∀ a, a ∈ nb a)
    (hp : ∀ a, p a ≤ ENNReal.ofReal (x a * ∏ c ∈ (nb a).erase a, (1 - x c)))
    {S : Finset A} {b : A} (hb : b ∈ S) :
    cap x (S.erase b) + p b * cap x (S.erase b ∪ nb b) ≤ cap x S := by
  have he : cap x (S.erase b) * cap x {b} = cap x S := by
    unfold cap
    rw [← ENNReal.ofReal_mul (zero_le_one.trans (cap_prod_lower hx (S.erase b))),
      Finset.prod_singleton, Finset.prod_erase_mul S (fun a => (1 - x a)⁻¹) hb]
  refine (add_le_add le_rfl (mul_le_mul' (hp b) (cap_union_le hx (S.erase b) (nb b)))).trans ?_
  rw [mul_left_comm, cap_neighborhood hx (hn b), ← he, cap_singleton hx b,
    mul_add, mul_one]

theorem logs_state_perm {A T : Type*} {nb : A → Finset A} {bad : A → T → Prop}
    {step : A → T → T} {z : T} (hc : Comm nb bad step) {s r : List A}
    (hp : s.Perm r) : state step z s = state step z r := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (step a) ih
  | swap a b l => exact hc.1 _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem hnext {A T : Type*} {nb : A → Finset A} {bad : A → T → Prop}
    {step : A → T → T} {z : T} (hc : Comm nb bad step) (b : A) (r s : List A)
    (hr : Exec bad step z (b :: r)) (hs : Exec bad step z s) (hp : s.Perm r) :
    Exec bad step z (b :: s) := by
  refine ⟨hs, ?_⟩
  rw [logs_state_perm hc hp]
  exact hr.2

theorem logs_front_swap {A : Type*} [DecidableEq A] {nb : A → Finset A} {b c : A}
    (hb : b ∉ nb c) (hc : c ∉ nb b) (r : List A) :
    front nb (b :: c :: r) = front nb (c :: b :: r) := by
  ext x
  by_cases hxb : x = b
  · subst x
    simp [front, hb]
  by_cases hxc : x = c
  · subst x
    simp [front, hc]
  simp [front, hxb, hxc, and_left_comm, and_comm]

theorem decap {A T : Type*} [DecidableEq A] {nb : A → Finset A} {bad : A → T → Prop}
    {step : A → T → T} {z : T} (hsym : ∀ a b, a ∈ nb b ↔ b ∈ nb a)
    (hc : Comm nb bad step) {b : A} {l : List A} (hl : Exec bad step z l)
    (hm : b ∈ front nb l) :
    ∃ r : List A, Exec bad step z (b :: r) ∧ (b :: r).Perm l ∧
      front nb (b :: r) = front nb l := by
  induction l with
  | nil => simp [front] at hm
  | cons c l ih =>
    by_cases hbc : b = c
    · subst c
      exact ⟨l, hl, .refl _, rfl⟩
    rw [front, Finset.mem_insert, or_iff_right hbc, Finset.mem_sdiff] at hm
    have hcb : c ∉ nb b := fun h => hm.2 ((hsym c b).mp h)
    obtain ⟨r, hr, hp, hf⟩ := ih hl.1 hm.1
    have hcr : Exec bad step z (c :: b :: r) := hnext hc c l _ hl hr hp
    refine ⟨c :: r, ?_, ?_, ?_⟩
    · exact ⟨⟨hr.1, (hc.2 c b _ hm.2).mp hcr.2⟩, (hc.2 b c _ hcb).mpr hr.2⟩
    · exact (List.Perm.swap _ _ _).trans (hp.cons c)
    · rw [logs_front_swap hm.2 hcb, front, hf, ← front]

theorem logs_prune_aux {A T : Type*} [DecidableEq A] {nb : A → Finset A}
    {bad : A → T → Prop} {step : A → T → T} {z : T}
    (hsym : ∀ a b, a ∈ nb b ↔ b ∈ nb a) (hc : Comm nb bad step) (a : A)
    (n : ℕ) {l : List A} (hl : Exec bad step z l) (hn : l.length ≤ n) :
    ∃ r : List A, Exec bad step z r ∧ front nb r ⊆ {a} ∧
      r.count a = l.count a ∧ r.length ≤ l.length := by
  induction n generalizing l with
  | zero =>
    have hnil : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst l
    exact ⟨[], hl, by simp [front], rfl, le_rfl⟩
  | succ n ih =>
    by_cases hsub : front nb l ⊆ {a}
    · exact ⟨l, hl, hsub, rfl, le_rfl⟩
    obtain ⟨b, hb, ha⟩ := Finset.not_subset.mp hsub
    have hba : b ≠ a := fun he => ha (Finset.mem_singleton.mpr he)
    obtain ⟨r, hr, hp, _⟩ := decap hsym hc hl hb
    rw [← hp.length_eq, List.length_cons] at hn
    obtain ⟨s, hs, hfs, hcs, hls⟩ := ih hr.1 (Nat.le_of_succ_le_succ hn)
    refine ⟨s, hs, hfs, ?_, ?_⟩
    · rw [← List.perm_iff_count.mp hp a, List.count_cons_of_ne hba, hcs]
    · rw [← hp.length_eq, List.length_cons]
      exact hls.trans (Nat.le_succ _)

theorem prune {A T : Type*} [DecidableEq A] {nb : A → Finset A} {bad : A → T → Prop}
    {step : A → T → T} {z : T} (hsym : ∀ a b, a ∈ nb b ↔ b ∈ nb a)
    (hc : Comm nb bad step) (a : A) {l : List A} (hl : Exec bad step z l) :
    ∃ r : List A, Exec bad step z r ∧ front nb r ⊆ {a} ∧
      r.count a = l.count a ∧ r.length ≤ l.length :=
  logs_prune_aux hsym hc a l.length hl le_rfl

open scoped ENNReal

theorem mtCoverWeight {A : Type*} [DecidableEq A] (p : A → ℝ≥0∞)
    (b : A) (U V : Finset (List A)) :
    (∑ l ∈ U ∪ V.image (List.cons b), (l.map p).prod) ≤
    (∑ l ∈ U, (l.map p).prod) + p b * ∑ l ∈ V, (l.map p).prod := by
  have inj : Set.InjOn (List.cons b) (↑V : Set (List A)) := by
    intro l _ r _ h
    exact (List.cons.inj h).2
  have himage : (∑ l ∈ V.image (List.cons b), (l.map p).prod) =
      p b * ∑ l ∈ V, (l.map p).prod := by
    rw [Finset.sum_image inj, Finset.mul_sum]
    simp only [List.map_cons, List.prod_cons]
  rw [← himage, ← Finset.sum_union_inter]
  exact le_self_add

-- The cover is chosen before the legality predicate, hence is independent of the random table.
theorem mtCover {A : Type*} [DecidableEq A] (nb : A → Finset A) (p : A → ℝ≥0∞)
    (c : Finset A → ℝ≥0∞) (hself : ∀ b, b ∈ nb b) (hone : ∀ S, 1 ≤ c S)
    (hstep : ∀ (S : Finset A) (b : A), b ∈ S →
      c (S.erase b) + p b * c (S.erase b ∪ nb b) ≤ c S) (n : ℕ) (S : Finset A) :
    ∃ W : Finset (List A), [] ∈ W ∧ (∑ l ∈ W, (l.map p).prod) ≤ c S ∧
      ∀ E : List A → Prop, (∀ b l, E (b :: l) → E l) →
      (∀ l b, E l → b ∈ front nb l →
        ∃ r, E (b :: r) ∧ (b :: r).Perm l ∧ front nb (b :: r) = front nb l) →
      (∀ b r s, E (b :: r) → E s → s.Perm r → E (b :: s)) →
      ∀ l, E l → l.length ≤ n → front nb l ⊆ S → ∃ r ∈ W, E r ∧ r.Perm l := by
  induction n generalizing S with
  | zero =>
    refine ⟨{[]}, by simp, by simpa using hone S, ?_⟩
    intro E _ _ _ l hl hlen _
    have hnil : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    exact ⟨l, by simp [hnil], hl, List.Perm.refl l⟩
  | succ n ih =>
    induction S using Finset.strongInductionOn with
    | _ S smaller =>
      by_cases hS : S.Nonempty
      · obtain ⟨b, hb⟩ := hS
        obtain ⟨U, hu, hmu, hcu⟩ := smaller (S.erase b) (Finset.erase_ssubset hb)
        obtain ⟨V, _, hmv, hcv⟩ := ih (S.erase b ∪ nb b)
        refine ⟨U ∪ V.image (List.cons b), Finset.mem_union_left _ hu,
          (mtCoverWeight p b U V).trans (le_trans
            (add_le_add hmu (mul_le_mul_right hmv (p b))) (hstep S b hb)), ?_⟩
        intro E hdrop hmove hnext l hl hlen hfront
        by_cases hmax : b ∈ front nb l
        · obtain ⟨r, hr, hperm, hf⟩ := hmove l b hl hmax
          rw [← hperm.length_eq, List.length_cons] at hlen
          have hrfront : front nb r ⊆ S.erase b ∪ nb b := by
            intro a ha
            by_cases hadj : a ∈ nb b
            · exact Finset.mem_union_right _ hadj
            · have hne : a ≠ b := by
                intro heq
                exact hadj (heq.symm ▸ hself b)
              apply Finset.mem_union_left
              apply Finset.mem_erase.mpr
              refine ⟨hne, hfront ?_⟩
              rw [← hf, front]
              exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ha, hadj⟩)
          obtain ⟨s, hs, hsok, hsp⟩ :=
            hcv E hdrop hmove hnext r (hdrop b r hr) (Nat.le_of_succ_le_succ hlen) hrfront
          exact ⟨b :: s, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs),
            hnext b r s hr hsok hsp, (hsp.cons b).trans hperm⟩
        · have hsub : front nb l ⊆ S.erase b := by
            intro a ha
            exact Finset.mem_erase.mpr ⟨fun heq => hmax (heq ▸ ha), hfront ha⟩
          obtain ⟨r, hr, hrok, hp⟩ := hcu E hdrop hmove hnext l hl hlen hsub
          exact ⟨r, Finset.mem_union_left _ hr, hrok, hp⟩
      · refine ⟨{[]}, by simp, by simpa using hone S, ?_⟩
        intro E _ _ _ l hl _ hfront
        cases l with
        | nil => exact ⟨[], by simp, hl, List.Perm.refl []⟩
        | cons a l =>
          exact False.elim (hS ⟨a, hfront (by rw [front]; exact Finset.mem_insert_self _ _)⟩)

open MeasureTheory
open scoped ENNReal

def cnt {A Ω : Type*} [DecidableEq A] (L : ℕ → Ω → List A) (a : A) (n : ℕ) (ω : Ω) : ℕ :=
  (L n ω).count a

noncomputable def num {A Ω : Type*} [DecidableEq A] (L : ℕ → Ω → List A)
    (a : A) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, (cnt L a n ω : ℝ≥0∞)

noncomputable def total {A Ω : Type*} (L : ℕ → Ω → List A) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n, ((L n ω).length : ℝ≥0∞)

theorem mt_length_as_counts {A : Type*} [Fintype A] [DecidableEq A] (l : List A) :
    (l.length : ℝ≥0∞) = ∑ a : A, (l.count a : ℝ≥0∞) := by
  have hc : l.length = ∑ a : A, l.count a := by
    rw [← List.sum_toFinset_count_eq_length l]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro a _ ha
    exact List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr ha)
  rw [hc, Nat.cast_sum]

theorem total_as_sum {A Ω : Type*} [Fintype A] [DecidableEq A] {L : ℕ → Ω → List A}
    (hmono : ∀ a ω, Monotone (fun n => cnt L a n ω)) (ω : Ω) :
    total L ω = ∑ a, num L a ω := by
  simp only [total, mt_length_as_counts]
  symm
  exact ENNReal.finsetSum_iSup_of_monotone
    (s := Finset.univ) (f := fun a n => (cnt L a n ω : ℝ≥0∞))
    (fun a _ _ hij => Nat.cast_le.mpr (hmono a ω hij))

theorem expect_bounds {A Ω : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace Ω]
    {μ : Measure Ω} {L : ℕ → Ω → List A} {b : A → ℝ≥0∞}
    (hm : ∀ a n, Measurable (cnt L a n))
    (hmono : ∀ a ω, Monotone (fun n => cnt L a n ω))
    (hb : ∀ a n, (∫⁻ ω, (cnt L a n ω : ℝ≥0∞) ∂μ) ≤ b a)
    (hf : ∀ a, b a < ∞) :
    (∀ a, (∫⁻ ω, num L a ω ∂μ) ≤ b a) ∧
    (∫⁻ ω, total L ω ∂μ) ≤ (∑ a, b a) ∧
    (∀ᵐ ω ∂μ, ∃ n, (L n ω).length < n) := by
  have hm' (a : A) (n : ℕ) : Measurable (fun ω => (cnt L a n ω : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (hm a n)
  have hnum (a : A) : Measurable (num L a) := Measurable.iSup (hm' a)
  have he (a : A) : (∫⁻ ω, num L a ω ∂μ) ≤ b a := by
    have hinc : Monotone (fun n ω => (cnt L a n ω : ℝ≥0∞)) :=
      fun _ _ hij ω => Nat.cast_le.mpr (hmono a ω hij)
    unfold num
    rw [lintegral_iSup (hm' a) hinc]
    exact iSup_le (hb a)
  have ht : (∫⁻ ω, total L ω ∂μ) ≤ ∑ a, b a := by
    simp only [total_as_sum hmono]
    rw [lintegral_finsetSum Finset.univ (f := num L) (fun a _ => hnum a)]
    exact Finset.sum_le_sum (fun a _ => he a)
  refine ⟨he, ht, ?_⟩
  have hmTot : Measurable (total L) := by
    rw [show total L = fun ω => ∑ a, num L a ω from funext (total_as_sum hmono)]
    exact Finset.measurable_fun_sum Finset.univ (f := num L) (fun a _ => hnum a)
  have hfin : (∫⁻ ω, total L ω ∂μ) < ∞ :=
    ht.trans_lt (ENNReal.sum_lt_top.mpr (fun a _ => hf a))
  filter_upwards [ae_lt_top hmTot hfin.ne] with ω hω
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hω.ne
  have hlen : ((L n ω).length : ℝ≥0∞) ≤ total L ω :=
    le_iSup (fun k => ((L k ω).length : ℝ≥0∞)) n
  exact ⟨n, Nat.cast_lt.mp (hlen.trans_lt hn)⟩

theorem bump_comm_mt {A I : Type*} [DecidableEq I] (v : A → Finset I) (a b : A)
    (z : I → ℕ) : bump v a (bump v b z) = bump v b (bump v a z) := by
  funext i
  by_cases ha : i ∈ v a <;> by_cases hb : i ∈ v b <;> simp [bump, ha, hb]

-- A fixed log reads each event at the pointer just before its resampling.
def mtQueries {A I : Type*} [DecidableEq I] (v : A → Finset I) :
    List A → List (A × (I → ℕ))
  | [] => []
  | a :: l => (a, state (bump v) 0 l) :: mtQueries v l

theorem mtQueryLt {A I : Type*} [DecidableEq I] (v : A → Finset I) (l : List A) :
    ∀ r ∈ mtQueries v l, ∀ i ∈ v r.1, r.2 i < state (bump v) 0 l i := by
  induction l with
  | nil => simp [mtQueries]
  | cons a l ih =>
    intro r hr i hi
    rcases List.mem_cons.mp hr with he | ht
    · subst r
      change i ∈ v a at hi
      simp [state, bump, hi]
    · apply lt_of_lt_of_le (ih r ht i hi)
      rw [state, bump]
      split
      · exact Nat.le_succ _
      · exact le_rfl

theorem mtQuerySep {A I : Type*} [DecidableEq I] (v : A → Finset I) (l : List A) :
    (mtQueries v l).Pairwise (fun r s => ∀ i ∈ v r.1, i ∈ v s.1 → r.2 i ≠ s.2 i) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [mtQueries, List.pairwise_cons]
    exact ⟨fun s hs i _ hi => (mtQueryLt v l s hs i hi).ne', ih⟩

theorem mtQueryExec {A I : Type*} [DecidableEq I] (v : A → Finset I)
    (bad : A → (I → ℕ) → Prop) (l : List A) :
    Exec bad (bump v) 0 l ↔ ∀ r ∈ mtQueries v l, bad r.1 r.2 := by
  induction l with
  | nil => simp [Exec, mtQueries]
  | cons a l ih =>
    rw [Exec, mtQueries, ih]
    constructor
    · rintro ⟨ht, ha⟩ r hr
      rcases List.mem_cons.mp hr with he | h
      · subst r
        exact ha
      · exact ht r h
    · intro h
      exact ⟨fun r hr => h r (List.mem_cons.mpr (Or.inr hr)),
        h _ (List.mem_cons.mpr (Or.inl rfl))⟩

theorem exec_meas_mt {A I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {v : A → Finset I} {hit : Ω → A → (I → ℕ) → Prop}
    (hm : ∀ a z, MeasurableSet {ω | hit ω a z}) (l : List A) :
    MeasurableSet {ω | Exec (hit ω) (bump v) 0 l} := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons a l ih => exact ih.inter (hm a (state (bump v) 0 l))

theorem exec_prob_mt {A I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    {μ : Measure Ω} {v : A → Finset I} {hit : Ω → A → (I → ℕ) → Prop} {p : A → ℝ≥0∞}
    (hind : ∀ q : List (A × (I → ℕ)),
      q.Pairwise (fun r s => ∀ i ∈ v r.1, i ∈ v s.1 → r.2 i ≠ s.2 i) →
      μ {ω | ∀ r ∈ q, hit ω r.1 r.2} = (q.map (fun r => p r.1)).prod) (l : List A) :
    μ {ω | Exec (hit ω) (bump v) 0 l} = (l.map p).prod := by
  have hmap : (mtQueries v l).map (fun r => p r.1) = l.map p := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [mtQueries, List.map_cons, List.map_cons, ih]
  have hset : {ω | Exec (hit ω) (bump v) 0 l} =
      {ω | ∀ r ∈ mtQueries v l, hit ω r.1 r.2} := Set.ext fun ω => mtQueryExec v (hit ω) l
  rw [hset, hind _ (mtQuerySep v l), hmap]

theorem mtShorten {A T : Type*} [DecidableEq A] {bad : A → T → Prop}
    {step : A → T → T} {z : T} {l : List A} (a : A)
    (hl : Exec bad step z l) (k : ℕ) (hk : k ≤ l.count a) :
    ∃ s, Exec bad step z s ∧ s.length ≤ l.length ∧ s.count a = k := by
  induction l with
  | nil =>
    have hzero : k = 0 := Nat.eq_zero_of_le_zero hk
    exact ⟨[], hl, le_rfl, hzero.symm⟩
  | cons b l ih =>
    by_cases h : k ≤ l.count a
    · obtain ⟨s, hs, hn, he⟩ := ih hl.1 h
      exact ⟨s, hs, hn.trans (Nat.le_succ _), he⟩
    · refine ⟨_, hl, le_rfl, ?_⟩
      by_cases hba : b = a
      · subst b
        rw [List.count_cons_self] at hk ⊢
        exact Nat.le_antisymm (Nat.lt_of_not_le h) hk
      · rw [List.count_cons_of_ne hba] at hk
        exact (h hk).elim

theorem mtCountCover {A T : Type*} [DecidableEq A] {bad : A → T → Prop}
    {step : A → T → T} {z : T} {l : List A} (a : A) (hl : Exec bad step z l)
    (W : Finset (List A))
    (hw : ∀ s, Exec bad step z s → s.length ≤ l.length →
      ∃ r ∈ W, Exec bad step z r ∧ r.count a = s.count a)
    [DecidablePred (Exec bad step z)] :
    l.count a + 1 ≤ (W.filter (Exec bad step z)).card := by
  have hsub : Finset.range (l.count a + 1) ⊆
      (W.filter (Exec bad step z)).image (fun r => r.count a) := by
    intro k hk
    obtain ⟨s, hs, hn, hcount⟩ := mtShorten a hl k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    obtain ⟨r, hr, he, hc⟩ := hw s hs hn
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, he⟩, hc.trans hcount⟩
  exact (Finset.card_range _).symm.le.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

theorem mtIntegrate {A T Ω : Type*} [DecidableEq A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {bad : Ω → A → T → Prop}
    {step : A → T → T} {z : T} (a : A) (L : Ω → List A)
    (hl : ∀ ω, Exec (bad ω) step z (L ω))
    (W : Finset (List A))
    (hw : ∀ ω s, Exec (bad ω) step z s → s.length ≤ (L ω).length →
      ∃ r ∈ W, Exec (bad ω) step z r ∧ r.count a = s.count a)
    (hm : ∀ r, MeasurableSet {ω | Exec (bad ω) step z r}) :
    1 + (∫⁻ ω, ((L ω).count a : ℝ≥0∞) ∂μ) ≤ ∑ r ∈ W, μ {ω | Exec (bad ω) step z r} := by
  classical
  let f (r : List A) := {ω | Exec (bad ω) step z r}.indicator (1 : Ω → ℝ≥0∞)
  have hf (r : List A) : Measurable (f r) := measurable_one.indicator (hm r)
  have hpoint (ω : Ω) : 1 + ((L ω).count a : ℝ≥0∞) ≤ ∑ r ∈ W, f r ω := by
    have h := mtCountCover a (hl ω) W (hw ω)
    have hcast := (Nat.cast_le (α := ℝ≥0∞)).mpr h
    rw [Nat.cast_add, Nat.cast_one, add_comm, Finset.natCast_card_filter] at hcast
    simpa only [f, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using hcast
  calc
    _ = ∫⁻ ω, 1 + ((L ω).count a : ℝ≥0∞) ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, ∑ r ∈ W, f r ω ∂μ := lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_finsetSum W (f := f) (fun r _ => hf r)]
      exact Finset.sum_congr rfl fun r _ => lintegral_indicator_one (hm r)

theorem mtBound {A I Ω : Type*} [DecidableEq I] [DecidableEq A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {hit : Ω → A → (I → ℕ) → Prop}
    {v : A → Finset I} {nb : A → Finset A} {p : A → ℝ≥0∞} {x : A → ℝ}
    (hm : ∀ a z, MeasurableSet {ω | hit ω a z})
    (hind : ∀ q : List (A × (I → ℕ)),
      q.Pairwise (fun r s => ∀ i ∈ v r.1, i ∈ v s.1 → r.2 i ≠ s.2 i) →
      μ {ω | ∀ r ∈ q, hit ω r.1 r.2} = (q.map (fun r => p r.1)).prod)
    (hself : ∀ a, a ∈ nb a) (hsym : ∀ a b, a ∈ nb b ↔ b ∈ nb a)
    (hc : ∀ ω, Comm nb (hit ω) (bump v))
    (hx : ∀ a, 0 < x a ∧ x a < 1)
    (hp : ∀ a, p a ≤ ENNReal.ofReal (x a * ∏ c ∈ (nb a).erase a, (1 - x c)))
    (a : A) (n : ℕ) (L : Ω → List A)
    (hl : ∀ ω, Exec (hit ω) (bump v) 0 (L ω))
    (hn : ∀ ω, (L ω).length ≤ n) :
    (∫⁻ ω, ((L ω).count a : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (x a / (1 - x a)) := by
  obtain ⟨W, _, hsum, hw⟩ := mtCover nb p (cap x) hself (one_le_cap hx)
    (fun _ _ h => cap_step hx hself hp h) n {a}
  have hcover (ω : Ω) (s : List A) (hs : Exec (hit ω) (bump v) 0 s)
      (hlen : s.length ≤ (L ω).length) :
      ∃ r ∈ W, Exec (hit ω) (bump v) 0 r ∧ r.count a = s.count a := by
    obtain ⟨u, hu, hf, he, hle⟩ := prune hsym (hc ω) a hs
    obtain ⟨r, hr, hrE, hrP⟩ := hw (Exec (hit ω) (bump v) 0)
      (fun _ _ h => h.1) (fun _ _ h hm' => decap hsym (hc ω) h hm')
      (hnext (hc ω)) u hu (hle.trans (hlen.trans (hn ω))) hf
    exact ⟨r, hr, hrE, (hrP.count_eq a).trans he⟩
  apply (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp
  refine (mtIntegrate a L hl W hcover (exec_meas_mt hm) (μ := μ)).trans ?_
  rw [← cap_singleton hx a]
  exact le_trans (Finset.sum_congr rfl (fun r _ => exec_prob_mt hind r)).le hsum

def MtRun {A T Ω : Type*} [DecidableEq A] [MeasurableSpace Ω]
    (bad : Ω → A → T → Prop) (step : A → T → T) (z : T) (L : ℕ → Ω → List A) : Prop :=
  (∀ a n, Measurable (cnt L a n)) ∧ (∀ ω, L 0 ω = []) ∧
  (∀ n ω, ((∀ a, ¬ bad ω a (state step z (L n ω))) ∧ L (n + 1) ω = L n ω) ∨
    (∃ a, bad ω a (state step z (L n ω)) ∧ L (n + 1) ω = a :: L n ω))

open scoped Classical in
noncomputable def mtScan {A T Ω : Type*} (bad : Ω → A → T → Prop) (t : T)
    (l : List A) (ω : Ω) : List A → List A
  | [] => l
  | a :: s => if bad ω a t then a :: l else mtScan bad t l ω s

theorem mtScan_spec {A T Ω : Type*} (bad : Ω → A → T → Prop) (t : T)
    (l : List A) (ω : Ω) (s : List A) :
    ((∀ a ∈ s, ¬ bad ω a t) ∧ mtScan bad t l ω s = l) ∨
    (∃ a, bad ω a t ∧ mtScan bad t l ω s = a :: l) := by
  induction s with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons a s ih =>
    rw [mtScan]
    split
    · exact Or.inr ⟨a, by assumption, rfl⟩
    · rename_i h
      rcases ih with ⟨hno, heq⟩ | hhit
      · exact Or.inl ⟨List.forall_mem_cons.mpr ⟨h, hno⟩, heq⟩
      · exact Or.inr hhit

theorem mtScan_meas {A T Ω : Type*} [MeasurableSpace Ω]
    (bad : Ω → A → T → Prop) (hm : ∀ a t, MeasurableSet {ω | bad ω a t})
    (t : T) (l s : List A) (P : List A → Prop) :
    MeasurableSet {ω | P (mtScan bad t l ω s)} := by
  induction s with
  | nil => exact MeasurableSet.const (P l)
  | cons a s ih =>
    have he : {ω | P (mtScan bad t l ω (a :: s))} =
        ({ω | bad ω a t} ∩ { _ω : Ω | P (a :: l)}) ∪
        ({ω | bad ω a t}ᶜ ∩ {ω | P (mtScan bad t l ω s)}) := by
      ext ω
      by_cases h : bad ω a t <;> simp [mtScan, h]
    rw [he]
    exact ((hm a t).inter (MeasurableSet.const _)).union ((hm a t).compl.inter ih)

noncomputable def mtCanonical {A T Ω : Type*}
    (bad : Ω → A → T → Prop) (step : A → T → T) (z : T) (s : List A) :
    ℕ → Ω → List A
  | 0, _ => []
  | n + 1, ω =>
    let l := mtCanonical bad step z s n ω
    mtScan bad (state step z l) l ω s

theorem mtCanonical_meas {A T Ω : Type*} [Fintype A] [MeasurableSpace Ω]
    (bad : Ω → A → T → Prop) (step : A → T → T) (z : T) (s : List A)
    (hm : ∀ a t, MeasurableSet {ω | bad ω a t}) (n : ℕ) (P : List A → Prop) :
    MeasurableSet {ω | P (mtCanonical bad step z s n ω)} := by
  induction n generalizing P with
  | zero => exact MeasurableSet.const (P [])
  | succ n ih =>
    have he : {ω | P (mtCanonical bad step z s (n + 1) ω)} =
        ⋃ l : List A, {ω | mtCanonical bad step z s n ω = l} ∩
          {ω | P (mtScan bad (state step z l) l ω s)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨_, rfl, h⟩
      · rintro ⟨l, rfl, h⟩
        exact h
    rw [he]
    exact MeasurableSet.iUnion fun l =>
      (ih (fun r => r = l)).inter (mtScan_meas bad hm (state step z l) l s P)

theorem mtRun_exists {A T Ω : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace Ω]
    (bad : Ω → A → T → Prop) (step : A → T → T) (z : T)
    (hm : ∀ a t, MeasurableSet {ω | bad ω a t}) : ∃ L, MtRun bad step z L := by
  let s := (Finset.univ : Finset A).toList
  let L := mtCanonical bad step z s
  refine ⟨L, ?_, fun _ => rfl, ?_⟩
  · intro a n u _
    exact mtCanonical_meas bad step z s hm n (fun r => r.count a ∈ u)
  · intro n ω
    rcases mtScan_spec bad (state step z (L n ω)) (L n ω) ω s with ⟨h, he⟩ | hhit
    · exact Or.inl ⟨fun a => h a (by simp [s]), he⟩
    · exact Or.inr hhit

theorem mtRun_mono {A T Ω : Type*} [DecidableEq A] [MeasurableSpace Ω]
    {bad : Ω → A → T → Prop} {step : A → T → T} {z : T}
    {L : ℕ → Ω → List A} (hr : MtRun bad step z L) (a : A) (ω : Ω) :
    Monotone (fun n => cnt L a n ω) := by
  apply monotone_nat_of_le_succ
  intro n
  change (L n ω).count a ≤ (L (n+1) ω).count a
  rcases hr.2.2 n ω with ⟨_, he⟩ | ⟨b, _, he⟩
  · rw [he]
  · rw [he, List.count_cons]
    exact Nat.le_add_right _ _

theorem mtRun_facts {A T Ω : Type*} [DecidableEq A] [MeasurableSpace Ω]
    {bad : Ω → A → T → Prop} {step : A → T → T} {z : T}
    {L : ℕ → Ω → List A} (hr : MtRun bad step z L) (n : ℕ) (ω : Ω) :
    Exec (bad ω) step z (L n ω) ∧ (L n ω).length ≤ n ∧
    ((L n ω).length < n → ∀ a, ¬bad ω a (state step z (L n ω))) := by
  induction n with
  | zero =>
    rw [hr.2.1 ω]
    exact ⟨trivial, le_rfl, fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    rcases hr.2.2 n ω with ⟨hg, he⟩ | ⟨b, hb, he⟩
    · rw [he]
      exact ⟨ih.1, ih.2.1.trans (Nat.le_succ _), fun _ => hg⟩
    · rw [he, List.length_cons]
      exact ⟨⟨ih.1, hb⟩, Nat.succ_le_succ ih.2.1,
        fun h => (ih.2.2 (Nat.lt_of_succ_lt_succ h) b hb).elim⟩

def MtGuarantee {A T Ω : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace Ω]
    (μ : Measure Ω) (bad : Ω → A → T → Prop) (step : A → T → T) (z : T)
    (L : ℕ → Ω → List A) (x : A → ℝ) : Prop :=
  (∀ a, (∫⁻ ω, num L a ω ∂μ) ≤ ENNReal.ofReal (x a / (1 - x a))) ∧
  (∫⁻ ω, total L ω ∂μ) ≤ (∑ a, ENNReal.ofReal (x a / (1 - x a))) ∧
  (∀ᵐ ω ∂μ, ∃ n, (L n ω).length < n ∧ ∀ a, ¬bad ω a (state step z (L n ω)))

theorem mtRun_bound {A I Ω : Type*} [Fintype A] [DecidableEq I] [DecidableEq A]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {hit : Ω → A → (I → ℕ) → Prop} {v : A → Finset I}
    {nb : A → Finset A} {p : A → ℝ≥0∞} {x : A → ℝ}
    (hm : ∀ a z, MeasurableSet {ω | hit ω a z})
    (hind : ∀ q : List (A × (I → ℕ)),
      q.Pairwise (fun r s => ∀ i ∈ v r.1, i ∈ v s.1 → r.2 i ≠ s.2 i) →
      μ {ω | ∀ r ∈ q, hit ω r.1 r.2} = (q.map (fun r => p r.1)).prod)
    (hself : ∀ a, a ∈ nb a) (hsym : ∀ a b, a ∈ nb b ↔ b ∈ nb a)
    (hc : ∀ ω, Comm nb (hit ω) (bump v))
    (hx : ∀ a, 0 < x a ∧ x a < 1)
    (hp : ∀ a, p a ≤ ENNReal.ofReal (x a * ∏ c ∈ (nb a).erase a, (1 - x c)))
    {L : ℕ → Ω → List A} (hr : MtRun hit (bump v) 0 L) :
    MtGuarantee μ hit (bump v) 0 L x := by
  have hf (a : A) (n : ℕ) :
      (∫⁻ ω, (cnt L a n ω : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (x a / (1 - x a)) :=
    mtBound hm hind hself hsym hc hx hp a n (L n)
      (fun ω => (mtRun_facts hr n ω).1) (fun ω => (mtRun_facts hr n ω).2.1)
  obtain ⟨ha, ht, hstop⟩ := expect_bounds (b := fun a => ENNReal.ofReal (x a / (1 - x a)))
    hr.1 (mtRun_mono hr) hf (fun _ => ENNReal.ofReal_lt_top)
  refine ⟨ha, ht, ?_⟩
  filter_upwards [hstop] with ω hw
  obtain ⟨n, hn⟩ := hw
  exact ⟨n, hn, (mtRun_facts hr n ω).2.2 hn⟩

open ProbabilityTheory

theorem mtReadLaw {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    {D : I → Type*} [∀ i, MeasurableSpace (D i)] {μ : Measure Ω}
    {tab : (i : I) → ℕ → Ω → D i}
    (hm : ∀ i n, Measurable (tab i n))
    (hi : iIndepFun (β := fun j : I × ℕ => D j.1) (fun j => tab j.1 j.2) μ)
    (hl : ∀ i n, μ.map (tab i n) = μ.map (tab i 0))
    {B : Set ((i : I) → D i)} (hb : MeasurableSet B) (z : I → ℕ) :
    μ {ω | (fun i => tab i (z i) ω) ∈ B} = μ {ω | (fun i => tab i 0 ω) ∈ B} := by
  have hmap (w : I → ℕ) : μ.map (fun ω i => tab i (w i) ω) =
      Measure.pi (fun i => μ.map (tab i (w i))) := by
    have hinj : Function.Injective (fun i => (i, w i)) := fun _ _ he => congrArg Prod.fst he
    exact (hi.precomp hinj).map_fun_eq_pi_map (fun i => (hm i (w i)).aemeasurable)
  have heq : μ.map (fun ω i => tab i (z i) ω) = μ.map (fun ω i => tab i 0 ω) := by
    rw [hmap z, hmap (fun _ => 0)]
    exact congrArg Measure.pi (funext fun i => hl i (z i))
  have hmz : Measurable (fun ω i => tab i (z i) ω) := measurable_pi_iff.mpr fun i => hm i (z i)
  have hm0 : Measurable (fun ω i => tab i 0 ω) := measurable_pi_iff.mpr fun i => hm i 0
  exact (Measure.map_apply hmz hb).symm.trans
    ((congrArg (fun ν : Measure ((i : I) → D i) => ν B) heq).trans (Measure.map_apply hm0 hb))

-- A query is measurable in the sigma algebra of just the cells that it uses.
theorem mtReadWithin {I Ω : Type*} [DecidableEq I] {D : I → Type*}
    [∀ i, MeasurableSpace (D i)] {tab : (i : I) → ℕ → Ω → D i}
    (ω₀ : Ω) (m : MeasurableSpace Ω) {B : Set ((i : I) → D i)}
    (hb : MeasurableSet B) {s : Finset I}
    (hs : ∀ u w : (i : I) → D i, (∀ i ∈ s, u i = w i) → (u ∈ B ↔ w ∈ B))
    (z : I → ℕ)
    (hm : ∀ i ∈ s, MeasurableSpace.comap (tab i (z i)) inferInstance ≤ m) :
    MeasurableSet[m] {ω | (fun i => tab i (z i) ω) ∈ B} := by
  let _ : MeasurableSpace Ω := m
  let f (ω : Ω) (i : I) := if i ∈ s then tab i (z i) ω else tab i 0 ω₀
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i ∈ s
    · simp only [f, ite_eq_left h]
      exact Measurable.of_comap_le (hm i h)
    · simp only [f, ite_eq_right h]
      exact measurable_const
  have heq : {ω | (fun i => tab i (z i) ω) ∈ B} = f ⁻¹' B := by
    ext ω
    exact hs _ (f ω) fun i h => (ite_eq_left h).symm
  rw [heq]
  exact hf hb

theorem mtAllReads {R Ω : Type*} (m : MeasurableSpace Ω) (F : R → Set Ω)
    (q : List R) (hm : ∀ r ∈ q, MeasurableSet[m] (F r)) :
    MeasurableSet[m] {ω | ∀ r ∈ q, ω ∈ F r} := by
  let _ : MeasurableSpace Ω := m
  induction q with
  | nil => simp
  | cons r q ih =>
    have heq : {ω | ∀ s ∈ r :: q, ω ∈ F s} = F r ∩ {ω | ∀ s ∈ q, ω ∈ F s} := by
      ext ω
      simp
    rw [heq]
    exact (hm r List.mem_cons_self).inter (ih fun s hs => hm s (List.mem_cons_of_mem _ hs))

theorem mtIndependentReads {A I Ω : Type*} [DecidableEq I] [Fintype I] [mΩ : MeasurableSpace Ω]
    {D : I → Type*} [∀ i, MeasurableSpace (D i)] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {v : A → Finset I} {B : A → Set ((i : I) → D i)} {tab : (i : I) → ℕ → Ω → D i}
    (hm : ∀ i n, Measurable (tab i n))
    (hi : iIndepFun (β := fun j : I × ℕ => D j.1) (fun j => tab j.1 j.2) μ)
    (hl : ∀ i n, μ.map (tab i n) = μ.map (tab i 0))
    (hb : ∀ a, MeasurableSet (B a))
    (hs : ∀ a (u w : (i : I) → D i), (∀ i ∈ v a, u i = w i) → (u ∈ B a ↔ w ∈ B a))
    (q : List (A × (I → ℕ)))
    (hq : q.Pairwise (fun r s => ∀ i ∈ v r.1, i ∈ v s.1 → r.2 i ≠ s.2 i)) :
    μ {ω | ∀ r ∈ q, (fun i => tab i (r.2 i) ω) ∈ B r.1} =
      (q.map (fun r => μ {ω | (fun i => tab i 0 ω) ∈ B r.1})).prod := by
  induction q with
  | nil => simp
  | cons r q ih =>
    obtain ⟨hdis, hq'⟩ := List.pairwise_cons.mp hq
    let F (s : A × (I → ℕ)) : Set Ω := {ω | (fun i => tab i (s.2 i) ω) ∈ B s.1}
    let m (j : I × ℕ) := MeasurableSpace.comap (tab j.1 j.2) inferInstance
    let S : Set (I × ℕ) := {j | j.1 ∈ v r.1 ∧ r.2 j.1 = j.2}
    let ω₀ := Classical.choice (nonempty_of_isProbabilityMeasure μ)
    have hle : ∀ j, m j ≤ mΩ := fun j => (hm j.1 j.2).comap_le
    have hind : Indep (⨆ j ∈ S, m j) (⨆ j ∈ Sᶜ, m j) μ :=
      indep_iSup_of_disjoint hle hi.iIndep disjoint_compl_right
    have hr : MeasurableSet[⨆ j ∈ S, m j] (F r) := by
      apply mtReadWithin (tab := tab) ω₀ _ (hb r.1) (hs r.1) r.2
      intro i h
      have hS : (i, r.2 i) ∈ S := ⟨h, rfl⟩
      exact le_iSup₂_of_le (i, r.2 i) hS le_rfl
    have ht : MeasurableSet[⨆ j ∈ Sᶜ, m j] {ω | ∀ s ∈ q, ω ∈ F s} := by
      apply mtAllReads
      intro s hsq
      apply mtReadWithin (tab := tab) ω₀ _ (hb s.1) (hs s.1) s.2
      intro i h
      have hS : (i, s.2 i) ∈ Sᶜ := fun h' => hdis s hsq i h'.1 h h'.2
      exact le_iSup₂_of_le (i, s.2 i) hS le_rfl
    have heq : {ω | ∀ s ∈ r :: q, (fun i => tab i (s.2 i) ω) ∈ B s.1} =
        F r ∩ {ω | ∀ s ∈ q, ω ∈ F s} := by
      ext ω
      simp [F]
    rw [heq, (Indep_iff _ _ _).mp hind _ _ hr ht, List.map_cons, List.prod_cons]
    exact congrArg₂ (· * ·) (mtReadLaw hm hi hl (hb r.1) r.2) (ih hq')

open ProbabilityTheory

-- [REPAIR] Any pointwise determining support is allowed. Use the paper's minimal one for both graph and resampling.
-- [REPAIR] Events are measurable predicates on the product of value spaces, evaluated also at recombined assignments.
-- Read pointers start at zero. Initial samples never count as resamplings.
def mtNb {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (v : A → Finset I) (a : A) : Finset A :=
  Finset.univ.filter fun b => b = a ∨ ¬Disjoint (v a) (v b)

def mtHit {A I Ω : Type*} {D : I → Type*}
    (B : A → Set ((i : I) → D i)) (tab : (i : I) → ℕ → Ω → D i)
    (ω : Ω) (a : A) (z : I → ℕ) : Prop :=
  (fun i => tab i (z i) ω) ∈ B a

def mtSupports {A I : Type*} {D : I → Type*}
    (B : A → Set ((i : I) → D i)) (v : A → Finset I) : Prop :=
  ∀ a (u w : (i : I) → D i), (∀ i ∈ v a, u i = w i) → (u ∈ B a ↔ w ∈ B a)

-- [REPAIR] Measurable finite log counts. All legal choices, even anticipatory ones, include each ordinary adaptive rule.
-- [REPAIR] We exhibit a legal run on each table space and make almost sure successful stopping explicit.
def mtAlgorithm {A I : Type} [Fintype A] [DecidableEq A] [DecidableEq I]
    {D : I → Type} [∀ i, MeasurableSpace (D i)]
    (B : A → Set ((i : I) → D i)) (v : A → Finset I)
    (law : (i : I) → Measure (D i)) (x : A → ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (tab : (i : I) → ℕ → Ω → D i),
    (∀ i n, Measurable (tab i n)) →
    iIndepFun (β := fun j : I × ℕ => D j.1) (fun j => tab j.1 j.2) μ →
    (∀ i n, μ.map (tab i n) = law i) →
    (∃ L, MtRun (mtHit B tab) (bump v) 0 L) ∧
    ∀ L, MtRun (mtHit B tab) (bump v) 0 L →
      MtGuarantee μ (mtHit B tab) (bump v) 0 L x

def claim_1 : Prop :=
  ∀ (A I : Type) [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I]
    (D : I → Type) [∀ i, MeasurableSpace (D i)]
    (Ξ : Type) [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (X : (i : I) → Ξ → D i) (B : A → Set ((i : I) → D i)) (v : A → Finset I)
    (x : A → ℝ),
    (∀ i, Measurable (X i)) → iIndepFun X ν →
    (∀ a, MeasurableSet (B a)) → mtSupports B v →
    (∀ a, 0 < x a ∧ x a < 1) →
    (∀ a, ν {ξ | (fun i => X i ξ) ∈ B a} ≤
      ENNReal.ofReal (x a * ∏ b ∈ (mtNb v a).erase a, (1 - x b))) →
    (∃ u : (i : I) → D i, ∀ a, u ∉ B a) ∧
    mtAlgorithm B v (fun i => ν.map (X i)) x

theorem mtNb_self {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (v : A → Finset I) (a : A) : a ∈ mtNb v a := by simp [mtNb]

theorem mtNb_symm {A I : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (v : A → Finset I) (a b : A) : a ∈ mtNb v b ↔ b ∈ mtNb v a := by
  simp only [mtNb, Finset.mem_filter, Finset.mem_univ, true_and]
  exact or_congr eq_comm (not_congr disjoint_comm)

theorem mtHit_comm {A I Ω : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    {D : I → Type*} {B : A → Set ((i : I) → D i)} {v : A → Finset I}
    (hs : mtSupports B v) (tab : (i : I) → ℕ → Ω → D i) (ω : Ω) :
    Comm (mtNb v) (mtHit B tab ω) (bump v) := by
  refine ⟨bump_comm_mt v, ?_⟩
  intro a b z h
  have hd : Disjoint (v a) (v b) := by
    by_contra hne
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hne⟩)
  apply hs a
  intro i hi
  have hni : i ∉ v b := Finset.disjoint_left.mp hd hi
  simp [bump, hni]

theorem mtInitialLaw {I Ω Ξ : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {D : I → Type*} [∀ i, MeasurableSpace (D i)] {μ : Measure Ω} {ν : Measure Ξ}
    {X : (i : I) → Ξ → D i} {tab : (i : I) → ℕ → Ω → D i}
    (hmX : ∀ i, Measurable (X i)) (hiX : iIndepFun X ν)
    (hm : ∀ i n, Measurable (tab i n))
    (hi : iIndepFun (β := fun j : I × ℕ => D j.1) (fun j => tab j.1 j.2) μ)
    (hl : ∀ i n, μ.map (tab i n) = ν.map (X i))
    {B : Set ((i : I) → D i)} (hb : MeasurableSet B) :
    μ {ω | (fun i => tab i 0 ω) ∈ B} = ν {ξ | (fun i => X i ξ) ∈ B} := by
  have hinj : Function.Injective (fun i : I => (i, (0 : ℕ))) :=
    fun _ _ he => congrArg Prod.fst he
  have hi' : iIndepFun (β := D) (fun i => tab i 0) μ :=
    hi.precomp (g := fun i : I => (i, (0 : ℕ))) hinj
  have heq : μ.map (fun ω i => tab i 0 ω) = ν.map (fun ξ i => X i ξ) := by
    rw [hi'.map_fun_eq_pi_map (fun i => (hm i 0).aemeasurable),
      hiX.map_fun_eq_pi_map (fun i => (hmX i).aemeasurable)]
    exact congrArg Measure.pi (funext fun i => hl i 0)
  have hmt : Measurable (fun ω i => tab i 0 ω) := measurable_pi_iff.mpr fun i => hm i 0
  have hmx : Measurable (fun ξ i => X i ξ) := measurable_pi_iff.mpr hmX
  exact (Measure.map_apply hmt hb).symm.trans
    ((congrArg (fun ρ : Measure ((i : I) → D i) => ρ B) heq).trans (Measure.map_apply hmx hb))

theorem mtSomeOutput {A I : Type} [Fintype A] [DecidableEq A] [DecidableEq I]
    {D : I → Type} [∀ i, MeasurableSpace (D i)]
    {B : A → Set ((i : I) → D i)} {v : A → Finset I}
    {law : (i : I) → Measure (D i)} [∀ i, IsProbabilityMeasure (law i)] {x : A → ℝ}
    (h : mtAlgorithm B v law x) : ∃ u : (i : I) → D i, ∀ a, u ∉ B a := by
  let Ω := (j : I × ℕ) → D j.1
  let P : (j : I × ℕ) → Measure (D j.1) := fun j => law j.1
  let μ := Measure.infinitePi P
  let tab (i : I) (n : ℕ) (ω : Ω) := ω (i, n)
  have hm : ∀ i n, Measurable (tab i n) := fun i n => measurable_pi_apply (i, n)
  have hi : iIndepFun (β := fun j : I × ℕ => D j.1) (fun j => tab j.1 j.2) μ :=
    iIndepFun_infinitePi (P := P) (X := fun _ y => y) (fun _ => measurable_id)
  have hl : ∀ i n, μ.map (tab i n) = law i := fun i n => Measure.infinitePi_map_eval P (i, n)
  obtain ⟨⟨L, hr⟩, hall⟩ := h Ω μ tab hm hi hl
  obtain ⟨ω, n, _, hgood⟩ := (hall L hr).2.2.exists
  exact ⟨fun i => tab i (state (bump v) 0 (L n ω) i) ω, hgood⟩

theorem prove_claim_1 : claim_1 := by
  intro A I _ _ _ _ D _ Ξ _ ν _ X B v x hmX hiX hb hs hx hp
  have ha : mtAlgorithm B v (fun i => ν.map (X i)) x := by
    intro Ω _ μ _ tab hm hi hl
    have hmeas (a : A) (z : I → ℕ) : MeasurableSet {ω | mtHit B tab ω a z} := by
      have hmt : Measurable (fun ω i => tab i (z i) ω) := measurable_pi_iff.mpr fun i => hm i (z i)
      exact hmt (hb a)
    refine ⟨mtRun_exists _ _ _ hmeas, ?_⟩
    intro L hr
    have hind := mtIndependentReads hm hi (fun i n => (hl i n).trans (hl i 0).symm) hb hs
    have hprob (a : A) : μ {ω | (fun i => tab i 0 ω) ∈ B a} ≤
        ENNReal.ofReal (x a * ∏ b ∈ (mtNb v a).erase a, (1 - x b)) :=
      (mtInitialLaw hmX hiX hm hi hl (hb a)).le.trans (hp a)
    exact mtRun_bound (hit := mtHit B tab) (v := v) (nb := mtNb v)
      (p := fun a => μ {ω | (fun i => tab i 0 ω) ∈ B a})
      hmeas hind (mtNb_self v) (mtNb_symm v) (mtHit_comm hs tab) hx hprob hr
  exact ⟨mtSomeOutput (law := fun i => ν.map (X i)) ha, ha⟩

end Audit.A11408
