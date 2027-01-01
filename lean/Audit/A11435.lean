import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11435

-- The first event counts all ties. The second counts only entries strictly
-- below the candidate, so equality with the kth calibration value is accepted.
def coUpper {N : ℕ} (k : ℕ) (r : Fin N → ℝ) (i : Fin N) : Prop :=
  (Finset.univ.filter (fun j => r j ≤ r i)).card ≤ k

def coLower {N : ℕ} (k : ℕ) (r : Fin N → ℝ) (i : Fin N) : Prop :=
  (Finset.univ.filter (fun j => r j < r i)).card < k

open MeasureTheory

abbrev CoX (d : ℕ) := Fin d → ℝ
abbrev CoZ (d : ℕ) := CoX d × ℝ
abbrev CoFit (d N : ℕ) := (Fin N → CoZ d) → CoX d → ℝ

noncomputable def coIID {d : ℕ} (P : Measure (CoZ d)) (N : ℕ) : Measure (Fin N → CoZ d) :=
  Measure.pi fun _ => P

noncomputable def coK (n : ℕ) (α : ℝ) : ℕ := ⌈((n : ℝ) + 1) * (1 - α)⌉₊

def coSym {d N : ℕ} (A : CoFit d N) : Prop :=
  ∀ (e : Equiv.Perm (Fin N)) (z : Fin N → CoZ d), A (z ∘ e) = A z

noncomputable def coFull {d N : ℕ} (A : CoFit d N) (z : Fin N → CoZ d) (i : Fin N) : ℝ :=
  |(z i).2 - A z (z i).1|

-- At the true response the augmented training set is exactly z.
def coHit {d n : ℕ} (A : CoFit d (n+1)) (α : ℝ) : Set (Fin (n+1) → CoZ d) :=
  {z | coUpper (coK n α) (coFull A z) (Fin.last n)}

abbrev CoSplit (d m : ℕ) := (Fin m → CoZ d) × (Fin (m+1) → CoZ d)

-- Split coordinates give two IID blocks with the next draw in the final position.
noncomputable def coLaw {d : ℕ} (P : Measure (CoZ d)) (m : ℕ) : Measure (CoSplit d m) :=
  (coIID P m).prod (coIID P (m+1))

noncomputable def coScore {d m : ℕ} (A : CoFit d m) (z : CoSplit d m) (i : Fin (m+1)) : ℝ :=
  |(z.2 i).2 - A z.1 (z.2 i).1|

-- Fewer than k calibration scores strictly below the test score means
-- membership in the closed interval. The test never counts itself, and
-- k=m+1 accepts all responses.
def coCover {d m : ℕ} (A : CoFit d m) (α : ℝ) : Set (CoSplit d m) :=
  {z | coLower (coK m α) (coScore A z) (Fin.last m)}

def coCalAC {d m : ℕ} (P : Measure (CoZ d)) (A : CoFit d m) : Prop :=
  (coLaw P m).map (fun z (i : Fin m) => coScore A z i.castSucc) ≪ volume

open MeasureTheory

-- [REPAIR] IMPLICIT_GUARD: Positive d,n. Measurable symmetric fitting. Evaluate (7) at the true response over the real line with (5)'s weak inequality and no tie breaking.
-- [REPAIR] IMPLICIT_GUARD: Theorem 2.1 lower bound only. The upper bound is claim_2.
def claim_1 : Prop :=
  ∀ (d n : ℕ), 0 < d → 0 < n →
    ∀ (P : Measure (CoZ d)), IsProbabilityMeasure P →
    ∀ (A : CoFit d (n+1)), Measurable (Function.uncurry A) → coSym A →
    ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 →
      1 - α ≤ (coIID P (n+1)).real (coHit A α)

-- [REPAIR] SAFE_GENERALIZATION: Theorem 2.1 upper bound only. With the weak inequality in (5), continuity is unnecessary. The lower bound is claim_1. Allow d=0 or n=0.
-- [REPAIR] IMPLICIT_GUARD: The coverage event is measurable in the completed IID law, so its probability is defined. The fit is symmetric but need not be jointly measurable.
def claim_2 : Prop :=
  ∀ (d n : ℕ),
    ∀ (P : Measure (CoZ d)), IsProbabilityMeasure P →
    ∀ (A : CoFit d (n+1)), coSym A →
    ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 →
      NullMeasurableSet (coHit A α) (coIID P (n+1)) →
      (coIID P (n+1)).real (coHit A α) ≤ 1 - α + 1 / ((n : ℝ) + 1)

-- [REPAIR] IMPLICIT_GUARD: Theorem 2.2 lower bound only. The upper bound is claim_4. Split independently using n=2m in IID block order. Only coverage-event measurability in the completed law is required.
-- [REPAIR] IMPLICIT_GUARD: Closed interval using the kth calibration value with multiplicity. Use the sample quantile convention of infinity at k=m+1.
-- [REPAIR] SAFE_GENERALIZATION: Allow d=0 or m=0. Here d denotes feature dimension throughout. The paper also writes d for interval half-width, represented separately by the calibration order statistic.
def claim_3 : Prop :=
  ∀ (d m : ℕ),
    ∀ (P : Measure (CoZ d)), IsProbabilityMeasure P →
    ∀ (A : CoFit d m),
    ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 →
      NullMeasurableSet (coCover A α) (coLaw P m) →
      1 - α ≤ (coLaw P m).real (coCover A α)

-- [REPAIR] IMPLICIT_GUARD: Positive d,m with n=2m. Measurable fitting. Use the same independent random split as claim_3. Theorem 2.2 upper bound only. The lower bound is claim_3.
-- [REPAIR] IMPLICIT_GUARD: Absolute continuity for the calibration residual vector as indexed, excluding the test residual. No conditioning on the training half or restriction to m ≥ 2 is printed.
-- [REPAIR] IMPLICIT_GUARD: Here d denotes feature dimension. Algorithm 2 also writes d for interval half-width. Use the kth calibration order statistic with multiplicities, infinity at k=m+1, and a closed interval.
def claim_4 : Prop :=
  ∀ (d m : ℕ), 0 < d → 0 < m →
    ∀ (P : Measure (CoZ d)), IsProbabilityMeasure P →
    ∀ (A : CoFit d m), Measurable (Function.uncurry A) → coCalAC P A →
    ∀ α : ℝ, α ∈ Set.Ioo (0 : ℝ) 1 →
      (coLaw P m).real (coCover A α) ≤ 1 - α + 2 / (2 * (m : ℝ) + 2)

open scoped Classical

theorem co106_up {N k : ℕ} (r : Fin N → ℝ) :
    (∑ i, if coUpper k r i then (1 : ℝ) else 0) ≤ k := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  let accepted := Finset.univ.filter (coUpper k r)
  change accepted.card ≤ k
  rcases accepted.eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · obtain ⟨i, hi, hmax⟩ := accepted.exists_max_image r hne
    have hcount : coUpper k r i := (Finset.mem_filter.mp hi).2
    apply le_trans (Finset.card_le_card ?_) hcount
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax j hj⟩

theorem co106_lo {N k : ℕ} (r : Fin N → ℝ) (hk : k ≤ N) :
    (k : ℝ) ≤ (∑ i, if coLower k r i then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  apply Nat.cast_le.mpr
  let rejected := Finset.univ.filter (fun j => ¬ coLower k r j)
  by_cases hall : ∀ j, coLower k r j
  · rw [Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_fin]
    exact hk
  · obtain ⟨j, hj⟩ := Classical.not_forall.mp hall
    have hne : rejected.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    obtain ⟨i, hi, hmin⟩ := rejected.exists_min_image r hne
    have hi' : ¬ coLower k r i := (Finset.mem_filter.mp hi).2
    apply le_trans (Nat.le_of_not_gt hi') (Finset.card_le_card ?_)
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hx'
    have hxr : x ∈ rejected := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
    exact (not_lt_of_ge (hmin x hxr)) (Finset.mem_filter.mp hx).2

theorem co106_tiefree {N k : ℕ} (r : Fin N → ℝ) (h : Function.Injective r) (i : Fin N) :
    coUpper k r i ↔ coLower k r i := by
  let below := Finset.univ.filter (fun j => r j < r i)
  have heq : Finset.univ.filter (fun j => r j ≤ r i) = insert i below := by
    ext j
    simp only [below, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases lt_or_eq_of_le hj with hj' | hj'
      · exact Or.inr hj'
      · exact Or.inl (h hj')
    · rintro (rfl | hj)
      · exact le_rfl
      · exact hj.le
  have hi : i ∉ below := by simp [below]
  unfold coUpper coLower
  rw [heq, Finset.card_insert_of_notMem hi]
  exact Iff.rfl

open MeasureTheory

-- A permutation relabels the indices satisfying the comparison, preserving their count.
theorem co106_events_rel {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (g : Ω → Fin N → ℝ)
    (hs : ∀ e : Equiv.Perm (Fin N), ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ z, g (T z) = g z ∘ e)
    (i : Fin N) (R : ℝ → ℝ → Prop) [DecidableRel R] (P : ℕ → Prop)
    (hm : NullMeasurableSet {z | P (Finset.univ.filter (fun a => R (g z a) (g z i))).card} μ) :
    let s := fun (j : Fin N) (z : Ω) => Finset.univ.filter (fun a => R (g z a) (g z j))
    let E := fun j => {z | P (s j z).card}
    (∀ j, NullMeasurableSet (E j) μ) ∧ (∀ j, μ.real (E j) = μ.real (E i)) := by
  intro s E
  suffices aux : ∀ j, NullMeasurableSet (E j) μ ∧ μ.real (E j) = μ.real (E i) from
    ⟨fun j => (aux j).1, fun j => (aux j).2⟩
  intro j
  obtain ⟨T, hT, hg⟩ := hs (Equiv.swap i j)
  have hpre : T ⁻¹' E i = E j := by
    ext z
    change P (s i (T z)).card ↔ P (s j z).card
    have hmap : (s i (T z)).map (Equiv.swap i j).toEmbedding = s j z := by
      simp only [s, hg, Function.comp_def, Equiv.swap_apply_left, Finset.map_filter,
        Finset.map_univ_equiv, Equiv.apply_symm_apply]
    rw [← Finset.card_map (s := s i (T z)) (Equiv.swap i j).toEmbedding, hmap]
  rw [← hpre]
  exact ⟨hm.preimage hT.quasiMeasurePreserving, hT.measureReal_preimage hm⟩

open MeasureTheory
open scoped Classical

theorem co106_avg {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : ℕ} (i : Fin N) (E : Fin N → Set Ω) (hm : ∀ j, NullMeasurableSet (E j) μ)
    (hs : ∀ j, μ.real (E j) = μ.real (E i)) (L U : ℝ)
    (hl : ∀ᵐ z ∂μ, L ≤ ∑ j, if z ∈ E j then (1 : ℝ) else 0)
    (hu : ∀ᵐ z ∂μ, (∑ j, if z ∈ E j then (1 : ℝ) else 0) ≤ U) :
    L ≤ (N : ℝ) * μ.real (E i) ∧ (N : ℝ) * μ.real (E i) ≤ U := by
  let f : Fin N → Ω → ℝ := fun j z => if z ∈ E j then 1 else 0
  have hfi (j : Fin N) : f j = (E j).indicator 1 := by
    funext z
    simp only [f, Set.indicator_apply, Pi.one_apply]
  have hf : ∀ j ∈ Finset.univ, Integrable (f j) μ := by
    intro j _
    rw [hfi]
    exact (integrable_const (1 : ℝ)).indicator₀ (hm j)
  have hint (j : Fin N) : (∫ z, f j z ∂μ) = μ.real (E i) := by
    rw [hfi, integral_indicator₀ (hm j)]
    change (∫ _ in E j, (1 : ℝ) ∂μ) = μ.real (E i)
    rw [setIntegral_one_eq_measureReal, hs j]
  have hsum : (∫ z, ∑ j, f j z ∂μ) = (N : ℝ) * μ.real (E i) := by
    rw [integral_finsetSum _ hf]
    simp [hint]
  have hInt := integrable_finsetSum _ hf
  rw [← hsum]
  constructor
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae (integrable_const L) hInt hl
  · simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hInt (integrable_const U) hu

open MeasureTheory

-- e lists the original observation indices in training, calibration, and test order.
def co106_blocks {d m : ℕ} {ι : Type*} (e : Fin m ⊕ Fin (m+1) ≃ ι)
    (z : ι → CoZ d) : CoSplit d m :=
  (fun i => z (e (.inl i)), fun j => z (e (.inr j)))

theorem co106_blocks_fixed {d m : ℕ} {ι : Type*} [Fintype ι]
    (P : Measure (CoZ d)) [IsProbabilityMeasure P] (e : Fin m ⊕ Fin (m+1) ≃ ι) :
    MeasurePreserving (co106_blocks (d := d) e) (Measure.pi fun _ : ι => P) (coLaw P m) := by
  have reindex := (measurePreserving_piCongrLeft (fun _ : ι => P) e).symm
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (m+1) => P)).comp reindex

-- The split label has any distribution on a countable discrete space. Its product
-- with the IID sample law expresses independence. The resulting blocks still
-- have their prescribed law even jointly with the label.
theorem co106_blocks_joint {d m : ℕ} {ι κ : Type*} [Fintype ι]
    [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    (P : Measure (CoZ d)) [IsProbabilityMeasure P] (Q : Measure κ) [IsProbabilityMeasure Q]
    (e : κ → (Fin m ⊕ Fin (m+1) ≃ ι)) :
    MeasurePreserving (fun p : κ × (ι → CoZ d) => (p.1, co106_blocks (e p.1) p.2))
      (Q.prod (Measure.pi fun _ : ι => P)) (Q.prod (coLaw P m)) := by
  apply (MeasurePreserving.id Q).skew_product (g := fun k => co106_blocks (e k))
  · exact measurable_from_prod_countable_right fun k => (co106_blocks_fixed P (e k)).measurable
  · exact ae_of_all _ fun k => (co106_blocks_fixed P (e k)).map_eq

theorem co106_blocks_random {d m : ℕ} {ι κ : Type*} [Fintype ι]
    [MeasurableSpace κ] [Countable κ] [MeasurableSingletonClass κ]
    (P : Measure (CoZ d)) [IsProbabilityMeasure P] (Q : Measure κ) [IsProbabilityMeasure Q]
    (e : κ → (Fin m ⊕ Fin (m+1) ≃ ι)) :
    MeasurePreserving (fun p : κ × (ι → CoZ d) => co106_blocks (e p.1) p.2)
      (Q.prod (Measure.pi fun _ : ι => P)) (coLaw P m) := by
  let : IsProbabilityMeasure (coLaw P m) := by
    unfold coLaw coIID
    infer_instance
  exact (measurePreserving_snd (μ := Q) (ν := coLaw P m)).comp (co106_blocks_joint P Q e)

-- Sort the calibration indices, retaining one entry for every tied score.
-- The paper uses one-based ranks, whereas the tuple starts at zero.
noncomputable def co106_width {m k : ℕ} (r : Fin (m + 1) → ℝ)
    (hk : 1 ≤ k) (hm : k ≤ m) : ℝ :=
  let f : Fin m → ℝ := fun i => r i.castSucc
  (f ∘ Tuple.sort f) ⟨k - 1, by omega⟩

theorem co106_width_count {m k : ℕ} (r : Fin (m + 1) → ℝ) :
    coLower k r (Fin.last m) ↔
      (Finset.univ.filter (fun i : Fin m => r i.castSucc < r (Fin.last m))).card < k := by
  rw [coLower, Fin.univ_castSuccEmb, Finset.filter_cons, ite_eq_right (lt_irrefl _),
    Finset.filter_map, Finset.card_map]
  rfl

theorem co106_width_iff {m k : ℕ} (r : Fin (m + 1) → ℝ) (hk : 1 ≤ k) (hm : k ≤ m) :
    coLower k r (Fin.last m) ↔ r (Fin.last m) ≤ co106_width r hk hm := by
  let f : Fin m → ℝ := fun i => r i.castSucc
  let j : Fin m := ⟨k - 1, by omega⟩
  have hc : (Finset.univ.filter (fun i => (f ∘ Tuple.sort f) i < r (Fin.last m))).card =
      (Finset.univ.filter (fun i => f i < r (Fin.last m))).card :=
    Finset.card_equiv (Tuple.sort f) (by intro i; simp)
  have hs := Tuple.lt_card_lt_iff_apply_lt_of_monotone
    (j := j) (a := r (Fin.last m)) (Tuple.monotone_sort f)
  rw [hc] at hs
  rw [co106_width_count]
  change (Finset.univ.filter (fun i => f i < r (Fin.last m))).card < k ↔
    r (Fin.last m) ≤ (f ∘ Tuple.sort f) j
  rw [← not_lt, ← hs, not_lt]
  have hj : j.val = k - 1 := rfl
  omega

-- For the infinite-width convention the bound also covers m = 0.
theorem co106_width_all {m : ℕ} (r : Fin (m + 1) → ℝ) :
    coLower (m + 1) r (Fin.last m) := by
  rw [co106_width_count]
  exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))

theorem co106_width_interval {d m : ℕ} (A : CoFit d m) (z : CoSplit d m) (α : ℝ)
    (hk : 1 ≤ coK m α) (hm : coK m α ≤ m) :
    z ∈ coCover A α ↔
      let a := A z.1 (z.2 (Fin.last m)).1
      let q := co106_width (coScore A z) hk hm
      (z.2 (Fin.last m)).2 ∈ Set.Icc (a - q) (a + q) := by
  have h (y a q : ℝ) : |y - a| ≤ q ↔ y ∈ Set.Icc (a - q) (a + q) := by
    rw [abs_sub_le_iff, Set.mem_Icc, and_comm, sub_le_comm (a := a),
      sub_le_iff_le_add' (a := y)]
  exact (co106_width_iff (coScore A z) hk hm).trans (h _ _ _)

open MeasureTheory

-- The inverse coordinate equivalence acts by precomposition with e.
theorem co106_perm {d N : ℕ} (P : Measure (CoZ d)) [IsProbabilityMeasure P]
    (e : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun z => z ∘ e) (coIID P N) (coIID P N) := by
  exact MeasurePreserving.symm _
    (measurePreserving_piCongrLeft (α := fun _ : Fin N => CoZ d) (fun _ => P) e)

theorem co106_full {d N : ℕ} (P : Measure (CoZ d)) [IsProbabilityMeasure P]
    (A : CoFit d N) (hs : coSym A) :
    (∀ e : Equiv.Perm (Fin N), ∃ T : (Fin N → CoZ d) → (Fin N → CoZ d),
      MeasurePreserving T (coIID P N) (coIID P N) ∧
      ∀ z, coFull A (T z) = coFull A z ∘ e) := by
  intro e
  refine ⟨fun z => z ∘ e, co106_perm P e, ?_⟩
  intro z
  funext i
  simp only [coFull, hs e z, Function.comp_apply]

-- Only the calibration block and the final draw are permuted.
theorem co106_split {d m : ℕ} (P : Measure (CoZ d)) [IsProbabilityMeasure P]
    (A : CoFit d m) :
    (∀ e : Equiv.Perm (Fin (m+1)), ∃ T : CoSplit d m → CoSplit d m,
      MeasurePreserving T (coLaw P m) (coLaw P m) ∧
      ∀ z, coScore A (T z) = coScore A z ∘ e) := by
  intro e
  refine ⟨Prod.map id (fun z => z ∘ e), ?_, fun _ => rfl⟩
  have : IsProbabilityMeasure (coIID P m) := by unfold coIID; infer_instance
  have : IsProbabilityMeasure (coIID P (m+1)) := by unfold coIID; infer_instance
  exact (MeasurePreserving.id (coIID P m)).prod (co106_perm P e)

open MeasureTheory
open scoped Classical

-- An exchangeable vector leads to two different rank bounds when ties occur.
theorem co106_bounds {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (g : Ω → Fin (m+1) → ℝ)
    (hs : ∀ e : Equiv.Perm (Fin (m+1)), ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ z, g (T z) = g z ∘ e)
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i : Fin (m+1)) :
    (NullMeasurableSet {z | coUpper (coK m α) (g z) i} μ →
      μ.real {z | coUpper (coK m α) (g z) i} ≤ 1 - α + 1 / ((m : ℝ) + 1)) ∧
    (NullMeasurableSet {z | coLower (coK m α) (g z) i} μ →
       1 - α ≤ μ.real {z | coLower (coK m α) (g z) i}) := by
  let k := coK m α
  have hpos : 0 < (m : ℝ) + 1 := by positivity
  have hnonneg : 0 ≤ ((m : ℝ) + 1) * (1-α) :=
    mul_nonneg hpos.le (sub_nonneg.mpr hα.2.le)
  have hceil : ((m : ℝ) + 1) * (1-α) ≤ k := Nat.le_ceil _
  have hnext : (k : ℝ) < ((m : ℝ) + 1) * (1-α) + 1 :=
    Nat.ceil_lt_add_one hnonneg
  have hk : k ≤ m+1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_le_of_le_one_right hpos.le (sub_le_self _ hα.1.le)
  constructor
  · intro hm
    let E (j : Fin (m+1)) := {z | coUpper k (g z) j}
    obtain ⟨h₁,h₂⟩ := co106_events_rel μ g hs i (· ≤ ·) (· ≤ k) hm
    have h := (co106_avg μ i E h₁ h₂ 0 k
      (ae_of_all _ fun _ => Finset.sum_nonneg (fun _ _ => by split <;> simp))
      (ae_of_all _ fun z => co106_up (k := k) (g z))).2
    rw [Nat.cast_add, Nat.cast_one] at h
    change μ.real (E i) ≤ 1 - α + 1 / ((m : ℝ) + 1)
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_add, ← mul_div_assoc, mul_one, div_self hpos.ne']
    exact h.trans hnext.le
  · intro hm
    let E (j : Fin (m+1)) := {z | coLower k (g z) j}
    obtain ⟨h₁,h₂⟩ := co106_events_rel μ g hs i (· < ·) (· < k) hm
    have h := (co106_avg μ i E h₁ h₂ k (m+1)
      (ae_of_all _ fun z => co106_lo (g z) hk)
      (ae_of_all _ fun z => by
        rw [Finset.sum_boole]
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (m+1)))).1
    rw [Nat.cast_add, Nat.cast_one] at h
    exact le_of_mul_le_mul_left (hceil.trans h) hpos

open MeasureTheory

-- Theorem 2.1, first inequality. All observations and fitted values are zero.
theorem refute_claim_1 : ¬ claim_1 := by
  intro lower
  let p : CoZ 1 := (fun _ => 0, 0)
  let P : Measure (CoZ 1) := Measure.dirac p
  let A : CoFit 1 4 := fun _ _ => 0
  have hP : IsProbabilityMeasure P := by unfold P; infer_instance
  have hA : Measurable (Function.uncurry A) := measurable_const
  have hsym : coSym A := fun _ _ => rfl
  have h0 : ∀ᵐ v ∂P, v.2 = 0 := by
    unfold P
    simp [p]
  have hy : ∀ᵐ z ∂coIID P 4, ∀ i, (z i).2 = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    exact (measurePreserving_eval (fun _ : Fin 4 => P) i).quasiMeasurePreserving.ae h0
  have hk : coK 3 (1/2) = 2 :=
    (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).mpr (by norm_num)
  have bad : coHit A (1/2) =ᵐ[coIID P 4] (∅ : Set (Fin 4 → CoZ 1)) := by
    filter_upwards [hy] with z hz
    change coUpper (coK 3 (1/2)) (coFull A z) (Fin.last 3) ↔ False
    rw [hk]
    norm_num [coUpper, coFull, A, hz]
  have hx := lower 1 3 (by decide) (by decide) P hP A hA hsym (1/2) (by norm_num [Set.mem_Ioo])
  rw [measureReal_def, measure_congr bad, measure_empty, ENNReal.toReal_zero] at hx
  norm_num at hx

open MeasureTheory

-- Theorem 2.2 indexes the continuity assumption by the calibration set only.
-- For n = 2 the single training feature T is uniform on (0,1). The fit
-- predicts T everywhere, and both held-out responses are zero.
theorem refute_claim_4 : ¬ claim_4 := by
  intro upper
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let obs : ℝ → CoZ 1 := fun t => (fun _ => t, 0)
  have ho : Measurable obs := (measurable_pi_iff.mpr fun _ => measurable_id).prodMk measurable_const
  let P := μ.map obs
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  have hIID (N : ℕ) : IsProbabilityMeasure (coIID P N) := by unfold coIID; infer_instance
  have : IsProbabilityMeasure (coLaw P 1) := by unfold coLaw; infer_instance
  let A : CoFit 1 1 := fun D _ => (D 0).1 0
  let T : CoSplit 1 1 → ℝ := fun z => (z.1 0).1 0
  have hx : MeasurePreserving (fun v : CoZ 1 => v.1 0) P μ := by
    have hm : Measurable (fun v : CoZ 1 => v.1 0) := measurable_fst.eval
    refine ⟨hm, ?_⟩
    rw [show P = μ.map obs from rfl, Measure.map_map hm ho]
    exact Measure.map_id
  have hA : Measurable (Function.uncurry A) := by
    have hm : Measurable (fun z : (Fin 1 → CoZ 1) × CoX 1 => z.1 0) := measurable_fst.eval
    exact hx.measurable.comp hm
  have hT : MeasurePreserving T (coLaw P 1) μ := by
    have hfst : MeasurePreserving Prod.fst (coLaw P 1) (coIID P 1) :=
      measurePreserving_fst (ν := coIID P 2)
    exact hx.comp ((measurePreserving_eval (fun _ : Fin 1 => P) 0).comp hfst)
  have hpos : ∀ᵐ z ∂coLaw P 1, T z ∈ Set.Ioo (0 : ℝ) 1 :=
    hT.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
  have hzero : ∀ᵐ v ∂P, v.2 = 0 := by
    apply (ae_map_iff ho.aemeasurable (measurableSet_eq_fun measurable_snd measurable_const)).mpr
    exact ae_of_all _ (fun _ => rfl)
  have hY : ∀ᵐ z ∂coLaw P 1, ∀ i, (z.2 i).2 = 0 := by
    have hsnd : MeasurePreserving Prod.snd (coLaw P 1) (coIID P 2) :=
      measurePreserving_snd (μ := coIID P 1)
    refine ae_all_iff.mpr fun i => ?_
    exact ((measurePreserving_eval (fun _ : Fin 2 => P) i).comp hsnd).quasiMeasurePreserving.ae hzero
  have hs : ∀ᵐ z ∂coLaw P 1, ∀ i, coScore A z i = T z := by
    filter_upwards [hpos, hY] with z hz hy
    intro i
    change |(z.2 i).2 - T z| = T z
    rw [hy i, zero_sub, abs_neg, abs_of_pos hz.1]
  have hac : coCalAC P A := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he : MeasurePreserving e.symm volume volume :=
      MeasurePreserving.symm e (volume_preserving_funUnique (Fin 1) ℝ)
    have hvec : (fun z (i : Fin 1) => coScore A z i.castSucc) =ᵐ[coLaw P 1] (e.symm ∘ T) := by
      filter_upwards [hs] with z hz
      apply e.injective
      rw [Function.comp_apply, e.apply_symm_apply]
      exact hz ((default : Fin 1).castSucc)
    unfold coCalAC
    rw [Measure.map_congr hvec, ← Measure.map_map he.measurable hT.measurable, hT.map_eq]
    apply Measure.absolutelyContinuous_of_le
    exact (Measure.map_mono (show μ ≤ volume from Measure.restrict_le_self) he.measurable).trans_eq
      he.map_eq
  have hk : coK 1 (3/4) = 1 := by
    exact (Nat.ceil_eq_iff (by decide : (1 : ℕ) ≠ 0)).mpr (by norm_num)
  have hcover : coCover A (3/4) =ᵐ[coLaw P 1] Set.univ := by
    refine Filter.eventuallyEqSet_univ.mpr ?_
    change ∀ᵐ z ∂coLaw P 1, coLower (coK 1 (3/4)) (coScore A z) (Fin.last 1)
    filter_upwards [hs] with z hz using by simp [coLower, hz, hk]
  have h := upper 1 1 (by decide) (by decide) P inferInstance A hA hac (3/4) (by norm_num [Set.mem_Ioo])
  rw [measureReal_def, measure_congr hcover, measure_univ, ENNReal.toReal_one] at h
  norm_num at h

open MeasureTheory

theorem prove_claim_2 : claim_2 := by
  intro d n P hP A hsym α hα hm
  have hμ : IsProbabilityMeasure (coIID P (n+1)) := by unfold coIID; infer_instance
  have hs := co106_full P A hsym
  exact (co106_bounds (coIID P (n+1)) (coFull A) hs α hα (Fin.last n)).1 hm

theorem prove_claim_3 : claim_3 := by
  intro d m P hP A α hα hm
  have hμ : IsProbabilityMeasure (coLaw P m) := by unfold coLaw coIID; infer_instance
  have hs := co106_split P A
  exact (co106_bounds (coLaw P m) (coScore A) hs α hα (Fin.last m)).2 hm

-- Corrected directions when the test observation also participates in the
-- no-ties condition. These are additional results, not premises of claims 1–4.
theorem co106_no_ties {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (g : Ω → Fin (m+1) → ℝ)
    (hs : ∀ e : Equiv.Perm (Fin (m+1)), ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      ∀ z, g (T z) = g z ∘ e)
    (h : ∀ᵐ z ∂μ, Function.Injective (g z))
    (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (i : Fin (m+1))
    (hm : NullMeasurableSet {z | coUpper (coK m α) (g z) i} μ) :
    1 - α ≤ μ.real {z | coUpper (coK m α) (g z) i} ∧
    μ.real {z | coLower (coK m α) (g z) i} ≤ 1 - α + 1 / ((m : ℝ) + 1) := by
  have he : {z | coUpper (coK m α) (g z) i} =ᵐ[μ] {z | coLower (coK m α) (g z) i} := by
    filter_upwards [h] with z hz using co106_tiefree (g z) hz i
  obtain ⟨u, l⟩ := co106_bounds μ g hs α hα i
  have ep := congrArg ENNReal.toReal (measure_congr he)
  exact ⟨(l (hm.congr he)).trans_eq ep.symm, ep.symm.trans_le (u hm)⟩

end Audit.A11435
