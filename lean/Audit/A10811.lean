import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10811

open MeasureTheory

-- [REPAIR] Include δ = 0 and δ = 1. The same probability inequalities and finite union bound apply at both endpoints.
abbrev LTTLevel := Set.Icc (0 : ℝ) 1
abbrev PVector (N : ℕ) := Fin N → LTTLevel
abbrev TestRule (N : ℕ) := PVector N → Set (Fin N)
abbrev Calibration (X Y : Type) (n : ℕ) := Fin n → X × Y

variable {N : ℕ} {Ω : Type} [MeasurableSpace Ω]

-- Only the marginal distributions indexed by the true nulls are constrained.
def ValidP (P : Measure Ω) (p : Ω → PVector N) (J : Set (Fin N)) : Prop :=
  ∀ j ∈ J, ∀ u ∈ Set.Icc (0 : ℝ) 1, P.real {w | (p w j : ℝ) ≤ u} ≤ u

-- [REPAIR] Make each rejection event measurable so the random subset and the event of any false rejection have well-defined probabilities.
def MeasurableTest (A : TestRule N) : Prop :=
  ∀ j, MeasurableSet {q | j ∈ A q}

-- [REPAIR] The procedure-level reading of L3055 quantifies over all true-null sets and compatible joint laws, so the same rule works even under dependence.
def StrongFWER (A : TestRule N) (δ : LTTLevel) : Prop :=
  MeasurableTest A ∧
  ∀ (ν : Measure (PVector N)) [IsProbabilityMeasure ν] (J : Set (Fin N)),
    ValidP ν id J → 1 - (δ : ℝ) ≤ ν.real {q | A q ⊆ Jᶜ}

def FalseRejection (A : TestRule N) (J : Set (Fin N)) : Set (PVector N) :=
  ⋃ j, ⋃ (_ : j ∈ J), {q | j ∈ A q}

-- [REPAIR] In the single-law reading of L3053 only the event of a false rejection for this J needs to be measurable, so its complement has a probability.
def FWERAtLaw (ν : Measure (PVector N)) (A : TestRule N) (J : Set (Fin N))
    (δ : LTTLevel) : Prop :=
  MeasurableSet (FalseRejection A J) ∧
  1 - (δ : ℝ) ≤ ν.real {q | A q ⊆ Jᶜ}

noncomputable def bonferroni (N : ℕ) (δ : LTTLevel) : TestRule N :=
  fun q => {j | (q j : ℝ) ≤ (δ : ℝ) / N}

noncomputable def worstRisk (R : Fin N → ℝ) (S : Set (Fin N)) : EReal :=
  ⨆ j ∈ S, (R j : EReal)

-- [REPAIR] Include the equivalent probability of any excess risk, since the supremum exceeds the target exactly if some reported candidate does.
-- [REPAIR] Also allow abstention via none. A wrong report is still an excess-risk selection, so no conditional-on-reporting guarantee or nonempty output is presumed.
-- [REPAIR] Explicitly prove measurability of the selection events for the random choices in Definition 1, using their measurable fibers on the finite grid.
def RiskControl (P : Measure Ω) (R : Fin N → ℝ) (α : ℝ) (δ : LTTLevel)
    (selected : Ω → Set (Fin N)) : Prop :=
  (1 - (δ : ℝ) ≤ P.real {w | worstRisk R (selected w) ≤ (α : EReal)}) ∧
  (P.real {w | ∃ j ∈ selected w, α < R j} ≤ (δ : ℝ)) ∧
  (∀ pick : Ω → Fin N, Measurable pick → (∀ w, pick w ∈ selected w) →
    MeasurableSet {w | R (pick w) ≤ α} ∧
    1 - (δ : ℝ) ≤ P.real {w | R (pick w) ≤ α}) ∧
  (∀ pick : Ω → Option (Fin N), (∀ j, MeasurableSet {w | pick w = some j}) →
    (∀ w j, pick w = some j → j ∈ selected w) →
    MeasurableSet {w | ∃ j, pick w = some j ∧ α < R j} ∧
    P.real {w | ∃ j, pick w = some j ∧ α < R j} ≤ (δ : ℝ))


theorem measurable_p_threshold (j : Fin N) (u : ℝ) :
    MeasurableSet {q : PVector N | (q j : ℝ) ≤ u} := by
  have hj : Measurable (fun q : PVector N => (q j : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pi_apply j)
  exact measurableSet_le hj measurable_const

theorem mem_falseRejection (A : TestRule N) (J : Set (Fin N)) (q : PVector N) :
    q ∈ FalseRejection A J ↔ ∃ j ∈ J, j ∈ A q := by
  simp [FalseRejection]

theorem measurable_falseRejection {A : TestRule N} (h : MeasurableTest A)
    (J : Set (Fin N)) : MeasurableSet (FalseRejection A J) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => h j

theorem noFalseRejection (A : TestRule N) (J : Set (Fin N)) :
    {q | A q ⊆ Jᶜ} = (FalseRejection A J)ᶜ := by
  ext q
  change A q ⊆ Jᶜ ↔ ¬q ∈ FalseRejection A J
  rw [mem_falseRejection]
  exact ⟨fun h ⟨_, hj, ha⟩ => h ha hj, fun h j ha hj => h ⟨j, hj, ha⟩⟩

-- Proposition 2 supplies a concrete rule independently of the risk theorem.
theorem bonferroni_controls (N : ℕ) (δ : LTTLevel) :
    StrongFWER (bonferroni N δ) δ := by
  have hm : MeasurableTest (bonferroni N δ) :=
    fun j => measurable_p_threshold j ((δ : ℝ) / N)
  refine ⟨hm, ?_⟩
  intro ν _ J hvalid
  rw [noFalseRejection, probReal_compl_eq_one_sub (measurable_falseRejection hm J)]
  apply sub_le_sub_left
  let E : Fin N → Set (PVector N) :=
    fun j => ⋃ (_ : j ∈ J), {q | j ∈ bonferroni N δ q}
  have h₀ : 0 ≤ (δ : ℝ) / N := div_nonneg δ.property.1 (Nat.cast_nonneg N)
  have hE (j : Fin N) : ν.real (E j) ≤ (δ : ℝ) / N := by
    by_cases hj : j ∈ J
    · have hjN : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast hjN
      have hu := (div_le_self δ.property.1 hN).trans δ.property.2
      simpa [E, hj, bonferroni] using hvalid j hj ((δ : ℝ) / N) ⟨h₀, hu⟩
    · simpa [E, hj] using h₀
  calc
    ν.real (FalseRejection (bonferroni N δ) J) ≤ ∑ j, ν.real (E j) :=
      measureReal_iUnion_fintype_le E
    _ ≤ ∑ _j : Fin N, (δ : ℝ) / N := Finset.sum_le_sum fun j _ => hE j
    _ = (N : ℝ) * ((δ : ℝ) / N) := by simp [nsmul_eq_mul]
    _ ≤ (δ : ℝ) := by
      by_cases hn : (N : ℝ) = 0
      · rw [hn, zero_mul]
        exact δ.property.1
      · exact (mul_div_cancel₀ _ hn).le

theorem worstRisk_empty (R : Fin N → ℝ) : worstRisk R ∅ = ⊥ := by
  simp [worstRisk]

theorem worstRisk_le_iff (R : Fin N → ℝ) (S : Set (Fin N)) (α : ℝ) :
    worstRisk R S ≤ (α : EReal) ↔ ∀ j ∈ S, R j ≤ α := by
  simp only [worstRisk, iSup_le_iff, EReal.coe_le_coe_iff]

-- Transfer the marginal bounds to the actual joint law, with no independence
-- assumption on the p-values calculated from the same calibration sample.
theorem valid_joint {P : Measure Ω} {p : Ω → PVector N} {J : Set (Fin N)}
    (hp : Measurable p) (hv : ValidP P p J) : ValidP (P.map p) id J := by
  intro j hj u hu
  change (P.map p).real {q : PVector N | (q j : ℝ) ≤ u} ≤ u
  rw [map_measureReal_apply hp (measurable_p_threshold j u)]
  exact hv j hj u hu

-- At a given law the FWER bound suffices directly, without using the marginal bounds again.
theorem risk_transfer_law (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin N → ℝ) (α : ℝ) (δ : LTTLevel)
    (p : Ω → PVector N) (A : TestRule N)
    (hp : Measurable p) (hlaw : FWERAtLaw (P.map p) A {j | α < R j} δ) :
    RiskControl P R α δ (fun w => A (p w)) := by
  let J := {j | α < R j}
  change FWERAtLaw (P.map p) A J δ at hlaw
  obtain ⟨hm, hctrl⟩ := hlaw
  rw [noFalseRejection, probReal_compl_eq_one_sub hm] at hctrl
  have hrate : (P.map p).real (FalseRejection A J) ≤ (δ : ℝ) :=
    (sub_le_sub_iff_left (1 : ℝ)).mp hctrl
  let bad := {w | ∃ j ∈ A (p w), α < R j}
  have hbad : bad = p ⁻¹' FalseRejection A J := by
    ext w
    rw [Set.mem_preimage, mem_falseRejection]
    exact ⟨fun ⟨j, ha', hr⟩ => ⟨j, hr, ha'⟩, fun ⟨j, hr, ha'⟩ => ⟨j, ha', hr⟩⟩
  have hmeas : MeasurableSet bad := hbad.symm ▸ hm.preimage hp
  have hfail : P.real bad ≤ (δ : ℝ) := by
    rw [hbad, ← map_measureReal_apply hp hm]
    exact hrate
  have hsup : 1 - (δ : ℝ) ≤ P.real {w | worstRisk R (A (p w)) ≤ (α : EReal)} := by
    have heq : {w | worstRisk R (A (p w)) ≤ (α : EReal)} = badᶜ := by
      ext w
      simp [bad, worstRisk_le_iff]
    rw [heq, probReal_compl_eq_one_sub hmeas]
    exact sub_le_sub_left hfail 1
  refine ⟨hsup, hfail, ?_, ?_⟩
  · intro pick hpick hsel
    have hset : MeasurableSet {j | R j ≤ α} := MeasurableSet.of_discrete
    refine ⟨hset.preimage hpick, hsup.trans (measureReal_mono ?_)⟩
    intro w hw
    exact (worstRisk_le_iff R (A (p w)) α).mp hw _ (hsel w)
  · intro pick hpick hsel
    constructor
    · have heq : {w | ∃ j, pick w = some j ∧ α < R j} =
          ⋃ j, ⋃ (_ : α < R j), {w | pick w = some j} := by
        ext w
        simp [and_comm]
      rw [heq]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hpick j
    · refine le_trans (measureReal_mono ?_) hfail
      rintro w ⟨j, hj, hr⟩
      exact ⟨j, hsel w j hj, hr⟩

theorem risk_transfer (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin N → ℝ) (α : ℝ) (δ : LTTLevel)
    (p : Ω → PVector N) (A : TestRule N)
    (hp : Measurable p) (hv : ValidP P p {j | α < R j})
    (ha : StrongFWER A δ) : RiskControl P R α δ (fun w => A (p w)) := by
  let J := {j | α < R j}
  have hlaw : FWERAtLaw (P.map p) A J δ :=
    ⟨measurable_falseRejection ha.1 J, ha.2 (P.map p) J (valid_joint hp hv)⟩
  exact risk_transfer_law P R α δ p A hp hlaw

theorem bonferroni_risk (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin N → ℝ) (α : ℝ) (δ : LTTLevel)
    (p : Ω → PVector N) (hp : Measurable p) (hv : ValidP P p {j | α < R j}) :
    RiskControl P R α δ (fun w => bonferroni N δ (p w)) :=
  risk_transfer P R α δ p _ hp hv (bonferroni_controls N δ)


-- The pretrained model and any post-processing are fixed in T. The risk
-- functional may depend on the population law and need not be a mean loss.
-- [REPAIR] State that the vector of p-values is measurable. The paper treats its coordinates as random variables, which gives this condition for a finite vector.
-- [REPAIR] Permit zero finite dimensions too. Nothing uses positive sample size, and the empty testing family has no errors and supremum minus infinity.
-- [REPAIR] Allow either universal FWER or just L3053 at the actual law and true-null set. The latter suffices since a selected excess risk is exactly a false rejection.
def claim_1 : Prop :=
  ∀ (X Y Z : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] (n N : ℕ)
    (T : Fin N → X → Z) (risk : Measure (X × Y) → (X → Z) → ℝ)
    (α : ℝ) (δ : LTTLevel)
    (p : Calibration X Y n → PVector N) (A : TestRule N),
    Measurable p →
    ValidP (Measure.pi fun _ : Fin n => μ) p {j | α < risk μ (T j)} →
    (StrongFWER A δ ∨
      FWERAtLaw ((Measure.pi fun _ : Fin n => μ).map p) A {j | α < risk μ (T j)} δ) →
    RiskControl (Measure.pi fun _ : Fin n => μ) (fun j => risk μ (T j)) α δ
      (fun sample => A (p sample))

theorem prove_claim_1 : claim_1 := by
  intro X Y Z mX mY μ hμ n N T risk α δ p A hp hv ha
  rcases ha with hstrong | hlaw
  · exact risk_transfer (Measure.pi fun _ : Fin n => μ)
      (fun j => risk μ (T j)) α δ p A hp hv hstrong
  · exact risk_transfer_law (Measure.pi fun _ : Fin n => μ)
      (fun j => risk μ (T j)) α δ p A hp hlaw

end Audit.A10811
