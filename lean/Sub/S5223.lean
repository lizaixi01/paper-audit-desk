import Mathlib
import Audit.A3766

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5223

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical

/-!
Counterexample to Audit.A3766.claim_17 (Theorem 5.14 of 0803.0924,
local-to-SQ learning equivalence).

In the printed definitions (Def. 5.11 and Def. 5.12), an adaptive SQ learner
may make poly(d, size(c), 1/alpha, log(1/beta)) queries depending on the target
concept c, whereas a local learner fixes its sample and query budgets
numSamples(d, eps, alpha, beta) and numCalls(d, eps, alpha, beta) uniformly
before seeing c, so any small-size concept (e.g. const false with size 0)
forces the local call budget T(d) to be polynomial in d.

On the standard Boolean hypercube X_d = (Fin d -> Bool) with all Boolean
concepts (const false having size 0, others having size 2^(2^d)), an adaptive
SQ learner identifies any concept via correlation queries of tolerance alpha/4,
while any eps-local learner with T(d) = poly(d) calls fails a Gilbert-Varshamov
packing bound of size (8/5)^(2^d/4) >> exp(poly(d)).
-/

noncomputable def cfFamily : Audit.A3766.PsLabelFamily where
  X := fun d => Fin d → Bool
  concepts := fun _ => Set.univ
  hypotheses := fun _ => Set.univ
  representationSize := fun d c =>
    if c = (fun _ => false) then 0 else Fintype.card ((Fin d → Bool) → Bool)

instance cfFamilyX_fintype (d : ℕ) : Fintype (cfFamily.X d) :=
  inferInstanceAs (Fintype (Fin d → Bool))

lemma cfCard_X (d : ℕ) : Fintype.card (cfFamily.X d) = 2 ^ d := by
  change Fintype.card (Fin d → Bool) = 2 ^ d
  simp [Fintype.card_bool, Fintype.card_fin]

lemma cfCard_eq (d : ℕ) :
    Fintype.card (cfFamily.X d → Bool) = 2 ^ (2 ^ d) := by
  rw [Fintype.card_fun, Fintype.card_bool, cfCard_X]

lemma cfCard_pos (d : ℕ) : 0 < Fintype.card (cfFamily.X d → Bool) := by
  rw [cfCard_eq]
  positivity

noncomputable def cfEnum (d : ℕ) :
    Fin (Fintype.card (cfFamily.X d → Bool)) ≃ (cfFamily.X d → Bool) :=
  (Fintype.equivFin (cfFamily.X d → Bool)).symm

noncomputable def cfCorrQuery (d : ℕ) (h : cfFamily.X d → Bool) (τ : ℝ) :
    Audit.A3766.PsQuery (Audit.A3766.PsLabeled cfFamily d) where
  query := fun p => if p.2 = h p.1 then 1 else 0
  tolerance := τ

inductive CfState (d : ℕ) : Type where
  | check0 (j : Fin (Fintype.card (cfFamily.X d → Bool)))
  | checkS (j : Fin (Fintype.card (cfFamily.X d → Bool)))
  | halt (h : Audit.A3766.PsHyp cfFamily d)

instance cfStateMeasurableSpace (d : ℕ) : MeasurableSpace (CfState d) := ⊤

noncomputable def cfSqMachine (d : ℕ) (α : ℝ) :
    Audit.A3766.PsStatMachine (Audit.A3766.PsLabeled cfFamily d)
      (Audit.A3766.PsHyp cfFamily d) (CfState d) where
  seedLaw := Measure.dirac (CfState.check0 ⟨0, cfCard_pos d⟩)
  next := fun s =>
    match s with
    | CfState.halt h => Sum.inl h
    | CfState.check0 j =>
        Sum.inr (cfCorrQuery d (fun _ => false) (α / 4), fun ans =>
          if 1 - 3 * α / 4 ≤ ans then
            CfState.halt ⟨fun _ => false, trivial⟩
          else
            CfState.checkS j)
    | CfState.checkS j =>
        Sum.inr (cfCorrQuery d (cfEnum d j) (α / 4), fun ans =>
          if 1 - 3 * α / 4 ≤ ans then
            CfState.halt ⟨cfEnum d j, trivial⟩
          else if hj : j.val + 1 < Fintype.card (cfFamily.X d → Bool) then
            CfState.check0 ⟨j.val + 1, hj⟩
          else
            CfState.halt ⟨fun _ => false, trivial⟩)

noncomputable def cfSqLearner : Audit.A3766.PsSQLearner cfFamily where
  state := CfState
  stateSpace := fun d => cfStateMeasurableSpace d
  raw := fun d α _ => cfSqMachine d α
  time := fun _ _ _ => 0
  evaluateQueryTime := fun _ _ _ => 0

lemma cfLabelDist_apply (d : ℕ) (μ : PMF (cfFamily.X d))
    (c : cfFamily.X d → Bool) (x : cfFamily.X d) (b : Bool) :
    Audit.A3766.psLabelDistribution (F := cfFamily) μ c (x, b) =
      if b = c x then μ x else 0 := by
  unfold Audit.A3766.psLabelDistribution
  rw [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single x]
  · by_cases hb : b = c x
    · subst hb
      simp [PMF.pure_apply]
    · simp [PMF.pure_apply, hb]
  · intro x' _ hx'
    have hne : (x, b) ≠ (x', c x') := fun h => hx' (congrArg Prod.fst h).symm
    simp [PMF.pure_apply, hne]
  · intro hx
    exact False.elim (hx (Finset.mem_univ x))

lemma cfPMF_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    (∑ x : α, (μ x).toReal) = 1 := by
  have hts : (∑ x : α, μ x) = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hne : ∀ x ∈ (Finset.univ : Finset α), μ x ≠ ⊤ := fun x _ => μ.apply_ne_top x
  rw [← ENNReal.toReal_sum hne, hts]
  simp

lemma cfCorrQuery_mean (d : ℕ) (μ : PMF (cfFamily.X d))
    (c h : cfFamily.X d → Bool) (τ : ℝ) :
    Audit.A3766.psPMFQueryMean
      (Audit.A3766.psLabelDistribution (F := cfFamily) μ c)
      (cfCorrQuery d h τ) =
      1 - (∑ x : cfFamily.X d, if h x ≠ c x then μ x else 0).toReal := by
  unfold Audit.A3766.psPMFQueryMean cfCorrQuery
  rw [tsum_fintype, Fintype.sum_prod_type]
  have hinner : ∀ x : cfFamily.X d,
      (∑ b : Bool,
        (Audit.A3766.psLabelDistribution (F := cfFamily) μ c (x, b)).toReal *
          (if b = h x then (1 : ℝ) else 0)) =
      if h x = c x then (μ x).toReal else 0 := by
    intro x
    rw [Fintype.sum_bool]
    simp only [cfLabelDist_apply]
    cases c x <;> cases h x <;> simp
  simp_rw [hinner]
  have hsum_ne : ∀ x ∈ (Finset.univ : Finset (cfFamily.X d)),
      (if h x ≠ c x then μ x else 0) ≠ ⊤ := by
    intro x _
    split_ifs
    · exact μ.apply_ne_top x
    · exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum hsum_ne]
  have hsplit : (∑ x : cfFamily.X d, (if h x = c x then (μ x).toReal else 0)) +
      (∑ x : cfFamily.X d, (if h x ≠ c x then μ x else 0).toReal) =
      ∑ x : cfFamily.X d, (μ x).toReal := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hxc : h x = c x
    · simp [hxc]
    · simp [hxc]
  rw [cfPMF_sum_toReal μ] at hsplit
  linarith

lemma cfCorrQuery_good (d : ℕ) (μ : PMF (cfFamily.X d))
    (c h : cfFamily.X d → Bool) (α : ℝ) (hα : 0 < α)
    (oracle : Audit.A3766.PsQuery (Audit.A3766.PsLabeled cfFamily d) → ℝ)
    (hor : Audit.A3766.psPmfOracle
      (Audit.A3766.psLabelDistribution (F := cfFamily) μ c) oracle)
    (hans : 1 - 3 * α / 4 ≤ oracle (cfCorrQuery d h (α / 4))) :
    (⟨h, trivial⟩ : Audit.A3766.PsHyp cfFamily d) ∈
      Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α := by
  have htol : (cfCorrQuery d h (α / 4)).tolerance = α / 4 := rfl
  have hq := hor (cfCorrQuery d h (α / 4)) (by rw [htol]; positivity)
  rw [cfCorrQuery_mean, htol, abs_le] at hq
  change (∑' x : cfFamily.X d, if h x ≠ c x then μ x else 0) ≤ ENNReal.ofReal α
  rw [tsum_fintype]
  have hfin : (∑ x : cfFamily.X d, if h x ≠ c x then μ x else 0) ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun x _ => ?_
    split_ifs
    · exact μ.apply_ne_top x
    · exact ENNReal.zero_ne_top
  have hle : (∑ x : cfFamily.X d, if h x ≠ c x then μ x else 0).toReal ≤ α := by
    linarith [hq.2, hans]
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hle

lemma cfCorrQuery_self (d : ℕ) (μ : PMF (cfFamily.X d))
    (c : cfFamily.X d → Bool) (α : ℝ) (hα : 0 < α)
    (oracle : Audit.A3766.PsQuery (Audit.A3766.PsLabeled cfFamily d) → ℝ)
    (hor : Audit.A3766.psPmfOracle
      (Audit.A3766.psLabelDistribution (F := cfFamily) μ c) oracle) :
    1 - 3 * α / 4 ≤ oracle (cfCorrQuery d c (α / 4)) := by
  have htol : (cfCorrQuery d c (α / 4)).tolerance = α / 4 := rfl
  have hq := hor (cfCorrQuery d c (α / 4)) (by rw [htol]; positivity)
  rw [cfCorrQuery_mean, htol, abs_le] at hq
  have hz : (∑ x : cfFamily.X d, if c x ≠ c x then μ x else (0 : ℝ≥0∞)) = 0 := by
    simp
  rw [hz, ENNReal.toReal_zero, sub_zero] at hq
  linarith [hq.1]

noncomputable def cfStateRank (d : ℕ) : CfState d → ℕ
  | CfState.halt _ => 0
  | CfState.check0 j => 2 * (Fintype.card (cfFamily.X d → Bool) - j.val)
  | CfState.checkS j => 2 * (Fintype.card (cfFamily.X d → Bool) - j.val) - 1

lemma cfStateRank_le (d : ℕ) (s : CfState d) :
    cfStateRank d s ≤ 2 * Fintype.card (cfFamily.X d → Bool) := by
  cases s with
  | check0 j => dsimp [cfStateRank]; omega
  | checkS j => dsimp [cfStateRank]; omega
  | halt h => dsimp [cfStateRank]; omega

lemma cfAfterReply_succ_step {D O State : Type} [MeasurableSpace State]
    (A : Audit.A3766.PsStatMachine D O State) (oracle : Audit.A3766.PsQuery D → ℝ)
    (k : ℕ) (s s' : State) (req : Audit.A3766.PsQuery D) (step : ℝ → State)
    (hnext : A.next s = Sum.inr (req, step)) (hs' : step (oracle req) = s') :
    Audit.A3766.psAfterReply A oracle (k + 1) s =
      Audit.A3766.psAfterReply A oracle k s' := by
  induction k with
  | zero =>
      simp [Audit.A3766.psAfterReply, hnext, hs']
  | succ m ih =>
      show ((Audit.A3766.psAfterReply A oracle (m + 1) s).bind _) =
        ((Audit.A3766.psAfterReply A oracle m s').bind _)
      rw [ih]

lemma cfHalt_by_rank (d : ℕ) (α : ℝ)
    (oracle : Audit.A3766.PsQuery (Audit.A3766.PsLabeled cfFamily d) → ℝ) :
    ∀ r : ℕ, ∀ s : CfState d, cfStateRank d s ≤ r →
      ∃ k : ℕ, k ≤ cfStateRank d s ∧
        s ∈ Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle k Set.univ := by
  intro r
  induction r with
  | zero =>
      intro s hs
      cases s with
      | check0 j =>
          exfalso
          dsimp [cfStateRank] at hs
          have hj := j.isLt
          omega
      | checkS j =>
          exfalso
          dsimp [cfStateRank] at hs
          have hj := j.isLt
          omega
      | halt h =>
          exact ⟨0, by simp [cfStateRank], CfState.halt h, rfl, h, trivial, rfl⟩
  | succ r ih =>
      intro s hs
      cases s with
      | check0 j =>
          set s' : CfState d :=
            if 1 - 3 * α / 4 ≤ oracle (cfCorrQuery d (fun _ => false) (α / 4)) then
              CfState.halt ⟨fun _ => false, trivial⟩
            else
              CfState.checkS j
          have hlt : cfStateRank d s' < cfStateRank d (CfState.check0 j) := by
            dsimp only [s']
            split_ifs <;> dsimp [cfStateRank] <;> have hj := j.isLt <;> omega
          obtain ⟨k, hk, hmem⟩ := ih s' (by omega)
          refine ⟨k + 1, by omega, ?_⟩
          rcases hmem with ⟨res, hres, o, ho, hnext⟩
          refine ⟨res, ?_, o, ho, hnext⟩
          rw [cfAfterReply_succ_step (cfSqMachine d α) oracle k (CfState.check0 j) s'
            (cfCorrQuery d (fun _ => false) (α / 4)) _ rfl rfl]
          exact hres
      | checkS j =>
          set s' : CfState d :=
            if 1 - 3 * α / 4 ≤ oracle (cfCorrQuery d (cfEnum d j) (α / 4)) then
              CfState.halt ⟨cfEnum d j, trivial⟩
            else if hj : j.val + 1 < Fintype.card (cfFamily.X d → Bool) then
              CfState.check0 ⟨j.val + 1, hj⟩
            else
              CfState.halt ⟨fun _ => false, trivial⟩
          have hlt : cfStateRank d s' < cfStateRank d (CfState.checkS j) := by
            dsimp only [s']
            split_ifs with h1 h2 <;> dsimp [cfStateRank] <;> have hj := j.isLt <;> omega
          obtain ⟨k, hk, hmem⟩ := ih s' (by omega)
          refine ⟨k + 1, by omega, ?_⟩
          rcases hmem with ⟨res, hres, o, ho, hnext⟩
          refine ⟨res, ?_, o, ho, hnext⟩
          rw [cfAfterReply_succ_step (cfSqMachine d α) oracle k (CfState.checkS j) s'
            (cfCorrQuery d (cfEnum d j) (α / 4)) _ rfl rfl]
          exact hres
      | halt h =>
          exact ⟨0, by simp [cfStateRank], CfState.halt h, rfl, h, trivial, rfl⟩

lemma cfHalt_false_fast (d : ℕ) (μ : PMF (cfFamily.X d)) (α : ℝ) (hα : 0 < α)
    (oracle : Audit.A3766.PsQuery (Audit.A3766.PsLabeled cfFamily d) → ℝ)
    (hor : Audit.A3766.psPmfOracle
      (Audit.A3766.psLabelDistribution (F := cfFamily) μ (fun _ => false)) oracle)
    (s : CfState d) :
    ∃ k : ℕ, k ≤ 2 ∧
      s ∈ Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle k Set.univ := by
  have h0 : 1 - 3 * α / 4 ≤ oracle (cfCorrQuery d (fun _ => false) (α / 4)) :=
    cfCorrQuery_self d μ (fun _ => false) α hα oracle hor
  cases s with
  | check0 j =>
      refine ⟨1, by omega, CfState.halt ⟨fun _ => false, trivial⟩, ?_,
        ⟨fun _ => false, trivial⟩, trivial, rfl⟩
      simp only [Audit.A3766.psAfterReply, cfSqMachine, Option.bind, if_pos h0]
  | checkS j =>
      by_cases h1 : 1 - 3 * α / 4 ≤ oracle (cfCorrQuery d (cfEnum d j) (α / 4))
      · refine ⟨1, by omega, CfState.halt ⟨cfEnum d j, trivial⟩, ?_,
          ⟨cfEnum d j, trivial⟩, trivial, rfl⟩
        simp only [Audit.A3766.psAfterReply, cfSqMachine, Option.bind, if_pos h1]
      · by_cases hj : j.val + 1 < Fintype.card (cfFamily.X d → Bool)
        · refine ⟨2, by omega, CfState.halt ⟨fun _ => false, trivial⟩, ?_,
            ⟨fun _ => false, trivial⟩, trivial, rfl⟩
          simp only [Audit.A3766.psAfterReply, cfSqMachine, Option.bind, if_neg h1,
            dif_pos hj, if_pos h0]
        · refine ⟨1, by omega, CfState.halt ⟨fun _ => false, trivial⟩, ?_,
            ⟨fun _ => false, trivial⟩, trivial, rfl⟩
          simp only [Audit.A3766.psAfterReply, cfSqMachine, Option.bind, if_neg h1,
            dif_neg hj]
  | halt h =>
      exact ⟨0, by omega, CfState.halt h, rfl, h, trivial, rfl⟩

def cfSafeState (d : ℕ) (μ : PMF (cfFamily.X d)) (c : cfFamily.X d → Bool)
    (α : ℝ) : CfState d → Prop
  | CfState.halt h => h ∈ Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α
  | CfState.check0 j => j.val ≤ ((cfEnum d).symm c).val
  | CfState.checkS j => j.val ≤ ((cfEnum d).symm c).val

lemma cfSafe_preserved (d : ℕ) (μ : PMF (cfFamily.X d)) (c : cfFamily.X d → Bool)
    (α : ℝ) (hα : 0 < α)
    (oracle : Audit.A3766.PsQuery (Audit.A3766.PsLabeled cfFamily d) → ℝ)
    (hor : Audit.A3766.psPmfOracle
      (Audit.A3766.psLabelDistribution (F := cfFamily) μ c) oracle) :
    ∀ k : ℕ, ∀ s r : CfState d,
      cfSafeState d μ c α s →
      Audit.A3766.psAfterReply (cfSqMachine d α) oracle k s = some r →
      cfSafeState d μ c α r := by
  intro k
  induction k with
  | zero =>
      intro s r hs hres
      simp [Audit.A3766.psAfterReply] at hres
      subst hres
      exact hs
  | succ m ih =>
      intro s r hs hres
      simp only [Audit.A3766.psAfterReply] at hres
      cases hprev : Audit.A3766.psAfterReply (cfSqMachine d α) oracle m s with
      | none =>
          rw [hprev] at hres
          simp at hres
      | some q =>
          rw [hprev] at hres
          have hqsafe : cfSafeState d μ c α q := ih s q hs hprev
          cases q with
          | check0 j =>
              dsimp only [cfSqMachine, Option.bind] at hres
              simp only [Option.some.injEq] at hres
              subst hres
              split_ifs with hans
              · exact cfCorrQuery_good d μ c (fun _ => false) α hα oracle hor hans
              · exact hqsafe
          | checkS j =>
              dsimp only [cfSqMachine, Option.bind] at hres
              simp only [Option.some.injEq] at hres
              subst hres
              split_ifs with hans hj
              · exact cfCorrQuery_good d μ c (cfEnum d j) α hα oracle hor hans
              · have hne : j ≠ (cfEnum d).symm c := by
                  intro heq
                  subst heq
                  have hself := cfCorrQuery_self d μ c α hα oracle hor
                  rw [Equiv.apply_symm_apply] at hans
                  exact hans hself
                have hval_ne : j.val ≠ ((cfEnum d).symm c).val :=
                  fun h => hne (Fin.ext h)
                change j.val + 1 ≤ ((cfEnum d).symm c).val
                dsimp [cfSafeState] at hqsafe
                omega
              · exfalso
                have hlt : j.val ≤ ((cfEnum d).symm c).val := hqsafe
                have hne : j ≠ (cfEnum d).symm c := by
                  intro heq
                  subst heq
                  have hself := cfCorrQuery_self d μ c α hα oracle hor
                  rw [Equiv.apply_symm_apply] at hans
                  exact hans hself
                have hval_ne : j.val ≠ ((cfEnum d).symm c).val :=
                  fun h => hne (Fin.ext h)
                have hbound := ((cfEnum d).symm c).isLt
                omega
          | halt h =>
              simp [cfSqMachine] at hres

lemma cfFamily_sqLearns : Audit.A3766.psSQLearns cfFamily false false := by
  refine ⟨cfSqLearner, 4, by norm_num, 1, ?_⟩
  intro d c _ μ α β hα hα1 hβ hβ1
  set queryPoly : ℝ :=
    4 * (Audit.A3766.psLearnScale d (cfFamily.representationSize d c) 1 α β) ^ 1
  have hlog_pos : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ).2 hβ1)
  have hscale_ge_inv : 1 / α ≤ Audit.A3766.psLearnScale d (cfFamily.representationSize d c) 1 α β := by
    unfold Audit.A3766.psLearnScale
    have h1 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h2 : (0 : ℝ) ≤ (cfFamily.representationSize d c : ℝ) := Nat.cast_nonneg _
    linarith
  have hqp_ge_alpha : 4 / α ≤ queryPoly := by
    dsimp only [queryPoly]
    rw [pow_one]
    have h4 : 4 * (1 / α) = 4 / α := by ring
    linarith
  have hqp_pos : 0 < queryPoly := lt_of_lt_of_le (by positivity) hqp_ge_alpha
  have hqp_ge_size :
      4 * ((cfFamily.representationSize d c : ℝ) + 2) ≤ queryPoly := by
    dsimp only [queryPoly]
    rw [pow_one]
    unfold Audit.A3766.psLearnScale
    have h1 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hinv : (0 : ℝ) < 1 / α := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change IsProbabilityMeasure (Measure.dirac (CfState.check0 ⟨0, cfCard_pos d⟩))
    infer_instance
  · intro r req step hnext
    have htol : req.tolerance = α / 4 ∧ ∀ x, |req.query x| ≤ 1 := by
      cases r with
      | check0 j =>
          dsimp [cfSqLearner, cfSqMachine] at hnext
          cases hnext
          refine ⟨rfl, fun x => ?_⟩
          dsimp [cfCorrQuery]
          split_ifs <;> norm_num
      | checkS j =>
          dsimp [cfSqLearner, cfSqMachine] at hnext
          cases hnext
          refine ⟨rfl, fun x => ?_⟩
          dsimp [cfCorrQuery]
          split_ifs <;> norm_num
      | halt h =>
          simp [cfSqLearner, cfSqMachine] at hnext
    rcases htol with ⟨htol_eq, hqbd⟩
    refine ⟨?_, ?_, hqbd⟩
    · rw [htol_eq, div_le_div_iff₀ hqp_pos (by norm_num : (0 : ℝ) < 4)]
      have hmul := mul_le_mul_of_nonneg_right hqp_ge_alpha hα.le
      have h4 : 4 / α * α = 4 := by field_simp [hα.ne']
      linarith
    · rw [htol_eq]
      linarith
  · intro h; cases h
  · intro h; cases h
  · intro oracle hor
    constructor
    · intro s
      by_cases hc : c = (fun _ => false)
      · subst hc
        obtain ⟨k, hk, hmem⟩ := cfHalt_false_fast d μ α hα oracle hor s
        refine ⟨k, ?_, hmem⟩
        have h2 : (2 : ℝ) ≤ queryPoly := by
          have hs0 : (0 : ℝ) ≤ (cfFamily.representationSize d (fun _ => false) : ℝ) :=
            Nat.cast_nonneg _
          linarith
        exact le_trans (by exact_mod_cast hk) h2
      · obtain ⟨k, hk, hmem⟩ :=
          cfHalt_by_rank d α oracle (2 * Fintype.card (cfFamily.X d → Bool)) s (cfStateRank_le d s)
        refine ⟨k, ?_, hmem⟩
        have hsize : cfFamily.representationSize d c = Fintype.card (cfFamily.X d → Bool) := by
          have hc' : (c : (Fin d → Bool) → Bool) ≠ (fun _ => false) := hc
          have hcard_eq' : Fintype.card ((Fin d → Bool) → Bool) =
              Fintype.card (cfFamily.X d → Bool) := by
            rw [cfCard_eq]
            simp [Fintype.card_bool, Fintype.card_fin]
          change (if (c : (Fin d → Bool) → Bool) = (fun _ => false) then 0
            else Fintype.card ((Fin d → Bool) → Bool)) = _
          rw [if_neg hc', hcard_eq']
        have hk' : (k : ℝ) ≤ 2 * (Fintype.card (cfFamily.X d → Bool) : ℝ) := by
          exact_mod_cast hk.trans (cfStateRank_le d s)
        rw [hsize] at hqp_ge_size
        linarith
    · set s0 : CfState d := CfState.check0 ⟨0, cfCard_pos d⟩
      obtain ⟨k, _, hmem⟩ :=
        cfHalt_by_rank d α oracle (2 * Fintype.card (cfFamily.X d → Bool)) s0 (cfStateRank_le d s0)
      rcases hmem with ⟨res, hres, o, _, hnext⟩
      have hsafe_res : cfSafeState d μ c α res :=
        cfSafe_preserved d μ c α hα oracle hor k s0 res (Nat.zero_le _) hres
      have ho_good : o ∈ Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α := by
        cases res with
        | check0 j => simp [cfSqMachine] at hnext
        | checkS j => simp [cfSqMachine] at hnext
        | halt h =>
            simp [cfSqMachine] at hnext
            subst hnext
            exact hsafe_res
      have hs0_in :
          s0 ∈ Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle k
            (Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α) :=
        ⟨res, hres, o, ho_good, hnext⟩
      have hdirac :
          (Measure.dirac s0)
            (Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle k
              (Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α)) = 1 := by
        rw [Measure.dirac_apply' s0 (by trivial : MeasurableSet _)]
        simp [Set.indicator_of_mem hs0_in]
      have hle_out :
          (1 : ℝ≥0∞) ≤
            Audit.A3766.psSQOut (cfSqMachine d α) oracle
              (Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α) := by
        unfold Audit.A3766.psSQOut
        calc
          (1 : ℝ≥0∞) =
              (Measure.dirac s0)
                (Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle k
                  (Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α)) := hdirac.symm
          _ ≤ ∑' m, (Measure.dirac s0)
                (Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle m
                  (Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α)) :=
              le_tsum (f := fun m => (Measure.dirac s0)
                (Audit.A3766.psStatHaltSet (cfSqMachine d α) oracle m
                  (Audit.A3766.psGoodHypEvent (F := cfFamily) μ c α))) k
      have h1mb : ENNReal.ofReal (1 - β) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact h1mb.trans hle_out

/-! Part 2: Refuting psLocalLearns cfFamily false false false. -/

lemma cfTsum_finset_sum {ι α : Type*} (S : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ a ∈ S, ∑' w : α, f a w) = ∑' w : α, ∑ a ∈ S, f a w := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ih, ENNReal.tsum_add]

lemma cfLrEvent_ratio {D W O : Type} {n : ℕ} :
    ∀ (t : ℕ) (ε : ℝ), 0 ≤ ε →
      ∀ (budget : Fin n → ℝ), (∀ i, budget i ≤ ε) →
      ∀ (tree : Audit.A3766.PsLrTree D W O n),
        Audit.A3766.psLocalBudget t budget tree →
        ∀ (z z' : Fin n → D) (E : Set O),
          Audit.A3766.psLrEventFixed z E tree ≤
            ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
              Audit.A3766.psLrEventFixed z' E tree := by
  intro t
  induction t with
  | zero =>
      intro ε _ budget _ tree hbud z z' E
      cases tree with
      | done out =>
          simp [Audit.A3766.psLrEventFixed]
      | ask req next =>
          exact False.elim hbud
  | succ m ih =>
      intro ε hε budget hbud_le tree hbud z z' E
      cases tree with
      | done out =>
          simp only [Audit.A3766.psLrEventFixed]
          have hexp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * ε)) := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
          split_ifs
          · simpa using hexp
          · simp
      | ask req next =>
          rcases hbud with ⟨⟨hreq_nonneg, hreq_dp⟩, hreq_le, hnext_bud⟩
          have hreq_le_eps : req.ε ≤ ε := hreq_le.trans (hbud_le req.i)
          have hupd_le : ∀ i, Function.update budget req.i (budget req.i - req.ε) i ≤ ε := by
            intro i
            by_cases hi : i = req.i
            · subst hi
              simp only [Function.update_self]
              linarith [hbud_le req.i, hreq_nonneg]
            · simp only [Function.update_of_ne hi]
              exact hbud_le i
          simp only [Audit.A3766.psLrEventFixed]
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum (fun w => ?_)
          have hstep1 :
              req.law (z req.i) w ≤
                ENNReal.ofReal (Real.exp ε) * req.law (z' req.i) w := by
            refine (hreq_dp (z req.i) (z' req.i) w).trans ?_
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hreq_le_eps)) le_rfl
          have hstep2 := ih ε hε _ hupd_le (next w) (hnext_bud w) z z' E
          have hexp_mul :
              ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ((m : ℝ) * ε)) =
                ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * ε)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            push_cast
            ring
          calc
            req.law (z req.i) w * Audit.A3766.psLrEventFixed z E (next w)
                ≤ (ENNReal.ofReal (Real.exp ε) * req.law (z' req.i) w) *
                    (ENNReal.ofReal (Real.exp ((m : ℝ) * ε)) *
                      Audit.A3766.psLrEventFixed z' E (next w)) :=
                  mul_le_mul' hstep1 hstep2
            _ = (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp ((m : ℝ) * ε))) *
                  (req.law (z' req.i) w * Audit.A3766.psLrEventFixed z' E (next w)) := by
                  ring
            _ = ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * ε)) *
                  (req.law (z' req.i) w * Audit.A3766.psLrEventFixed z' E (next w)) := by
                  rw [hexp_mul]

lemma cfLrEvent_sum_disjoint_le_one {D W O ι : Type} {n : ℕ}
    (S : Finset ι) (G : ι → Set O)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (G a) (G b))
    (z : Fin n → D) (tree : Audit.A3766.PsLrTree D W O n) :
    (∑ a ∈ S, Audit.A3766.psLrEventFixed z (G a) tree) ≤ 1 := by
  induction tree with
  | done out =>
      simp only [Audit.A3766.psLrEventFixed]
      by_cases hex : ∃ a ∈ S, out ∈ G a
      · rcases hex with ⟨a, haS, hout⟩
        rw [Finset.sum_eq_single a]
        · simp [hout]
        · intro b hbS hba
          have hnot : out ∉ G b := fun hb =>
            Set.disjoint_left.1 (hdisj a haS b hbS hba.symm) hout hb
          simp [hnot]
        · intro hna
          exact False.elim (hna haS)
      · have hzero : (∑ a ∈ S, if out ∈ G a then (1 : ℝ≥0∞) else 0) = 0 :=
          Finset.sum_eq_zero fun a ha => by
            have hnot : out ∉ G a := fun hout => hex ⟨a, ha, hout⟩
            simp [hnot]
        rw [hzero]
        exact zero_le_one
  | ask req next ih =>
      simp only [Audit.A3766.psLrEventFixed]
      rw [cfTsum_finset_sum]
      calc
        (∑' w : W, ∑ a ∈ S, req.law (z req.i) w * Audit.A3766.psLrEventFixed z (G a) (next w))
            = ∑' w : W, req.law (z req.i) w *
                (∑ a ∈ S, Audit.A3766.psLrEventFixed z (G a) (next w)) := by
              congr 1; funext w; rw [Finset.mul_sum]
        _ ≤ ∑' w : W, req.law (z req.i) w * 1 :=
              tsum_le_tsum fun w => mul_le_mul' le_rfl (ih w)
        _ = 1 := by
              simp only [mul_one]
              exact (req.law (z req.i)).tsum_coe

lemma cfLintegral_add_superadd {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g : α → ℝ≥0∞) :
    (∫⁻ a, f a ∂μ) + (∫⁻ a, g a ∂μ) ≤ ∫⁻ a, (f a + g a) ∂μ := by
  have hf : (∫⁻ a, f a ∂μ) =
      ⨆ s : {s : SimpleFunc α ℝ≥0∞ // ⇑s ≤ f}, s.1.lintegral μ := by
    rw [lintegral, iSup_subtype']
  have hg : (∫⁻ a, g a ∂μ) =
      ⨆ s : {s : SimpleFunc α ℝ≥0∞ // ⇑s ≤ g}, s.1.lintegral μ := by
    rw [lintegral, iSup_subtype']
  have : Nonempty {s : SimpleFunc α ℝ≥0∞ // ⇑s ≤ f} := ⟨⟨0, fun _ => bot_le⟩⟩
  have : Nonempty {s : SimpleFunc α ℝ≥0∞ // ⇑s ≤ g} := ⟨⟨0, fun _ => bot_le⟩⟩
  rw [hf, hg, ENNReal.iSup_add]
  refine iSup_le fun s₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun s₂ => ?_
  rw [← SimpleFunc.lintegral_eq_lintegral, ← SimpleFunc.lintegral_eq_lintegral,
      ← lintegral_add_left s₁.1.measurable]
  exact lintegral_mono fun a => add_le_add (s₁.2 a) (s₂.2 a)

lemma cfLintegral_finset_sum_superadd {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ S, ∫⁻ a, f i a ∂μ) ≤ ∫⁻ a, (∑ i ∈ S, f i a) ∂μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hadd := cfLintegral_add_superadd μ (f a) (fun x => ∑ i ∈ S, f i x)
      refine (add_le_add le_rfl ih).trans (hadd.trans ?_)
      refine lintegral_mono fun x => ?_
      rw [Finset.sum_insert ha]

lemma cfProdPMF_sum {D : Type} [Fintype D] (n : ℕ) (μ : PMF D) :
    (∑ z : Fin n → D, ∏ i : Fin n, μ (z i)) = 1 := by
  rw [← Fintype.prod_sum]
  have h1 : (∑ x : D, μ x) = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  simp [h1]

lemma cfLocalEvent_ratio {D W O Seed : Type} [Fintype D] [MeasurableSpace Seed] {n : ℕ}
    (t : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (A : Audit.A3766.PsLocalProcess D W O Seed n)
    (hbud : ∀ s, Audit.A3766.psLocalBudget t (fun _ => ε) (A.start s))
    (μ μ' : PMF D) (E : Set O) :
    Audit.A3766.psLocalEvent μ A E ≤
      ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) * Audit.A3766.psLocalEvent μ' A E := by
  unfold Audit.A3766.psLocalEvent
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun s => ?_
  rw [tsum_fintype, tsum_fintype, Finset.mul_sum]
  have hpoint : ∀ z z' : Fin n → D,
      Audit.A3766.psLrEventFixed z E (A.start s) ≤
        ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
          Audit.A3766.psLrEventFixed z' E (A.start s) :=
    fun z z' => cfLrEvent_ratio t ε hε (fun _ => ε) (fun _ => le_rfl) (A.start s) (hbud s) z z' E
  have hfixed : ∀ z' : Fin n → D,
      (∑ z : Fin n → D, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z E (A.start s)) ≤
        ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
          Audit.A3766.psLrEventFixed z' E (A.start s) := by
    intro z'
    calc
      (∑ z : Fin n → D, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z E (A.start s))
          ≤ ∑ z : Fin n → D, (∏ i, μ (z i)) *
              (ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
                Audit.A3766.psLrEventFixed z' E (A.start s)) :=
            Finset.sum_le_sum fun z _ => mul_le_mul' le_rfl (hpoint z z')
      _ = (∑ z : Fin n → D, ∏ i, μ (z i)) *
            (ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
              Audit.A3766.psLrEventFixed z' E (A.start s)) := by
            rw [Finset.sum_mul]
      _ = ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
            Audit.A3766.psLrEventFixed z' E (A.start s) := by
            rw [cfProdPMF_sum n μ, one_mul]
  calc
    (∑ z : Fin n → D, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z E (A.start s))
        = (∑ z' : Fin n → D, ∏ i, μ' (z' i)) *
            (∑ z : Fin n → D, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z E (A.start s)) := by
          rw [cfProdPMF_sum n μ', one_mul]
    _ = ∑ z' : Fin n → D, (∏ i, μ' (z' i)) *
          (∑ z : Fin n → D, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z E (A.start s)) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ z' : Fin n → D, (∏ i, μ' (z' i)) *
          (ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
            Audit.A3766.psLrEventFixed z' E (A.start s)) :=
          Finset.sum_le_sum fun z' _ => mul_le_mul' le_rfl (hfixed z')
    _ = ∑ z' : Fin n → D,
          ENNReal.ofReal (Real.exp ((t : ℝ) * ε)) *
            ((∏ i, μ' (z' i)) * Audit.A3766.psLrEventFixed z' E (A.start s)) := by
          refine Finset.sum_congr rfl fun z' _ => ?_
          ring

lemma cfLocalEvent_sum_disjoint_le_one {D W O Seed ι : Type} [Fintype D]
    [MeasurableSpace Seed] {n : ℕ}
    (A : Audit.A3766.PsLocalProcess D W O Seed n) [IsProbabilityMeasure A.seedLaw]
    (μ : PMF D) (S : Finset ι) (G : ι → Set O)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (G a) (G b)) :
    (∑ a ∈ S, Audit.A3766.psLocalEvent μ A (G a)) ≤ 1 := by
  unfold Audit.A3766.psLocalEvent
  refine (cfLintegral_finset_sum_superadd A.seedLaw S _).trans ?_
  have hpt : ∀ s : Seed,
      (∑ a ∈ S, ∑' z : Fin n → D, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z (G a) (A.start s)) ≤
        1 := by
    intro s
    simp_rw [tsum_fintype]
    rw [Finset.sum_comm]
    calc
      (∑ z : Fin n → D, ∑ a ∈ S, (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z (G a) (A.start s))
          = ∑ z : Fin n → D, (∏ i, μ (z i)) *
              (∑ a ∈ S, Audit.A3766.psLrEventFixed z (G a) (A.start s)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
      _ ≤ ∑ z : Fin n → D, (∏ i, μ (z i)) * 1 :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul' le_rfl (cfLrEvent_sum_disjoint_le_one S G hdisj z (A.start s))
      _ = 1 := by
            simp only [mul_one]
            exact cfProdPMF_sum n μ
  calc
    (∫⁻ s, (∑ a ∈ S, ∑' z : Fin n → D,
        (∏ i, μ (z i)) * Audit.A3766.psLrEventFixed z (G a) (A.start s)) ∂A.seedLaw)
        ≤ ∫⁻ _s, (1 : ℝ≥0∞) ∂A.seedLaw := lintegral_mono hpt
    _ = 1 := by simp

/-! Part 3: Gilbert-Varshamov packing on Boolean functions over any Fintype alpha. -/

def cfHamming {α : Type*} [Fintype α] (f g : α → Bool) : ℕ :=
  (Finset.univ.filter fun x => f x ≠ g x).card

lemma cfHamming_comm {α : Type*} [Fintype α] (f g : α → Bool) :
    cfHamming f g = cfHamming g f := by
  unfold cfHamming
  congr 1
  ext x
  simp [ne_comm]

lemma cfHamming_triangle {α : Type*} [Fintype α] (f g h : α → Bool) :
    cfHamming f h ≤ cfHamming f g + cfHamming g h := by
  unfold cfHamming
  have hsub : (Finset.univ.filter fun x => f x ≠ h x) ⊆
      (Finset.univ.filter fun x => f x ≠ g x) ∪ (Finset.univ.filter fun x => g x ≠ h x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_cases hfg : f x = g x
    · exact Or.inr (by rw [← hfg]; exact hx)
    · exact Or.inl hfg
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma cfBall_card_eq {α : Type*} [Fintype α] (f : α → Bool) (r : ℕ) :
    (Finset.univ.filter fun g : α → Bool => cfHamming f g ≤ r).card =
      (Finset.univ.filter fun g : α → Bool => cfHamming (fun _ => false) g ≤ r).card := by
  let e : (α → Bool) ≃ (α → Bool) :=
    { toFun := fun g x => Bool.xor (f x) (g x)
      invFun := fun g x => Bool.xor (f x) (g x)
      left_inv := fun g => by funext x; dsimp only; cases f x <;> cases g x <;> rfl
      right_inv := fun g => by funext x; dsimp only; cases f x <;> cases g x <;> rfl }
  refine Finset.card_bij (fun g _ => e g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have hEq : cfHamming (fun _ => false) (e g) = cfHamming f g := by
      unfold cfHamming
      congr 1
      ext x
      cases hfx : f x <;> cases hgx : g x <;> simp [e, hfx, hgx]
    rwa [hEq]
  · intro g₁ _ g₂ _ h
    exact e.injective h
  · intro g hg
    refine ⟨e g, ?_, e.left_inv g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    have hEq : cfHamming f (e g) = cfHamming (fun _ => false) g := by
      unfold cfHamming
      congr 1
      ext x
      cases hfx : f x <;> cases hgx : g x <;> simp [e, hfx, hgx]
    rwa [hEq]

lemma cfBall_volume_fourth {α : Type*} [Fintype α] :
    ((Finset.univ.filter fun g : α → Bool =>
        4 * cfHamming (fun _ => false) g ≤ Fintype.card α).card : ℝ) ^ 4 ≤
      (10 : ℝ) ^ Fintype.card α := by
  set N := Fintype.card α
  set B : Finset (α → Bool) :=
    Finset.univ.filter fun g : α → Bool => 4 * cfHamming (fun _ => false) g ≤ N
  have hwt_prod : ∀ g : α → Bool,
      (∏ x : α, if g x then (1 / 3 : ℝ) else 1) = (1 / 3 : ℝ) ^ cfHamming (fun _ => false) g := by
    intro g
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    unfold cfHamming
    congr 1
    ext x
    cases g x <;> simp
  have hsum_all : (∑ g : α → Bool, (1 / 3 : ℝ) ^ cfHamming (fun _ => false) g) =
      (4 / 3 : ℝ) ^ N := by
    calc
      (∑ g : α → Bool, (1 / 3 : ℝ) ^ cfHamming (fun _ => false) g)
          = ∑ g : α → Bool, ∏ x : α, (if g x then (1 / 3 : ℝ) else 1) := by
            refine Finset.sum_congr rfl fun g _ => (hwt_prod g).symm
      _ = ∏ x : α, ∑ b : Bool, (if b then (1 / 3 : ℝ) else 1) := by
            rw [Fintype.prod_sum]
      _ = ∏ _x : α, (4 / 3 : ℝ) := by
            refine Finset.prod_congr rfl fun _ _ => ?_
            rw [Fintype.sum_bool]
            norm_num
      _ = (4 / 3 : ℝ) ^ N := by
            rw [Finset.prod_const, Finset.card_univ]
  have hsum_B : (∑ g ∈ B, (1 / 3 : ℝ) ^ cfHamming (fun _ => false) g) ≤ (4 / 3 : ℝ) ^ N := by
    rw [← hsum_all]
    exact Finset.sum_le_univ_sum_of_nonneg fun g => by positivity
  have hquad :
      ((1 / 3 : ℝ) ^ N) * (B.card : ℝ) ^ 4 ≤
        (∑ g ∈ B, (1 / 3 : ℝ) ^ cfHamming (fun _ => false) g) ^ 4 := by
    have hlhs :
        ((1 / 3 : ℝ) ^ N) * (B.card : ℝ) ^ 4 =
          ∑ g₁ ∈ B, ∑ g₂ ∈ B, ∑ g₃ ∈ B, ∑ g₄ ∈ B, (1 / 3 : ℝ) ^ N := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    have hrhs :
        (∑ g ∈ B, (1 / 3 : ℝ) ^ cfHamming (fun _ => false) g) ^ 4 =
          ∑ g₁ ∈ B, ∑ g₂ ∈ B, ∑ g₃ ∈ B, ∑ g₄ ∈ B,
            (1 / 3 : ℝ) ^ (cfHamming (fun _ => false) g₁ + cfHamming (fun _ => false) g₂ +
              cfHamming (fun _ => false) g₃ + cfHamming (fun _ => false) g₄) := by
      simp only [pow_succ, pow_zero, one_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ =>
        Finset.sum_congr rfl fun g₃ _ => Finset.sum_congr rfl fun g₄ _ => ?_
      simp only [pow_add]
      ring
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun g₂ hg₂ =>
      Finset.sum_le_sum fun g₃ hg₃ => Finset.sum_le_sum fun g₄ hg₄ => ?_
    have h1 : 4 * cfHamming (fun _ => false) g₁ ≤ N := (Finset.mem_filter.1 hg₁).2
    have h2 : 4 * cfHamming (fun _ => false) g₂ ≤ N := (Finset.mem_filter.1 hg₂).2
    have h3 : 4 * cfHamming (fun _ => false) g₃ ≤ N := (Finset.mem_filter.1 hg₃).2
    have h4 : 4 * cfHamming (fun _ => false) g₄ ≤ N := (Finset.mem_filter.1 hg₄).2
    have hsum_le : cfHamming (fun _ => false) g₁ + cfHamming (fun _ => false) g₂ +
        cfHamming (fun _ => false) g₃ + cfHamming (fun _ => false) g₄ ≤ N := by omega
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum_le
  have hstep := hquad.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_B 4)
  have hmul3 := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ N)
  have hleft : (3 : ℝ) ^ N * ((1 / 3 : ℝ) ^ N * (B.card : ℝ) ^ 4) = (B.card : ℝ) ^ 4 := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hright : (3 : ℝ) ^ N * ((4 / 3 : ℝ) ^ N) ^ 4 ≤ (10 : ℝ) ^ N := by
    have heq : (3 : ℝ) ^ N * ((4 / 3 : ℝ) ^ N) ^ 4 = (256 / 27 : ℝ) ^ N := by
      rw [← pow_mul, mul_comm N 4, pow_mul, ← mul_pow]
      congr 1
      norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) N
  linarith

lemma cfPacking_exists_type (α : Type*) [Fintype α] :
    ∃ S : Finset (α → Bool),
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g → Fintype.card α < 4 * cfHamming f g) ∧
      (8 / 5 : ℝ) ^ Fintype.card α ≤ (S.card : ℝ) ^ 4 := by
  set N := Fintype.card α
  let good : Finset (Finset (α → Bool)) :=
    (Finset.univ : Finset (α → Bool)).powerset.filter fun S =>
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g → N < 4 * cfHamming f g
  have hne : good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩⟩
    intro f hf
    exact False.elim (Finset.notMem_empty f hf)
  obtain ⟨S, hSgood, hSmax⟩ := Finset.exists_max_image good Finset.card hne
  have hSsep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → N < 4 * cfHamming f g := (Finset.mem_filter.1 hSgood).2
  have hcover : (Finset.univ : Finset (α → Bool)) ⊆
      S.biUnion fun f => Finset.univ.filter fun g => cfHamming f g ≤ N / 4 := by
    intro g _
    by_contra hnot
    have hgnot : g ∉ S := by
      intro hgS
      apply hnot
      refine Finset.mem_biUnion.2 ⟨g, hgS, ?_⟩
      simp [cfHamming]
    have hsep_g : ∀ f ∈ S, N < 4 * cfHamming f g := by
      intro f hfS
      by_contra hle
      apply hnot
      refine Finset.mem_biUnion.2 ⟨f, hfS, Finset.mem_filter.2 ⟨Finset.mem_univ g, ?_⟩⟩
      omega
    have hgood' : insert g S ∈ good := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with rfl | hxS <;>
        rcases Finset.mem_insert.1 hy with rfl | hyS
      · exact False.elim (hxy rfl)
      · rw [cfHamming_comm]; exact hsep_g y hyS
      · exact hsep_g x hxS
      · exact hSsep x hxS y hyS hxy
    have hle_card := hSmax (insert g S) hgood'
    rw [Finset.card_insert_of_notMem hgnot] at hle_card
    omega
  set B0 := Finset.univ.filter fun g : α → Bool => 4 * cfHamming (fun _ => false) g ≤ N
  have hB0_eq : ∀ f : α → Bool,
      (Finset.univ.filter fun g => cfHamming f g ≤ N / 4).card = B0.card := by
    intro f
    have h1 := cfBall_card_eq f (N / 4)
    have h2 : (Finset.univ.filter fun g : α → Bool => cfHamming (fun _ => false) g ≤ N / 4) = B0 := by
      ext g
      simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact h1.trans (congrArg Finset.card h2)
  have hcard_le : 2 ^ N ≤ S.card * B0.card := by
    have htot : Fintype.card (α → Bool) = 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool]
    calc
      2 ^ N = (Finset.univ : Finset (α → Bool)).card := htot.symm
      _ ≤ (S.biUnion fun f => Finset.univ.filter fun g => cfHamming f g ≤ N / 4).card :=
            Finset.card_le_card hcover
      _ ≤ ∑ f ∈ S, (Finset.univ.filter fun g => cfHamming f g ≤ N / 4).card :=
            Finset.card_biUnion_le
      _ = ∑ _f ∈ S, B0.card := Finset.sum_congr rfl fun f _ => hB0_eq f
      _ = S.card * B0.card := by simp
  have hreal : ((2 : ℝ) ^ N) ^ 4 ≤ (S.card : ℝ) ^ 4 * (B0.card : ℝ) ^ 4 := by
    have hcast : (2 : ℝ) ^ N ≤ (S.card : ℝ) * (B0.card : ℝ) := by exact_mod_cast hcard_le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcast 4
  have hvol : (B0.card : ℝ) ^ 4 ≤ (10 : ℝ) ^ N := cfBall_volume_fourth
  have h16 : (16 : ℝ) ^ N ≤ (S.card : ℝ) ^ 4 * (10 : ℝ) ^ N := by
    have hpow16 : ((2 : ℝ) ^ N) ^ 4 = (16 : ℝ) ^ N := by
      rw [← pow_mul, mul_comm N 4, pow_mul]
      norm_num
    rw [← hpow16]
    exact hreal.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
  refine ⟨S, hSsep, ?_⟩
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
  rw [show (8 / 5 : ℝ) ^ N = (16 : ℝ) ^ N / (10 : ℝ) ^ N by rw [← div_pow]; norm_num]
  exact (div_le_iff₀ h10pos).2 h16

lemma cfPacking_exists (d : ℕ) :
    ∃ S : Finset (cfFamily.X d → Bool),
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g → 2 ^ d < 4 * cfHamming f g) ∧
      (8 / 5 : ℝ) ^ (2 ^ d) ≤ (S.card : ℝ) ^ 4 := by
  obtain ⟨S, hsep, hpack⟩ := cfPacking_exists_type (cfFamily.X d)
  rw [cfCard_X] at hsep hpack
  exact ⟨S, hsep, hpack⟩

noncomputable def cfUniformPMF (d : ℕ) : PMF (cfFamily.X d) := by
  refine ⟨fun _ => ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹, ?_⟩
  have hsum : (∑ _x : cfFamily.X d, ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, cfCard_X, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _)
  rw [← hsum]
  exact hasSum_fintype _

lemma cfGood_disjoint (d : ℕ) (f g : cfFamily.X d → Bool)
    (hsep : 2 ^ d < 4 * cfHamming f g) :
    Disjoint (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) f (1 / 8))
      (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) g (1 / 8)) := by
  rw [Set.disjoint_left]
  intro h hf hg
  have herr : ∀ c : cfFamily.X d → Bool,
      (∑' x : cfFamily.X d, if h.val x ≠ c x then cfUniformPMF d x else 0) =
        ENNReal.ofReal ((cfHamming h.val c : ℝ) / (2 ^ d : ℝ)) := by
    intro c
    rw [tsum_fintype]
    have hterm : ∀ x : cfFamily.X d,
        (if h.val x ≠ c x then cfUniformPMF d x else 0) =
          if h.val x ≠ c x then ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun _ => rfl
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change ((cfHamming h.val c : ℝ≥0∞) * ((2 ^ d : ℕ) : ℝ≥0∞)⁻¹) = _
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simp
  change (∑' x : cfFamily.X d, if h.val x ≠ f x then cfUniformPMF d x else 0) ≤
      ENNReal.ofReal (1 / 8) at hf
  change (∑' x : cfFamily.X d, if h.val x ≠ g x then cfUniformPMF d x else 0) ≤
      ENNReal.ofReal (1 / 8) at hg
  rw [herr f] at hf
  rw [herr g] at hg
  have hf' : (cfHamming h.val f : ℝ) / (2 ^ d : ℝ) ≤ 1 / 8 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hf
  have hg' : (cfHamming h.val g : ℝ) / (2 ^ d : ℝ) ≤ 1 / 8 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hg
  have h2pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  have hf'' : (cfHamming h.val f : ℝ) ≤ (2 ^ d : ℝ) / 8 := by
    rwa [div_le_iff₀ h2pos, show (1 / 8 : ℝ) * (2 ^ d : ℝ) = (2 ^ d : ℝ) / 8 by ring] at hf'
  have hg'' : (cfHamming h.val g : ℝ) ≤ (2 ^ d : ℝ) / 8 := by
    rwa [div_le_iff₀ h2pos, show (1 / 8 : ℝ) * (2 ^ d : ℝ) = (2 ^ d : ℝ) / 8 by ring] at hg'
  have htri : (cfHamming f g : ℝ) ≤ (cfHamming h.val f : ℝ) + (cfHamming h.val g : ℝ) := by
    rw [cfHamming_comm h.val f]
    exact_mod_cast cfHamming_triangle f h.val g
  have hsep' : (2 ^ d : ℝ) < 4 * (cfHamming f g : ℝ) := by exact_mod_cast hsep
  linarith

lemma cfExp_beats_poly (A : ℝ) (p : ℕ) :
    ∃ d : ℕ, A + A * ((d : ℝ) + 14) ^ p < (2 : ℝ) ^ d * Real.log (8 / 5) := by
  have hlog : (1 / 4 : ℝ) < Real.log (8 / 5) := by
    have h1 : Real.exp (1 / 4) < (8 / 5 : ℝ) := by
      have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow4 : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      by_contra hnot
      have hle : (8 / 5 : ℝ) ≤ Real.exp (1 / 4) := le_of_not_gt hnot
      have h4 : (8 / 5 : ℝ) ^ 4 ≤ (Real.exp (1 / 4)) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hle 4
      rw [hpow4] at h4
      norm_num at h4
      linarith
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have h2_ge_exp : ∀ d : ℕ, Real.exp ((d : ℝ) / 2) ≤ (2 : ℝ) ^ d := by
    intro d
    have hbase : Real.exp (1 / 2) ≤ 2 := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    calc
      Real.exp ((d : ℝ) / 2) = Real.exp ((d : ℕ) * (1 / 2 : ℝ)) := by congr 1; ring
      _ = (Real.exp (1 / 2)) ^ d := Real.exp_nat_mul (1 / 2) d
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le hbase d
  have hexp_ge_pow : ∀ (x : ℝ), 0 ≤ x →
      x ^ (p + 1) / ((p + 1).factorial : ℝ) ≤ Real.exp x := by
    intro x hx
    have hsum := Real.sum_le_exp_of_nonneg hx (p + 2)
    have hmem : p + 1 ∈ Finset.range (p + 2) := Finset.mem_range.2 (by omega)
    have hsingle : x ^ (p + 1) / ((p + 1).factorial : ℝ) ≤
        ∑ i ∈ Finset.range (p + 2), x ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
    exact hsingle.trans hsum
  set B : ℝ := max A 0 + 1
  have hB : 0 < B := by positivity
  set K : ℝ := 4 * (2 * B) * (2 : ℝ) ^ (2 * p + 1) * ((p + 1).factorial : ℝ)
  obtain ⟨d0, hd0⟩ := exists_nat_gt K
  let d : ℕ := max 14 d0
  refine ⟨d, ?_⟩
  have hd14 : (14 : ℝ) ≤ d := by exact_mod_cast le_max_left 14 d0
  have hdK : K < (d : ℝ) := lt_of_lt_of_le hd0 (by exact_mod_cast le_max_right 14 d0)
  have hdpos : (0 : ℝ) < d := by linarith
  have hpow_le : ((d : ℝ) + 14) ^ p ≤ (2 : ℝ) ^ p * (d : ℝ) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) p
  have hlhs_le : A + A * ((d : ℝ) + 14) ^ p ≤ 2 * B * (2 : ℝ) ^ p * (d : ℝ) ^ p := by
    have hA_le : A ≤ B := le_trans (le_max_left A 0) (by linarith)
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ p * (d : ℝ) ^ p := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (d : ℝ) ^ p := one_le_pow₀ (by linarith)
      nlinarith
    have h1 : A ≤ B * ((2 : ℝ) ^ p * (d : ℝ) ^ p) := by nlinarith
    have h2 : A * ((d : ℝ) + 14) ^ p ≤ B * ((2 : ℝ) ^ p * (d : ℝ) ^ p) := by
      calc
        A * ((d : ℝ) + 14) ^ p ≤ B * ((d : ℝ) + 14) ^ p :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
        _ ≤ B * ((2 : ℝ) ^ p * (d : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left hpow_le hB.le
    linarith
  have hrhs_ge :
      ((d : ℝ) / 2) ^ (p + 1) / ((p + 1).factorial : ℝ) * (1 / 4) <
        (2 : ℝ) ^ d * Real.log (8 / 5) := by
    have hterm_pos : 0 < ((d : ℝ) / 2) ^ (p + 1) / ((p + 1).factorial : ℝ) := by positivity
    have hpow_ge : ((d : ℝ) / 2) ^ (p + 1) / ((p + 1).factorial : ℝ) ≤ (2 : ℝ) ^ d :=
      (hexp_ge_pow ((d : ℝ) / 2) (by positivity)).trans (h2_ge_exp d)
    have hstep1 := mul_lt_mul_of_pos_left hlog hterm_pos
    have hstep2 := mul_le_mul_of_nonneg_right hpow_ge (by linarith : (0 : ℝ) ≤ Real.log (8 / 5))
    exact lt_of_lt_of_le hstep1 hstep2
  have hcomp :
      2 * B * (2 : ℝ) ^ p * (d : ℝ) ^ p <
        ((d : ℝ) / 2) ^ (p + 1) / ((p + 1).factorial : ℝ) * (1 / 4) := by
    have hfac : (0 : ℝ) < ((p + 1).factorial : ℝ) := by positivity
    have h2p1 : (0 : ℝ) < (2 : ℝ) ^ (p + 1) := by positivity
    have hsimp :
        ((d : ℝ) / 2) ^ (p + 1) / ((p + 1).factorial : ℝ) * (1 / 4) =
          (d : ℝ) ^ p * (d : ℝ) / (4 * (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ)) := by
      rw [div_pow, pow_succ]
      ring
    rw [hsimp, lt_div_iff₀ (by positivity)]
    have hmulK :
        2 * B * (2 : ℝ) ^ p * (4 * (2 : ℝ) ^ (p + 1) * ((p + 1).factorial : ℝ)) = K := by
      dsimp only [K]
      rw [show 2 * p + 1 = p + (p + 1) by omega, pow_add]
      ring
    have hdp : 0 < (d : ℝ) ^ p := by positivity
    have hlt := mul_lt_mul_of_pos_left hdK hdp
    nlinarith [hmulK, hlt]
  linarith

lemma cfFamily_not_localLearns : ¬ Audit.A3766.psLocalLearns cfFamily false false false := by
  rintro ⟨A, C, hC, p, hA⟩
  have hbound_all : ∀ d : ℕ,
      (8 / 5 : ℝ) ^ (2 ^ d) ≤
        (2 * Real.exp (C * ((d : ℝ) + 14) ^ p)) ^ 4 := by
    intro d
    let _ : MeasurableSpace (A.seed d) := A.seedSpace d
    have h0 := hA d (fun _ => false) trivial (cfUniformPMF d) 1 (1 / 8) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rcases h0 with ⟨_, _, hcalls_le, hprob, hbud, _, _, _, _⟩
    have : IsProbabilityMeasure (A.raw d 1 (1 / 8) (1 / 4)).seedLaw := hprob
    have hlog4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
      have h4 : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
      rw [h4]
      have hlt : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1 2
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq ⊢
        exact hsq
      have hlog := Real.log_le_log (by norm_num) hlt
      rwa [Real.log_exp] at hlog
    have hscale_le :
        Audit.A3766.psLearnScale d (cfFamily.representationSize d (fun _ => false)) 1 (1 / 8) (1 / 4) ≤
          (d : ℝ) + 14 := by
      unfold Audit.A3766.psLearnScale
      have hs0 : cfFamily.representationSize d (fun _ => false) = 0 := by simp [cfFamily]
      rw [hs0]
      norm_num
      linarith
    have hT_le :
        ((A.numCalls d 1 (1 / 8) (1 / 4) : ℕ) : ℝ) ≤ C * ((d : ℝ) + 14) ^ p := by
      refine hcalls_le.trans ?_
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hscale_le p) hC.le
      unfold Audit.A3766.psLearnScale
      have hlog_nonneg : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) :=
        Real.log_nonneg (by norm_num)
      have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hrn : (0 : ℝ) ≤ cfFamily.representationSize d (fun _ => false) := Nat.cast_nonneg _
      linarith
    obtain ⟨S, hSsep, hSpack⟩ := cfPacking_exists d
    set prog := A.raw d 1 (1 / 8) (1 / 4)
    set T := A.numCalls d 1 (1 / 8) (1 / 4)
    set μ0 := Audit.A3766.psLabelDistribution (F := cfFamily) (cfUniformPMF d) (fun _ => false)
    have hsum_le_one :
        (∑ c ∈ S, Audit.A3766.psLocalEvent μ0 prog
          (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) c (1 / 8))) ≤ 1 := by
      refine cfLocalEvent_sum_disjoint_le_one prog μ0 S _ ?_
      intro f hf g hg hfg
      exact cfGood_disjoint d f g (hSsep f hf g hg hfg)
    have hterm_ge : ∀ c ∈ S,
        ENNReal.ofReal (3 / 4) ≤
          ENNReal.ofReal (Real.exp ((T : ℝ) * 1)) *
            Audit.A3766.psLocalEvent μ0 prog
              (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) c (1 / 8)) := by
      intro c _
      have hc := hA d c trivial (cfUniformPMF d) 1 (1 / 8) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hgood : ENNReal.ofReal (3 / 4) ≤
          Audit.A3766.psLocalEvent
            (Audit.A3766.psLabelDistribution (F := cfFamily) (cfUniformPMF d) c)
            prog
            (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) c (1 / 8)) := by
        have hraw := hc.2.2.2.2.2.1
        rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at hraw
        exact hraw
      exact hgood.trans (cfLocalEvent_ratio T 1 (by norm_num) prog hbud _ μ0 _)
    have hcard_enn :
        (S.card : ℝ≥0∞) * ENNReal.ofReal (3 / 4) ≤ ENNReal.ofReal (Real.exp (T : ℝ)) := by
      calc
        (S.card : ℝ≥0∞) * ENNReal.ofReal (3 / 4)
            = ∑ _c ∈ S, ENNReal.ofReal (3 / 4) := by simp
        _ ≤ ∑ c ∈ S, ENNReal.ofReal (Real.exp ((T : ℝ) * 1)) *
              Audit.A3766.psLocalEvent μ0 prog
                (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) c (1 / 8)) :=
              Finset.sum_le_sum hterm_ge
        _ = ENNReal.ofReal (Real.exp (T : ℝ)) *
              ∑ c ∈ S, Audit.A3766.psLocalEvent μ0 prog
                (Audit.A3766.psGoodHypEvent (F := cfFamily) (cfUniformPMF d) c (1 / 8)) := by
              rw [← Finset.mul_sum, mul_one]
        _ ≤ ENNReal.ofReal (Real.exp (T : ℝ)) * 1 := mul_le_mul' le_rfl hsum_le_one
        _ = ENNReal.ofReal (Real.exp (T : ℝ)) := mul_one _
    have hcard_real : (S.card : ℝ) * (3 / 4) ≤ Real.exp (T : ℝ) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcard_enn
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hcard_enn
    have hS_le : (S.card : ℝ) ≤ 2 * Real.exp (C * ((d : ℝ) + 14) ^ p) := by
      have hexp_le : Real.exp (T : ℝ) ≤ Real.exp (C * ((d : ℝ) + 14) ^ p) :=
        Real.exp_le_exp.2 hT_le
      linarith
    exact hSpack.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le 4)
  set A0 : ℝ := max (4 * Real.log 2) (4 * C)
  obtain ⟨d, hd⟩ := cfExp_beats_poly A0 p
  have hbd := hbound_all d
  have hlog_bd := Real.log_le_log (by positivity) hbd
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp] at hlog_bd
  have hle1 : 4 * Real.log 2 ≤ A0 := le_max_left _ _
  have hle2 : 4 * C ≤ A0 := le_max_right _ _
  have hpow_nonneg : (0 : ℝ) ≤ ((d : ℝ) + 14) ^ p := by positivity
  have hle_A0 :
      (4 : ℝ) * (Real.log 2 + C * ((d : ℝ) + 14) ^ p) ≤ A0 + A0 * ((d : ℝ) + 14) ^ p := by
    nlinarith
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d := by push_cast; rfl
  rw [hcast] at hlog_bd
  linarith

theorem solution : ¬ Audit.A3766.claim_17 := by
  intro h
  have heq := (h cfFamily).1
  exact cfFamily_not_localLearns (heq.mpr cfFamily_sqLearns)

end Sub.S5223
