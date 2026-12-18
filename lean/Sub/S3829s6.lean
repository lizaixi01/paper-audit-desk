import Mathlib
import Audit.A3829
import Audit.A3829s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3829s6

open scoped BigOperators

private theorem observations_agree {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : Audit.A3829.MDPStruct S A) (N : S → A → ℕ) :
    Audit.A3829.IsEmpiricalMDP M N ↔ Audit.A3829s6.recorded M.reward M.trans N := by
  constructor
  · intro h
    obtain ⟨r, t, hp, hr, ht⟩ := h
    refine ⟨hp, fun s a i => (r s a i, t s a i), ?_, ?_⟩
    · intro s a
      exact congrFun (congrFun hr s) a
    · intro s a x
      exact congrFun (congrFun (congrFun ht s) a) x
  · intro h
    obtain ⟨hp, rows, hr, ht⟩ := h
    refine ⟨fun s a i => (rows s a i).1, fun s a i => (rows s a i).2, hp, ?_, ?_⟩
    · funext s a
      exact hr s a
    · funext s a t
      exact ht s a t

private theorem state_law_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3829.MDPStruct S A) (π : S → A → ℝ) (ρ : S → ℝ) (n : ℕ) :
    Audit.A3829.DistIter ρ (Audit.A3829.PolicyKernel M π) n =
      Audit.A3829s6.stateLaw M.trans π ρ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Audit.A3829.DistIter, Audit.A3829s6.stateLaw, ih] <;> rfl

private theorem return_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3829.MDPStruct S A) (π : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) :
    Audit.A3829.DiscountedReturn M π ρ γ = Audit.A3829s6.returnValue M.trans M.reward π ρ γ := by
  unfold Audit.A3829.DiscountedReturn Audit.A3829s6.returnValue Audit.A3829.PolicyReward
  apply congrArg tsum
  funext n
  rw [state_law_agrees]

private theorem occupancy_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3829.MDPStruct S A) (π : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) :
    Audit.A3829.DiscountedOccupancy M π ρ γ = Audit.A3829s6.occupancy M.trans π ρ γ := by
  funext s
  unfold Audit.A3829.DiscountedOccupancy Audit.A3829s6.occupancy
  apply congrArg ((1 - γ) * ·)
  apply congrArg tsum
  funext n
  rw [state_law_agrees]

private theorem bound_agrees {S A : Type} [Fintype S] [Fintype A]
    (M Mhat : Audit.A3829.MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ)
    (N : S → A → ℕ) (γ Cr Ct R : ℝ) :
    Audit.A3829.SamplingTerm M Mhat π β ρ γ Cr Ct R N =
      Audit.A3829s6.errorBound Mhat.trans π β ρ N γ Cr Ct R := by
  unfold Audit.A3829.SamplingTerm Audit.A3829s6.errorBound
    Audit.A3829.CQLStatePenaltySelf Audit.A3829.CQLPenaltySelf
  rw [occupancy_agrees]


private theorem penalty_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3829.MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) :
    (α / (1 - γ) * ∑ s, Audit.A3829.DiscountedOccupancy M π ρ γ s * Audit.A3829.CQLStatePenaltySelf π β s) =
      Audit.A3829s6.expectedPenalty M.trans π β ρ γ α := by
  unfold Audit.A3829s6.expectedPenalty Audit.A3829.CQLStatePenaltySelf Audit.A3829.CQLPenaltySelf
  rw [occupancy_agrees]

private theorem objective_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3829.MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) :
    Audit.A3829.CQLPenalizedObjective M π β ρ γ α =
      Audit.A3829s6.penalizedValue M.trans M.reward π β ρ γ α := by
  unfold Audit.A3829.CQLPenalizedObjective Audit.A3829s6.penalizedValue
  rw [return_agrees, penalty_agrees]


private theorem mass_agrees {Ω : Type} [Fintype Ω] (prob : Ω → ℝ) (E : Set Ω) :
    Audit.A3829s6.eventMass prob E = Audit.A3829.EventProb prob (· ∈ E) := by
  classical
  unfold Audit.A3829s6.eventMass Audit.A3829.EventProb
  rw [Finset.sum_filter]

private theorem zeta_agrees {Ω S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3829.MDPStruct S A) (Mhat : Ω → Audit.A3829.MDPStruct S A)
    (π β : S → A → ℝ) (ρ : S → ℝ) (γ Cr Ct R : ℝ) (N : S → A → ℕ) (ω : Ω) :
    Audit.A3829.Zeta M Mhat π β ρ γ Cr Ct R N ω =
      2 * Audit.A3829s6.errorBound (Mhat ω).trans π β ρ N γ Cr Ct R -
        (Audit.A3829s6.returnValue (Mhat ω).trans (Mhat ω).reward π ρ γ -
         Audit.A3829s6.returnValue (Mhat ω).trans (Mhat ω).reward β ρ γ) := by
  unfold Audit.A3829.Zeta
  rw [bound_agrees, return_agrees, return_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3829.claim_6 ↔ Audit.A3829s6.claim_1 := by
  unfold Audit.A3829.claim_6 Audit.A3829s6.claim_1
  constructor
  · intro first Ω S A _ _ _ _ _ _ prob δ E p q r rEmp β best ρ N γ α Cr Ct R
      hprob hδ hδ' hmass hp hq hβ hpos hρ hγ hconst hR hdata hcount hclose hbest ω hω
    let M : Audit.A3829.MDPStruct S A := ⟨r,p,hp.1,hp.2⟩
    let Mhat (x : Ω) : Audit.A3829.MDPStruct S A := ⟨rEmp x,q x,(hq x).1,(hq x).2⟩
    have harg (x : Ω) (hx : x ∈ E) :
        Audit.A3829.Maximizes (Audit.A3829.CQLPenalizedObjective (Mhat x) · (β x) ρ γ α) (best x) := by
      refine ⟨(hbest x hx).1, ?_⟩
      intro π hπ
      change Audit.A3829.CQLPenalizedObjective (Mhat x) π (β x) ρ γ α ≤
        Audit.A3829.CQLPenalizedObjective (Mhat x) (best x) (β x) ρ γ α
      rw [objective_agrees, objective_agrees]
      exact (hbest x hx).2 π hπ
    have h := first Ω S A prob δ (· ∈ E) M Mhat β best ρ γ α Cr Ct R N
      hprob.1 hprob.2 hδ hδ' ((mass_agrees prob E) ▸ hmass) hβ hpos hρ hγ.1 hγ.2
      hconst.1 hconst.2.1 hconst.2.2.1 hconst.2.2.2 hR
      (fun x hx => (observations_agree (Mhat x) (N x)).mpr (hdata x hx))
      hcount (fun x hx s a => (hclose x hx s a).1) (fun x hx s a => (hclose x hx s a).2) harg ω hω
    obtain ⟨hgain, hsafety⟩ := h
    rw [return_agrees M (best ω), return_agrees M (β ω), zeta_agrees] at hsafety
    rw [return_agrees (Mhat ω) (best ω), return_agrees (Mhat ω) (β ω), penalty_agrees] at hgain
    exact ⟨hsafety,hgain⟩
  · intro second Ω S A _ _ _ _ _ _ prob δ Good M Mhat β best ρ γ α Cr Ct R N
      hnonneg hsum hδ hδ' hmass hβ hpos hρ hγ hγ' hα hCr hCt hR hreward hdata hcount hr ht hbest ω hω
    let E : Set Ω := {x | Good x}
    have harg (x : Ω) (hx : x ∈ E) :
        (∀ s, Audit.A3829s6.distribution (best x s)) ∧
        ∀ π : S → A → ℝ, (∀ s, Audit.A3829s6.distribution (π s)) →
          Audit.A3829s6.penalizedValue (Mhat x).trans (Mhat x).reward π (β x) ρ γ α ≤
          Audit.A3829s6.penalizedValue (Mhat x).trans (Mhat x).reward (best x) (β x) ρ γ α := by
      refine ⟨(hbest x hx).1, ?_⟩
      intro π hπ
      rw [← objective_agrees (Mhat x) π, ← objective_agrees (Mhat x) (best x)]
      exact (hbest x hx).2 π hπ
    have hm : 1 - δ ≤ Audit.A3829s6.eventMass prob E := by
      rw [mass_agrees]
      exact hmass
    have h := second Ω S A prob δ E M.trans (fun x => (Mhat x).trans)
      M.reward (fun x => (Mhat x).reward) β best ρ N γ α Cr Ct R
      ⟨hnonneg,hsum⟩ hδ hδ' hm ⟨M.trans_nonneg,M.trans_sum⟩
      (fun x => ⟨(Mhat x).trans_nonneg,(Mhat x).trans_sum⟩)
      hβ hpos hρ ⟨hγ,hγ'⟩ ⟨hα,hCr,hCt,hR⟩ hreward
      (fun x hx => (observations_agree (Mhat x) (N x)).mp (hdata x hx))
      hcount (fun x hx s a => ⟨hr x hx s a,ht x hx s a⟩) harg ω hω
    rw [return_agrees M (best ω), return_agrees M (β ω), zeta_agrees,
      return_agrees (Mhat ω) (best ω), return_agrees (Mhat ω) (β ω), penalty_agrees]
    exact ⟨h.2,h.1⟩

end Sub.S3829s6
