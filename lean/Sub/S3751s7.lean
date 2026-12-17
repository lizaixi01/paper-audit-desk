import Mathlib
import Audit.A3751
import Audit.A3751s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3751s7

open scoped BigOperators

private theorem observations_agree {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : Audit.A3751.MDPStruct S A) (N : S → A → ℕ) :
    Audit.A3751.IsEmpiricalMDP M N ↔ Audit.A3751s7.recorded M.reward M.trans N := by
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
    (M : Audit.A3751.MDPStruct S A) (π : S → A → ℝ) (ρ : S → ℝ) (n : ℕ) :
    Audit.A3751.DistIter ρ (Audit.A3751.PolicyKernel M π) n =
      Audit.A3751s7.stateLaw M.trans π ρ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Audit.A3751.DistIter, Audit.A3751s7.stateLaw, ih] <;> rfl

private theorem return_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3751.MDPStruct S A) (π : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) :
    Audit.A3751.DiscountedReturn M π ρ γ = Audit.A3751s7.returnValue M.trans M.reward π ρ γ := by
  unfold Audit.A3751.DiscountedReturn Audit.A3751s7.returnValue Audit.A3751.PolicyReward
  apply congrArg tsum
  funext n
  rw [state_law_agrees]

private theorem occupancy_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3751.MDPStruct S A) (π : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) :
    Audit.A3751.DiscountedOccupancy M π ρ γ = Audit.A3751s7.occupancy M.trans π ρ γ := by
  funext s
  unfold Audit.A3751.DiscountedOccupancy Audit.A3751s7.occupancy
  apply congrArg ((1 - γ) * ·)
  apply congrArg tsum
  funext n
  rw [state_law_agrees]

private theorem bound_agrees {S A : Type} [Fintype S] [Fintype A]
    (M Mhat : Audit.A3751.MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ)
    (N : S → A → ℕ) (γ Cr Ct R : ℝ) :
    Audit.A3751.SamplingTerm M Mhat π β ρ γ Cr Ct R N =
      Audit.A3751s7.errorBound Mhat.trans π β ρ N γ Cr Ct R := by
  unfold Audit.A3751.SamplingTerm Audit.A3751s7.errorBound
    Audit.A3751.CQLStatePenaltySelf Audit.A3751.CQLPenaltySelf
  rw [occupancy_agrees]


private theorem penalty_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3751.MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) :
    (α / (1 - γ) * ∑ s, Audit.A3751.DiscountedOccupancy M π ρ γ s * Audit.A3751.CQLStatePenaltySelf π β s) =
      Audit.A3751s7.expectedPenalty M.trans π β ρ γ α := by
  unfold Audit.A3751s7.expectedPenalty Audit.A3751.CQLStatePenaltySelf Audit.A3751.CQLPenaltySelf
  rw [occupancy_agrees]

private theorem objective_agrees {S A : Type} [Fintype S] [Fintype A]
    (M : Audit.A3751.MDPStruct S A) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) :
    Audit.A3751.CQLPenalizedObjective M π β ρ γ α =
      Audit.A3751s7.penalizedValue M.trans M.reward π β ρ γ α := by
  unfold Audit.A3751.CQLPenalizedObjective Audit.A3751s7.penalizedValue
  rw [return_agrees, penalty_agrees]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3751.claim_7 ↔ Audit.A3751s7.claim_1 := by
  unfold Audit.A3751.claim_7 Audit.A3751s7.claim_1
  constructor
  · intro first S A _ _ _ _ _ p q r rEmp β best ρ N γ α Cr Ct R
      hp hq hpol hβ hρ hγ hα hconst hR hdata hcount hclose hbest
    let M : Audit.A3751.MDPStruct S A := ⟨r, p, hp.1, hp.2⟩
    let Mhat : Audit.A3751.MDPStruct S A := ⟨rEmp, q, hq.1, hq.2⟩
    have harg : Audit.A3751.Maximizes (Audit.A3751.CQLPenalizedObjective Mhat · β ρ γ α) best := by
      refine ⟨fun s => (hpol s).2, ?_⟩
      intro π hπ
      change Audit.A3751.CQLPenalizedObjective Mhat π β ρ γ α ≤
        Audit.A3751.CQLPenalizedObjective Mhat best β ρ γ α
      rw [objective_agrees Mhat π, objective_agrees Mhat best]
      exact hbest π hπ
    have h := first S A M Mhat β best ρ γ α Cr Ct R N
      (fun s => (hpol s).1) hβ hρ hγ.1 hγ.2 hα hconst.1 hconst.2.1 hconst.2.2
      hR ((observations_agree Mhat N).mpr hdata) hcount
      (fun s a => (hclose s a).1) (fun s a => (hclose s a).2) harg
    rw [return_agrees M best, return_agrees M β, bound_agrees, penalty_agrees] at h
    exact h
  · intro second S A _ _ _ _ _ M Mhat β best ρ γ α Cr Ct R N
      hpol hβ hρ hγ hγ' hα hCr hCt hR hreward hdata hcount hr hp hbest
    rw [return_agrees M best, return_agrees M β, bound_agrees, penalty_agrees]
    apply second S A M.trans Mhat.trans M.reward Mhat.reward β best ρ N γ α Cr Ct R
      ⟨M.trans_nonneg, M.trans_sum⟩ ⟨Mhat.trans_nonneg, Mhat.trans_sum⟩
      (fun s => ⟨hpol s,hbest.1 s⟩) hβ hρ ⟨hγ,hγ'⟩ hα ⟨hCr,hCt,hR⟩ hreward
      ((observations_agree Mhat N).mp hdata) hcount (fun s a => ⟨hr s a,hp s a⟩)
    intro π hπ
    rw [← objective_agrees Mhat π, ← objective_agrees Mhat best]
    exact hbest.2 π hπ

end Sub.S3751s7
