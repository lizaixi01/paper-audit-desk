import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4282

open scoped BigOperators Matrix

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonNeg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

def IsStateDist {S : Type} [Fintype S] (d : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1

noncomputable def Bellman {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

noncomputable def D1Target {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (qprev : S → A → ℝ) :
    S × A → ℝ :=
  fun x => Bellman M π γ qprev x.1 x.2

noncomputable def D1DeltaSA {S A : Type} [Fintype S] [Fintype A]
    (π β : S → A → ℝ) : S × A → ℝ :=
  fun x => (π x.1 x.2 - β x.1 x.2) / β x.1 x.2

noncomputable def D1A0SA {S A κ : Type} [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ]
    (Fmat : Matrix (S × A) κ ℝ) (Dd : Matrix (S × A) (S × A) ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Fmat * (Fmat.transpose * Dd * Fmat)⁻¹ * Fmat.transpose

noncomputable def D1QhatVec {S A κ : Type} [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ]
    (Fmat : Matrix (S × A) κ ℝ) (Dd : Matrix (S × A) (S × A) ℝ)
    (π β : S → A → ℝ) (target : S × A → ℝ) (α : ℝ) : S × A → ℝ :=
  Fmat.mulVec ((Fmat.transpose * Dd * Fmat)⁻¹.mulVec
    (Fmat.transpose.mulVec (Dd.mulVec (target - α • D1DeltaSA π β))))

noncomputable def D1Num {S A κ : Type} [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ]
    (Fmat : Matrix (S × A) κ ℝ) (Dd : Matrix (S × A) (S × A) ℝ)
    (target : S × A → ℝ) : ℝ :=
  ∑ i, (Dd.transpose.mulVec ((D1A0SA Fmat Dd - 1).mulVec target)) i

noncomputable def D1Den {S A κ : Type} [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ]
    (Fmat : Matrix (S × A) κ ℝ) (Dd : Matrix (S × A) (S × A) ℝ)
    (π β : S → A → ℝ) : ℝ :=
  ∑ i, (Dd.transpose.mulVec ((D1A0SA Fmat Dd).mulVec (Dd.mulVec (D1DeltaSA π β)))) i

def claim_1 : Prop :=
  ∀ (S A κ : Type) [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (β π : S → A → ℝ) (dβ : S → ℝ)
    (qhatPrev qTruePrev : S → A → ℝ)
    (γ α : ℝ) (Fmat : Matrix (S × A) κ ℝ) (Dd : Matrix (S × A) (S × A) ℝ),
    IsPolicyFamily π → IsPolicyFamily β → (∀ s a, 0 < β s a) →
    IsStateDist dβ → 0 < γ → γ < 1 →
    (∀ x y : S × A, x ≠ y → Dd x y = 0) →
    (∀ s a, Dd (s, a) (s, a) = dβ s * β s a) →
    IsUnit (Fmat.transpose * Dd * Fmat) →
    max (D1Num Fmat Dd (D1Target M π γ qhatPrev) / D1Den Fmat Dd π β) 0 ≤ α →
    (∑ s, dβ s * PolicyExp (π s)
      (fun a => D1QhatVec Fmat Dd π β (D1Target M π γ qhatPrev) α (s, a))) ≤
      (∑ s, dβ s * PolicyExp (π s) (fun a => Bellman M π γ qTruePrev s a))

def oneStateMDP : MDPStruct Unit Bool where
  reward _ a := if a = false then 1 else 0
  trans _ _ _ := 1
  trans_nonNeg := by intros; norm_num
  trans_sum := by intros; simp

noncomputable def betaUniform : Unit → Bool → ℝ := fun _ _ => 1 / 2

noncomputable def piTilted : Unit → Bool → ℝ := fun _ a =>
  if a = false then 1 / 10 else 9 / 10

noncomputable def rhoPoint : Unit → ℝ := fun _ => 1

noncomputable def qZero : Unit → Bool → ℝ := fun _ _ => 0

noncomputable def Ones : Matrix (Unit × Bool) (Fin 1) ℝ := fun _ _ => 1

noncomputable def diagBeta : Matrix (Unit × Bool) (Unit × Bool) ℝ :=
  fun x y => if x = y then 1 / 2 else 0

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hπ : IsPolicyFamily piTilted := by
    intro s
    constructor
    · intro a; cases a <;> norm_num [piTilted]
    · norm_num [piTilted, Fintype.sum_bool]
  have hβ : IsPolicyFamily betaUniform := by
    intro s
    constructor
    · intro a; norm_num [betaUniform]
    · norm_num [betaUniform, Fintype.sum_bool]
  have hβpos : ∀ s a, 0 < betaUniform s a := by
    intro s a; norm_num [betaUniform]
  have hρ : IsStateDist rhoPoint := by
    constructor
    · intro s; norm_num [rhoPoint]
    · simp [rhoPoint]
  have hdiag : ∀ x y : Unit × Bool, x ≠ y → diagBeta x y = 0 := by
    intro x y hxy
    simp [diagBeta, hxy]
  have hentry : ∀ s a, diagBeta (s, a) (s, a) = rhoPoint s * betaUniform s a := by
    intro s a
    simp [diagBeta, rhoPoint, betaUniform]
  have hunit : IsUnit (Ones.transpose * diagBeta * Ones) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [Ones, diagBeta, betaUniform, Matrix.det_fin_one, Matrix.inv_subsingleton, Ring.inverse_eq_inv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.one_apply]
  have hthreshold : max (D1Num Ones diagBeta (D1Target oneStateMDP piTilted (1 / 2) qZero) /
      D1Den Ones diagBeta piTilted betaUniform) 0 ≤ 0 := by
    norm_num [D1Num, D1Den, D1A0SA, D1Target, D1DeltaSA, Bellman,
      oneStateMDP, piTilted, betaUniform, qZero, PolicyExp, Ones, diagBeta,
      Matrix.det_fin_one, Matrix.inv_subsingleton, Ring.inverse_eq_inv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  have hcon := h Unit Bool (Fin 1) oneStateMDP betaUniform piTilted rhoPoint
    qZero qZero (1 / 2) 0 Ones diagBeta hπ hβ hβpos hρ (by norm_num) (by norm_num)
    hdiag hentry hunit hthreshold
  norm_num [D1QhatVec, D1A0SA, D1Target, D1DeltaSA, Bellman, oneStateMDP,
    piTilted, betaUniform, qZero, rhoPoint, PolicyExp, Ones, diagBeta,
    Matrix.det_fin_one, Matrix.inv_subsingleton, Ring.inverse_eq_inv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool] at hcon

end Audit.A4282
