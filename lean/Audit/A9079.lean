import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9079

open scoped BigOperators Matrix

structure MDPStruct (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s', trans s a s' = 1

def IsPolicy {A : Type} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def IsPolicyFamily {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop := ∀ s, IsPolicy (π s)

def IsStateDist {S : Type} [Fintype S] (d : S → ℝ) : Prop :=
  (∀ s, 0 ≤ d s) ∧ ∑ s, d s = 1

def PolicyExp {A : Type} [Fintype A] (p : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, p a * f a

def Bellman {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + γ *
    ∑ s', M.trans s a s' * PolicyExp (π s') (q s')

def StateTransition {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

def SATransition {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : Matrix (S × A) (S × A) ℝ :=
  fun p p' => M.trans p.1 p.2 p'.1 * π p'.1 p'.2

def PushDist {S : Type} [Fintype S] (d : S → ℝ) (P : S → S → ℝ) : S → ℝ :=
  fun s' => ∑ s, d s * P s s'

def PolicyKernel {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) : S → S → ℝ :=
  fun s s' => ∑ a, π s a * M.trans s a s'

def DistIter {S : Type} [Fintype S] (d : S → ℝ) (P : S → S → ℝ) : ℕ → S → ℝ
  | 0 => d
  | n + 1 => PushDist (DistIter d P n) P

noncomputable def DiscountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (d0 : S → ℝ) (γ : ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' n : ℕ, γ ^ n * DistIter d0 (PolicyKernel M π) n s

def D1Target {S A : Type} [Fintype S] [Fintype A]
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

def TrueIter {S A : Type} [Fintype S] [Fintype A]
    (M : MDPStruct S A) (π : S → A → ℝ) (γ : ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => Bellman M π γ (TrueIter M π γ q0 n)

noncomputable def LinearCQLIter {S A κ : Type} [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ]
    (M : MDPStruct S A) (Fmat : Matrix (S × A) κ ℝ) (Dd : Matrix (S × A) (S × A) ℝ)
    (π β : S → A → ℝ) (γ : ℝ) (αSeq : ℕ → ℝ) (q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => q0
  | n + 1 => fun s a =>
      D1QhatVec Fmat Dd π β
        (D1Target M π γ (LinearCQLIter M Fmat Dd π β γ αSeq q0 n)) (αSeq n) (s, a)

noncomputable def EventProb {Ω : Type} [Fintype Ω] (prob : Ω → ℝ) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if E ω then prob ω else 0

noncomputable def CQLDiv {A : Type} [Fintype A] (p β : A → ℝ) : ℝ :=
  ∑ a, p a * (p a / β a - 1)

def StateCount {S A : Type} [Fintype A] (counts : S → A → ℕ) (s : S) : ℕ :=
  ∑ a, counts s a

noncomputable def InvSqrtCountS {S A : Type} [Fintype A]
    (counts : S → A → ℕ) (bigVal : ℝ) (s : S) : ℝ :=
  if StateCount counts s = 0 then bigVal else 1 / Real.sqrt (StateCount counts s : ℝ)

noncomputable def InvSqrtCountSA {S A : Type}
    (counts : S → A → ℕ) (bigVal : ℝ) (p : S × A) : ℝ :=
  if counts p.1 p.2 = 0 then bigVal else 1 / Real.sqrt (counts p.1 p.2 : ℝ)

/-- Theorem D.1: CQL with linear function approximation. -/
def claim_1 : Prop :=
  ∀ (S A κ : Type) [Fintype S] [Fintype A] [Fintype κ]
    [DecidableEq S] [DecidableEq A] [DecidableEq κ] [Nonempty S] [Nonempty A]
    (M : MDPStruct S A) (β π : S → A → ℝ) (d0 : S → ℝ) (w0 : κ → ℝ)
    (γ : ℝ) (αSeq : ℕ → ℝ) (k : ℕ) (Fmat : Matrix (S × A) κ ℝ),
    IsPolicyFamily π → IsPolicyFamily β → (∀ s a, 0 < β s a) →
    IsStateDist d0 → 0 < γ → γ < 1 →
    let dβ : S → ℝ := DiscountedOccupancy M β d0 γ
    let Dd : Matrix (S × A) (S × A) ℝ :=
      Matrix.diagonal (fun x : S × A => dβ x.1 * β x.1 x.2)
    let q0 : S → A → ℝ := fun s a => (Fmat.mulVec w0) (s, a)
    IsUnit (Fmat.transpose * Dd * Fmat) →
    D1Den Fmat Dd π β ≠ 0 →
    (∀ j : ℕ, j ≤ k →
      max (D1Num Fmat Dd
        (D1Target M π γ (LinearCQLIter M Fmat Dd π β γ αSeq q0 j)) /
        D1Den Fmat Dd π β) 0 ≤ αSeq j) →
    (∑ s, dβ s * PolicyExp (π s)
      (LinearCQLIter M Fmat Dd π β γ αSeq q0 (k + 1) s)) ≤
      (∑ s, dβ s * PolicyExp (π s) (TrueIter M π γ q0 (k + 1) s))

/-- Theorem 3.2: Tighter lower bound on expected policy value under Equation 2. -/
def claim_2 : Prop :=
  ∀ (Ω S A : Type) [Fintype Ω] [Fintype S] [Fintype A]
    [DecidableEq S] [Nonempty S] [Nonempty A]
    (prob : Ω → ℝ) (δ : ℝ) (Good : Ω → Prop)
    (M : MDPStruct S A) (π : S → A → ℝ) (β : Ω → S → A → ℝ)
    (γ α C Rmax bigVal : ℝ)
    (counts : Ω → S → A → ℕ)
    (Bhat : Ω → (S → A → ℝ) → S → A → ℝ)
    (Q : S → A → ℝ) (Qhat : Ω → S → A → ℝ),
    (∀ ω, 0 ≤ prob ω) → (∑ ω, prob ω = 1) →
    0 < δ → δ < 1 → 1 - δ ≤ EventProb prob Good →
    IsPolicyFamily π → (∀ ω, IsPolicyFamily (β ω)) → (∀ ω s a, 0 < β ω s a) →
    (∀ ω s a, 0 < StateCount (counts ω) s →
      β ω s a = (counts ω s a : ℝ) / (StateCount (counts ω) s : ℝ)) →
    0 < γ → γ < 1 → 0 ≤ α → 0 ≤ C → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    2 * Rmax / (1 - γ) ≤ bigVal →
    (∀ s a, Q s a = Bellman M π γ Q s a) →
    (∀ ω s a, Qhat ω s a = Bhat ω (Qhat ω) s a - α * (π s a / β ω s a - 1)) →
    (∀ ω, Good ω → ∀ s a,
      |Bhat ω (Qhat ω) s a - Bellman M π γ (Qhat ω) s a| ≤
        C * Rmax / (1 - γ) * InvSqrtCountS (counts ω) bigVal s) →
    let V : S → ℝ := fun s => PolicyExp (π s) (Q s)
    let Pπ : Matrix S S ℝ := StateTransition M π
    (1 - δ ≤ EventProb prob (fun ω =>
      ∀ s, 0 < StateCount (counts ω) s →
        PolicyExp (π s) (Qhat ω s) ≤
          V s - α * (((1 - γ • Pπ)⁻¹).mulVec (fun t => CQLDiv (π t) (β ω t))) s +
            (((1 - γ • Pπ)⁻¹).mulVec
              (fun t => C * Rmax / (1 - γ) * InvSqrtCountS (counts ω) bigVal t)) s)) ∧
    (1 - δ ≤ EventProb prob (fun ω =>
      (∀ s, 0 < StateCount (counts ω) s →
        C * Rmax / ((1 - γ) * Real.sqrt (StateCount (counts ω) s : ℝ)) <
          α * CQLDiv (π s) (β ω s)) →
      ∀ s, 0 < StateCount (counts ω) s →
        PolicyExp (π s) (Qhat ω s) ≤ V s)) ∧
    (∀ ω, (∀ f s a, Bhat ω f s a = Bellman M π γ f s a) → 0 < α →
      ∀ s, 0 < StateCount (counts ω) s →
        PolicyExp (π s) (Qhat ω s) ≤ V s)

/-- Theorem 3.1: Pointwise lower bound on Q-values under Equation 1. -/
def claim_3 : Prop :=
  ∀ (Ω S A : Type) [Fintype Ω] [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [Nonempty S] [Nonempty A]
    (prob : Ω → ℝ) (δ : ℝ) (Good : Ω → Prop)
    (M : MDPStruct S A) (π μ : S → A → ℝ) (β : Ω → S → A → ℝ)
    (γ C Rmax bigVal : ℝ)
    (counts : Ω → S → A → ℕ)
    (Bhat : Ω → (S → A → ℝ) → S → A → ℝ)
    (Q : S → A → ℝ) (QhatOf : ℝ → Ω → S → A → ℝ),
    (∀ ω, 0 ≤ prob ω) → (∑ ω, prob ω = 1) →
    0 < δ → δ < 1 → 1 - δ ≤ EventProb prob Good →
    IsPolicyFamily π → IsPolicyFamily μ → (∀ ω, IsPolicyFamily (β ω)) →
    (∀ ω s a, 0 < StateCount (counts ω) s →
      β ω s a = (counts ω s a : ℝ) / (StateCount (counts ω) s : ℝ)) →
    (∀ ω s a, 0 < μ s a → 0 < β ω s a) →
    0 < γ → γ < 1 → 0 ≤ C → 0 ≤ Rmax →
    (∀ s a, |M.reward s a| ≤ Rmax) →
    2 * Rmax / (1 - γ) ≤ bigVal →
    (∀ s a, Q s a = Bellman M π γ Q s a) →
    (∀ α : ℝ, 0 ≤ α → ∀ ω s a,
      QhatOf α ω s a = Bhat ω (QhatOf α ω) s a - α * (μ s a / β ω s a)) →
    (∀ ω, Good ω → ∀ α : ℝ, 0 ≤ α → ∀ s a,
      |Bhat ω (QhatOf α ω) s a - Bellman M π γ (QhatOf α ω) s a| ≤
        C * Rmax / (1 - γ) * InvSqrtCountSA (counts ω) bigVal (s, a)) →
    let Psa : Matrix (S × A) (S × A) ℝ := SATransition M π
    (∀ α : ℝ, 0 ≤ α →
      1 - δ ≤ EventProb prob (fun ω =>
        ∀ s a, 0 < StateCount (counts ω) s →
          QhatOf α ω s a ≤
            Q s a - α * (((1 - γ • Psa)⁻¹).mulVec
              (fun p => μ p.1 p.2 / β ω p.1 p.2)) (s, a) +
              (((1 - γ • Psa)⁻¹).mulVec
                (fun p => C * Rmax / (1 - γ) * InvSqrtCountSA (counts ω) bigVal p)) (s, a))) ∧
    (∃ α₀ : ℝ, 0 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      1 - δ ≤ EventProb prob (fun ω =>
        ∀ s a, 0 < StateCount (counts ω) s → QhatOf α ω s a ≤ Q s a)) ∧
    (∀ ω, (∀ f s a, Bhat ω f s a = Bellman M π γ f s a) →
      ∀ α : ℝ, 0 < α → ∀ s a, 0 < StateCount (counts ω) s →
        QhatOf α ω s a ≤ Q s a)

end Audit.A9079
