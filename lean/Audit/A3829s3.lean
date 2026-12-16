import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s3

noncomputable def cqlDiscountedStateDist {S A : Type*} [Fintype S] [Fintype A]
    (γ : ℝ) (d0 : S → ℝ) (πβ : S → A → ℝ) (T : S → A → S → ℝ) : ℕ → S → ℝ
  | 0 => d0
  | (t + 1) => fun s =>
      ∑ sp : S, ∑ ap : A, cqlDiscountedStateDist γ d0 πβ T t sp * πβ sp ap * T sp ap s

noncomputable def cqlStateDist {S A : Type*} [Fintype S] [Fintype A]
    (γ : ℝ) (d0 : S → ℝ) (πβ : S → A → ℝ) (T : S → A → S → ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' t : ℕ, γ ^ t * cqlDiscountedStateDist γ d0 πβ T t s

noncomputable def cqlBellman {S A : Type*} [Fintype S] [Fintype A]
    (γ : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (π : S → A → ℝ)
    (Q : S → A → ℝ) : S → A → ℝ :=
  fun s a => r s a + γ * ∑ sp : S, T s a sp * ∑ ap : A, π sp ap * Q sp ap

noncomputable def cqlTabularIterate {S A : Type*} [Fintype S] [Fintype A]
    (γ : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (π : S → A → ℝ)
    (Q0 : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => Q0
  | (k + 1) => cqlBellman γ r T π (cqlTabularIterate γ r T π Q0 k)

noncomputable def cqlLinearQ {S A : Type*} {n : ℕ}
    (F : S → A → Fin n → ℝ) (w : Fin n → ℝ) : S → A → ℝ :=
  fun s a => ∑ i : Fin n, w i * F s a i

noncomputable def cqlLinearObjective {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (γ : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (π πβ : S → A → ℝ)
    (d : S → ℝ) (F : S → A → Fin n → ℝ) (αk : ℝ) (Qk : S → A → ℝ)
    (w : Fin n → ℝ) : ℝ :=
  αk * ∑ s : S, d s * ∑ a : A, (π s a - πβ s a) * cqlLinearQ F w s a
    + (1 / 2 : ℝ) * ∑ s : S, d s * ∑ a : A,
        πβ s a * (cqlLinearQ F w s a - cqlBellman γ r T π Qk s a) ^ 2

noncomputable def cqlMinWeight {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (γ : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (π πβ : S → A → ℝ)
    (d : S → ℝ) (F : S → A → Fin n → ℝ) (αk : ℝ) (Qk : S → A → ℝ) :
    Fin n → ℝ :=
  @dite (Fin n → ℝ)
    (∃ w : Fin n → ℝ, ∀ w' : Fin n → ℝ,
      cqlLinearObjective γ r T π πβ d F αk Qk w
        ≤ cqlLinearObjective γ r T π πβ d F αk Qk w')
    (Classical.propDecidable _)
    (fun h => Classical.choose h)
    (fun _ => 0)

noncomputable def cqlLinearIterate {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (γ : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ) (π πβ : S → A → ℝ)
    (d : S → ℝ) (F : S → A → Fin n → ℝ) (α : ℕ → ℝ) (Q0 : S → A → ℝ) :
    ℕ → S → A → ℝ
  | 0 => Q0
  | (k + 1) =>
      cqlLinearQ F (cqlMinWeight γ r T π πβ d F (α k)
        (cqlLinearIterate γ r T π πβ d F α Q0 k))

noncomputable def cqlGramInv {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (d : S → ℝ) (πβ : S → A → ℝ) (F : S → A → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of (fun i j =>
      ∑ p : S × A, F p.1 p.2 i * (d p.1 * πβ p.1 p.2) * F p.1 p.2 j))⁻¹

noncomputable def cqlProjApply {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (d : S → ℝ) (πβ : S → A → ℝ) (F : S → A → Fin n → ℝ)
    (v : S → A → ℝ) : S × A → ℝ :=
  fun p => ∑ i : Fin n, F p.1 p.2 i *
    ∑ j : Fin n, cqlGramInv d πβ F i j *
      ∑ q : S × A, F q.1 q.2 j * v q.1 q.2

noncomputable def cqlProjNumerator {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (d : S → ℝ) (πβ : S → A → ℝ) (F : S → A → Fin n → ℝ)
    (v : S → A → ℝ) : ℝ :=
  ∑ p : S × A, (d p.1 * πβ p.1 p.2) *
    (cqlProjApply d πβ F v p - v p.1 p.2)

noncomputable def cqlProjDenominator {S A : Type*} [Fintype S] [Fintype A] {n : ℕ}
    (d : S → ℝ) (π πβ : S → A → ℝ) (F : S → A → Fin n → ℝ) : ℝ :=
  ∑ p : S × A, (d p.1 * πβ p.1 p.2) *
    cqlProjApply d πβ F
      (fun s a => d s * πβ s a * ((π s a - πβ s a) / πβ s a)) p

def claim_1 : Prop :=
  ∀ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : Nonempty S) (_ : Nonempty A)
    (n : ℕ) (γ Rmax : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ)
    (π πβ : S → A → ℝ) (d0 : S → ℝ) (F : S → A → Fin n → ℝ)
    (α : ℕ → ℝ) (Q0 : S → A → ℝ),
    0 < γ → γ < 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s a sp, 0 ≤ T s a sp) →
    (∀ s a, ∑ sp : S, T s a sp = 1) →
    (∀ s a, 0 ≤ π s a) →
    (∀ s, ∑ a : A, π s a = 1) →
    (∀ s a, 0 < πβ s a) →
    (∀ s, ∑ a : A, πβ s a = 1) →
    (∀ s, 0 ≤ d0 s) →
    (∑ s : S, d0 s = 1) →
    IsUnit (Matrix.of (fun i j =>
        ∑ p : S × A, F p.1 p.2 i *
          ((cqlStateDist γ d0 πβ T p.1) * πβ p.1 p.2) * F p.1 p.2 j) :
      Matrix (Fin n) (Fin n) ℝ) →
    ∀ k : ℕ,
      α k ≥ max
        (cqlProjNumerator (cqlStateDist γ d0 πβ T) πβ F
          (cqlBellman γ r T π (cqlLinearIterate γ r T π πβ
            (cqlStateDist γ d0 πβ T) F α Q0 k)) /
         cqlProjDenominator (cqlStateDist γ d0 πβ T) π πβ F) 0 →
      ∑ s : S, (cqlStateDist γ d0 πβ T) s * ∑ a : A,
          π s a * cqlLinearIterate γ r T π πβ
            (cqlStateDist γ d0 πβ T) F α Q0 (k + 1) s a
        ≤ ∑ s : S, (cqlStateDist γ d0 πβ T) s * ∑ a : A,
            π s a * cqlTabularIterate γ r T π Q0 (k + 1) s a

end Audit.A3829s3
