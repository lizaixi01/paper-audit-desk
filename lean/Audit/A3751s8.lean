import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3751s8

open Finset

noncomputable def stateDist {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (ρ : S → ℝ) (π : S → A → ℝ) : ℕ → S → ℝ
  | 0 => ρ
  | (n + 1) => fun s' => ∑ s : S, ∑ a : A, stateDist T ρ π n s * π s a * T s a s'

noncomputable def retVal {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s : S, ∑ a : A, stateDist T ρ π n s * π s a * r s a

noncomputable def discStateDist {S A : Type*} [Fintype S] [Fintype A]
    (T : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateDist T ρ π n s

def cntSA {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℕ :=
  (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).length

def cntS {S A : Type*} [DecidableEq S] (D : List (S × A × ℝ × S)) (s : S) : ℕ :=
  (D.filter (fun t => decide (t.1 = s))).length

def cntSAS {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℕ :=
  (D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s'))).length

noncomputable def hatBeta {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (cntSA D s a : ℝ) / (cntS D s : ℝ)

noncomputable def hatR {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  ((D.filter (fun t => decide (t.1 = s ∧ t.2.1 = a))).map (fun t => t.2.2.1)).sum
    / (cntSA D s a : ℝ)

noncomputable def hatT {S A : Type*} [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  (cntSAS D s a s' : ℝ) / (cntSA D s a : ℝ)

noncomputable def invCntS {S A : Type*} [DecidableEq S]
    (D : List (S × A × ℝ × S)) (big : ℝ) (s : S) : ℝ :=
  if cntS D s = 0 then big else 1 / (cntS D s : ℝ)

noncomputable def dCQL {S A : Type*} [Fintype A] [DecidableEq S] [DecidableEq A]
    (D : List (S × A × ℝ × S)) (π : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, π s a * (π s a / hatBeta D s a - 1)

def claim_1 : Prop :=
  ∀ (S A : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Nonempty S)
    (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A),
  ∀ (T : S → A → S → ℝ) (r : S → A → ℝ) (ρ : S → ℝ) (γ Rmax δ Cr CT big : ℝ)
    (D : List (S × A × ℝ × S)) (π : S → A → ℝ),
  0 < γ → γ < 1 →
  0 < δ → δ < 1 →
  (∀ s a, |r s a| ≤ Rmax) →
  (∀ s a s', 0 ≤ T s a s') →
  (∀ s a, ∑ s' : S, T s a s' = 1) →
  (∀ s, 0 ≤ ρ s) →
  (∑ s : S, ρ s = 1) →
  (∀ s a, 0 ≤ π s a) →
  (∀ s, ∑ a : A, π s a = 1) →
  (∀ s a, 0 < hatBeta D s a) →
  big ≥ 2 * Rmax / (1 - γ) →
  (∀ s a, 0 < cntSA D s a →
    |hatR D s a - r s a| ≤ Cr / Real.sqrt (cntSA D s a : ℝ) ∧
    (∑ s' : S, |hatT D s a s' - T s a s'|) ≤ CT / Real.sqrt (cntSA D s a : ℝ)) →
  |retVal (hatT D) (hatR D) ρ γ π - retVal T r ρ γ π| ≤
    (Cr / (1 - γ) + γ * Rmax * CT / (1 - γ) ^ 2) *
      ∑ s : S, discStateDist (hatT D) ρ γ π s *
        (Real.sqrt (Fintype.card A : ℝ) * invCntS D big s *
          Real.sqrt (dCQL D π s + 1))

end Audit.A3751s8
