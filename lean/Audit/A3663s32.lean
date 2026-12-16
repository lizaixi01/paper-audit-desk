import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s32

def GammaN {k h : ℕ} (Γ : Fin h → Finset (Fin k)) (j : Fin h) : Finset (Fin k) := Γ j

def GammaSet {k h : ℕ} (Γ : Fin h → Finset (Fin k)) (I : Finset (Fin k)) : Finset (Fin h) :=
  Finset.univ.filter (fun j => ∃ i ∈ I, i ∈ Γ j)

def GammaJ {k h : ℕ} (Γ : Fin h → Finset (Fin k)) (J : Finset (Fin h)) (I : Finset (Fin k)) :
    Finset (Fin h) :=
  J.filter (fun j => ∃ i ∈ I, i ∈ Γ j)

def supportsMatching {k h : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Γ : Fin h → Finset (Fin k)) (c : Fin h → Fin k → K) : Prop :=
  ∀ j : Fin h, Finset.univ.filter (fun i => c j i ≠ 0) = Γ j

def submatrixInvertible {k h : ℕ} {K : Type*} [Field K]
    (c : Fin h → Fin k → K) (I : Finset (Fin k)) (J : Finset (Fin h)) : Prop :=
  ∃ e : (↑I : Type _) ≃ (↑J : Type _),
    IsUnit (Matrix.of (fun i i' : (↑I : Type _) => c (e i') i))

def generalPosition {k h : ℕ} {K : Type*} [Field K]
    (Γ : Fin h → Finset (Fin k)) (c : Fin h → Fin k → K) : Prop :=
  ∀ (I : Finset (Fin k)) (J : Finset (Fin h)) (e : (↑I : Type _) ≃ (↑J : Type _)),
    (∀ i : (↑I : Type _), i.1 ∈ Γ (e i).1) →
    IsUnit (Matrix.of (fun i i' : (↑I : Type _) => c (e i') i))

def restrictCoord {k : ℕ} {K : Type*} (I : Finset (Fin k)) (v : Fin k → K) : (↑I : Type _) → K :=
  fun i => v i.1

def claim_1 : Prop :=
  ∀ (n k h : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (Γ : Fin h → Finset (Fin k)) (c : Fin h → Fin k → K)
    (I : Finset (Fin k)) (J : Finset (Fin h)) (j₀ : Fin h),
    n = k + h →
    IsPrimePow (Fintype.card K) →
    n ≤ Fintype.card K →
    supportsMatching Γ c →
    generalPosition Γ c →
    (∀ I' ⊆ I, I'.Nonempty → I'.card < (GammaJ Γ J I').card) →
    J ⊆ GammaSet Γ I →
    j₀ ∈ J →
    ∃ (J'' : Finset (Fin h)) (μ : Fin h → K),
      J'' ⊆ J.erase j₀ ∧
      J''.card = I.card ∧
      (∃ e : (↑I : Type _) ≃ (↑J'' : Type _),
        ∀ i : (↑I : Type _), i.1 ∈ Γ (e i).1) ∧
      submatrixInvertible c I J'' ∧
      (∃ j ∈ J, μ j ≠ 0) ∧
      restrictCoord I (c j₀) = ∑ j ∈ J'', μ j • restrictCoord I (c j)

end Audit.A3663s32
