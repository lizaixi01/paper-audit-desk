import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s4

noncomputable def lpNorm {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ i, |x i|

def embeddedCoefficients {m : ℕ} (T : Finset (Fin m)) (c : T → ℝ) : Fin m → ℝ :=
  fun j => if h : j ∈ T then c ⟨j, h⟩ else 0

def restrictedNormSq {m : ℕ} (T : Finset (Fin m)) (c : T → ℝ) : ℝ :=
  ∑ j : T, c j ^ 2

noncomputable def restrictedIsoBound {p m : ℕ}
    (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) (δ : ℝ) : Prop :=
  ∀ (T : Finset (Fin m)), T.card ≤ S →
    ∀ c : T → ℝ,
      (1 - δ) * restrictedNormSq T c ≤
          ∑ i, (F.mulVec (embeddedCoefficients T c) i) ^ 2 ∧
        ∑ i, (F.mulVec (embeddedCoefficients T c) i) ^ 2 ≤
          (1 + δ) * restrictedNormSq T c

noncomputable def restrictedIsometry {p m : ℕ}
    (F : Matrix (Fin p) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | restrictedIsoBound F S δ}

noncomputable def restrictedOrthoBound {p m : ℕ}
    (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) (θ : ℝ) : Prop :=
  ∀ (T T' : Finset (Fin m)),
    Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ (c : T → ℝ) (c' : T' → ℝ),
      |∑ i, F.mulVec (embeddedCoefficients T c) i *
            F.mulVec (embeddedCoefficients T' c') i| ≤
        θ * Real.sqrt (restrictedNormSq T c) *
          Real.sqrt (restrictedNormSq T' c')

noncomputable def restrictedOrthogonality {p m : ℕ}
    (F : Matrix (Fin p) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {θ : ℝ | restrictedOrthoBound F S S' θ}

def IsUniqueMinimizer {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (f : Fin n → ℝ) : Prop :=
  (∀ g : Fin n → ℝ,
      lpNorm (y - A.mulVec g) ≥ lpNorm (y - A.mulVec f)) ∧
  (∀ g : Fin n → ℝ,
      lpNorm (y - A.mulVec g) = lpNorm (y - A.mulVec f) → g = f)

def claim_1 : Prop :=
  ∀ (p m n S : ℕ),
    n < m → 1 ≤ S → S ≤ m → 3 * S ≤ m →
    ∀ (F : Matrix (Fin p) (Fin m) ℝ)
      (A : Matrix (Fin m) (Fin n) ℝ),
      F * A = 0 →
      restrictedIsometry F S +
          restrictedOrthogonality F S S +
          restrictedOrthogonality F S (2 * S) < 1 →
      ∀ (f : Fin n → ℝ) (e : Fin m → ℝ) (T : Finset (Fin m)),
        T.card ≤ S →
        (∀ i, e i ≠ 0 → i ∈ T) →
        IsUniqueMinimizer A (A.mulVec f + e) f

end Audit.A3696s4
