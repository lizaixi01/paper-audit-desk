import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s19

noncomputable def e1101 (t : ZMod 3) : ℂ :=
  if t = 0 then 1
  else if t = 1 then (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  else (-(1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

def dot1101 (N : ℕ) (a x : Fin N → ZMod 3) : ZMod 3 := ∑ i, a i * x i

noncomputable def fhat1101 (N : ℕ) (A : Finset (Fin N → ZMod 3)) (x : Fin N → ZMod 3) : ℂ :=
  ((3 : ℂ) ^ N)⁻¹ * ∑ a ∈ A, e1101 (dot1101 N a x)

noncomputable def rho1101 (N : ℕ) (A : Finset (Fin N → ZMod 3)) : ℝ :=
  (A.card : ℝ) / (3 : ℝ) ^ N

noncomputable def spectrum1101 (N : ℕ) (c : ℝ) (A : Finset (Fin N → ZMod 3)) :
    Set (Fin N → ZMod 3) :=
  {x | x ≠ 0 ∧ c * (rho1101 N A) ^ 2 ≤ ‖fhat1101 N A x‖}

def capset1101 (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∧ b = c

noncomputable def codim1101 (N : ℕ) (V : Submodule (ZMod 3) (Fin N → ZMod 3)) : ℕ :=
  N - Module.finrank (ZMod 3) V

noncomputable def noStrongIncrements1101 (N : ℕ) (A : Finset (Fin N → ZMod 3)) : Prop :=
  ∀ V : Submodule (ZMod 3) (Fin N → ZMod 3),
    (codim1101 N V : ℝ) ≤ (N : ℝ) / 2 →
      (Set.ncard {v : Fin N → ZMod 3 | v ∈ A ∧ v ∈ V} : ℝ) /
        ((3 : ℝ) ^ (Module.finrank (ZMod 3) V)) ≤
        rho1101 N A + 20 * ((codim1101 N V : ℝ) * rho1101 N A) / (N : ℝ)

noncomputable def E4_1101 (N : ℕ) (S : Set (Fin N → ZMod 3)) : ℕ :=
  Set.ncard {t : Fin 4 → (Fin N → ZMod 3) |
    (∀ i, t i ∈ S) ∧ t 0 + t 1 = t 2 + t 3}

noncomputable def E8_1101 (N : ℕ) (S : Set (Fin N → ZMod 3)) : ℕ :=
  Set.ncard {t : Fin 8 → (Fin N → ZMod 3) |
    (∀ i, t i ∈ S) ∧ t 0 + t 1 + t 2 + t 3 = t 4 + t 5 + t 6 + t 7}

def sgn1101 (N : ℕ) (b : Bool) (x : Fin N → ZMod 3) : Fin N → ZMod 3 :=
  if b then x else -x

noncomputable def signedQuads1101 (N : ℕ) (S : Set (Fin N → ZMod 3)) (a : Fin N → ZMod 3) : ℕ :=
  Set.ncard {p : (Fin 4 → Bool) × (Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3) |
    p.2.1 ∈ S ∧ p.2.2.1 ∈ S ∧ p.2.2.2 ∈ S ∧
      sgn1101 N (p.1 0) a + sgn1101 N (p.1 1) p.2.1 =
        sgn1101 N (p.1 2) p.2.2.1 + sgn1101 N (p.1 3) p.2.2.2}

noncomputable def robustNonSmoothing1101 (N : ℕ) (C δ : ℝ) (S : Set (Fin N → ZMod 3)) : Prop :=
  (∀ x ∈ S, -x ∈ S) ∧
  (N : ℝ) ^ 3 ≤ C * (S.ncard : ℝ) ∧
  (S.ncard : ℝ) ≤ C * (N : ℝ) ^ (3 + δ) ∧
  (∀ T : Set (Fin N → ZMod 3), T ⊆ S → (∀ x ∈ T, -x ∈ T) →
    (3 / 5 : ℝ) * (S.ncard : ℝ) ≤ (T.ncard : ℝ) →
    (N : ℝ) ^ (7 - δ) ≤ C * (E4_1101 N T : ℝ)) ∧
  (E8_1101 N S : ℝ) ≤ C * (N : ℝ) ^ (15 + δ) ∧
  ∀ a ∈ S, (signedQuads1101 N S a : ℝ) ≤ C * (N : ℝ) ^ (4 + δ)

noncomputable def claim_1 : Prop :=
  ∃ c C K : ℝ, 0 < c ∧ 1 ≤ C ∧ 0 < K ∧
    ∀ (N : ℕ) (ε : ℝ) (A : Finset (Fin N → ZMod 3)),
      1 ≤ N → 0 < ε →
      capset1101 N A →
      C * ((3 : ℝ) ^ N / (N : ℝ) ^ (1 + ε)) ≤ (A.card : ℝ) →
      noStrongIncrements1101 N A →
      ∃ D' : Set (Fin N → ZMod 3),
        D' ⊆ spectrum1101 N c A ∧ robustNonSmoothing1101 N C (K * ε) D'

end Audit.A3490s19
