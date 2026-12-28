import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s14

open scoped BigOperators
open scoped Classical

def Mat (n1 n2 : Nat) : Type := Fin n1 → Fin n2 → ℝ

noncomputable def vecNormSq {n : Nat} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * x i

noncomputable def matVec {n1 n2 : Nat} (X : Mat n1 n2) (x : Fin n2 → ℝ) : Fin n1 → ℝ :=
  fun i : Fin n1 => ∑ j : Fin n2, X i j * x j

noncomputable def spectralNorm {n1 n2 : Nat} (X : Mat n1 n2) : ℝ :=
  sSup { t : ℝ | ∃ x : Fin n2 → ℝ, vecNormSq x = 1 ∧ t = Real.sqrt (vecNormSq (matVec X x)) }

noncomputable def vecDot {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

def orthonormalFamily (n r : Nat) (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r, vecDot (u k) (u l) = (if k = l then (1 : ℝ) else 0)

noncomputable def projU {n r : Nat} (u : Fin r → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i a => ∑ k : Fin r, u k i * u k a

noncomputable def PT (n1 n2 r : Nat)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Mat n1 n2) : Mat n1 n2 :=
  fun i j =>
    (∑ a : Fin n1, projU u i a * X a j)
    + (∑ b : Fin n2, X i b * projU v b j)
    - (∑ a : Fin n1, ∑ b : Fin n2, projU u i a * X a b * projU v b j)

noncomputable def PTc (n1 n2 r : Nat)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (X : Mat n1 n2) : Mat n1 n2 :=
  fun i j => X i j - PT n1 n2 r u v X i j

noncomputable def projOmega {n1 n2 : Nat}
    (δ : Fin n1 → Fin n2 → Bool) (X : Mat n1 n2) : Mat n1 n2 :=
  fun i j => if δ i j = true then X i j else 0

noncomputable def E (n1 n2 r : Nat)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ) : Mat n1 n2 :=
  fun i j => ∑ k : Fin r, u k i * v k j

noncomputable def H (n1 n2 r : Nat)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (p : ℝ) (δ : Fin n1 → Fin n2 → Bool) (X : Mat n1 n2) : Mat n1 n2 :=
  fun i j =>
    PT n1 n2 r u v X i j
    - p⁻¹ * (PT n1 n2 r u v (projOmega δ (PT n1 n2 r u v X)) i j)

noncomputable def H3 (n1 n2 r : Nat)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (p : ℝ) (δ : Fin n1 → Fin n2 → Bool) (X : Mat n1 n2) : Mat n1 n2 :=
  H n1 n2 r u v p δ (H n1 n2 r u v p δ (H n1 n2 r u v p δ X))

noncomputable def order3Term (n1 n2 r : Nat)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ)
    (p : ℝ) (δ : Fin n1 → Fin n2 → Bool) : Mat n1 n2 :=
  PTc n1 n2 r u v
    (projOmega δ
      (PT n1 n2 r u v
        (H3 n1 n2 r u v p δ (E n1 n2 r u v))))

noncomputable def maxAbs {n1 n2 : Nat} (X : Mat n1 n2) : ℝ :=
  sSup { c : ℝ | ∃ i : Fin n1, ∃ j : Fin n2, c = abs (X i j) }

noncomputable def coherence (n r : Nat) (u : Fin r → Fin n → ℝ) : ℝ :=
  ((n : ℝ) / (r : ℝ)) *
    sSup { c : ℝ | ∃ i : Fin n, c = ∑ a : Fin n, (projU u i a) * (projU u i a) }

noncomputable def bernWeight {n1 n2 : Nat} (p : ℝ)
    (δ : Fin n1 → Fin n2 → Bool) : ℝ :=
  ∏ i : Fin n1, ∏ j : Fin n2,
    if δ i j = true then p else 1 - p

noncomputable def bernProb (n1 n2 : Nat) (p : ℝ)
    (A : (Fin n1 → Fin n2 → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n1 → Fin n2 → Bool),
    if A δ then bernWeight p δ else 0

def claim_1 : Prop :=
  ∀ beta lam : ℝ,
    2 ≤ beta →
    1 ≤ lam →
    ∃ C3 c3 : ℝ,
      0 < C3 ∧ 0 < c3 ∧
        (∀ (n1 n2 r : Nat),
          0 < n1 →
          0 < n2 →
          0 < r →
          r ≤ n1 →
          r ≤ n2 →
          ∀ (M : Mat n1 n2) (sigma : Fin r → ℝ)
            (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
            (∀ k : Fin r, 0 < sigma k) →
            orthonormalFamily n1 r u →
            orthonormalFamily n2 r v →
            M = (fun i j => ∑ k : Fin r, sigma k * u k i * v k j) →
            ∀ mu0 mu1 : ℝ,
              0 < mu0 →
              1 ≤ mu1 →
              max (coherence n1 r u) (coherence n2 r v) ≤ mu0 →
              maxAbs (E n1 n2 r u v) ≤
                mu1 * Real.sqrt ((r : ℝ) / ((n1 : ℝ) * (n2 : ℝ))) →
              ∀ m : Nat,
                0 < m →
                (m : ℝ) ≤ (n1 : ℝ) * (n2 : ℝ) →
                let n : Nat := Nat.max n1 n2;
                let p : ℝ := (m : ℝ) / ((n1 : ℝ) * (n2 : ℝ));
                lam * mu0 ^ 2 * (n : ℝ) * (r : ℝ) ^ 2 * beta *
                    Real.log (n : ℝ) ≤ (m : ℝ) →
                bernProb n1 n2 p
                  (fun δ : Fin n1 → Fin n2 → Bool =>
                    p⁻¹ * spectralNorm (order3Term n1 n2 r u v p δ) ≤
                      C3 / Real.sqrt lam) ≥
                  1 - c3 * Real.rpow (n : ℝ) (-beta))

end Audit.A10219s14
