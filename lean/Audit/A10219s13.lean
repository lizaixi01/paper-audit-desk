import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s13

open scoped Classical

noncomputable def ambientSize (n1 n2 : ℕ) : ℝ :=
  ((max n1 n2 : ℕ) : ℝ)

noncomputable def samplingP (n1 n2 m : ℕ) : ℝ :=
  (m : ℝ) / ((n1 * n2 : ℕ) : ℝ)

def IsOrthonormal {d r : ℕ} (u : Fin r → Fin d → ℝ) : Prop :=
  ∀ k k' : Fin r,
    (∑ i : Fin d, u k i * u k' i) =
      if k = k' then (1 : ℝ) else 0

noncomputable def coherence (d r : ℕ)
    (u : Fin r → Fin d → ℝ) : ℝ :=
  ((d : ℝ) / (r : ℝ)) *
    sSup {x : ℝ | ∃ i : Fin d,
      x = ∑ k : Fin r, (u k i) ^ 2}

noncomputable def projU {n r : ℕ}
    (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i a => ∑ k : Fin r, u k i * u k a

noncomputable def projV {n r : ℕ}
    (v : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun b j => ∑ k : Fin r, v k b * v k j

noncomputable def projT {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j =>
    (∑ a : Fin n1, projU u i a * X a j) +
    (∑ b : Fin n2, X i b * projV v b j) -
    (∑ a : Fin n1, ∑ b : Fin n2,
      projU u i a * X a b * projV v b j)

noncomputable def projTperp {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => X i j - projT u v X i j

noncomputable def projOmega {n1 n2 : ℕ}
    (δ : Fin n1 × Fin n2 → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if δ (i, j) = true then X i j else 0

noncomputable def Emat {n1 n2 r : ℕ}
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => ∑ k : Fin r, u k i * v k j

noncomputable def Happly {n1 n2 r : ℕ}
    (p : ℝ)
    (u : Fin r → Fin n1 → ℝ)
    (v : Fin r → Fin n2 → ℝ)
    (δ : Fin n1 × Fin n2 → Bool)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j =>
    (projT u v X) i j -
      (1 / p) *
        ((projT u v (projOmega δ (projT u v X))) i j)

noncomputable def countOnes {n1 n2 : ℕ}
    (δ : Fin n1 × Fin n2 → Bool) : ℕ :=
  (Finset.univ.filter
    (fun idx : Fin n1 × Fin n2 => δ idx = true)).card

noncomputable def bernoulliWeight {n1 n2 : ℕ} (p : ℝ)
    (δ : Fin n1 × Fin n2 → Bool) : ℝ :=
  p ^ (countOnes δ) *
    (1 - p) ^ ((n1 * n2) - countOnes δ)

noncomputable def bernoulliProb {n1 n2 : ℕ} (p : ℝ)
    (event : (Fin n1 × Fin n2 → Bool) → Prop) : ℝ :=
  ∑ δ : (Fin n1 × Fin n2 → Bool),
    if event δ then bernoulliWeight p δ else 0

noncomputable def spectralNorm {n1 n2 : ℕ}
    (A : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  sSup {t : ℝ |
    ∃ x : (Fin n2 → ℝ),
      (∑ j : Fin n2, (x j) ^ 2) = 1 ∧
      t = Real.sqrt
        (∑ i : Fin n1,
          (∑ j : Fin n2, A i j * x j) ^ 2)}

def claim_1 : Prop :=
  ∀ (beta lam : ℝ),
    2 ≤ beta → 1 ≤ lam →
      ∃ C2 c2 : ℝ,
        (0 < C2 ∧ 0 < c2) ∧
        ∀ (n1 n2 r : ℕ) (mu0 : ℝ)
          (u : Fin r → Fin n1 → ℝ)
          (v : Fin r → Fin n2 → ℝ)
          (m : ℕ),
          0 < n1 → 0 < n2 → 0 < r → 0 < mu0 →
          m ≤ n1 * n2 →
          IsOrthonormal u →
          IsOrthonormal v →
          coherence n1 r u ≤ mu0 →
          coherence n2 r v ≤ mu0 →
          lam * Real.rpow mu0 ((4 : ℝ) / 3) *
              ambientSize n1 n2 *
              Real.rpow (r : ℝ) ((4 : ℝ) / 3) *
              beta * Real.log (ambientSize n1 n2) ≤
            (m : ℝ) →
          1 - c2 * Real.rpow (ambientSize n1 n2) (-beta) ≤
            bernoulliProb (samplingP n1 n2 m)
              (fun δ : (Fin n1 × Fin n2 → Bool) =>
                (1 / samplingP n1 n2 m) *
                  spectralNorm
                    (projTperp u v
                      (projOmega δ
                        (projT u v
                          (Happly (samplingP n1 n2 m) u v δ
                            (Happly (samplingP n1 n2 m) u v δ
                              (Emat u v))))))
                ≤ C2 * Real.rpow lam (-((3 : ℝ) / 2)))

end Audit.A10219s13
