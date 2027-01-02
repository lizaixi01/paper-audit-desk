import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s11

noncomputable def abODE {N1 N2 N3 : ℕ} (tau : ℝ) (s : ℕ → ℝ)
    (W21 : Matrix (Fin N2) (Fin N1) ℝ) (W32 : Matrix (Fin N3) (Fin N2) ℝ) :
    Matrix (Fin N2) (Fin N1) ℝ × Matrix (Fin N3) (Fin N2) ℝ :=
  let S31 : Matrix (Fin N3) (Fin N1) ℝ :=
    Matrix.of (fun i j => if (i : ℕ) = (j : ℕ) then s i else 0)
  ((1 / tau) • (W32.transpose * (S31 - W32 * W21)),
   (1 / tau) • ((S31 - W32 * W21) * W21.transpose))

noncomputable def matPairDist {N1 N2 N3 : ℕ}
    (p q : Matrix (Fin N2) (Fin N1) ℝ × Matrix (Fin N3) (Fin N2) ℝ) : ℝ :=
  Real.sqrt
    ((∑ i : Fin N2, ∑ j : Fin N1, (p.1 i j - q.1 i j) ^ 2) +
     (∑ i : Fin N3, ∑ j : Fin N2, (p.2 i j - q.2 i j) ^ 2))

def isLyapunovStablePair {N1 N2 N3 : ℕ} (tau : ℝ) (s : ℕ → ℝ)
    (z0 : Matrix (Fin N2) (Fin N1) ℝ × Matrix (Fin N3) (Fin N2) ℝ) : Prop :=
  ∀ eps > 0, ∃ delta > 0, ∀ zInit : Matrix (Fin N2) (Fin N1) ℝ × Matrix (Fin N3) (Fin N2) ℝ,
    matPairDist zInit z0 < delta →
    ∀ z : ℝ → Matrix (Fin N2) (Fin N1) ℝ × Matrix (Fin N3) (Fin N2) ℝ,
      z 0 = zInit →
      (∀ t ≥ 0,
        (∀ i j, HasDerivAt (fun t' => (z t').1 i j) ((abODE tau s (z t).1 (z t).2).1 i j) t) ∧
        (∀ i j, HasDerivAt (fun t' => (z t').2 i j) ((abODE tau s (z t).1 (z t).2).2 i j) t)) →
      ∀ t ≥ 0, matPairDist (z t) z0 < eps

def claim_1 : Prop :=
  ∀ (N1 N2 N3 : ℕ) (tau : ℝ)
    (Sigma31 : Matrix (Fin N3) (Fin N1) ℝ)
    (U33 : Matrix (Fin N3) (Fin N3) ℝ)
    (V11 : Matrix (Fin N1) (Fin N1) ℝ)
    (s : ℕ → ℝ),
    N2 < N1 →
    N2 < N3 →
    0 < tau →
    U33.transpose * U33 = 1 →
    U33 * U33.transpose = 1 →
    V11.transpose * V11 = 1 →
    V11 * V11.transpose = 1 →
    (∀ k, 0 ≤ s k) →
    (∀ j k, j ≤ k → s k ≤ s j) →
    (∀ k ≥ min N1 N3, s k = 0) →
    let S31 : Matrix (Fin N3) (Fin N1) ℝ :=
      Matrix.of (fun i j => if (i : ℕ) = (j : ℕ) then s i else 0)
    Sigma31 = U33 * S31 * V11.transpose →
    let aVec : Matrix (Fin N2) (Fin N1) ℝ → Fin N1 → Fin N2 → ℝ :=
      fun W21 α i => W21 i α
    let bVec : Matrix (Fin N3) (Fin N2) ℝ → Fin N3 → Fin N2 → ℝ :=
      fun W32 α i => W32 α i
    (∀ (W21 : Matrix (Fin N2) (Fin N1) ℝ) (W32 : Matrix (Fin N3) (Fin N2) ℝ),
      (∀ α : Fin N1, s α = 0 → aVec W21 α = 0) →
      (∀ β : Fin N3, s β = 0 → bVec W32 β = 0) →
      (∀ α β : Fin (min N1 N3),
        (aVec W21 ⟨α, lt_of_lt_of_le α.isLt (min_le_left _ _)⟩ ≠ 0 ∨
         bVec W32 ⟨α, lt_of_lt_of_le α.isLt (min_le_right _ _)⟩ ≠ 0) →
        (aVec W21 ⟨β, lt_of_lt_of_le β.isLt (min_le_left _ _)⟩ ≠ 0 ∨
         bVec W32 ⟨β, lt_of_lt_of_le β.isLt (min_le_right _ _)⟩ ≠ 0) →
        dotProduct (aVec W21 ⟨α, lt_of_lt_of_le α.isLt (min_le_left _ _)⟩)
                   (bVec W32 ⟨β, lt_of_lt_of_le β.isLt (min_le_right _ _)⟩) =
          if α = β then s α else 0) →
      (Finset.univ.filter (fun α : Fin (min N1 N3) =>
        aVec W21 ⟨α, lt_of_lt_of_le α.isLt (min_le_left _ _)⟩ ≠ 0 ∨
        bVec W32 ⟨α, lt_of_lt_of_le α.isLt (min_le_right _ _)⟩ ≠ 0)).card ≤ N2) ∧
    (let r := Sigma31.rank
     let activeSubsets : Finset (Finset (Fin (min N1 N3))) :=
       Finset.univ.filter (fun I => I.card = N2 ∧ ∀ α ∈ I, s α ≠ 0)
     activeSubsets.card = Nat.choose r N2 ∧
     let topModes : Finset (Fin (min N1 N3)) :=
       Finset.univ.filter (fun α => (α : ℕ) < N2)
     ∀ I ∈ activeSubsets,
       let family : Set (Matrix (Fin N2) (Fin N1) ℝ × Matrix (Fin N3) (Fin N2) ℝ) :=
         {p | (∀ α ∈ I, ∀ β ∈ I,
                dotProduct (aVec p.1 ⟨α, lt_of_lt_of_le α.isLt (min_le_left _ _)⟩)
                           (bVec p.2 ⟨β, lt_of_lt_of_le β.isLt (min_le_right _ _)⟩) =
                  if α = β then s α else 0) ∧
              (∀ α : Fin N1, (∀ h : (α : ℕ) < min N1 N3, ⟨α, h⟩ ∉ I) → aVec p.1 α = 0) ∧
              (∀ β : Fin N3, (∀ h : (β : ℕ) < min N1 N3, ⟨β, h⟩ ∉ I) → bVec p.2 β = 0)}
       family.Nonempty ∧
       ∀ p ∈ family,
         abODE tau s p.1 p.2 = (0, 0) ∧
         (I ≠ topModes → ¬ isLyapunovStablePair tau s p) ∧
         (I = topModes → isLyapunovStablePair tau s p))

end Audit.A10265s11
