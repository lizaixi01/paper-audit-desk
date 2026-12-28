import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s69

open scoped BigOperators

def claim1Elem {n1 n2 : ℕ} (a : Fin n1) (b : Fin n2) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  fun i j => if i = a ∧ j = b then (1 : ℝ) else 0

def claim1MatInner {n1 n2 : ℕ}
    (X Y : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  ∑ i : Fin n1, ∑ j : Fin n2, X i j * Y i j

def claim1FrobSq {n1 n2 : ℕ}
    (X : Matrix (Fin n1) (Fin n2) ℝ) : ℝ :=
  claim1MatInner X X

def claim1Gram {n r : ℕ} (u : Fin r → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k : Fin r, u k i * u k j

noncomputable def claim1Coherence (n r : ℕ)
    (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (n : ℝ) / (r : ℝ) *
    sSup (Set.range (fun i : Fin n => ∑ j : Fin n, (P j i) ^ 2))

def claim1ProjT {n1 n2 : ℕ}
    (PU : Matrix (Fin n1) (Fin n1) ℝ)
    (PV : Matrix (Fin n2) (Fin n2) ℝ)
    (X : Matrix (Fin n1) (Fin n2) ℝ) :
    Matrix (Fin n1) (Fin n2) ℝ :=
  PU * X + X * PV - (PU * X) * PV

def claim1Orthonormal {n r : ℕ} (u : Fin r → Fin n → ℝ) : Prop :=
  ∀ k l : Fin r,
    (∑ i : Fin n, u k i * u l i) = if k = l then (1 : ℝ) else 0

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ),
    0 < n1 →
    0 < n2 →
    0 < r →
    r ≤ n1 →
    r ≤ n2 →
    ∀ (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
      claim1Orthonormal u →
      claim1Orthonormal v →
        let PU : Matrix (Fin n1) (Fin n1) ℝ := claim1Gram u
        let PV : Matrix (Fin n2) (Fin n2) ℝ := claim1Gram v
        ∀ (mu0 : ℝ),
          0 < mu0 →
          claim1Coherence n1 r PU ≤ mu0 →
          claim1Coherence n2 r PV ≤ mu0 →
          ∀ (a : Fin n1) (b : Fin n2),
            (∑ a' : Fin n1, ∑ b' : Fin n2,
              (|claim1MatInner (claim1ProjT PU PV (claim1Elem a' b'))
                  (claim1Elem a b)|) ^ 2) =
            (∑ a' : Fin n1, ∑ b' : Fin n2,
              (|claim1MatInner (claim1ProjT PU PV (claim1Elem a b))
                  (claim1Elem a' b')|) ^ 2) ∧
            (∑ a' : Fin n1, ∑ b' : Fin n2,
              (|claim1MatInner (claim1ProjT PU PV (claim1Elem a b))
                  (claim1Elem a' b')|) ^ 2) =
            claim1FrobSq (claim1ProjT PU PV (claim1Elem a b)) ∧
            claim1FrobSq (claim1ProjT PU PV (claim1Elem a b)) ≤
              2 * mu0 * (r : ℝ) / (Nat.min n1 n2 : ℝ)

end Audit.A10219s69
