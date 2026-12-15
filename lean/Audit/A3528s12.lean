import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s12

open Matrix

def assocScheme (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin (d + 1), ∀ a b : Fin n, A i a b = 0 ∨ A i a b = 1) ∧
  A 0 = 1 ∧
  (∀ i : Fin (d + 1), (A i).IsSymm) ∧
  (∑ i : Fin (d + 1), A i) = Matrix.of (fun _ _ => 1) ∧
  ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
    ∀ i j : Fin (d + 1),
      A i * A j = ∑ k : Fin (d + 1), (p i j k : ℝ) • A k

def schemeMetric (d : ℕ)
    (p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ) : Prop :=
  (∀ i j k : Fin (d + 1), p i j k ≠ 0 → k.val ≤ i.val + j.val) ∧
  (∀ i j : Fin (d + 1), (h : i.val + j.val ≤ d) →
    p i j ⟨i.val + j.val, by omega⟩ ≠ 0)

def schemePPolynomial (n d : ℕ)
    (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (E : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ)
    (P : Fin (d + 1) → Fin (d + 1) → ℝ)
    (q : Fin (d + 1) → Polynomial ℝ),
    (∀ j : Fin (d + 1), E j * E j = E j ∧ E j ≠ 0) ∧
    (∀ j k : Fin (d + 1), j ≠ k → E j * E k = 0) ∧
    (∑ j : Fin (d + 1), E j) = 1 ∧
    (∀ j : Fin (d + 1), ∃ c : Fin (d + 1) → ℝ, E j = ∑ i : Fin (d + 1), c i • A i) ∧
    (∀ i : Fin (d + 1), A i = ∑ j : Fin (d + 1), P j i • E j) ∧
    (∀ k : Fin (d + 1), (q k).natDegree = k.val ∧
      ∀ i : Fin (d + 1), P k i = (q k).eval (P i 1))

def distanceRegular (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧
  ∃ b c : ℕ → ℕ,
    ∀ i : ℕ, ∀ u v : Fin n, G.dist u v = i →
      {w : Fin n | G.Adj v w ∧ G.dist u w = i - 1}.ncard = c i ∧
      {w : Fin n | G.Adj v w ∧ G.dist u w = i + 1}.ncard = b i

def schemeFromDRG (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ G : SimpleGraph (Fin n),
    distanceRegular n G ∧
    (∀ u v : Fin n, G.dist u v ≤ d) ∧
    (∃ u v : Fin n, G.dist u v = d) ∧
    ∀ i : Fin (d + 1), ∀ u v : Fin n,
      A i u v = if G.dist u v = i.val then 1 else 0

def claim_1 : Prop :=
  ∀ (n d : ℕ) (A : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ),
    assocScheme n d A →
    ∀ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℤ,
      (∀ i j : Fin (d + 1),
        A i * A j = ∑ k : Fin (d + 1), (p i j k : ℝ) • A k) →
      List.TFAE
        [schemeMetric d p,
         schemePPolynomial n d A,
         schemeFromDRG n d A]

end Audit.A3528s12
