import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2789s3

def IsMonomialIdeal {k : Type*} [CommRing k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) : Prop :=
  ∀ f ∈ I, ∀ u ∈ MvPolynomial.support f,
    MvPolynomial.monomial u (1 : k) ∈ I

def dotR {n : ℕ} (u α : Fin n → ℝ) : ℝ := ∑ i, u i * α i

def newtonPoly {k : Type*} [CommRing k] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) k)) : Set (Fin n → ℝ) :=
  (convexHull ℝ) {u : Fin n → ℝ |
    ∃ v : (Fin n →₀ ℕ), MvPolynomial.monomial v (1 : k) ∈ I ∧
      u = fun i => ((v i : ℕ) : ℝ)}

def polySeq {k : Type*} [CommRing k] {n : ℕ}
    (a : ℕ → Ideal (MvPolynomial (Fin n) k)) : Set (Fin n → ℝ) :=
  closure (⋃ m ∈ {m : ℕ | 1 ≤ m},
    {p : Fin n → ℝ | ∃ q ∈ newtonPoly (a m), p = ((m : ℕ) : ℝ)⁻¹ • q})

noncomputable def valMono {k : Type*} [CommRing k] {n : ℕ}
    (α : Fin n → ℝ) (I : Ideal (MvPolynomial (Fin n) k)) : ℝ :=
  sInf {r : ℝ |
    ∃ v : (Fin n →₀ ℕ), MvPolynomial.monomial v (1 : k) ∈ I ∧
      r = dotR (fun i => ((v i : ℕ) : ℝ)) α}

noncomputable def valSeq {k : Type*} [CommRing k] {n : ℕ}
    (α : Fin n → ℝ) (a : ℕ → Ideal (MvPolynomial (Fin n) k)) : ℝ :=
  sInf {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ r = valMono α (a m) / ((m : ℕ) : ℝ)}

def claim_1 : Prop :=
  ∀ (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (a : ℕ → Ideal (MvPolynomial (Fin n) k)),
    (∀ m : ℕ, 1 ≤ m → IsMonomialIdeal (a m)) →
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q → a p * a q ≤ a (p + q)) →
    (∃ m : ℕ, 1 ≤ m ∧ a m ≠ ⊥) →
    ∀ α : Fin n → ℝ, (∀ i, 0 ≤ α i) →
      (valSeq α a = sInf {r : ℝ | ∃ u ∈ polySeq a, r = dotR u α}) ∧
      (polySeq a = {u : Fin n → ℝ |
        (∀ i, 0 ≤ u i) ∧
        ∀ β : Fin n → ℝ, (∀ i, 0 ≤ β i) → dotR u β ≥ valSeq β a})

end Audit.A2789s3
