import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s137

abbrev GF4 := QuadraticAlgebra (ZMod 2) 1 1

instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

instance : Fintype GF4 :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm

def conj4 (x : GF4) : GF4 := x ^ 2

noncomputable def gDagger (n : ℕ) (κ : GF4) (g : Polynomial GF4) : Polynomial GF4 :=
  Polynomial.C (κ * conj4 (g.coeff 0)) +
    ∑ j ∈ Finset.Ico 1 n, Polynomial.C (conj4 (g.coeff (n - j))) * Polynomial.X ^ j

noncomputable def modPoly (n : ℕ) (κ : GF4) : Polynomial GF4 :=
  Polynomial.X ^ n - Polynomial.C κ

noncomputable def quotMk (n : ℕ) (κ : GF4) :
    Polynomial GF4 →+* Polynomial GF4 ⧸ Ideal.span ({modPoly n κ} : Set (Polynomial GF4)) :=
  Ideal.Quotient.mk (Ideal.span ({modPoly n κ} : Set (Polynomial GF4)))

noncomputable def gBarInv (n : ℕ) (κ : GF4) (g : Polynomial GF4) :
    Polynomial GF4 ⧸ Ideal.span ({modPoly n κ} : Set (Polynomial GF4)) :=
  let xInv := quotMk n κ (Polynomial.C κ⁻¹ * Polynomial.X ^ (n - 1))
  ∑ j ∈ Finset.range n, quotMk n κ (Polynomial.C (conj4 (g.coeff j))) * xInv ^ j

def claim_1 : Prop :=
  ∀ (n : ℕ), Odd n →
    ∀ (κ : GF4), κ ≠ 0 →
      ∀ (g : Polynomial GF4), (∀ j : ℕ, n ≤ j → g.coeff j = 0) →
        quotMk n κ (gDagger n κ g) = gBarInv n κ g

end Audit.A4037s137
