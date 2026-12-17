import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s109

abbrev GF4 := QuadraticAlgebra (ZMod 2) 1 1

instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

instance : Fintype GF4 :=
  Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (1 : ZMod 2) 1).symm

def omega4 : GF4 := ⟨0, 1⟩

def embed2 (a : ZMod 2) : GF4 := ⟨a, 0⟩

def hammingWeight {α : Type} [Fintype α] (u : α → GF4) : ℕ :=
  (Finset.univ.filter (fun i : α => u i ≠ 0)).card

def dot2 {m : ℕ} (a v : Fin m → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, a i * v i

def gmVec {m : ℕ} (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (a : Fin m → ZMod 2) (c : GF4) : (Fin m → ZMod 2) → GF4 :=
  fun v => embed2 (dot2 a v) + omega4 * embed2 (dot2 (f a) v) + c

def gmCode {m : ℕ} (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    Finset ((Fin m → ZMod 2) → GF4) :=
  (Finset.univ.product Finset.univ).image (fun p : (Fin m → ZMod 2) × GF4 => gmVec f p.1 p.2)

noncomputable def weightEnum {α : Type} [Fintype α] (C : Finset (α → GF4)) :
    MvPolynomial (Fin 2) ℕ :=
  ∑ u ∈ C, MvPolynomial.X 0 ^ (Fintype.card α - hammingWeight u) *
    MvPolynomial.X 1 ^ (hammingWeight u)

def claim_1 : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (f : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)),
      (∀ a : Fin m → ZMod 2, a ≠ 0 → f a ≠ a) →
      weightEnum (gmCode f) =
        MvPolynomial.X 0 ^ (2 ^ m) +
        MvPolynomial.C (4 * (2 ^ m - 1)) *
          MvPolynomial.X 0 ^ (2 ^ (m - 2)) * MvPolynomial.X 1 ^ (3 * 2 ^ (m - 2)) +
        MvPolynomial.C 3 * MvPolynomial.X 1 ^ (2 ^ m)

end Audit.A4037s109
