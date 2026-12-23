import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3804s38

noncomputable def IsLinearized (Fq K : Type) [Field Fq] [Fintype Fq] [Field K]
    (p : Polynomial K) : Prop :=
  ∃ (s : Finset ℕ) (a : ℕ → K),
    p = Finset.sum s (fun i =>
      Polynomial.C (a i) *
        Polynomial.X ^ ((Fintype.card Fq) ^ i))

noncomputable def subspaceProduct (Fq K : Type) [Field Fq] [Field K] [Algebra Fq K]
    (V : Submodule Fq K) (hV : Finite V) : Polynomial K :=
  letI : Finite V := hV
  letI : Fintype V := Fintype.ofFinite V
  Finset.prod Finset.univ (fun β : V =>
    Polynomial.X - Polynomial.C (β.1 : K))

def claim_1 : Prop :=
  ∀ (Fq K : Type) [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K]
    (n : ℕ) (V : Submodule Fq K) (hV : Finite V),
    Module.finrank Fq V = n →
    Polynomial.Monic (subspaceProduct Fq K V hV) ∧
      IsLinearized Fq K (subspaceProduct Fq K V hV)

end Audit.A3804s38
