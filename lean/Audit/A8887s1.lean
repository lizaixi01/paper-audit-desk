import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8887s1

noncomputable def matRank {K : Type} [Field K] {R C : Type} [Fintype R] [Fintype C]
    (A : Matrix R C K) : Nat :=
  Module.finrank K (Submodule.span K (Set.range (fun i : R => A i)))

noncomputable def pairSpan {K : Type} [Field K] {N n m : Nat}
    (A : Matrix (Fin N) (Fin n) K) (y : Matrix (Fin N) (Fin m) K) :
    Submodule K ((Fin n → K) × (Fin m → K)) :=
  Submodule.span K (Set.range (fun i : Fin N => (A i, y i)))

noncomputable def blockSpan {K : Type} [Field K] {n m d : Nat}
    (W : Matrix (Fin n) (Fin n) K) (r : Matrix (Fin n) (Fin m) K)
    (E : Matrix (Fin d) (Fin m) K) :
    Submodule K ((Fin n → K) × (Fin m → K)) :=
  Submodule.span K (Set.range (fun s : Fin n ⊕ Fin d =>
    match s with
    | Sum.inl i => (W i, r i)
    | Sum.inr j => ((0 : Fin n → K), E j)))

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (n m N : Nat), 0 < m →
    ∀ (A : Matrix (Fin N) (Fin n) K) (y : Matrix (Fin N) (Fin m) K),
      Module.finrank K (pairSpan A y) = N →
      let μ := n - matRank A
      let δ := N - matRank A
      ∃ (U : Finset (Fin n)),
      ∃ (e : Fin μ ≃ {i : Fin n // i ∈ U}),
      ∃ (L : Matrix (Fin n) (Fin μ) K),
      ∃ (E : Matrix (Fin δ) (Fin m) K),
      ∃ (r : Matrix (Fin n) (Fin m) K),
        let IU : Matrix (Fin n) (Fin μ) K :=
          fun i j => if i = (e j).1 then (1 : K) else 0;
        U.card = μ ∧
        Matrix.transpose IU * r = (0 : Matrix (Fin μ) (Fin m) K) ∧
        Matrix.transpose IU * L = -(1 : Matrix (Fin μ) (Fin μ) K) ∧
        matRank E = δ ∧
        blockSpan
          ((1 : Matrix (Fin n) (Fin n) K) + L * Matrix.transpose IU) r E
          = pairSpan A y

end Audit.A8887s1
