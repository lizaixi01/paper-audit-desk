import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2992s13

noncomputable def hWt {K : Type} [Field K] {m : ℕ} (c : Fin m → K) : ℕ :=
  @Finset.card _ (@Finset.filter _ (fun i => c i ≠ 0) (Classical.decPred _) Finset.univ)

def hGRS {K : Type} [Field K] {n : ℕ} (k : ℕ) (γ w : Fin n → K) :
    Submodule K (Fin n → K) :=
  Submodule.span K (Set.range (fun j : Fin k => fun i : Fin n => γ i * w i ^ (j : ℕ)))

def hConj {K : Type} [Field K] (q : ℕ) (a : K) : K := a ^ q

def hIsMDS {K : Type} [Field K] {m : ℕ} (C : Submodule K (Fin m → K))
    (k d : ℕ) : Prop :=
  Module.finrank K C = k ∧
  (∀ c ∈ C, c ≠ 0 → d ≤ hWt c) ∧
  (∃ c ∈ C, c ≠ 0 ∧ hWt c = d)

def hParityCheck {K : Type} [Field K] {r m : ℕ}
    (H : Matrix (Fin r) (Fin m) K) (C : Submodule K (Fin m → K)) : Prop :=
  ∀ y : Fin m → K, y ∈ C ↔ ∀ i : Fin r, ∑ j : Fin m, H i j * y j = 0

def hDagger {K : Type} [Field K] (q : ℕ) {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) : Matrix (Fin m) (Fin r) K :=
  fun i j => hConj q (A j i)

def hEAQECC (q n k d c : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K),
    Fintype.card K = q ^ 2 ∧
    ∃ (D : Submodule K (Fin n → K)) (H : Matrix (Fin (n - Module.finrank K D)) (Fin n) K),
      hParityCheck H D ∧
      (∀ y ∈ D, y ≠ 0 → d ≤ hWt y) ∧
      (∃ y ∈ D, y ≠ 0 ∧ hWt y = d) ∧
      k + n = 2 * Module.finrank K D + c ∧
      Matrix.rank (H * hDagger q H) = c

def claim_1 : Prop :=
  ∀ (q : ℕ), IsPrimePow q → 2 < q →
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
  ∀ (n k : ℕ), 1 ≤ n → n ≤ q ^ 2 →
  ∀ (C : Submodule K (Fin n → K)),
    hIsMDS C k (n - k + 1) →
    (∃ γ w : Fin n → K, (∀ i, γ i ≠ 0) ∧ Function.Injective w ∧ C = hGRS k γ w) →
    (∀ u : Fin n → K, (∀ w ∈ C, ∑ i : Fin n, u i * hConj q (w i) = 0) → u ∈ C) →
    ∃ (β v : Fin n → K),
      (∀ i, β i ≠ 0) ∧ Function.Injective v ∧
      (∀ u : Fin n → K,
        (∀ w ∈ C, ∑ i : Fin n, u i * hConj q (w i) = 0) ↔ u ∈ hGRS (n - k) β v) ∧
      (let x : Fin n → K := fun i => β i * v i ^ (n - k);
       ∀ α : K, α ≠ 0 → α ^ (q + 1) ≠ -(∑ i : Fin n, x i * hConj q (x i)) →
        let H' : Matrix (Fin (n - k + 1)) (Fin (n + 1)) K := fun i =>
          if i = Fin.last (n - k) then Fin.cons α x
          else Fin.cons 0 (fun j => β j * v j ^ (i : ℕ));
        (∃ C' : Submodule K (Fin (n + 1) → K),
            hParityCheck H' C' ∧ hIsMDS C' k (n - k + 2)) ∧
        Matrix.rank (H' * hDagger q H') = 1 ∧
        hEAQECC q (n + 1) (2 * k - n) (n - k + 2) 1 ∧
        hEAQECC q (n + 1) 1 (k + 1) (2 * k - n - 1))

end Audit.A2992s13
