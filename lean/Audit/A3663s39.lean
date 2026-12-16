import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3663s39

def HasLocRep {n k : ℕ} {F : Type} [Field F] [DecidableEq F]
    (c : Fin n → (Fin k → F)) (i : Fin n) (r : ℕ) : Prop :=
  ∃ L : Finset (Fin n), ∃ lam : Fin n → F,
    i ∉ L ∧ L.card = r ∧ c i = ∑ j ∈ L, lam j • c j

noncomputable def locVal {n k : ℕ} {F : Type} [Field F] [DecidableEq F]
    (c : Fin n → (Fin k → F)) (i : Fin n) : ℕ :=
  sInf {r : ℕ | HasLocRep c i r}

def suppFinset {k : ℕ} {F : Type} [Zero F] [DecidableEq F]
    (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun a => v a ≠ 0)

def PrimePowNat (q : ℕ) : Prop :=
  ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ p ^ e = q

def claim_1 : Prop :=
  ∀ (n k d r q : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F],
    PrimePowNat q → Fintype.card F = q →
    0 < r → r < k → r ∣ k → d < r + 3 →
    (n : ℤ) = (k : ℤ) + ((k / r : ℕ) : ℤ) + (d : ℤ) - 2 →
    ∀ c : Fin n → (Fin k → F),
      Function.Injective c →
      (∀ S : Finset (Fin n),
        (Module.finrank F (Submodule.span F (c '' (S : Set (Fin n)))) : ℤ)
          ≤ (k : ℤ) - 1 →
        (S.card : ℤ) ≤ (n : ℤ) - (d : ℤ)) →
      (∃ e : Fin k → Fin n, Function.Injective e ∧
        ∀ a : Fin k, c (e a) = Pi.single a 1) →
      (∃ I : Finset (Fin n),
        (∀ i ∈ I, locVal c i ≤ r) ∧
        Module.finrank F (Submodule.span F (c '' (I : Set (Fin n)))) = k) →
      ∃ I : Finset (Fin n), ∃ P : Finset (Fin n), ∃ Q : Finset (Fin n),
        I.card = k ∧ P.card = k / r ∧ (Q.card : ℤ) = (d : ℤ) - 2 ∧
        Disjoint I P ∧ Disjoint I Q ∧ Disjoint P Q ∧
        I ∪ P ∪ Q = Finset.univ ∧
        (∃ e : Fin k → Fin n, Function.Injective e ∧
          (∀ a : Fin k, c (e a) = Pi.single a 1) ∧
          (∀ i : Fin n, i ∈ I ↔ i ∈ Set.range e)) ∧
        (∀ i ∈ P, (suppFinset (c i)).card = r) ∧
        (∀ i ∈ P, ∀ j ∈ P, i ≠ j →
          Disjoint (suppFinset (c i)) (suppFinset (c j))) ∧
        (∀ a : Fin k, ∃ i ∈ P, a ∈ suppFinset (c i)) ∧
        (∀ i ∈ Q, ∀ a : Fin k, c i a ≠ 0) ∧
        ∀ i ∈ Q,
          ∃ L : Finset (Fin n), ∃ lam : Fin n → F,
            i ∉ L ∧ L.card = locVal c i ∧
            c i = ∑ j ∈ L, lam j • c j

end Audit.A3663s39
