import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s55

structure SignedGraph (V : Type) where
  adj : V → V → Prop
  sign : V → V → ℤ

noncomputable def allPositive {V : Type} (G : V → V → Prop) : SignedGraph V where
  adj := G
  sign := fun u v =>
    @ite ℤ (G u v) (@Classical.propDecidable (G u v)) (1 : ℤ) 0

def BetaAdj {ν : ℕ} {V : Fin ν → Type}
    (S : ∀ i, SignedGraph (V i)) (β : Fin ν → Bool) (u v : ∀ i, V i) : Prop :=
  ∀ i, if β i then (S i).adj (u i) (v i) else u i = v i

def BetaSign {ν : ℕ} {V : Fin ν → Type}
    (S : ∀ i, SignedGraph (V i)) (β : Fin ν → Bool) (u v : ∀ i, V i) : ℤ :=
  (Finset.univ : Finset (Fin ν)).prod
    (fun i => if β i then (S i).sign (u i) (v i) else (1 : ℤ))

noncomputable def BetaSignedEntry {ν : ℕ} {V : Fin ν → Type}
    (S : ∀ i, SignedGraph (V i)) (β : Fin ν → Bool) (u v : ∀ i, V i) : ℤ :=
  @ite ℤ (BetaAdj S β u v) (@Classical.propDecidable (BetaAdj S β u v))
    (BetaSign S β u v) 0

noncomputable def nepsSigned {ν : ℕ} {V : Fin ν → Type}
    (S : ∀ i, SignedGraph (V i)) (B : Finset (Fin ν → Bool)) :
    SignedGraph (∀ i, V i) where
  adj := fun u v => ∃ β ∈ B, BetaAdj S β u v
  sign := fun u v => B.sum (fun β => BetaSignedEntry S β u v)

def nepsUnsignedAdj {ν : ℕ} {V : Fin ν → Type}
    (G : ∀ i, SimpleGraph (V i)) (B : Finset (Fin ν → Bool))
    (u v : ∀ i, V i) : Prop :=
  ∃ β ∈ B, ∀ i, if β i then (G i).Adj (u i) (v i) else u i = v i

def IsBasis {ν : ℕ} (B : Finset (Fin ν → Bool)) : Prop :=
  (∃ β, β ∈ B) ∧
  (∀ β ∈ B, β ≠ (fun _ : Fin ν => false)) ∧
  (∀ i : Fin ν, ∃ β ∈ B, β i = true)

def claim_1 : Prop :=
  ∀ {ν : ℕ} {V : Fin ν → Type}
    (hF : ∀ i, Fintype (V i))
    (G : ∀ i, SimpleGraph (V i))
    (B : Finset (Fin ν → Bool)),
    IsBasis B →
    nepsSigned (ν := ν) (V := V)
        (fun i => allPositive (fun u v => (G i).Adj u v)) B =
      allPositive (nepsUnsignedAdj (ν := ν) (V := V) G B)

end Audit.A3636s55
