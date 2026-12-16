import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s1

noncomputable def shiftedPlus (hbar : ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  f (u + hbar / 2)

noncomputable def shiftedMinus (hbar : ℂ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  f (u - hbar / 2)

def ProportionalTo (f g : ℂ → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ u : ℂ, f u = c * g u

def IsPolynomialFunction (f : ℂ → ℂ) : Prop :=
  ∃ p : Polynomial ℂ, ∀ u : ℂ, f u = Polynomial.eval u p

def rowLengthOf (rows : List Nat) (a : Nat) : Nat :=
  (rows[a]?).getD (0 : Nat)

structure PartitionDiagram where
  lengthTotal : Nat
  rows : List Nat
  rows_sum : rows.sum = lengthTotal
  rows_antitone : ∀ i : Nat, rowLengthOf rows (i + 1) ≤ rowLengthOf rows i

def rowLength (d : PartitionDiagram) (a : Nat) : Nat :=
  rowLengthOf d.rows a

def OnVertex (d : PartitionDiagram) (a s : Nat) : Prop :=
  a ≤ d.rows.length ∧ s ≤ rowLength d a

def OnBoundary (d : PartitionDiagram) (a s : Nat) : Prop :=
  OnVertex d a s ∧ (s = rowLength d a ∨ a = d.rows.length)

def prefixBosonic (N a : Nat) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => i.val < a)

def prefixFermionic (M s : Nat) : Finset (Fin M) :=
  Finset.univ.filter (fun i : Fin M => i.val < s)

def distinguishedQ {N M : Nat}
    (q : (Finset (Fin N) × Finset (Fin M)) → ℂ → ℂ) (a s : Nat) : ℂ → ℂ :=
  q (prefixBosonic N a, prefixFermionic M s)

structure QSystem (d : PartitionDiagram) (N M : Nat) (hbar : ℂ) where
  q : (Finset (Fin N) × Finset (Fin M)) → ℂ → ℂ
  degree : (Finset (Fin N) × Finset (Fin M)) → Nat
  boundaryPoint : OnBoundary d N M
  diagramFitsInRectangle : ∀ a s : Nat, OnVertex d a s → a ≤ N ∧ s ≤ M
  distinguished_eq : ∀ a s : Nat,
    distinguishedQ q a s = q (prefixBosonic N a, prefixFermionic M s)
  distinguished_minimalDegree : ∀ (a s : Nat)
      (A : Finset (Fin N)) (J : Finset (Fin M)),
      A.card = a → J.card = s → a ≤ N → s ≤ M →
      degree (prefixBosonic N a, prefixFermionic M s) ≤ degree (A, J)
  bosonicQQ : ∀ (A : Finset (Fin N)) (alpha beta : Fin N) (J : Finset (Fin M)),
      alpha ∉ A → beta ∉ A → alpha ≠ beta →
      ProportionalTo
        (fun u : ℂ => q (insert alpha (insert beta A), J) u * q (A, J) u)
        (fun u : ℂ =>
          shiftedPlus hbar (q (insert alpha A, J)) u *
              shiftedMinus hbar (q (insert beta A, J)) u -
            shiftedMinus hbar (q (insert alpha A, J)) u *
              shiftedPlus hbar (q (insert beta A, J)) u)
  fermionicQQ : ∀ (A : Finset (Fin N)) (alpha : Fin N)
      (J : Finset (Fin M)) (beta : Fin M),
      alpha ∉ A → beta ∉ J →
      ProportionalTo
        (fun u : ℂ => q (insert alpha A, J) u * q (A, insert beta J) u)
        (fun u : ℂ =>
          shiftedPlus hbar (q (insert alpha A, insert beta J)) u *
              shiftedMinus hbar (q (A, J)) u -
            shiftedMinus hbar (q (insert alpha A, insert beta J)) u *
              shiftedPlus hbar (q (A, J)) u)
  homogeneousBoundary : ∀ u : ℂ, q (∅, ∅) u = Polynomial.eval u (Polynomial.X ^ d.lengthTotal)

def claim_1 : Prop :=
  ∀ (N M : Nat) (hbar : ℂ) (d : PartitionDiagram) (qs : QSystem d N M hbar),
    (∀ a s : Nat, OnVertex d a s →
      IsPolynomialFunction (distinguishedQ qs.q a s)) →
    (∀ a s : Nat, OnBoundary d a s →
      ∀ u : ℂ, distinguishedQ qs.q a s u = 1) →
    ∀ (A : Finset (Fin N)) (J : Finset (Fin M)),
      IsPolynomialFunction (qs.q (A, J))

end Audit.A3559s1
