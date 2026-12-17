import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4033s21

def triples (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 n).powersetCard 3).filter (fun t => 2 ≤ (t ∩ Finset.Icc 1 3).card)

def endIndex (t : Finset ℕ) : ℕ :=
  ((Finset.range 4).filter (fun k => (t ∩ Finset.Icc 1 (2 * k)).card = k)).sup id

def modified (t : Finset ℕ) : Finset ℕ :=
  if t = Finset.Icc 2 4 then t
  else if 1 ∈ t then t
  else
    let a := Finset.Icc 1 (2 * endIndex t)
    (t \ a) ∪ (a \ t)

def claim_1 : Prop :=
  ∀ n : ℕ, 6 < n → (triples n).image modified = triples n

end Audit.A4033s21
