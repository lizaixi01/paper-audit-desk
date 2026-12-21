import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8997

def HasSubgraph {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ f : β → α, Function.Injective f ∧ ∀ a b : β, H.Adj a b → G.Adj (f a) (f b)

def forestVertex (ks : List ℕ) := Σ i : Fin ks.length, Fin (ks.get i)

def forestRel (ks : List ℕ) (a b : forestVertex ks) : Prop :=
  a.1 = b.1 ∧ a.2.val + 1 = b.2.val

def forestG (ks : List ℕ) : SimpleGraph (forestVertex ks) := SimpleGraph.fromRel (forestRel ks)

noncomputable def exN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

noncomputable def exConN (n : ℕ) {β : Type} (H : SimpleGraph β) : ℕ := by
  classical
  exact Nat.findGreatest (fun e => ∃ G : SimpleGraph (Fin n), G.Connected ∧ ¬ HasSubgraph G H ∧ Nat.card G.edgeSet = e) (n.choose 2)

def bracketThree (n m l : ℕ) : ℕ :=
  if n ≤ m - 1 then n.choose 2
  else (m - 1).choose 2 + ((n - (m - 1)) / (l - 1)) * (l - 1).choose 2 +
    ((n - (m - 1)) % (l - 1)).choose 2

def bracketTwo (n m : ℕ) : ℕ :=
  (m / 2 - 1).choose 2 + ((m - 2) / 2) * (n - m / 2 + 1)

noncomputable def oddCount (ks : List ℕ) : ℕ := by
  classical
  exact (ks.filter fun k => decide (Odd k)).length

def claim_1 : Prop :=
  ∀ (s km n : ℕ) (ls : Fin s → List ℕ) (ns : Fin s → ℕ),
    0 < s →
    3 ≤ km →
    (∀ i, 0 < (ls i).length) →
    (∀ i, (ls i).Pairwise (fun a b => b ≤ a)) →
    (∀ i, ∀ x ∈ ls i, km ≤ x) →
    oddCount ((List.ofFn ls).flatten ++ [km]) ≤ 1 →
    (∀ i, (ls i).sum ≤ ns i) →
    (∑ i, ns i) ≤ n →
      (∑ i, exConN (ns i) (forestG (ls i ++ [km]))) +
        exN (n - ∑ i, ns i) (SimpleGraph.pathGraph km) ≤
        max (bracketThree n ((∑ i, (ls i).sum) + km) km)
            (bracketTwo n ((∑ i, (ls i).sum) + km))

end Audit.A8997
