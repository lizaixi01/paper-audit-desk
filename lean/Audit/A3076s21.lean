import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s21

structure BipartiteGraph where
  left : Finset ℕ
  right : Finset ℕ
  adj : ℕ → ℕ → Prop

def singleEdge : BipartiteGraph where
  left := {0}
  right := {1}
  adj := fun a b => a = 0 ∧ b = 1

def neighbors (G : BipartiteGraph) (a : ℕ) : Set ℕ := {b | G.adj a b}

inductive TreeArrangeable : BipartiteGraph → Prop
  | base : TreeArrangeable singleEdge
  | op1 (G : BipartiteGraph) (hG : TreeArrangeable G) (v : ℕ) (hv : v ∈ G.left)
      (w : ℕ) (hw : w ∉ G.right) :
      TreeArrangeable {
        left := G.left
        right := insert w G.right
        adj := fun a b => G.adj a b ∨ (a = v ∧ b = w) }
  | op2 (G : BipartiteGraph) (hG : TreeArrangeable G) (v : ℕ) (hv : v ∈ G.left)
      (S : Set ℕ) (hS : S ⊆ neighbors G v) (w : ℕ) (hw : w ∉ G.left) :
      TreeArrangeable {
        left := insert w G.left
        right := G.right
        adj := fun a b => G.adj a b ∨ (a = w ∧ b ∈ S) }

def evenCycle (n : ℕ) : BipartiteGraph where
  left := Finset.image (fun i => 2 * i) (Finset.range n)
  right := Finset.image (fun i => 2 * i + 1) (Finset.range n)
  adj := fun a b =>
    (∃ i : ℕ, i < n ∧ a = 2 * i ∧ b = 2 * i + 1) ∨
    (∃ i : ℕ, i < n ∧ a = 2 * ((i + 1) % n) ∧ b = 2 * i + 1)

def claim_1 : Prop := ∀ n : ℕ, 2 ≤ n → TreeArrangeable (evenCycle n)

end Audit.A3076s21
