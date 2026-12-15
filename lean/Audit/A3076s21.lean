import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s21

structure BGraph where
  left : Finset ℕ
  right : Finset ℕ
  edges : Finset (ℕ × ℕ)

inductive TreeArrangeable : BGraph → Prop
  | singleEdge : TreeArrangeable ⟨{1}, {2}, {(1, 2)}⟩
  | addSecond (G : BGraph) (v w : ℕ) :
      TreeArrangeable G → v ∈ G.left → w ∉ G.left ∪ G.right →
      TreeArrangeable ⟨G.left, insert w G.right, insert (v, w) G.edges⟩
  | addFirst (G : BGraph) (u w : ℕ) (S : Finset ℕ) :
      TreeArrangeable G → u ∈ G.left → S ⊆ G.right →
      (∀ b ∈ S, (u, b) ∈ G.edges) → w ∉ G.left ∪ G.right →
      TreeArrangeable ⟨insert w G.left, G.right,
        G.edges ∪ S.image (fun b => (w, b))⟩

def evenCycle (n : ℕ) : BGraph :=
  { left := Finset.filter (fun i => i % 2 = 0) (Finset.range (2 * n))
    right := Finset.filter (fun i => i % 2 = 1) (Finset.range (2 * n))
    edges := Finset.filter
      (fun p : ℕ × ℕ => p.2 = (p.1 + 1) % (2 * n) ∨ p.1 = (p.2 + 1) % (2 * n))
      (Finset.product
        (Finset.filter (fun i => i % 2 = 0) (Finset.range (2 * n)))
        (Finset.filter (fun i => i % 2 = 1) (Finset.range (2 * n)))) }

def claim_1 : Prop := ∀ n : ℕ, 2 ≤ n → TreeArrangeable (evenCycle n)

end Audit.A3076s21
