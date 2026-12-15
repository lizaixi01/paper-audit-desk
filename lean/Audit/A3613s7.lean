import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s7

structure Graph where
  V : Type
  adj : V → V → Bool

def Simple (G : Graph) : Prop :=
  ∀ v : G.V, G.adj v v = false

def Undirected (G : Graph) : Prop :=
  ∀ v w : G.V, G.adj v w = G.adj w v

def Bipartite (G : Graph) : Prop :=
  ∃ c : G.V → Bool, ∀ v w : G.V,
    G.adj v w = true → c v ≠ c w

def Regular (G : Graph) [Fintype G.V] (d : ℕ) : Prop :=
  ∀ v : G.V,
    ((Finset.univ.filter (fun w : G.V => G.adj v w = true)).card : ℕ) = d

def Hom (G H : Graph) [Fintype G.V] [Fintype H.V] [DecidableEq G.V] : Finset (G.V → H.V) :=
  Finset.univ.filter (fun f : G.V → H.V =>
    ∀ v w : G.V, G.adj v w = true → H.adj (f v) (f w) = true)

def completeBipartite (d : ℕ) : Graph where
  V := Fin (2 * d)
  adj := fun v w => decide (v.val < d) != decide (w.val < d)

instance instFintypeCompleteBipartite (d : ℕ) : Fintype (completeBipartite d).V :=
  inferInstanceAs (Fintype (Fin (2 * d)))

instance instDecidableEqCompleteBipartite (d : ℕ) : DecidableEq (completeBipartite d).V :=
  inferInstanceAs (DecidableEq (Fin (2 * d)))

def claim_1 : Prop :=
  ∀ (G H : Graph) [Fintype G.V] [Fintype H.V] [DecidableEq G.V]
    (d N : ℕ) (hd : 0 < d)
    (hN : N = Fintype.card G.V)
    (hsimple : Simple G)
    (hundirected : Undirected G)
    (hbipartite : Bipartite G)
    (hregular : Regular G d),
    ((Hom G H).card : ℝ) ≤
      Real.rpow ((Hom (completeBipartite d) H).card : ℝ)
        ((N : ℝ) / (2 * d))

end Audit.A3613s7
