import Mathlib.Topology.UnitInterval

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5510s10

abbrev Grade := ↥unitInterval

-- Section 2, the four t-norm laws and the two enrichment axioms.
def isNorm (t : Grade → Grade → Grade) : Prop :=
  (∀ x y, t x y = t y x) ∧
  (∀ x y z w, x ≤ z → y ≤ w → t x y ≤ t z w) ∧
  (∀ x y z, t x (t y z) = t (t x y) z) ∧
  (∀ x, t x ⊤ = x)

variable {X D : Type}

def enriched (t : Grade → Grade → Grade) (a : X → X → Grade) : Prop :=
  (∀ x, a x x = ⊤) ∧ (∀ x y z, t (a y z) (a x y) ≤ a x z)

noncomputable def tailValue [Preorder D] (f : D → Grade) : Grade :=
  ⨆ i : D, ⨅ j : {j : D // i ≤ j}, f j.val

def cauchyNet (a : X → X → Grade) [Preorder D] (u : D → X) : Prop :=
  (⨆ i : D, ⨅ j : {j : D // i ≤ j}, ⨅ k : {k : D // i ≤ k}, a (u j.val) (u k.val)) = ⊤

def isBilimit (a : X → X → Grade) [Preorder D] (u : D → X) (b : X) : Prop :=
  ∀ x, tailValue (fun i => a x (u i)) = a x b ∧
    tailValue (fun i => a (u i) x) = a b x

def completeByNets (a : X → X → Grade) : Prop :=
  ∀ (I : Type) [Preorder I], Nonempty I → (∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) →
    ∀ u : I → X, cauchyNet a u → ∃ b, isBilimit a u b

-- Eventual membership in every basic symmetric ball containing b.
def ballLimit (a : X → X → Grade) (u : ℕ → X) (b : X) : Prop :=
  ∀ (x : X) (r : Grade), r < ⊤ → r < min (a x b) (a b x) →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → r < min (a x (u n)) (a (u n) x)

-- Theorem 4.6 states uniqueness, without assuming separation.
def claim_1 : Prop :=
  ∀ t, isNorm t → ∀ (Y : Type) (a : Y → Y → Grade), enriched t a →
    (completeByNets a ↔ ∀ u : ℕ → Y, cauchyNet a u → ∃! b, ballLimit a u b)

end Audit.A5510s10
