import Mathlib

set_option autoImplicit false

namespace Audit.A2370s1

open Classical

noncomputable def degreeNat {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  letI : DecidablePred (fun w => G.Adj v w) := fun _ => Classical.propDecidable _
  (Finset.univ.filter (fun w => G.Adj v w)).card

noncomputable def alphaMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    (if i = j then a * (degreeNat G i : ℝ) else 0) +
      (if G.Adj i j then 1 - a else 0)

noncomputable def alphaSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a : ℝ) : ℝ :=
  sSup ((fun x : ℝ => |x|) '' spectrum ℝ (alphaMatrix G a))

def HasMatchingOfSize {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : Fin k → V × V,
    (∀ i, G.Adj (f i).1 (f i).2) ∧
    (∀ i j, i ≠ j →
      (f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
      (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2)

noncomputable def matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  letI : DecidablePred (HasMatchingOfSize G) := fun _ => Classical.propDecidable _
  Nat.findGreatest (HasMatchingOfSize G) (Fintype.card V)

def attachPathsRel {V ι : Type*} (G : SimpleGraph V) (v : V) (len : ι → ℕ) :
    (V ⊕ (Σ i, Fin (len i))) → (V ⊕ (Σ i, Fin (len i))) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr ⟨i, j⟩ => x = v ∧ j.val = 0
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr ⟨i, j⟩, Sum.inr ⟨k, l⟩ => i = k ∧ j.val + 1 = l.val

noncomputable def attachPathsGraph {V ι : Type*} (G : SimpleGraph V) (v : V)
    (len : ι → ℕ) : SimpleGraph (V ⊕ (Σ i, Fin (len i))) :=
  SimpleGraph.fromRel (attachPathsRel G v len)

noncomputable def treeWithOnePendentPath {V : Type*} (G : SimpleGraph V) (v : V)
    (p : ℕ) : SimpleGraph (V ⊕ (Σ _ : Unit, Fin p)) :=
  attachPathsGraph G v (fun _ : Unit => p)

noncomputable def treeWithTwoPendentPaths {V : Type*} (G : SimpleGraph V) (v : V)
    (p : ℕ) :
    SimpleGraph (V ⊕ (Σ i : Fin 2, Fin (if i.val = 0 then 2 else p - 2))) :=
  attachPathsGraph G v (fun i : Fin 2 => if i.val = 0 then 2 else p - 2)

def claim_1 : Prop :=
  ∀ n p : ℕ, ∀ a : ℝ, ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (T1 : SimpleGraph V) (v : V),
    0 ≤ a → a ≤ 1 → T1.IsTree → Fintype.card V = n - p →
    matchingNumber (treeWithOnePendentPath T1 v p) =
        matchingNumber (treeWithTwoPendentPaths T1 v p) ∧
    alphaSpectralRadius (treeWithOnePendentPath T1 v p) a <
      alphaSpectralRadius (treeWithTwoPendentPaths T1 v p) a

end Audit.A2370s1
