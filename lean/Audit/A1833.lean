import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

set_option autoImplicit false

namespace Audit.A1833

inductive SeedTree (V : Type) where
  | leaf (value : V)
  | fork (left right : SeedTree V)

def leafOrder {V : Type} : SeedTree V → List V
  | .leaf v => [v]
  | .fork a b => leafOrder a ++ leafOrder b

def bracketBalanced {V : Type} : Nat → SeedTree V → Prop
  | 0, .leaf _ => True
  | h+1, .fork a b => bracketBalanced h a ∧ bracketBalanced h b
  | _, _ => False

def playingWinner {V : Type} (beats : V → V → Bool) : SeedTree V → V
  | .leaf v => v
  | .fork a b =>
    let x := playingWinner beats a
    let y := playingWinner beats b
    if beats x y then x else y

def binomialEmbedding {V : Type} (beats : V → V → Bool) : Nat → SeedTree V → V → Prop
  | 0, .leaf x, v => x=v
  | h+1, .fork a b, v =>
    ∃ w, binomialEmbedding beats h a v ∧ binomialEmbedding beats h b w ∧ beats v w = true
  | _, _, _ => False

def spansOnce {V : Type} (T : SeedTree V) : Prop :=
  (leafOrder T).Nodup ∧ ∀ v, v ∈ leafOrder T

def claim_1 : Prop :=
  ∀ (n h : Nat) (beats : Fin n → Fin n → Bool) (v : Fin n),
  (∀ a b, a ≠ b → beats a b = !beats b a) →
    ((∃ T, spansOnce T ∧ bracketBalanced h T ∧ playingWinner beats T = v) ↔
      ∃ T, spansOnce T ∧ binomialEmbedding beats h T v)

end Audit.A1833
