import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s27

open scoped BigOperators
def spin (b : Bool) : ℤ := if b then 1 else -1
def correlation (s : Fin 14 → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin (14-k),spin (s ⟨i.val,by omega⟩)*spin (s ⟨i.val+k,by omega⟩)
def energy (s : Fin 14 → Bool) : ℤ :=
  ∑ k ∈ Finset.Ico 1 14,(correlation s k)^2
def runs : List ℕ → Bool → List Bool
  | [],_ => []
  | k::ks,b => List.replicate k b ++ runs ks (!b)
def decode (r : List ℕ) (h : (runs r true).length=14) : Fin 14 → Bool :=
  fun i => (runs r true).get ⟨i.val,by rw [h];exact i.isLt⟩
def listed : List (Fin 14 → Bool) :=
  [decode [4,1,1,1,2,2,2,1] rfl,decode [6,2,2,1,1,1,1] rfl,
   decode [5,2,2,2,1,1,1] rfl,decode [3,3,1,1,1,2,1,2] rfl,
   decode [4,1,1,1,1,2,2,2] rfl,decode [4,2,2,1,1,1,1,2] rfl,
   decode [5,2,2,1,1,1,2] rfl,decode [5,3,1,1,1,2,1] rfl]
def reverseSpin (s : Fin 14 → Bool) (i : Fin 14) : Bool :=
  s ⟨14-1-i.val,by omega⟩
def negateSpin (s : Fin 14 → Bool) (i : Fin 14) : Bool := !s i
def alternateSpin (s : Fin 14 → Bool) (i : Fin 14) : Bool :=
  if i.val % 2 = 0 then !s i else s i
def reversal : Equiv.Perm (Fin 14 → Bool) :=
  ⟨reverseSpin,reverseSpin,by intro s;funext i;dsimp [reverseSpin];congr 1;apply Fin.ext;dsimp;omega,
    by intro s;funext i;dsimp [reverseSpin];congr 1;apply Fin.ext;dsimp;omega⟩
def negation : Equiv.Perm (Fin 14 → Bool) :=
  ⟨negateSpin,negateSpin,by intro s;funext i;simp [negateSpin],by intro s;funext i;simp [negateSpin]⟩
def alternation : Equiv.Perm (Fin 14 → Bool) :=
  ⟨alternateSpin,alternateSpin,by intro s;funext i;dsimp [alternateSpin];split_ifs <;> simp,
    by intro s;funext i;dsimp [alternateSpin];split_ifs <;> simp⟩
def symmetries : Subgroup (Equiv.Perm (Fin 14 → Bool)) :=
  Subgroup.closure ({reversal,negation,alternation} : Set (Equiv.Perm (Fin 14 → Bool)))
def claim_1 : Prop :=
  (∀ s : Fin 14 → Bool,19≤energy s) ∧
  (∀ s : Fin 14 → Bool,(∀ t,energy s≤energy t) →
    ∃ r∈listed,∃ g : symmetries,g.val r=s)

end Audit.A3489s27
