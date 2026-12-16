import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s2

def isSubstr {α : Type} (s t : List α) : Prop :=
  ∃ p q, t = p ++ s ++ q

def properPfx {α : Type} (s t : List α) : Prop :=
  ∃ u, u ≠ [] ∧ t = s ++ u

def isSfx {α : Type} (s t : List α) : Prop :=
  ∃ u, t = u ++ s

def properSfx {α : Type} (s t : List α) : Prop :=
  ∃ u, u ≠ [] ∧ t = u ++ s

def Ep {α : Type} (hash dollar : α) (w : ℕ) (E : Set (List α)) : Set (List α) :=
  E ∪ {[hash], List.replicate w dollar}

def dictD {α : Type} (hash dollar : α) (w : ℕ) (E : Set (List α)) (T : List α) :
    Set (List α) :=
  {d | isSubstr d ([hash] ++ T ++ List.replicate w dollar) ∧
    (∃! p, properPfx p d ∧ p ∈ Ep hash dollar w E) ∧
    (∃! s, properSfx s d ∧ s ∈ Ep hash dollar w E) ∧
    (∀ u, isSubstr u d → u ∈ Ep hash dollar w E → properPfx u d ∨ properSfx u d)}

def setS {α : Type} (hash dollar : α) (w : ℕ) (E : Set (List α)) (T : List α) :
    Set (List α) :=
  {s | ∃ d ∈ dictD hash dollar w E T, isSfx s d ∧ w < s.length}

def overAlph {α : Type} (alph : Set α) (hash dollar : α) (l : List α) : Prop :=
  ∀ a ∈ l, a ∈ alph ∨ a = hash ∨ a = dollar

def claim_1 : Prop :=
  ∀ (α : Type) [LinearOrder α] (alph : Set α) (hash dollar : α) (w : ℕ)
    (E : Set (List α)) (T : List α),
    hash ≠ dollar →
    hash ∉ alph →
    dollar ∉ alph →
    (∀ a ∈ alph, hash < a) →
    (∀ a ∈ alph, dollar < a) →
    1 ≤ w →
    (∀ e ∈ E, e.length = w ∧ ∀ a ∈ e, a ∈ alph) →
    (∀ a ∈ T, a ∈ alph) →
    ∀ s ∈ setS hash dollar w E T,
    ∀ s' ∈ setS hash dollar w E T,
    List.Lex (fun a b => a < b) s s' →
    ∀ x x' : List α,
    overAlph alph hash dollar x →
    overAlph alph hash dollar x' →
    List.Lex (fun a b => a < b) (s ++ x) (s' ++ x')

end Audit.A3499s2
