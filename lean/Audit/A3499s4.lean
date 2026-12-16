import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3499s4

inductive Ext (Sigma : Type) where
| hash : Ext Sigma
| dollar : Ext Sigma
| sigma : Sigma -> Ext Sigma

instance {Sigma : Type} [LinearOrder Sigma] : LT (Ext Sigma) where
  lt a b :=
    match a, b with
    | Ext.hash, Ext.dollar => True
    | Ext.hash, Ext.sigma _ => True
    | Ext.dollar, Ext.sigma _ => True
    | Ext.sigma x, Ext.sigma y => x < y
    | _, _ => False

inductive LexLt {Sigma : Type} [LinearOrder Sigma] : List (Ext Sigma) -> List (Ext Sigma) -> Prop where
| nil_cons (a : Ext Sigma) (t : List (Ext Sigma)) : LexLt [] (a :: t)
| cons_head {a b : Ext Sigma} (h : a < b) (t1 t2 : List (Ext Sigma)) : LexLt (a :: t1) (b :: t2)
| cons_tail (a : Ext Sigma) {t1 t2 : List (Ext Sigma)} (h : LexLt t1 t2) : LexLt (a :: t1) (a :: t2)

def extText {Sigma : Type} (w : Nat) (T : List Sigma) : List (Ext Sigma) :=
  Ext.hash :: ((T.map Ext.sigma) ++ List.replicate w Ext.dollar)

def ePrime {Sigma : Type} (w : Nat) (E : Set (List Sigma)) : Set (List (Ext Sigma)) :=
  {[Ext.hash], List.replicate w Ext.dollar} ∪ (fun e => e.map Ext.sigma) '' E

def isPrefixOf {Sigma : Type} (s d : List (Ext Sigma)) : Prop :=
  ∃ t, s ++ t = d

def isProperPrefixOf {Sigma : Type} (s d : List (Ext Sigma)) : Prop :=
  ∃ t, t ≠ [] ∧ s ++ t = d

def isSuffixOf {Sigma : Type} (s d : List (Ext Sigma)) : Prop :=
  ∃ t, t ++ s = d

def isProperSuffixOf {Sigma : Type} (s d : List (Ext Sigma)) : Prop :=
  ∃ t, t ≠ [] ∧ t ++ s = d

def isSubstringOf {Sigma : Type} (d t : List (Ext Sigma)) : Prop :=
  ∃ a b, a ++ d ++ b = t

def dSet {Sigma : Type} (w : Nat) (E : Set (List Sigma)) (T : List Sigma) : Set (List (Ext Sigma)) :=
  {d | isSubstringOf d (extText w T) ∧
    (∃! p, p ∈ ePrime w E ∧ isProperPrefixOf p d) ∧
    (∃! s, s ∈ ePrime w E ∧ isProperSuffixOf s d) ∧
    (∀ a y b, d = a ++ y ++ b -> y ∈ ePrime w E -> a = [] ∨ b = [])}

def sSet {Sigma : Type} (w : Nat) (E : Set (List Sigma)) (T : List Sigma) : Set (List (Ext Sigma)) :=
  {s | ∃ d, d ∈ dSet w E T ∧ isSuffixOf s d ∧ w < s.length}

noncomputable def fOf {Sigma : Type} (w : Nat) (E : Set (List Sigma)) (T : List Sigma) (x : List (Ext Sigma)) : List (Ext Sigma) := by
  classical
  exact if h : ∃ s, s ∈ sSet w E T ∧ isPrefixOf s x then Classical.choose h else []

def claim_1 : Prop :=
  ∀ (Sigma : Type) [LinearOrder Sigma] (w : Nat), 1 ≤ w ->
  ∀ (E : Set (List Sigma)), (∀ e ∈ E, e.length = w) ->
  ∀ (n : Nat) (T : List Sigma), T.length = n ->
  ∀ (x x' : List (Ext Sigma)),
    isSuffixOf x (extText w T) ->
    isSuffixOf x' (extText w T) ->
    w < x.length ->
    w < x'.length ->
    LexLt (fOf w E T x) (fOf w E T x') ->
    LexLt x x'

end Audit.A3499s4
