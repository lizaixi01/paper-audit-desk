import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1739s2

abbrev EdgeW5 : Type := Fin 5 ⊕ (Fin 2 × Fin 2) ⊕ Fin 3

def rimVertex (i : Fin 5) : Fin 6 :=
  ⟨i.val + 1, by have h := i.isLt; omega⟩

def nextRim (i : Fin 5) : Fin 5 :=
  ⟨(i.val + 1) % 5, Nat.mod_lt _ (by norm_num)⟩

def doubleRimVertex (p : Fin 2) : Fin 6 :=
  ⟨p.val + 1, by have h := p.isLt; omega⟩

def singleRimVertex (k : Fin 3) : Fin 6 :=
  ⟨k.val + 3, by have h := k.isLt; omega⟩

def endpointsW5 (e : EdgeW5) : Fin 6 × Fin 6 :=
  match e with
  | Sum.inl i => (rimVertex i, rimVertex (nextRim i))
  | Sum.inr (Sum.inl p) => (0, doubleRimVertex p.1)
  | Sum.inr (Sum.inr k) => (0, singleRimVertex k)

def stepW5 (F : Finset EdgeW5) (a b : Fin 6) : Prop :=
  ∃ e ∈ F, endpointsW5 e = (a, b) ∨ endpointsW5 e = (b, a)

def connectedOnW5 (F : Finset EdgeW5) (S : Finset (Fin 6)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (stepW5 F) a b

def edgesInsideW5 (e : EdgeW5) (S : Finset (Fin 6)) : Prop :=
  (endpointsW5 e).1 ∈ S ∧ (endpointsW5 e).2 ∈ S

def isSpanningTreeW5 (F : Finset EdgeW5) (S : Finset (Fin 6)) : Prop :=
  (∀ e ∈ F, edgesInsideW5 e S) ∧ F.card + 1 = S.card ∧ connectedOnW5 F S

noncomputable def tauOfInducedW5 (S : Finset (Fin 6)) : ℕ :=
  Nat.card {F : Finset EdgeW5 // isSpanningTreeW5 F S}

def stepInducedW5 (S : Finset (Fin 6)) (a b : Fin 6) : Prop :=
  a ∈ S ∧ b ∈ S ∧ stepW5 Finset.univ a b

def connectedInducedW5 (S : Finset (Fin 6)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (stepInducedW5 S) a b

def noIsolatedComplementW5 (S : Finset (Fin 6)) : Prop :=
  ∀ v : Fin 6, v ∉ S → ∃ e : EdgeW5, ∃ w : Fin 6,
    w ∉ S ∧ (endpointsW5 e = (v, w) ∨ endpointsW5 e = (w, v))

def inC4W5 (S : Finset (Fin 6)) : Prop :=
  (0 : Fin 6) ∈ S ∧ S ⊂ Finset.univ ∧ S.card = 4 ∧
    connectedInducedW5 S ∧ noIsolatedComplementW5 S

def claim_1 : Prop :=
  ∀ S : Finset (Fin 6), inC4W5 S →
    tauOfInducedW5 S = 4 * 3 ^ 2 - 2 - 2 ∧ tauOfInducedW5 S = 32

end Audit.A1739s2
