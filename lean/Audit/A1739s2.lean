import Mathlib

set_option autoImplicit false

namespace Audit.A1739s2

def mgAdj {V E : Type} (ends : E → V × V) (e : E) (a b : V) : Prop :=
  ends e = (a, b) ∨ ends e = (b, a)
def mgStep {V E : Type} (ends : E → V × V) (P : E → Prop) (a b : V) : Prop :=
  ∃ e, P e ∧ mgAdj ends e a b
noncomputable def mgTauInd {V E : Type} (ends : E → V × V) (S : Finset V) : Nat :=
  Nat.card { T : Finset E // (∀ e ∈ T, Prod.fst (ends e) ∈ S ∧ Prod.snd (ends e) ∈ S) ∧ Finset.card T + 1 = Finset.card S ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (mgStep ends (fun e => e ∈ T)) x y }
def mgConnected {V E : Type} (ends : E → V × V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen (mgStep ends (fun _ => True)) x y
def mgLoopless {V E : Type} (ends : E → V × V) : Prop :=
  ∀ e : E, Prod.fst (ends e) ≠ Prod.snd (ends e)
def mgInC {V E : Type} (ends : E → V × V) (u : V) (i : Nat) (S : Finset V) : Prop :=
  1 ≤ i ∧ i ≤ Nat.card V - 2 ∧ u ∈ S ∧ Finset.card S = i ∧
  (∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (mgStep ends (fun e => Prod.fst (ends e) ∈ S ∧ Prod.snd (ends e) ∈ S)) x y) ∧
  (∀ v : V, v ∉ S → ∃ e : E, ∃ w : V, w ∉ S ∧ w ≠ v ∧ mgAdj ends e v w)
def endsW5p : (Fin 5 ⊕ (Fin 5 × Fin 2)) → Option (Fin 5) × Option (Fin 5)
  | Sum.inl i => (Option.some i, Option.some (i + 1))
  | Sum.inr p => (Option.none, Option.some (Prod.fst p))
def centerW5p : Option (Fin 5) :=
  Option.none
def claim_1 : Prop :=
  mgLoopless endsW5p ∧ mgConnected endsW5p ∧
  (∀ S : Finset (Option (Fin 5)), mgInC endsW5p centerW5p 4 S →
    mgTauInd endsW5p S = 4 * 3 ^ 2 - 2 - 2 ∧ mgTauInd endsW5p S = 32)

end Audit.A1739s2
