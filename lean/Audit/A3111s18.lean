import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s18

def claimConn {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

noncomputable def claimEdgeCount {V : Type*} [LinearOrder V] (G : SimpleGraph V) : ℕ :=
  Nat.card {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}

noncomputable def claimInternalEdgeCount {V : Type*} [LinearOrder V] (G : SimpleGraph V) (C : Set V) : ℕ :=
  Nat.card {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1 ∈ C ∧ p.2 ∈ C}

noncomputable def claimIsTreeComponent {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) : Prop :=
  claimInternalEdgeCount G {w : V | claimConn G v w} + 1 =
    Nat.card {w : V // claimConn G v w}

def claimIsBipartiteComponent {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ c : {w : V // claimConn G v w} → Bool,
    ∀ x y : {w : V // claimConn G v w}, G.Adj x.1 y.1 → c x ≠ c y

noncomputable def claimIsUnicyclicComponent {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) : Prop :=
  claimInternalEdgeCount G {w : V | claimConn G v w} =
    Nat.card {w : V // claimConn G v w}

noncomputable def claimIsEvenUnicyclicComponent {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) : Prop :=
  claimIsUnicyclicComponent G v ∧ claimIsBipartiteComponent G v

noncomputable def claimIsOddUnicyclicComponent {V : Type*} [LinearOrder V] (G : SimpleGraph V) (v : V) : Prop :=
  claimIsUnicyclicComponent G v ∧ ¬ claimIsBipartiteComponent G v

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    claimEdgeCount G = n →
      ((∃ v : Fin n, claimIsTreeComponent G v) ∨
       ((∀ v : Fin n, claimIsUnicyclicComponent G v) ∧
        (∃ v : Fin n, claimIsEvenUnicyclicComponent G v)) ∨
       (∀ v : Fin n, claimIsOddUnicyclicComponent G v))

end Audit.A3111s18
