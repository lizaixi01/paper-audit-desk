import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s46

open Classical
open scoped Classical BigOperators

def isIndep {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

noncomputable def deg {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ u : V, if G.Adj v u then 1 else 0

noncomputable def indSetCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  ∑ S : Finset V, if isIndep G S then 1 else 0

noncomputable def isoCount {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ v : V, if deg G v = 0 then 1 else 0

def completeBipartiteGraph (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  SimpleGraph.fromRel (fun x y =>
    match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False)

noncomputable def edgeProd {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ∏ p : V × V,
    if (Fintype.equivFin V p.1).val < (Fintype.equivFin V p.2).val ∧ G.Adj p.1 p.2 then
      Real.rpow (indSetCount (completeBipartiteGraph (deg G p.1) (deg G p.2)) : ℝ)
        ((1 : ℝ) / ((deg G p.1 : ℝ) * (deg G p.2 : ℝ)))
    else 1

noncomputable def j {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  (2 : ℝ) ^ (isoCount G) * edgeProd G

noncomputable def degLeft {A B : Type} [Fintype B]
    (R : A → B → Prop) (a : A) : ℕ :=
  ∑ b : B, if R a b then 1 else 0

noncomputable def degRight {A B : Type} [Fintype A]
    (R : A → B → Prop) (b : B) : ℕ :=
  ∑ a : A, if R a b then 1 else 0

noncomputable def isoLeft {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) : ℕ :=
  ∑ a : A, if degLeft R a = 0 then 1 else 0

noncomputable def isoRight {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) : ℕ :=
  ∑ b : B, if degRight R b = 0 then 1 else 0

noncomputable def biPoly {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (R : A → B → Prop) (lam mu : ℝ) : ℝ :=
  ∑ SA : Finset A, ∑ SB : Finset B,
    if (∀ a ∈ SA, ∀ b ∈ SB, ¬ R a b) then
      lam ^ SA.card * mu ^ SB.card
    else 0

noncomputable def biPlus {A B : Type} [Fintype A] [Fintype B]
    (R : A → B → Prop) (lam mu : ℝ) : ℝ :=
  ((1 + lam) ^ (isoLeft R)) * ((1 + mu) ^ (isoRight R)) *
    ∏ a : A, ∏ b : B,
      if R a b then
        Real.rpow
          (((1 + mu) ^ (degLeft R a)) + ((1 + lam) ^ (degRight R b)) - 1)
          ((1 : ℝ) / ((degLeft R a : ℝ) * (degRight R b : ℝ)))
      else 1

def graphSum {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) :=
  SimpleGraph.fromRel (fun x y =>
    match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inr u, Sum.inr v => H.Adj u v
    | _, _ => False)

def biSum {A B C D : Type} (R : A → B → Prop) (Q : C → D → Prop)
    (x : A ⊕ C) (y : B ⊕ D) : Prop :=
  match x, y with
  | Sum.inl a, Sum.inl b => R a b
  | Sum.inr a, Sum.inr b => Q a b
  | _, _ => False

def claim_1 : Prop :=
  (∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      indSetCount (graphSum G H) = indSetCount G * indSetCount H) ∧
  (∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W),
      j (graphSum G H) = j G * j H) ∧
  (∀ {A B C D : Type}
      [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
      (R : A → B → Prop) (Q : C → D → Prop) (lam mu : ℝ),
      lam > 0 → mu > 0 →
      biPoly (biSum R Q) lam mu = biPoly R lam mu * biPoly Q lam mu) ∧
  (∀ {A B C D : Type}
      [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
      (R : A → B → Prop) (Q : C → D → Prop) (lam mu : ℝ),
      lam > 0 → mu > 0 →
      biPlus (biSum R Q) lam mu = biPlus R lam mu * biPlus Q lam mu)

end Audit.A3805s46
