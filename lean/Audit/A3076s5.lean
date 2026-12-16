import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s5

def Scheme (V : Type) :=
  ∀ n : ℕ, SimpleGraph (Fin n) → (V → Fin n) → ℝ

def IsHom {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (φ : V → W) : Prop :=
  ∀ u v : V, H.Adj u v → G.Adj (φ u) (φ v)

def GraphNonempty {W : Type} (G : SimpleGraph W) : Prop :=
  ∃ e : Sym2 W, e ∈ G.edgeSet

def margVia {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
    (f : Scheme V) (n : ℕ) (G : SimpleGraph (Fin n)) (β : S → V) (z : S → Fin n) : ℝ :=
  ∑ φ : V → Fin n, if ∀ i : S, φ (β i) = z i then f n G φ else 0

def margSet {V : Type} [Fintype V] [DecidableEq V]
    (f : Scheme V) (n : ℕ) (G : SimpleGraph (Fin n))
    (A : Finset V) (u : V → Fin n) : ℝ :=
  ∑ φ : V → Fin n, if ∀ a ∈ A, φ a = u a then f n G φ else 0

def pairMarg {V : Type} [Fintype V] [DecidableEq V]
    (f : Scheme V) (n : ℕ) (G : SimpleGraph (Fin n))
    (A B : Finset V) (u v : V → Fin n) : ℝ :=
  ∑ φ : V → Fin n,
    if (∀ a ∈ A, φ a = u a) ∧ (∀ b ∈ B, φ b = v b) then f n G φ else 0

noncomputable def uniformEdgeScheme : Scheme (Fin 2) := by
  classical exact
    fun n G φ =>
      if IsHom (⊤ : SimpleGraph (Fin 2)) G φ then
        ((Nat.card {ψ // IsHom (⊤ : SimpleGraph (Fin 2)) G ψ} : ℝ))⁻¹
      else 0

inductive CouplingStruct : ∀ (V : Type), SimpleGraph V → Scheme V → Prop where
  | base : CouplingStruct (Fin 2) ⊤ uniformEdgeScheme
  | glue {V1 V2 V3 F : Type}
      [Fintype V1] [DecidableEq V1] [Fintype V2] [DecidableEq V2]
      [Fintype F] [DecidableEq F]
      {H1 : SimpleGraph V1} {H2 : SimpleGraph V2} {H3 : SimpleGraph V3}
      {f1 : Scheme V1} {f2 : Scheme V2} {f3 : Scheme V3}
      (h1 : CouplingStruct V1 H1 f1) (h2 : CouplingStruct V2 H2 f2)
      (β1 : F → V1) (β2 : F → V2)
      (hβ1 : Function.Injective β1) (hβ2 : Function.Injective β2)
      (hmarg : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), GraphNonempty G →
        ∀ z : F → Fin n, margVia f1 n G β1 z = margVia f2 n G β2 z)
      (τ1 : V1 → V3) (τ2 : V2 → V3)
      (hτ1 : Function.Injective τ1) (hτ2 : Function.Injective τ2)
      (hτβ : τ1 ∘ β1 = τ2 ∘ β2)
      (hτiff : ∀ v1 : V1, ∀ v2 : V2, τ1 v1 = τ2 v2 ↔ ∃ i : F, β1 i = v1 ∧ β2 i = v2)
      (hτcover : ∀ v3 : V3, (∃ v1 : V1, τ1 v1 = v3) ∨ (∃ v2 : V2, τ2 v2 = v3))
      (hH3 : ∀ a b : V3, H3.Adj a b ↔
        (∃ v1 v2 : V1, τ1 v1 = a ∧ τ1 v2 = b ∧ H1.Adj v1 v2) ∨
        (∃ v1 v2 : V2, τ2 v1 = a ∧ τ2 v2 = b ∧ H2.Adj v1 v2))
      (hf3 : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ φ : V3 → Fin n,
        f3 n G φ =
          f1 n G (fun v => φ (τ1 v)) * f2 n G (fun v => φ (τ2 v)) /
            margVia f1 n G β1 (fun i => φ (τ1 (β1 i)))) :
      CouplingStruct V3 H3 f3

def oneSet {V : Type} [DecidableEq V] (S : Finset V) : Finset V → ℝ :=
  fun T => if T = S then 1 else 0

def tSet {V : Type} [DecidableEq V] (A B : Finset V) : Finset V → ℝ :=
  oneSet (A ∪ B) - oneSet A - oneSet B + oneSet (A ∩ B)

noncomputable def spannedEdges {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (A : Finset V) : Finset (Finset V) := by
  classical exact
    Finset.univ.filter (fun S : Finset V =>
      S ⊆ A ∧ S.card = 2 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v)

noncomputable def sFun {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (A : Finset V) : Finset V → ℝ :=
  -oneSet A + ∑ e ∈ spannedEdges H A, oneSet e

def InQ {V : Type} [Fintype V] [DecidableEq V] (x : Finset V → ℝ) : Prop :=
  ∃ c : ℝ, ∃ a : Finset V → ℝ, ∃ b : Finset V → Finset V → ℝ,
    (∀ A : Finset V, 0 ≤ a A) ∧ (∀ A B : Finset V, 0 ≤ b A B) ∧
    x = c • oneSet (∅ : Finset V) +
      (∑ A : Finset V, a A • oneSet A) +
      (∑ A : Finset V, ∑ B : Finset V, b A B • tSet A B)

def CPair {V : Type} [Fintype V] [DecidableEq V] (f : Scheme V)
    (A B : Finset V) : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), GraphNonempty G →
    ∀ u v : V → Fin n, (∀ x ∈ A ∩ B, u x = v x) →
      pairMarg f n G A B u v * margSet f n G (A ∩ B) u =
        margSet f n G A u * margSet f n G B v

def ISPair {V : Type} [Fintype V] [DecidableEq V] (f : Scheme V)
    (A B : Finset V) : Prop :=
  ∃ e : V ≃ V, (∀ a : V, e a ∈ B ↔ a ∈ A) ∧
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), GraphNonempty G →
      ∀ u : V → Fin n,
        margSet f n G A u = margSet f n G B (u ∘ e.symm)

def Csub {V : Type} [Fintype V] [DecidableEq V] (f : Scheme V) :
    Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {x | ∃ A B : Finset V, CPair f A B ∧ x = tSet A B}

def Isub {V : Type} [Fintype V] [DecidableEq V] (f : Scheme V) :
    Submodule ℝ (Finset V → ℝ) :=
  Submodule.span ℝ {x | ∃ A B : Finset V, ISPair f A B ∧ x = oneSet A - oneSet B}

noncomputable def homDensity {W : Type} [Fintype W] (H : SimpleGraph W)
    (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (Nat.card {φ // IsHom H G φ} : ℝ) / (Nat.card (W → Fin n) : ℝ)

def SidorenkoProp {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), GraphNonempty G →
    homDensity (⊤ : SimpleGraph (Fin 2)) n G ^ Nat.card H.edgeSet ≤ homDensity H n G

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (f : Scheme V),
    CouplingStruct V H f →
    ∀ A : Finset V,
      (∃ y ∈ Csub f, ∃ z ∈ Isub f, InQ (sFun H A - y - z)) →
      SidorenkoProp (H.induce (↑A : Set V))

end Audit.A3076s5
