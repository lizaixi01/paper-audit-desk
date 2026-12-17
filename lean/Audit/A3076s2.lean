import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s2

open Classical

def singleEdge : SimpleGraph (Fin 2) where
  Adj a b := a ≠ b
  symm := ⟨by intro _ _ h; exact h.symm⟩
  loopless := ⟨by intro _ h; exact h rfl⟩

def IsGraphHom {V W : Type} (H : SimpleGraph V) (G : SimpleGraph W) (f : V → W) : Prop :=
  ∀ u v, H.Adj u v → G.Adj (f u) (f v)

noncomputable def homSet {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (H : SimpleGraph V) (G : SimpleGraph W) : Finset (V → W) :=
  Finset.univ.filter (fun f => IsGraphHom H G f)

noncomputable def edgeCount {V : Type} [Fintype V] (H : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card / 2

noncomputable def tDens {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (H : SimpleGraph V) (G : SimpleGraph W) : ℝ :=
  ((homSet H G).card : ℝ) / (Fintype.card (V → W) : ℝ)

noncomputable def uniformDist {X : Type} [Fintype X] (S : Finset X) (x : X) : ℝ :=
  if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0

def IsProbDist {X : Type} [Fintype X] (μ : X → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1)

def IsProbDistOnHom {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (H : SimpleGraph V) (G : SimpleGraph W) (μ : (V → W) → ℝ) : Prop :=
  IsProbDist μ ∧ ∀ f, ¬ IsGraphHom H G f → μ f = 0

noncomputable def relEntropy {X : Type} [Fintype X] (μ ν : X → ℝ) : ℝ :=
  ∑ x, if μ x = 0 then 0 else (Real.log (μ x) - Real.log (ν x)) * μ x

noncomputable def vertexFactor {V W : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {n : ℕ}
    (μ : (V → W) → ℝ) (β : Fin n → V) : (Fin n → W) → ℝ :=
  fun ψ => ∑ φ ∈ Finset.univ.filter (fun φ : V → W => φ ∘ β = ψ), μ φ

abbrev GlueVert (V1 : Type) {V2 : Type} {n : ℕ} (β2 : Fin n → V2) : Type :=
  V1 ⊕ { v : V2 // v ∉ Set.range β2 }

def glueInl (V1 : Type) {V2 : Type} {n : ℕ} (β2 : Fin n → V2) (v : V1) :
    GlueVert V1 β2 :=
  Sum.inl v

noncomputable def glueInr (V1 : Type) {V2 : Type} {n : ℕ}
    (β1 : Fin n → V1) (β2 : Fin n → V2) (v : V2) : GlueVert V1 β2 :=
  if h : ∃ i : Fin n, β2 i = v then
    Sum.inl (β1 (Classical.choose h))
  else
    Sum.inr ⟨v, h⟩

noncomputable def glueGraph {V1 V2 : Type} (H1 : SimpleGraph V1) (H2 : SimpleGraph V2)
    {n : ℕ} (β1 : Fin n → V1) (β2 : Fin n → V2)
    (hβ1 : Function.Injective β1) :
    SimpleGraph (GlueVert V1 β2) where
  Adj x y :=
    (∃ a b : V1, glueInl V1 β2 a = x ∧ glueInl V1 β2 b = y ∧ H1.Adj a b) ∨
    (∃ a b : V2, glueInr V1 β1 β2 a = x ∧ glueInr V1 β1 β2 b = y ∧ H2.Adj a b)
  symm := ⟨by
    intro x y h
    rcases H1.symm with ⟨hsym1⟩
    rcases H2.symm with ⟨hsym2⟩
    rcases h with ⟨a, b, ha, hb, hadj⟩ | ⟨a, b, ha, hb, hadj⟩
    · exact Or.inl ⟨b, a, hb, ha, by apply hsym1; exact hadj⟩
    · exact Or.inr ⟨b, a, hb, ha, by apply hsym2; exact hadj⟩⟩
  loopless := ⟨by
    intro x h
    rcases H1.loopless with ⟨hirr1⟩
    rcases H2.loopless with ⟨hirr2⟩
    rcases h with ⟨a, b, ha, hb, hadj⟩ | ⟨a, b, ha, hb, hadj⟩
    · have hab : a = b := Sum.inl.inj (ha.trans hb.symm)
      rw [hab] at hadj
      apply hirr1
      exact hadj
    · have eq1 : glueInr V1 β1 β2 a = glueInr V1 β1 β2 b := ha.trans hb.symm
      unfold glueInr at eq1
      have hab : a = b := by
        by_cases h1 : ∃ i : Fin n, β2 i = a
        · by_cases h2 : ∃ i : Fin n, β2 i = b
          · rw [dif_pos h1, dif_pos h2] at eq1
            exact (Classical.choose_spec h1).symm.trans
              ((congrArg β2 (hβ1 (Sum.inl.inj eq1))).trans (Classical.choose_spec h2))
          · rw [dif_pos h1, dif_neg h2] at eq1
            cases eq1
        · by_cases h2 : ∃ i : Fin n, β2 i = b
          · rw [dif_neg h1, dif_pos h2] at eq1
            cases eq1
          · rw [dif_neg h1, dif_neg h2] at eq1
            exact congrArg Subtype.val (Sum.inr.inj eq1)
      rw [hab] at hadj
      apply hirr2
      exact hadj⟩

noncomputable def condIndepCoupling {V1 V2 W : Type} [Fintype V1] [DecidableEq V1]
    [Fintype V2] [DecidableEq V2] [Fintype W] [DecidableEq W]
    {n : ℕ} (μ1 : (V1 → W) → ℝ) (μ2 : (V2 → W) → ℝ)
    (β1 : Fin n → V1) (β2 : Fin n → V2) :
    (GlueVert V1 β2 → W) → ℝ :=
  fun φ =>
    let φ1 := φ ∘ glueInl V1 β2
    let φ2 := φ ∘ glueInr V1 β1 β2
    (μ1 φ1 * μ2 φ2) / (vertexFactor μ1 β1 (φ1 ∘ β1))

structure GraphScheme where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  frame : SimpleGraph V
  scheme : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    (∃ u v, G.Adj u v) → (V → W) → ℝ

instance instFintypeGraphSchemeV (s : GraphScheme) : Fintype s.V := s.fintypeV

instance instDecidableEqGraphSchemeV (s : GraphScheme) : DecidableEq s.V := s.decEqV

noncomputable def edgeScheme : GraphScheme where
  V := Fin 2
  frame := singleEdge
  scheme G _ := uniformDist (homSet singleEdge G)

noncomputable def coupleScheme (s1 s2 : GraphScheme) {n : ℕ}
    (β1 : Fin n → s1.V) (β2 : Fin n → s2.V)
    (hβ1 : Function.Injective β1) : GraphScheme where
  V := GlueVert s1.V β2
  frame := glueGraph s1.frame s2.frame β1 β2 hβ1
  scheme G hG := condIndepCoupling (s1.scheme G hG) (s2.scheme G hG) β1 β2

inductive InA1 : GraphScheme → Prop where
  | base : InA1 edgeScheme
  | step (s1 s2 : GraphScheme) (n : ℕ) (β1 : Fin n → s1.V) (β2 : Fin n → s2.V)
      (hβ1 : Function.Injective β1) (hβ2 : Function.Injective β2)
      (hjoint : ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        (hG : ∃ u v, G.Adj u v),
        vertexFactor (s1.scheme G hG) β1 = vertexFactor (s2.scheme G hG) β2)
      (hind1 : ∀ i j : Fin n, ¬ s1.frame.Adj (β1 i) (β1 j))
      (hind2 : ∀ i j : Fin n, ¬ s2.frame.Adj (β2 i) (β2 j)) :
      InA1 s1 → InA1 s2 → InA1 (coupleScheme s1 s2 β1 β2 hβ1)

def SimpleGraphIso {V1 V2 : Type} (H1 : SimpleGraph V1) (H2 : SimpleGraph V2) : Prop :=
  ∃ e : V1 ≃ V2, ∀ u v, H1.Adj u v ↔ H2.Adj (e u) (e v)

def InS1 {V : Type} (H : SimpleGraph V) : Prop :=
  ∃ s : GraphScheme, InA1 s ∧ SimpleGraphIso H s.frame

def IsWitnessScheme (s : GraphScheme) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (hG : ∃ u v, G.Adj u v),
    IsProbDistOnHom s.frame G (s.scheme G hG) ∧
    relEntropy (s.scheme G hG) (uniformDist (Finset.univ : Finset (s.V → W))) ≤
      (edgeCount s.frame : ℝ) *
        relEntropy (uniformDist (homSet singleEdge G))
          (uniformDist (Finset.univ : Finset (Fin 2 → W)))

def SatisfiesSidorenko {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : SimpleGraph W),
    tDens H G ≥ (tDens singleEdge G) ^ (edgeCount H)

def claim_1 : Prop :=
  (∀ (s : GraphScheme), InA1 s → IsWitnessScheme s) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V),
    InS1 H → SatisfiesSidorenko H)

end Audit.A3076s2
