import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s11

noncomputable def indSet {V : Type*} (S T : Set V) : ℝ :=
  if T = S then 1 else 0

noncomputable def tFun {V : Type*} (A B : Set V) : Set V → ℝ :=
  fun T => indSet (A ∪ B) T - indSet A T - indSet B T + indSet (A ∩ B) T

structure BHyp (V : Type*) where
  edges : Set (Set V)
  rels : Set (Set V × Set V)
  symm : ∀ A B : Set V, (A, B) ∈ rels → (B, A) ∈ rels

inductive ConeMem {V : Type*} : (Set V → ℝ) → Prop
  | gen_t (A B : Set V) : ConeMem (tFun A B)
  | gen_one (A : Set V) : ConeMem (indSet A)
  | zero_mem : ConeMem 0
  | add_mem {f g : Set V → ℝ} : ConeMem f → ConeMem g → ConeMem (f + g)
  | smul_mem {c : ℝ} (hc : 0 ≤ c) {f : Set V → ℝ} : ConeMem f → ConeMem (c • f)

def QMem {V : Type*} (f : Set V → ℝ) : Prop :=
  ∃ a : ℝ, ∃ g : Set V → ℝ, ConeMem g ∧ f = a • indSet (∅ : Set V) + g

def frameAdj {V : Type*} (M : BHyp V) (x y : V) : Prop :=
  x ≠ y ∧ ({x, y} : Set V) ∈ M.edges ∧ ({x, y} : Set V).ncard = 2

noncomputable def degSpan {V : Type*} (M : BHyp V) (X : Set V) (v : V) : ℝ :=
  (({u : V | u ∈ X ∧ frameAdj M v u} : Set V).ncard : ℝ)

noncomputable def hFun {V : Type*} [Fintype V] (M : BHyp V) (X : Set V) : Set V → ℝ :=
  fun T => - indSet X T
    + (∑ e ∈ @Finset.filter (Set V) (fun e : Set V => e ⊆ X ∧ e ∈ M.edges ∧ e.ncard = 2) (fun e => Classical.propDecidable _) Finset.univ, indSet e T)
    - (∑ v ∈ @Finset.filter V (fun v : V => v ∈ X) (fun v => Classical.propDecidable _) Finset.univ, (degSpan M X v - 1) * indSet ({v} : Set V) T)

noncomputable def wSpace {V : Type*} (M : BHyp V) : Submodule ℝ (Set V → ℝ) :=
  Submodule.span ℝ {f : Set V → ℝ | ∃ A B : Set V, (A, B) ∈ M.rels ∧ tFun A B = f}

def Thick {V : Type*} [Fintype V] (M : BHyp V) : Prop :=
  ∃ w : Set V → ℝ, w ∈ wSpace M ∧ ∃ q : Set V → ℝ, QMem q ∧ hFun M Set.univ = w + q

def spanGraph {V : Type*} (M : BHyp V) (S : Set V) : SimpleGraph S where
  Adj a b := frameAdj M a.1 b.1
  symm := by
    refine ⟨?_⟩
    intro a b h
    obtain ⟨hne, hedge, hcard⟩ := h
    have hset : ({b.1, a.1} : Set V) = ({a.1, b.1} : Set V) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    refine ⟨fun he => hne he.symm, ?_, ?_⟩
    · rw [hset]
      exact hedge
    · rw [hset]
      exact hcard
  loopless := by
    refine ⟨?_⟩
    intro a h
    exact h.1 rfl

def IsForestGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → False

def claim_1 : Prop :=
  ∀ {V1 V2 F : Type*} [Fintype V1] [Fintype V2] [Finite F],
    ∀ (M1 : BHyp V1) (M2 : BHyp V2) (φ1 : F → V1) (φ2 : F → V2),
      Function.Injective φ1 → Function.Injective φ2 →
      Thick M1 → Thick M2 →
      (∀ f1 f2 : F, frameAdj M1 (φ1 f1) (φ1 f2) ↔ frameAdj M2 (φ2 f1) (φ2 f2)) →
      IsForestGraph (spanGraph M1 (Set.range φ1)) →
      ∃ (W : Type*) (iF : Fintype W),
        ∃ (τ1 : V1 → W) (τ2 : V2 → W) (M : BHyp W),
        Function.Injective τ1 ∧ Function.Injective τ2 ∧
        (∀ v1 : V1, ∀ v2 : V2, τ1 v1 = τ2 v2 ↔ ∃ f : F, φ1 f = v1 ∧ φ2 f = v2) ∧
        (∀ w : W, (∃ v1 : V1, τ1 v1 = w) ∨ (∃ v2 : V2, τ2 v2 = w)) ∧
        M.edges =
          ((fun s : Set V1 => τ1 '' s) '' M1.edges) ∪ ((fun s : Set V2 => τ2 '' s) '' M2.edges) ∪
          (setOf fun e : Set W => ∃ K1 ∈ M1.edges, ∃ K2 ∈ M2.edges,
            Set.range φ1 ⊆ K1 ∧ Set.range φ2 ⊆ K2 ∧ e = τ1 '' K1 ∪ τ2 '' K2) ∧
        M.rels =
          ((fun p : Set V1 × Set V1 => (τ1 '' p.1, τ1 '' p.2)) '' M1.rels) ∪
          ((fun p : Set V2 × Set V2 => (τ2 '' p.1, τ2 '' p.2)) '' M2.rels) ∪
          (setOf fun p : Set W × Set W => ∃ K1 ∈ M1.edges, ∃ K2 ∈ M2.edges,
            Set.range φ1 ⊆ K1 ∧ Set.range φ2 ⊆ K2 ∧ p = (τ1 '' K1, τ2 '' K2)) ∧
        @Thick W iF M

end Audit.A3076s11
