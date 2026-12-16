import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3076s17

open Classical

structure BHypergraph where
  V : Type
  fintype : Fintype V
  decEq : DecidableEq V
  E : Finset (Finset V)
  B : Finset V → Finset V → Prop
  B_symm : ∀ A₁ A₂, B A₁ A₂ → B A₂ A₁

def BHypergraphIso (M₁ M₂ : BHypergraph) : Prop :=
  let _ := M₁.fintype
  let _ := M₁.decEq
  let _ := M₂.fintype
  let _ := M₂.decEq
  ∃ e : M₁.V ≃ M₂.V,
    (∀ K : Finset M₁.V, K ∈ M₁.E ↔ K.map e.toEmbedding ∈ M₂.E) ∧
    (∀ A₁ A₂ : Finset M₁.V, M₁.B A₁ A₂ ↔ M₂.B (A₁.map e.toEmbedding) (A₂.map e.toEmbedding))

def trivialComplex : BHypergraph where
  V := Fin 2
  fintype := inferInstance
  decEq := inferInstance
  E := {Finset.univ}
  B := fun _ _ => False
  B_symm := fun _ _ h => h

def reflectStep (M : BHypergraph) (L X : Finset M.V) : BHypergraph :=
  let _ := M.fintype
  let _ := M.decEq
  let V' := M.V ⊕ {x : M.V // x ∈ L ∧ x ∉ X}
  let τ₁ : M.V → V' := Sum.inl
  let τ₂ : M.V → V' := fun x =>
    if hx : x ∈ L ∧ x ∉ X then Sum.inr ⟨x, hx⟩ else Sum.inl x
  let E_L := M.E.filter (· ⊆ L)
  let E₁ := M.E.image (Finset.image τ₁)
  let E₂ := E_L.image (Finset.image τ₂)
  let E_prod := (M.E.filter (X ⊆ ·)).product (E_L.filter (X ⊆ ·))
  let E₃ := E_prod.image (fun p => Finset.image τ₁ p.1 ∪ Finset.image τ₂ p.2)
  { V := V'
    fintype := inferInstance
    decEq := inferInstance
    E := E₁ ∪ E₂ ∪ E₃
    B := fun A₁ A₂ =>
      (∃ K₁ K₂, M.B K₁ K₂ ∧ A₁ = Finset.image τ₁ K₁ ∧ A₂ = Finset.image τ₁ K₂) ∨
      (∃ K₁ K₂, K₁ ⊆ L ∧ K₂ ⊆ L ∧ M.B K₁ K₂ ∧ A₁ = Finset.image τ₂ K₁ ∧ A₂ = Finset.image τ₂ K₂) ∨
      (∃ K₁ K₂, K₁ ∈ M.E ∧ K₂ ∈ M.E ∧ K₂ ⊆ L ∧ X ⊆ K₁ ∧ X ⊆ K₂ ∧
        ((A₁ = Finset.image τ₁ K₁ ∧ A₂ = Finset.image τ₂ K₂) ∨
         (A₁ = Finset.image τ₂ K₂ ∧ A₂ = Finset.image τ₁ K₁)))
    B_symm := by
      intro A₁ A₂ h
      rcases h with ⟨K₁, K₂, hB, h1, h2⟩ | ⟨K₁, K₂, hL1, hL2, hB, h1, h2⟩ | ⟨K₁, K₂, hE1, hE2, hL2, hX1, hX2, hpair⟩
      · exact Or.inl ⟨K₂, K₁, M.B_symm K₁ K₂ hB, h2, h1⟩
      · exact Or.inr (Or.inl ⟨K₂, K₁, hL2, hL1, M.B_symm K₁ K₂ hB, h2, h1⟩)
      · exact Or.inr (Or.inr ⟨K₁, K₂, hE1, hE2, hL2, hX1, hX2, hpair.symm.imp And.symm And.symm⟩) }

inductive IsReflectionComplex : BHypergraph → Prop
  | trivial : ∀ M, BHypergraphIso M trivialComplex → IsReflectionComplex M
  | step : ∀ M L X M', IsReflectionComplex M → L ∈ M.E → X ⊆ L →
      BHypergraphIso M' (reflectStep M L X) → IsReflectionComplex M'

def frameGraph (M : BHypergraph) : SimpleGraph M.V :=
  SimpleGraph.fromRel (fun u v => u ≠ v ∧ ∃ e ∈ M.E, ∀ x, x ∈ e ↔ x = u ∨ x = v)

abbrev GraphHom {V₁ V₂ : Type} (H : SimpleGraph V₁) (G : SimpleGraph V₂) : Type :=
  { φ : V₁ → V₂ // ∀ u v, H.Adj u v → G.Adj (φ u) (φ v) }

structure ProbDist (α : Type) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x, prob x = 1

noncomputable def vertexFactor {V S GV : Type}
    [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Fintype GV] [DecidableEq GV]
    {H : SimpleGraph V} {G : SimpleGraph GV}
    (μ : ProbDist (GraphHom H G)) (β : S → V) : ProbDist (S → GV) where
  prob := fun ψ => ∑ φ : GraphHom H G, if (fun s => φ.1 (β s)) = ψ then μ.prob φ else 0
  nonneg := fun _ => Finset.sum_nonneg (fun φ _ => by split_ifs; exact μ.nonneg φ; exact le_rfl)
  sum_one := by
    rw [Finset.sum_comm]
    simp [μ.sum_one]

noncomputable def restrictDist {V GV : Type}
    [Fintype V] [DecidableEq V] [Fintype GV] [DecidableEq GV]
    {H : SimpleGraph V} {G : SimpleGraph GV}
    (μ : ProbDist (GraphHom H G)) (S : Finset V) : ProbDist ({x : V // x ∈ S} → GV) :=
  vertexFactor μ Subtype.val

structure ProbScheme (V : Type) [Fintype V] [DecidableEq V] where
  frame : SimpleGraph V
  dist : ∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV),
    (∃ u v : GV, G.Adj u v) → ProbDist (GraphHom frame G)

noncomputable def uniformEdgeDist {GV : Type} [Fintype GV] [DecidableEq GV]
    (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v) :
    ProbDist (GraphHom (⊤ : SimpleGraph (Fin 2)) G) :=
  let n : ℕ := Fintype.card (GraphHom (⊤ : SimpleGraph (Fin 2)) G)
  { prob := fun _ => (1 : ℝ) / n
    nonneg := fun _ => by positivity
    sum_one := by
      have hne : Nonempty (GraphHom (⊤ : SimpleGraph (Fin 2)) G) := by
        rcases hG with ⟨u, v, huv⟩
        refine ⟨⟨fun i => if i = 0 then u else v, fun i j hij => ?_⟩⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact huv
        · exact huv.symm
        · exact absurd rfl hij
      have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hpos.ne'] }

noncomputable def uniformEdgeScheme : ProbScheme (Fin 2) :=
  { frame := ⊤
    dist := fun {GV} _ _ G hG => by convert uniformEdgeDist G hG }

def ProbSchemeIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (f₁ : ProbScheme V₁) (f₂ : ProbScheme V₂) : Prop :=
  ∃ (e : V₁ ≃ V₂) (he : ∀ u v, f₁.frame.Adj u v ↔ f₂.frame.Adj (e u) (e v)),
    ∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v)
      (φ : GraphHom f₂.frame G),
      (f₂.dist G hG).prob φ =
        (f₁.dist G hG).prob ⟨fun v => φ.1 (e v), fun u v huv => φ.2 (e u) (e v) ((he u v).mp huv)⟩

def IsCondIndepCoupling {V V₁ V₂ S : Type}
    [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype S] [DecidableEq S]
    (f : ProbScheme V) (f₁ : ProbScheme V₁) (f₂ : ProbScheme V₂)
    (β₁ : S → V₁) (β₂ : S → V₂) : Prop :=
  Function.Injective β₁ ∧
  Function.Injective β₂ ∧
  (∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v),
    vertexFactor (f₁.dist G hG) β₁ = vertexFactor (f₂.dist G hG) β₂) ∧
  ∃ (τ₁ : V₁ → V) (τ₂ : V₂ → V)
    (hτ₁ : ∀ u₁ v₁, f₁.frame.Adj u₁ v₁ → f.frame.Adj (τ₁ u₁) (τ₁ v₁))
    (hτ₂ : ∀ u₂ v₂, f₂.frame.Adj u₂ v₂ → f.frame.Adj (τ₂ u₂) (τ₂ v₂)),
    Function.Injective τ₁ ∧
    Function.Injective τ₂ ∧
    (∀ v₁ v₂, τ₁ v₁ = τ₂ v₂ ↔ ∃ s, β₁ s = v₁ ∧ β₂ s = v₂) ∧
    (∀ v : V, (∃ v₁, τ₁ v₁ = v) ∨ (∃ v₂, τ₂ v₂ = v)) ∧
    (∀ x y : V, f.frame.Adj x y ↔ x ≠ y ∧
      ((∃ u₁ v₁, f₁.frame.Adj u₁ v₁ ∧ x = τ₁ u₁ ∧ y = τ₁ v₁) ∨
       (∃ u₂ v₂, f₂.frame.Adj u₂ v₂ ∧ x = τ₂ u₂ ∧ y = τ₂ v₂))) ∧
    (∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v)
      (φ : GraphHom f.frame G),
      let z : S → GV := fun s => φ.1 (τ₁ (β₁ s))
      let μ₃ := (vertexFactor (f₁.dist G hG) β₁).prob z
      (f.dist G hG).prob φ =
        if μ₃ = 0 then 0
        else ((f₁.dist G hG).prob ⟨fun v₁ => φ.1 (τ₁ v₁), fun u₁ v₁ h => φ.2 _ _ (hτ₁ u₁ v₁ h)⟩ *
              (f₂.dist G hG).prob ⟨fun v₂ => φ.1 (τ₂ v₂), fun u₂ v₂ h => φ.2 _ _ (hτ₂ u₂ v₂ h)⟩) / μ₃)

inductive IsCouplingStructure : ∀ {V : Type} [Fintype V] [DecidableEq V], ProbScheme V → Prop
  | edge : ∀ {V : Type} [Fintype V] [DecidableEq V] (f : ProbScheme V),
      ProbSchemeIso f uniformEdgeScheme → IsCouplingStructure f
  | couple : ∀ {V V₁ V₂ S : Type} [Fintype V] [DecidableEq V] [Fintype V₁] [DecidableEq V₁]
      [Fintype V₂] [DecidableEq V₂] [Fintype S] [DecidableEq S]
      (f : ProbScheme V) (f₁ : ProbScheme V₁) (f₂ : ProbScheme V₂) (β₁ : S → V₁) (β₂ : S → V₂),
      IsCouplingStructure f₁ → IsCouplingStructure f₂ →
      IsCondIndepCoupling f f₁ f₂ β₁ β₂ → IsCouplingStructure f

noncomputable def IsUniformEdgeMarginal {V : Type} [Fintype V] [DecidableEq V]
    (f : ProbScheme V) (e : Finset V) : Prop :=
  ∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v)
    (ψ : {x : V // x ∈ e} → GV),
    (restrictDist (f.dist G hG) e).prob ψ =
      if ∀ x y : {x : V // x ∈ e}, x ≠ y → G.Adj (ψ x) (ψ y)
      then (1 : ℝ) / (Fintype.card (GraphHom (⊤ : SimpleGraph {x : V // x ∈ e}) G) : ℝ)
      else 0

def IsCondIndepPair {V : Type} [Fintype V] [DecidableEq V]
    (f : ProbScheme V) (A₁ A₂ : Finset V) : Prop :=
  ∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v)
    (ψ : {x : V // x ∈ A₁ ∪ A₂} → GV),
    (restrictDist (f.dist G hG) (A₁ ∪ A₂)).prob ψ *
      (restrictDist (f.dist G hG) (A₁ ∩ A₂)).prob
        (fun x => ψ ⟨x.1, Finset.mem_union_left A₂ (Finset.mem_inter.mp x.2).1⟩) =
    (restrictDist (f.dist G hG) A₁).prob
        (fun x => ψ ⟨x.1, Finset.mem_union_left A₂ x.2⟩) *
      (restrictDist (f.dist G hG) A₂).prob
        (fun x => ψ ⟨x.1, Finset.mem_union_right A₁ x.2⟩)

def IsCouplingStructureRestriction {V : Type} [Fintype V] [DecidableEq V]
    (f : ProbScheme V) (A : Finset V) : Prop :=
  ∃ g : ProbScheme {x : V // x ∈ A},
    IsCouplingStructure g ∧
    ∀ {GV : Type} [Fintype GV] [DecidableEq GV] (G : SimpleGraph GV) (hG : ∃ u v : GV, G.Adj u v)
      (ψ : {x : V // x ∈ A} → GV),
      (restrictDist (f.dist G hG) A).prob ψ =
        ∑ φ : GraphHom g.frame G, if φ.1 = ψ then (g.dist G hG).prob φ else 0

def claim_1 : Prop :=
  ∀ N : BHypergraph, IsReflectionComplex N →
    let _ := N.fintype
    let _ := N.decEq
    let H := frameGraph N
    ∃ f : ProbScheme N.V,
      (IsCouplingStructure f ∧
       f.frame = H ∧
       (∀ u v : N.V, H.Adj u v → IsUniformEdgeMarginal f {u, v}) ∧
       (∀ A₁ A₂ : Finset N.V, N.B A₁ A₂ → IsCondIndepPair f A₁ A₂)) ∧
      (∀ f' : ProbScheme N.V,
        (IsCouplingStructure f' ∧
         f'.frame = H ∧
         (∀ u v : N.V, H.Adj u v → IsUniformEdgeMarginal f' {u, v}) ∧
         (∀ A₁ A₂ : Finset N.V, N.B A₁ A₂ → IsCondIndepPair f' A₁ A₂)) →
        f' = f) ∧
      (∀ A : Finset N.V, A ∈ N.E → IsCouplingStructureRestriction f A)

end Audit.A3076s17
