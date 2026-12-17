import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6104

noncomputable def chowIdeal {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) :
    Ideal (MvPolynomial {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} ℝ) :=
  Ideal.span ({y | ∃ i1 i2 : α, i1 ≠ i2 ∧ y =
      (∑ F ∈ Finset.univ.filter (fun F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} => i1 ∈ F.1), MvPolynomial.X F) -
      (∑ F ∈ Finset.univ.filter (fun F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} => i2 ∈ F.1), MvPolynomial.X F)} ∪
    {y | ∃ F1 F2 : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, ¬ F1.1 ⊆ F2.1 ∧ ¬ F2.1 ⊆ F1.1 ∧
      y = MvPolynomial.X F1 * MvPolynomial.X F2})

noncomputable abbrev chowRing {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) : Type :=
  MvPolynomial {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ} ℝ ⧸ chowIdeal ℱ

noncomputable def chowX {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α))
    (F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}) : chowRing ℱ :=
  Ideal.Quotient.mk _ (MvPolynomial.X F)

noncomputable def chowPiece {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)) (q : ℕ) :
    Submodule ℝ (chowRing ℱ) :=
  Submodule.span ℝ {y | ∃ f : Fin q → {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, y = ∏ i, chowX ℱ (f i)}

def strictSubmodFn {α : Type} [Fintype α] [DecidableEq α] (c : Finset α → ℝ) : Prop :=
  c ∅ = 0 ∧ c Finset.univ = 0 ∧ ∀ I1 I2 : Finset α, ¬ I1 ⊆ I2 → ¬ I2 ⊆ I1 →
    c I1 + c I2 > c (I1 ∩ I2) + c (I1 ∪ I2)

def IsGraphicFlat {α : Type} [DecidableEq α] (G : SimpleGraph α) (F : Finset (Sym2 α)) : Prop :=
  ∀ a b : α, G.Adj a b → s(a, b) ∉ F → ¬ (SimpleGraph.fromRel (fun x y => s(x, y) ∈ F)).Reachable a b

def claim_4 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (ℱ : Finset (Finset α)),
    Finset.univ ∈ ℱ →
    (∀ F1 ∈ ℱ, ∀ F2 ∈ ℱ, F1 ∩ F2 ∈ ℱ) →
    (∀ F ∈ ℱ, ∀ a : α, a ∉ F → ∃! G, G ∈ ℱ ∧ (F ⊂ G ∧ ∀ H ∈ ℱ, F ⊂ H → H ⊆ G → H = G) ∧ a ∈ G) →
    ∅ ∈ ℱ →
    ∀ (d : ℕ) (deg : chowRing ℱ →ₗ[ℝ] ℝ),
    (∀ (F : Fin d → {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}), StrictMono (fun i => (F i).1) →
      (∀ G : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, (∀ i, G.1 ⊆ (F i).1 ∨ (F i).1 ⊆ G.1) → ∃ i, G = F i) →
      deg (∏ i, chowX ℱ (F i)) = 1) →
    (∃ F : Fin d → {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, StrictMono (fun i => (F i).1) ∧
      (∀ G : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, (∀ i, G.1 ⊆ (F i).1 ∨ (F i).1 ⊆ G.1) → ∃ i, G = F i) ∧
      deg (∏ i, chowX ℱ (F i)) = 1) →
    ∀ (q : ℕ), 2 * q ≤ d → ∀ (L : Fin (d - 2 * q + 1) → chowRing ℱ)
      (c : Fin (d - 2 * q + 1) → (Finset α → ℝ)),
      (∀ i, strictSubmodFn (c i)) →
      (∀ i, L i = ∑ F : {F // F ∈ ℱ ∧ F ≠ ∅ ∧ F ≠ Finset.univ}, c i F.1 • chowX ℱ F) →
      (∀ η ∈ chowPiece ℱ q, (∀ ξ ∈ chowPiece ℱ (d - q), deg (η * ξ) = 0) → η = 0) ∧
      (∀ ξ ∈ chowPiece ℱ (d - q), (∀ η ∈ chowPiece ℱ q, deg (η * ξ) = 0) → ξ = 0) ∧
      (∀ η ∈ chowPiece ℱ q, (∏ i : Fin (d - 2 * q), L i.succ) * η = 0 → η = 0) ∧
      (∀ ξ ∈ chowPiece ℱ (d - q), ∃ η ∈ chowPiece ℱ q, (∏ i : Fin (d - 2 * q), L i.succ) * η = ξ) ∧
      (∀ η ∈ chowPiece ℱ q, (∏ i, L i) * η = 0 → η ≠ 0 →
        0 < (-1 : ℝ) ^ q * deg ((∏ i : Fin (d - 2 * q), L i.succ) * η * η))

def claim_10 : Prop :=
  ∀ {α : Type} [DecidableEq α] [Fintype α] (G : SimpleGraph α) (E : Finset (Sym2 α)),
    (∀ e : Sym2 α, e ∈ E ↔ ∃ a b : α, G.Adj a b ∧ e = s(a, b)) →
    IsGraphicFlat G E ∧ IsGraphicFlat G ∅ ∧
    (∀ F1 F2 : Finset (Sym2 α), F1 ⊆ E → F2 ⊆ E →
      IsGraphicFlat G F1 → IsGraphicFlat G F2 → IsGraphicFlat G (F1 ∩ F2)) ∧
    (∀ F : Finset (Sym2 α), F ⊆ E → IsGraphicFlat G F → ∀ e ∈ E, e ∉ F →
      ∃! H : Finset (Sym2 α), H ⊆ E ∧ IsGraphicFlat G H ∧ F ⊂ H ∧ e ∈ H ∧
        (∀ H' : Finset (Sym2 α), H' ⊆ E → IsGraphicFlat G H' → F ⊂ H' → H' ⊆ H → H' = H))

def IsProjSubspace {P : Type} (lines : Finset (Finset P)) (S : Set P) : Prop :=
  ∀ x y : P, x ∈ S → y ∈ S → x ≠ y → ∀ L ∈ lines, x ∈ L → y ∈ L → ∀ z ∈ L, z ∈ S

def claim_13 : Prop :=
  ∀ {P : Type} (lines : Finset (Finset P)),
    (∀ L ∈ lines, ∃ x y z : P, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) →
    (∀ x y : P, x ≠ y → ∃! L, L ∈ lines ∧ x ∈ L ∧ y ∈ L) →
    (∀ x y z w : P, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (∀ L ∈ lines, ¬ (x ∈ L ∧ y ∈ L ∧ z ∈ L)) → (∀ L ∈ lines, ¬ (x ∈ L ∧ y ∈ L ∧ w ∈ L)) →
      (∀ L ∈ lines, ¬ (x ∈ L ∧ z ∈ L ∧ w ∈ L)) → (∀ L ∈ lines, ¬ (y ∈ L ∧ z ∈ L ∧ w ∈ L)) →
      (∃ L1 ∈ lines, ∃ L2 ∈ lines, x ∈ L1 ∧ y ∈ L1 ∧ z ∈ L2 ∧ w ∈ L2 ∧ ∃ p : P, p ∈ L1 ∧ p ∈ L2) →
      ∃ L3 ∈ lines, ∃ L4 ∈ lines, x ∈ L3 ∧ z ∈ L3 ∧ y ∈ L4 ∧ w ∈ L4 ∧ ∃ p : P, p ∈ L3 ∧ p ∈ L4) →
    ∀ E : Finset P,
      ((E : Set P) ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∀ F1 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ∀ F2 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        F1 ∩ F2 ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∅ ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S}) ∧
      (∀ F ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
        ∀ p ∈ (E : Set P), p ∉ F →
        ∃! G, G ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S} ∧
          F ⊂ G ∧ p ∈ G ∧
          (∀ G' ∈ {F : Set P | ∃ S : Set P, IsProjSubspace lines S ∧ F = (E : Set P) ∩ S},
            F ⊂ G' → G' ⊆ G → G' = G))

end Audit.A6104
