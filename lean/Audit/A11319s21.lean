import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s21

open scoped Classical

def nearBy {V : Type} (G : V → V → Prop) (r : ℕ) (x y : V) : Prop :=
  ∃ m ≤ r, ∃ p : ℕ → V, p 0 = x ∧ p m = y ∧ ∀ j < m, G (p j) (p (j+1))

def swEdge {V : Type} (s t x y : V) : Prop :=
  (x=s ∧ y=t) ∨ (x=t ∧ y=s)

def hasCircuit {V : Type} (G : V → V → Prop) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ p : ℕ → V, p 0 = p m ∧
    (∀ i < m, ∀ j < m, p i = p j → i=j) ∧ ∀ j < m, G (p j) (p (j+1))

def localGraph {V : Type} (G : V → V → Prop) (r : ℕ) (v x y : V) : Prop :=
  G x y ∧ nearBy G r v x ∧ nearBy G r v y

def regularBase {N : ℕ} (G : Fin N → Fin N → Prop) (d R ω : ℕ) (δ : ℝ) : Prop :=
  (∀ x y, G x y → G y x) ∧ (∀ x, ¬G x x) ∧
  (∀ x, (Finset.univ.filter (G x)).card = d) ∧
  (∀ v, ∃ D : Finset (Fin N × Fin N), D.card ≤ ω ∧
    ¬hasCircuit (fun x y => localGraph G R v x y ∧ (x,y) ∉ D ∧ (y,x) ∉ D)) ∧
  ((Finset.univ.filter fun v => hasCircuit (localGraph G R v)).card : ℝ) ≤ (N:ℝ)^δ

def outside {V : Type} (G : V → V → Prop) (T : V → Prop) (x y : V) : Prop :=
  G x y ∧ ¬ T x ∧ ¬ T y

def sampleData {V : Type} {μ : ℕ} (G : V → V → Prop) (T : V → Prop)
    (l a b c : Fin μ → V) : Prop :=
  Function.Injective (fun i => (l i,a i)) ∧
  (∀ x y, (T x ∧ ¬ T y ∧ G x y) ↔ ∃ i, l i = x ∧ a i = y) ∧
  (∀ i, outside G T (b i) (c i))

def switchOK {V : Type} {μ : ℕ} (G : V → V → Prop)
    (l a b c : Fin μ → V) (i : Fin μ) : Prop :=
  let S := fun j => ({l j,a j,b j,c j} : Finset V)
  (S i).card = 4 ∧
  (∀ x ∈ S i, ∀ y ∈ S i, G x y ↔ swEdge (l i) (a i) x y ∨ swEdge (b i) (c i) x y) ∧
  ∀ j, j ≠ i → (S i ∩ S j).card ≤ 1

def rewired {V : Type} {μ : ℕ} (G : V → V → Prop)
    (a b c : Fin μ → V) (W : Fin μ → Prop) (x y : V) : Prop :=
  (G x y ∧ ¬∃ i, W i ∧ swEdge (b i) (c i) x y) ∨
    ∃ i, W i ∧ swEdge (a i) (b i) x y

noncomputable def defects {V : Type} {μ : ℕ} (G : V → V → Prop) (R : ℕ)
    (a b : Fin μ → V) : Finset (Fin μ) :=
  Finset.univ.filter fun i => (∃ j, j ≠ i ∧ nearBy G (R/2) (a i) (a j)) ∨
    ∃ j, nearBy G (R/2) (a i) (b j)

def endsAt {V : Type} {μ : ℕ} (a b : Fin μ → V) (i : Fin μ) (x : V) : Prop :=
  x = a i ∨ x = b i

def bothDistances {V : Type} {μ : ℕ} (G H : V → V → Prop) (R ω : ℕ)
    (a b : Fin μ → V) (T : V → Prop) : Prop :=
  let A := defects G R a b
  let B := defects G R b a
  A.card < 3 * ω → B.card < 2 * ω →
    (∀ i, i ∉ A ∪ B → ∀ j, j ≠ i → ∀ x y, endsAt a b i x → endsAt a b j y →
      ¬ nearBy H (R/2) x y) ∧
    (∀ x, ¬ T x → (Finset.univ.filter fun i => ∃ y, endsAt a b i y ∧
      nearBy H (R/4) x y).card ≤ 5 * ω)

def claim_1 : Prop :=
  ∀ (α δ κ : ℝ) (d ω : ℕ), 4 < α → 8 ≤ ω → 0 < δ → δ < 1 / (ω : ℝ) →
  0 < κ → κ < δ / (2 * (ω : ℝ)+2) →
  ((ω:ℝ)+1) * (2:ℝ)^(2*ω+45) ≤ Real.sqrt ((d:ℝ)-1) →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N*d → Even (N*d) → ∀ hN : 0 < N,
    let R := ⌊κ * Real.logb ((d:ℝ)-1) N⌋₊
    let L := ⌈α * Real.logb ((d:ℝ)-1) (Real.log N)⌉₊
    ∀ ℓ : ℕ, L ≤ ℓ → ℓ ≤ 2*L →
    ∀ G : Fin N → Fin N → Prop, regularBase G d R ω δ →
      let T := nearBy G ℓ ⟨0,hN⟩
      ∀ (μ : ℕ) (l a b c : Fin μ → Fin N), sampleData G T l a b c →
        let F := outside G T
        let H := rewired F a b c (switchOK G l a b c)
        bothDistances F H R ω a b T

end Audit.A11319s21
