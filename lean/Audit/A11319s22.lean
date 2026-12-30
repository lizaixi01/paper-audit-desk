import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s22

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


def coreEdge {V : Type} (F : V → V → Prop) (r : ℕ) (i j x y : V) : Prop :=
  F x y ∧ ∃ s t : ℕ, s+1+t ≤ r ∧
    ((nearBy F s i x ∧ nearBy F t y j) ∨ (nearBy F s i y ∧ nearBy F t x j))

noncomputable def outDeg {V : Type} [Fintype V] (F : V → V → Prop) (x : V) : ℕ :=
  (Finset.univ.filter (F x)).card

noncomputable def kernelG {V : Type} [Fintype V] [DecidableEq V]
    (F U : V → V → Prop) (d : ℕ) (z m : ℂ) : Matrix V V ℂ :=
  (Matrix.of fun x y =>
    (if U x y then (1:ℂ) / (Real.sqrt ((d:ℝ)-1) : ℂ) else 0) -
    (if x=y then z + m * ((outDeg F x : ℂ) - outDeg U x) / ((d:ℂ)-1) else 0))⁻¹

def greenFit {V : Type} [Fintype V] [DecidableEq V] (F : V → V → Prop) (T : V → Prop)
    (d r : ℕ) (z m : ℂ) : Prop :=
  ∀ i j, ¬T i → ¬T j →
    ‖kernelG F F d z m i j - kernelG F (coreEdge F r i j) d z m i j‖ ≤
      (2:ℝ)^10 * ‖m‖ * (‖m‖ / Real.sqrt ((d:ℝ)-1))^r

def greenLink {N : ℕ} (F : Fin N → Fin N → Prop) (T : Fin N → Prop)
    (d ℓ : ℕ) (δ : ℝ) (z m : ℂ) (x y : Fin N) : Prop :=
  let r := 2*ℓ+1
  let M := (d:ℝ)^(9*ℓ) * (Real.log N)^δ
  ¬ T x ∧ ¬ T y ∧ ∃ u v, nearBy F (4*r) x u ∧ nearBy F (4*r) y v ∧
    M / Real.sqrt ((N:ℝ)*z.im) ≤ ‖kernelG F F d z m u v‖

noncomputable def oneComp {V : Type} [Fintype V] (D : V → Prop) (J : V → V → Prop)
    (x : V) : Finset V :=
  Finset.univ.filter fun y => D y ∧ Relation.ReflTransGen
    (fun u v => D u ∧ D v ∧ (J u v ∨ J v u)) x y

noncomputable def roots9 {V : Type} [Fintype V] {μ : ℕ} (a : Fin μ → V)
    (D : V → Prop) (J : V → V → Prop) : Finset V :=
  Finset.univ.biUnion fun i => oneComp D J (a i)

noncomputable def classes9 {V : Type} [Fintype V] (A : Finset V) (D : V → Prop)
    (J : V → V → Prop) : Finset (Finset V) :=
  insert A ((Finset.univ.filter fun x => D x ∧ x ∉ A).image (oneComp D J))

noncomputable def ball9 {V : Type} [Fintype V] (F : V → V → Prop) (r : ℕ)
    (C : Finset V) : Finset V :=
  Finset.univ.filter fun y => ∃ x ∈ C, nearBy F (2*r) x y

def close9 {V : Type} (H : V → V → Prop) (q : ℕ) (B C : Finset V) : Prop :=
  ∃ x ∈ B, ∃ y ∈ C, nearBy H q x y

noncomputable def merged9 {V : Type} [Fintype V] (H : V → V → Prop) (r : ℕ)
    (first : Finset V) (S : Finset (Finset V)) : Finset (Finset V) :=
  let rest := S.erase first
  insert first (rest.image fun B =>
    (oneComp (· ∈ rest) (close9 H (2*r)) B).biUnion id)

def apart9 {V : Type} {μ : ℕ} (a b : Fin μ → V) (i : Fin μ) (x : V) : Prop :=
  (∃ j, x = a j) ∨ ∃ k, k ≠ i ∧ x = b k

def farTest9 {V : Type} {μ : ℕ} (a b c : Fin μ → V)
    (W : Fin μ → Prop) (i : Fin μ) (x : V) : Prop :=
  (∃ k, k ≠ i ∧ x = a k) ∨ ∃ m, W m ∧ m ≠ i ∧ (x = b m ∨ x = c m)

def estimates9 {V : Type} [Fintype V] {μ : ℕ} (a b c : Fin μ → V)
    (W : Fin μ → Prop) (T : V → Prop) (F H J : V → V → Prop)
    (r R h ω : ℕ) : Prop :=
  let D := fun x => (∃ i, x = a i) ∨ ∃ i, W i ∧ x = b i
  let A := roots9 a D J
  let C := classes9 A D J
  let B := ball9 F r
  let S := C.image B
  let S' := merged9 H r (B A) S
  let E := fun i => ∃ x, apart9 a b i x ∧ J (b i) x
  let isolated := fun i => D (b i) ∧ oneComp D J (b i) = {b i} ∧
    ∃ Y ∈ S, b i ∈ Y ∧ ∀ x ∈ Y, ¬ apart9 a b i x
  let short := fun i => ∃ Y ∈ S', b i ∈ Y ∧
    (Y = B A ∨ ∃ x ∈ Y, ∃ y, farTest9 a b c W i y ∧ nearBy H (R/4) x y)
  (∀ x, ¬ T x →
     (Finset.univ.filter fun i => J x (b i)).card < h ∧
     (C.filter fun I => ∃ y ∈ I, J x y).card ≤ h) ∧
  (Finset.univ.filter E).card < h ∧
  (Finset.univ.filter fun i => ¬ isolated i).card ≤ h ∧
  (∀ Y ∈ S, (Finset.univ.filter fun i => b i ∈ Y).card ≤ h) ∧
  (Finset.univ.filter fun i => W i ∧ short i).card < h+5*ω ∧
  (∀ Y ∈ S', (Finset.univ.filter fun i => W i ∧ b i ∈ Y).card ≤ h+5*ω)

def cellBound9 {N μ : ℕ} (G : Fin N → Fin N → Prop) (T : Fin N → Prop)
    (l a : Fin μ → Fin N) (d ℓ R ω : ℕ) (δ ε : ℝ) (z m : ℂ) : Prop :=
  let F := outside G T
  let J := greenLink F T d ℓ δ z m
  let samples := (Finset.univ : Finset (Fin μ → Fin N × Fin N)).filter
    fun p => ∀ i, F (p i).1 (p i).2
  let good := fun p : Fin μ → Fin N × Fin N =>
    let b := fun i => (p i).1
    let c := fun i => (p i).2
    let W := switchOK G l a b c
    let H := rewired F a b c W
    estimates9 a b c W T F H J (2*ℓ+1) R ⌊Real.log N⌋₊ ω
  0 < samples.card ∧
    ((samples.filter fun p => ¬ good p).card : ℝ) / (samples.card:ℝ) ≤
      ε * (N:ℝ)^(-(ω:ℝ)+δ)

def claim_1 : Prop :=
  ∀ (α δ κ : ℝ) (d ω : ℕ), 4 < α → 8 ≤ ω → 0 < δ → δ < 1 / (ω : ℝ) →
  0 < κ → κ < δ / (2 * (ω : ℝ)+2) →
  ((ω:ℝ)+1) * (2:ℝ)^(2*ω+45) ≤ Real.sqrt ((d:ℝ)-1) →
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N*d → Even (N*d) → ∀ hN : 0 < N,
    let R := ⌊κ * Real.logb ((d:ℝ)-1) N⌋₊
    let L := ⌈α * Real.logb ((d:ℝ)-1) (Real.log N)⌉₊
    ∀ ℓ : ℕ, L ≤ ℓ → ℓ ≤ 2*L →
    ∀ z m : ℂ, 0 < z.im → 0 < m.im → z = -(m + 1/m) →
    ∀ G : Fin N → Fin N → Prop, regularBase G d R ω δ →
      let T := nearBy G ℓ ⟨0,hN⟩
      greenFit (outside G T) T d (2*ℓ+1) z m →
      ∀ (μ : ℕ) (l a : Fin μ → Fin N),
        Function.Injective (fun i => (l i,a i)) →
        (∀ x y, (T x ∧ ¬ T y ∧ G x y) ↔ ∃ i, l i = x ∧ a i = y) →
        cellBound9 G T l a d ℓ R ω δ ε z m

end Audit.A11319s22
