import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319s42

open scoped Classical

def parameters (α : ℝ) (ω d : ℕ) (δ κ : ℝ) : Prop :=
  4 < α ∧ 8 ≤ ω ∧ 0 < δ ∧ δ < 1 / (ω : ℝ) ∧
  0 < κ ∧ κ < δ / (2 * (ω : ℝ) + 2) ∧
  ((ω : ℝ) + 1) * 2 ^ (2 * ω + 45) ≤ Real.sqrt ((d : ℝ) - 1)

noncomputable def ellBase (N d : ℕ) (α : ℝ) : ℕ :=
  ⌈α * (Real.log (Real.log N) / Real.log ((d : ℝ) - 1))⌉₊

noncomputable def largeRadius (N d : ℕ) (κ : ℝ) : ℕ :=
  ⌊κ * (Real.log N / Real.log ((d : ℝ) - 1))⌋₊

noncomputable def cellScale (N d ℓ : ℕ) (δ : ℝ) : ℝ :=
  (d : ℝ) ^ (9 * ℓ) * (Real.log N) ^ δ

def semicircle (z m : ℂ) : Prop :=
  0 < z.im ∧ 0 < m.im ∧ m * (z + m) = -1

noncomputable def degree {N : ℕ} (A : Fin N → Fin N → Prop) (u : Fin N) : ℕ :=
  (Finset.univ.filter (fun v => A u v)).card

def regular {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) : Prop :=
  (∀ u : Fin N, ¬ A u u) ∧ (∀ u v : Fin N, A u v ↔ A v u) ∧
  ∀ u : Fin N, degree A u = d

def within {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x y : Fin N) : Prop :=
  ∃ n : ℕ, n ≤ k ∧ ∃ p : ℕ → Fin N, p 0 = x ∧ p n = y ∧
    ∀ t : ℕ, t < n → A (p t) (p (t + 1))

noncomputable def ball {N : ℕ} (A : Fin N → Fin N → Prop) (k : ℕ) (x : Fin N) :
    Finset (Fin N) :=
  Finset.univ.filter (fun y => within A k x y)

noncomputable def ballExcess {N : ℕ} (A : Fin N → Fin N → Prop) (R : ℕ) (x : Fin N) : ℕ :=
  let B := ball A R x
  let edges := Finset.univ.filter (fun e : Fin N × Fin N =>
    e.1 < e.2 ∧ e.1 ∈ B ∧ e.2 ∈ B ∧ A e.1 e.2)
  edges.card + 1 - B.card

def barOmega {N : ℕ} (A : Fin N → Fin N → Prop) (d ω R : ℕ) (δ : ℝ) : Prop :=
  regular A d ∧ (∀ x : Fin N, ballExcess A R x ≤ ω) ∧
  ((Finset.univ.filter (fun x : Fin N => 0 < ballExcess A R x)).card : ℝ) ≤ (N : ℝ) ^ δ

def removeVertices {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N))
    (u v : Fin N) : Prop :=
  u ∉ T ∧ v ∉ T ∧ A u v

def shortEdges {N : ℕ} (A : Fin N → Fin N → Prop) (r : ℕ) (i j u v : Fin N) : Prop :=
  A u v ∧ ∃ a b : ℕ, a + 1 + b ≤ r ∧
    ((within A a i u ∧ within A b v j) ∨ (within A a i v ∧ within A b u j))

noncomputable def shiftedInverse {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ)
    (z : ℂ) (shift : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (Matrix.of (fun u v : Fin N =>
    (if A u v then (Real.sqrt ((d : ℝ) - 1) : ℂ)⁻¹ else 0) -
    (if u = v then z + shift u else 0)))⁻¹

noncomputable def green {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) (z : ℂ)
    (i j : Fin N) : ℂ :=
  shiftedInverse A d z (fun _ => 0) i j

noncomputable def localized {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) (z m : ℂ)
    (r : ℕ) (i j : Fin N) : ℂ :=
  let E := shortEdges A r i j
  shiftedInverse E d z
    (fun u => m * ((degree A u - degree E u : ℕ) : ℂ) / ((d : ℂ) - 1)) i j

def linked {N : ℕ} (D : Fin N → Fin N → Prop) (d : ℕ) (z : ℂ) (M : ℝ) (r : ℕ)
    (x y : Fin N) : Prop :=
  ∃ u v : Fin N, within D (4 * r) x u ∧ within D (4 * r) y v ∧
    M / Real.sqrt ((N : ℝ) * z.im) ≤ ‖green D d z u v‖

noncomputable def boundary {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N)) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun e => e.1 ∈ T ∧ e.2 ∉ T ∧ A e.1 e.2)

noncomputable def orientedEdges {N : ℕ} (D : Fin N → Fin N → Prop) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun e => D e.1 e.2)

def Draw {N : ℕ} (E : Finset (Fin N × Fin N)) := ↥E → Fin N × Fin N

noncomputable def samples {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N)) :
    Finset (Draw (boundary A T)) :=
  (Finset.univ : Finset (↥(boundary A T) → Fin N × Fin N)).filter
    (fun S => ∀ i, S i ∈ orientedEdges (removeVertices A T))

def matchesEdge {N : ℕ} (e : Fin N × Fin N) (u v : Fin N) : Prop :=
  (u = e.1 ∧ v = e.2) ∨ (u = e.2 ∧ v = e.1)

def endsOf {N : ℕ} (e f : Fin N × Fin N) : Finset (Fin N) :=
  {e.1, e.2, f.1, f.2}

noncomputable def switchable {N : ℕ} (A : Fin N → Fin N → Prop)
    (E : Finset (Fin N × Fin N)) (S : Draw E) : Finset ↥E :=
  Finset.univ.filter (fun i : ↥E =>
    let U := endsOf i.val (S i)
    U.card = 4 ∧
    (∀ u ∈ U, ∀ v ∈ U, A u v ↔ matchesEdge i.val u v ∨ matchesEdge (S i) u v) ∧
    ∀ j : ↥E, j ≠ i → (U ∩ endsOf j.val (S j)).card ≤ 1)

def switched {N : ℕ} (A : Fin N → Fin N → Prop)
    (E : Finset (Fin N × Fin N)) (S : Draw E) (u v : Fin N) : Prop :=
  let W := switchable A E S
  (A u v ∧ ¬ ∃ i ∈ W, matchesEdge i.val u v ∨ matchesEdge (S i) u v) ∨
    ∃ i ∈ W, matchesEdge (i.val.1, (S i).2) u v ∨ matchesEdge (i.val.2, (S i).1) u v

def seed {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Draw E)
    (W : Finset ↥E) (x : Fin N) : Prop :=
  (∃ i : ↥E, i.val.2 = x) ∨ ∃ i ∈ W, (S i).1 = x

def cellCore {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Draw E)
    (W : Finset ↥E) (L : Fin N → Fin N → Prop) (p q : Fin N) : Prop :=
  let a := fun x => ∃ i : ↥E, i.val.2 = x
  let U := seed E S W
  U p ∧ U q ∧ within (fun x y => U x ∧ U y ∧ (L x y ∨ (a x ∧ a y))) N p q

def firstCore {N : ℕ} (E : Finset (Fin N × Fin N)) (C : Fin N → Fin N → Prop)
    (p : Fin N) : Prop :=
  ∃ i : ↥E, C p i.val.2

def inCell {N : ℕ} (D C : Fin N → Fin N → Prop) (r : ℕ) (p x : Fin N) : Prop :=
  ∃ y : Fin N, C p y ∧ within D (2 * r) y x

def inMergedCell {N : ℕ} (E : Finset (Fin N × Fin N))
    (D B C : Fin N → Fin N → Prop) (r : ℕ) (p x : Fin N) : Prop :=
  let V := inCell D C r
  let joinCells := fun s t =>
    C s t ∨ (¬ firstCore E C s ∧ ¬ firstCore E C t ∧
      ∃ u v : Fin N, V s u ∧ V t v ∧ within B (2 * r) u v)
  ∃ q : Fin N, within joinCells N p q ∧ V q x

def nearOther {N : ℕ} (E : Finset (Fin N × Fin N)) (S : Draw E)
    (W : Finset ↥E) (B : Fin N → Fin N → Prop) (R : ℕ) (i : ↥E) (x : Fin N) : Prop :=
  (∃ k : ↥E, k ≠ i ∧ within B (R / 4) x k.val.2) ∨
    ∃ k ∈ W, k ≠ i ∧ (within B (R / 4) x (S k).1 ∨ within B (R / 4) x (S k).2)

def distanceConditions {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N))
    (E : Finset (Fin N × Fin N)) (S : Draw E) (ω R : ℕ) : Prop :=
  let D := removeVertices A T
  let U := fun u v => A u v ∧ ¬ (u ∈ T ∧ v ∈ T)
  let I : Finset ↥E := Finset.univ
  let close := within D (R / 2)
  let nearA := fun i : ↥E => ∃ j : ↥E, j ≠ i ∧ close i.val.2 j.val.2
  (I.filter nearA).card ≤ 2 * ω ∧
  (∀ x : Fin N, x ∉ T →
    (I.filter (fun i => close x i.val.2)).card ≤ ω + 1 ∧
    ((E.image Prod.fst).filter (fun v => within U (R / 2) x v)).card ≤ ω + 1 ∧
    (I.filter (fun i => close x (S i).1)).card < ω) ∧
  (I.filter (fun i => nearA i ∨ ∃ j : ↥E, close i.val.2 (S j).1)).card < 3 * ω ∧
  (I.filter (fun i => (∃ j : ↥E, close (S i).1 j.val.2) ∨
    ∃ j : ↥E, j ≠ i ∧ close (S i).1 (S j).1)).card < 2 * ω

def greenConditions {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N))
    (E : Finset (Fin N × Fin N)) (S : Draw E) (d ω R r : ℕ) (z : ℂ) (M : ℝ) : Prop :=
  let D := removeVertices A T
  let B := removeVertices (switched A E S) T
  let W := switchable A E S
  let L := linked D d z M r
  let C := cellCore E S W L
  let V := inMergedCell E D B C r
  let I : Finset ↥E := Finset.univ
  let n := ⌊Real.log N⌋₊
  (∀ x : Fin N, x ∉ T → (I.filter (fun i => L x (S i).1)).card < n) ∧
  (I.filter (fun i => (∃ j : ↥E, L (S i).1 j.val.2) ∨
    ∃ j : ↥E, j ≠ i ∧ L (S i).1 (S j).1)).card < n ∧
  (W.filter (fun i => ∃ p : Fin N, V p (S i).1 ∧
    (firstCore E C p ∨ ∃ x : Fin N, V p x ∧ nearOther E S W B R i x))).card < n + 5 * ω

def inF {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N))
    (E : Finset (Fin N × Fin N)) (S : Draw E) (d ω R r : ℕ) (z : ℂ) (M : ℝ) : Prop :=
  E.card ≤ (switchable A E S).card + 3 * ω ∧
  (Finset.univ.filter (fun i : ↥E =>
    0 < ballExcess (removeVertices A T) R (S i).2)).card < ω ∧
  distanceConditions A T E S ω R ∧ greenConditions A T E S d ω R r z M

noncomputable def globalI {N : ℕ} (A : Fin N → Fin N → Prop) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ e ∈ orientedEdges A, green (removeVertices A {e.1}) d z e.2 e.2) /
    ((N : ℂ) * (d : ℂ))

noncomputable def diagonalError {N : ℕ} (D : Fin N → Fin N → Prop) (d r : ℕ)
    (z m : ℂ) (x : Fin N) : ℂ :=
  green D d z x x - localized D d z m r x x

noncomputable def boundaryScale (N d r μ : ℕ) (m : ℂ) (δ : ℝ) : ℝ :=
  (Real.log N) ^ ((1 : ℝ) / 2 + δ) * ‖m‖ * (‖m‖ / Real.sqrt ((d : ℝ) - 1)) ^ r /
    Real.sqrt μ

def inFPrime {N : ℕ} (A : Fin N → Fin N → Prop) (T : Finset (Fin N))
    (E : Finset (Fin N × Fin N)) (S : Draw E) (d ω R r : ℕ) (z m : ℂ) (M δ : ℝ) : Prop :=
  let D := removeVertices A T
  let avg := (∑ k : ↥E, diagonalError (removeVertices D {(S k).1}) d r z m (S k).2) /
    (E.card : ℂ)
  inF A T E S d ω R r z M ∧
    ‖avg - (globalI D d z - m)‖ ≤ boundaryScale N d r E.card m δ

def improvedBounds {N : ℕ} (B : Fin N → Fin N → Prop) (o : Fin N)
    (d ω ℓ R μ : ℕ) (K δ : ℝ) (z m : ℂ) : Prop :=
  let r := 2 * ℓ + 1
  let h := Real.sqrt ((d : ℝ) - 1)
  let q := ‖m‖ / h
  let md := m / (1 - m ^ 2 / ((d : ℂ) - 1))
  let bias := globalI B d z - m
  let scale := (Real.log N) ^ ((1 : ℝ) / 2 + δ) * ‖m‖ /
    Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) ^ ℓ)
  let neighbors := Finset.univ.filter (fun x : Fin N => B o x)
  let avg := (∑ x ∈ neighbors, green B d z o x) / (d : ℂ)
  ‖green B d z o o - localized B d z m r o o -
    md ^ 2 * m ^ (2 * ℓ) * (μ : ℂ) / ((d : ℂ) - 1) ^ (ℓ + 1) * bias‖ ≤
      2 ^ (2 * ω + 10) * K ^ 3 * ‖m‖ * q ^ (r + 1) ∧
  (∀ x : Fin N, x ≠ o →
    ‖green B d z o x - localized B d z m r o x‖ ≤
      ((ω : ℝ) + 1) * 2 ^ (2 * ω + 14) * K ^ 3 * ‖m‖ * q ^ (r + 1)) ∧
  (ballExcess B R o = 0 →
    ‖green B d z o o - md - md ^ 2 * m ^ (2 * ℓ) * (d : ℂ) / ((d : ℂ) - 1) * bias‖ ≤
      4 * scale * q ^ r ∧
    ‖avg + md * m / (h : ℂ) -
      (-(md ^ 2) * m ^ (2 * ℓ - 1) * (1 + m ^ 2) / (h : ℂ)) * bias‖ ≤
      16 * scale * q ^ (r + 1))

def claim_1 : Prop :=
  ∀ (α : ℝ) (ω d : ℕ) (δ κ K : ℝ), parameters α ω d δ κ → 2 ≤ K →
    let h := Real.sqrt ((d : ℝ) - 1)
    max (((ω : ℝ) + 1) ^ 2 * 2 ^ (2 * ω + 10)) (2 ^ 8 * ((ω : ℝ) + 1) * K) ≤ h →
    ∃ τ : ℝ, 0 < τ ∧ ∃ N₀ : ℕ,
      ∀ N : ℕ, N₀ ≤ N → Even (N * d) →
      ∀ ℓ : ℕ, ellBase N d α ≤ ℓ → ℓ ≤ 2 * ellBase N d α →
      ∀ z m : ℂ, semicircle z m →
        let R := largeRadius N d κ
        let r := 2 * ℓ + 1
        let q := ‖m‖ / h
        let M := cellScale N d ℓ δ
        let n : ℝ := (⌊Real.log N⌋₊ : ℕ)
        n * q ^ r < τ → n ^ 2 * q ^ ℓ < τ →
        M * ((d : ℝ) - 1) ^ (ℓ + 1) ≤ Real.sqrt ((N : ℝ) * z.im) →
        M ≤ Real.sqrt ((N : ℝ) * z.im) * q ^ (3 * r + 2) →
        ∀ (A : Fin N → Fin N → Prop) (o : Fin N), barOmega A d ω R δ →
          let T := ball A ℓ o
          let D := removeVertices A T
          let E := boundary A T
          (∀ i j : Fin N, i ∉ T → j ∉ T →
            ‖green D d z i j - localized D d z m r i j‖ ≤ K * ‖m‖ * q ^ r) →
          (∀ i j : Fin N, i ∉ T → j ∉ T →
            ‖green D d z i j - localized D d z m r i j‖ ≤ 2 ^ 10 * ‖m‖ * q ^ r) →
          ∀ S : Draw E, S ∈ samples A T → inFPrime A T E S d ω R r z m M δ →
            let B := switched A E S
            barOmega B d ω R δ →
              improvedBounds B o d ω ℓ R E.card K δ z m

end Audit.A11319s42
