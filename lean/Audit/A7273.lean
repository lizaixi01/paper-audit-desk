import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7273

open scoped Classical
open MeasureTheory

abbrev Net (n : ℕ) := SimpleGraph (Fin n)

noncomputable def deg {V : Type} (G : SimpleGraph V) (x : V) : ℕ :=
  (G.neighborSet x).ncard

def bounded {V : Type} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ x, (G.neighborSet x).Finite ∧ deg G x ≤ d

def regular {n : ℕ} (G : Net n) (d : ℕ) : Prop :=
  ∀ x, deg G x = d

def graphs (n d : ℕ) : Set (Net n) := {G | regular G d}

noncomputable def chance {A : Type} (s : Set A) (p : A → Prop) : ℝ :=
  ({x ∈ s | p x}.ncard : ℝ) / s.ncard

def largeN (d : ℕ) (p : ℕ → Prop) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, 2 ≤ n → d < n → Even (n*d) → p n

def typical (d : ℕ) (b : ℝ) (p : ∀ n, Net n → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → largeN d fun n =>
    (graphs n d).Nonempty ∧
    chance (graphs n d) (fun G => ¬ p n G) ≤ ε * (n : ℝ) ^ b

noncomputable def scale (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) - 1)

noncomputable def semicircle (x : ℝ) : ℝ :=
  Real.sqrt (max 0 (4 - x^2)) / (2 * Real.pi)

noncomputable def sc (z : ℂ) : ℂ :=
  ∫ x : ℝ, (semicircle x : ℂ) / ((x : ℂ) - z)

noncomputable def km (d : ℕ) (z : ℂ) : ℂ :=
  ∫ x : ℝ in Set.Icc (-2 : ℝ) 2,
    ((semicircle x / (1 + 1 / ((d : ℝ) - 1) - x^2 / d) : ℝ) : ℂ) / ((x : ℂ) - z)

noncomputable def rate (d : ℕ) (z : ℂ) : ℝ := ‖sc z‖ / scale d

def resolventRow {V : Type} (G : SimpleGraph V) (d : ℕ) (z : ℂ)
    (x : V) (f : V → ℂ) : Prop :=
  Summable (fun y => ‖f y‖ ^ 2) ∧ ∀ y,
    (∑' k : G.neighborSet y, f k.val) / (scale d : ℂ) - z * f y =
      if x = y then 1 else 0

noncomputable def green {V : Type} (G : SimpleGraph V) (d : ℕ)
    (z : ℂ) (x : V) : V → ℂ :=
  Classical.epsilon (resolventRow G d z x)

abbrev TreeVertex {V : Type} (G : SimpleGraph V) (d : ℕ) (g : V → ℕ) :=
  Σ v : V, Option (Fin (d - g v - deg G v) × List (Fin (d-1)))

def extendTree {V : Type} (G : SimpleGraph V) (d : ℕ)
    (g : V → ℕ) : SimpleGraph (TreeVertex G d g) :=
  SimpleGraph.fromRel fun x y =>
    (∃ v w, G.Adj v w ∧ x = ⟨v, none⟩ ∧ y = ⟨w, none⟩) ∨
    ∃ (v : V) (k : Fin (d - g v - deg G v)),
      (x = ⟨v, none⟩ ∧ y = ⟨v, some (k, [])⟩) ∨
      ∃ (b : Fin (d-1)) (s : List (Fin (d-1))),
        x = ⟨v, some (k, s)⟩ ∧ y = ⟨v, some (k, b :: s)⟩

noncomputable def treeP {V : Type} (G : SimpleGraph V) (d : ℕ)
    (g : V → ℕ) (z : ℂ) (x y : V) : ℂ :=
  green (extendTree G d g) d z ⟨x, none⟩ ⟨y, none⟩

def keep {V : Type} (G : SimpleGraph V) (U : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ U ∧ y ∈ U ∧ G.Adj x y

def ballV {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.edist x y ≤ r}

def ballG {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : SimpleGraph V :=
  keep G (ballV G x r)

def layer {V : Type} (G : SimpleGraph V) (x : V) (r : ℕ) : Set V :=
  {y | G.edist x y = r}

def localEdges {V : Type} (G : SimpleGraph V) (i j : V) (r : ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => G.Adj x y ∧ G.edist i x + 1 + G.edist y j ≤ r

noncomputable def localP {V : Type} (G : SimpleGraph V) (d r : ℕ)
    (z : ℂ) (i j : V) : ℂ :=
  treeP (localEdges G i j r) d (fun x => d - deg G x) z i j

def approxOn {V : Type} (G : SimpleGraph V) (d r : ℕ)
    (z : ℂ) (U : Set V) (K : ℝ) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U,
    ‖green G d z i j - localP G d r z i j‖ ≤ K * ‖sc z‖ * rate d z ^ r

noncomputable def logN (n : ℕ) := Real.log (n : ℝ)
noncomputable def baseLog (d : ℕ) (x : ℝ) := Real.logb ((d : ℝ) - 1) x

def away (a : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  (logN n) ^ (1 - a / 2) ≤ ‖z - 2‖ ∧ (logN n) ^ (1 - a / 2) ≤ ‖z + 2‖

def spectral (a : ℝ) (n : ℕ) (z : ℂ) : Prop :=
  0 < z.im ∧ (logN n) ^ (48*a + 1) / (n : ℝ) ≤ z.im ∧ away a n z

def hypotheses (a : ℝ) (w d : ℕ) : Prop :=
  4 < a ∧ 8 ≤ w ∧ ((w : ℝ) + 1) * 2 ^ (2*w + 45) ≤ scale d

noncomputable def empirical {n : ℕ} (G : Net n) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ i, green G d z i i) / (n : ℂ)


def fewCycles {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ w

noncomputable def rad (d n : ℕ) (κ : ℝ) : ℕ := ⌊κ * baseLog d n⌋₊

def shortStructure {n : ℕ} (G : Net n) (w R : ℕ) (δ : ℝ) : Prop :=
  (∀ x, fewCycles (ballG G x R) w) ∧
    (({x | ¬ (ballG G x R).IsAcyclic} : Set (Fin n)).ncard : ℝ) ≤ (n : ℝ) ^ δ

def tailV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).1 else (ends e.1).2

def headV {V E : Type} (ends : E → V × V) (e : E × Bool) : V :=
  if e.2 then (ends e.1).2 else (ends e.1).1

def route {V E : Type} (ends : E → V × V) (x y : V) (p : List (E × Bool)) : Prop :=
  (x :: p.map (headV ends)) = p.map (tailV ends) ++ [y]

def noBack {V E : Type} (ends : E → V × V) (p : List (E × Bool)) : Prop :=
  ∀ (a b : List (E × Bool)) (e f : E × Bool),
    p = a ++ e :: f :: b → tailV ends e ≠ headV ends f

def excessMulti {V E : Type} (ends : E → V × V) (w : ℕ) : Prop :=
  ∃ cut : Finset E, cut.card ≤ w ∧ ∀ e ∉ cut,
    ¬ ∃ p, route ends (ends e).1 (ends e).2 p ∧ ∀ f ∈ p, f.1 ≠ e ∧ f.1 ∉ cut

def atMost {A : Type} (p : A → Prop) (k : ℕ) : Prop :=
  Nonempty ({u // p u} ↪ Fin k)

structure Params where
  a : ℝ
  w : ℕ
  d : ℕ
  δ : ℝ
  κ : ℝ

def Params.rangeOK (p : Params) : Prop :=
  4 < p.a ∧ 0 < p.δ ∧ p.δ < 1 / (p.w : ℝ) ∧ 0 < p.κ ∧
    p.κ < p.δ / (2*p.w + 2)

def Params.ok (p : Params) : Prop := p.rangeOK ∧ hypotheses p.a p.w p.d

noncomputable def Params.R (p : Params) (n : ℕ) := rad p.d n p.κ

noncomputable def Params.start (p : Params) (n : ℕ) : ℕ :=
  ⌈p.a * baseLog p.d (logN n)⌉₊

def Params.admits (p : Params) (n l : ℕ) : Prop :=
  p.start n ≤ l ∧ l ≤ 2 * p.start n

def Params.bar (p : Params) {n : ℕ} (G : Net n) : Prop :=
  regular G p.d ∧ shortStructure G p.w (p.R n) p.δ

def boundaryE {V : Type} (G : SimpleGraph V) (T : Set V) : Set (V × V) :=
  {e | G.Adj e.1 e.2 ∧ e.1 ∈ T ∧ e.2 ∉ T}

def outside {V : Type} (G : SimpleGraph V) (T : Set V) : SimpleGraph V :=
  keep G Tᶜ

def eraseInside {V : Type} (G : SimpleGraph V) (T : Set V) : SimpleGraph V :=
  SimpleGraph.fromRel fun i j => G.Adj i j ∧ ¬ (i ∈ T ∧ j ∈ T)

def closeBy {V : Type} (G : SimpleGraph V) (i j : V) (r : ℕ) : Prop :=
  G.edist i j ≤ r

def closeBoundary {n : ℕ} (G : Net n) (o : Fin n) (w R l : ℕ) : Prop :=
  let T := ballV G o l
  let B := boundaryE G T
  let H := outside G T
  ({e ∈ B | ∃ f ∈ B, f ≠ e ∧ closeBy H e.2 f.2 (R/2)}).ncard ≤ 2*w ∧
    ∀ x ∉ T, ({e ∈ B | closeBy H x e.2 (R/2)}).ncard ≤ w+1 ∧
      ({v ∈ layer G o l | closeBy (eraseInside G T) x v (R/2)}).ncard ≤ w+1

def componentOf {V : Type} (G : SimpleGraph V) (x : V) : Set V :=
  {y | G.Reachable x y}

def deficitBound {n : ℕ} (B : Net n) (U : Set (Fin n)) (cap : ℕ) : Prop :=
  let D := outside B U
  ∀ x ∉ U, (∑ y ∈ (componentOf D x).toFinset, (deg B y - deg D y)) ≤ cap

def annulusGroups {n : ℕ} (G : Net n) (o : Fin n) (R l : ℕ) :
    Set (Set (Fin n × Fin n)) :=
  let T := ballV G o l
  let B := boundaryE G T
  let D := outside (ballG G o R) T
  (fun e : Fin n × Fin n => {f ∈ B | D.Reachable e.2 f.2}) '' B

noncomputable def ancestorDepth {V : Type} (G : SimpleGraph V) (o x y : V) : ℕ :=
  (G.dist o x + G.dist o y - G.dist x y) / 2

noncomputable def decay {V : Type} (G : SimpleGraph V) (x y : V) (q : ℝ) : ℝ :=
  if G.Reachable x y then q ^ G.dist x y else 0

def deficitOK {n : ℕ} (G : Net n) (d : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, deg G x + g x ≤ d

def pieceBounds {n : ℕ} (G : Net n) (w : ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ x, fewCycles (keep G (componentOf G x)) w ∧
    (∑ y ∈ (componentOf G x).toFinset, g y) ≤ 8*w

noncomputable def normalized {n : ℕ} (G : Net n) (d : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if G.Adj i j then (scale d : ℂ)⁻¹ else 0

noncomputable def effective {n : ℕ} (G : Net n) (d : ℕ) (g : Fin n → ℕ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  normalized G d + Matrix.diagonal fun x =>
    (-sc z * ((d : ℂ) - g x - deg G x) / (scale d : ℂ)) / (scale d : ℂ)

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Draw (n : ℕ) := Edge n → Edge n

def samples {n : ℕ} (G : Net n) (o : Fin n) (l : ℕ) : Set (Draw n) :=
  let T := ballV G o l
  let B := boundaryE G T
  {s | (∀ i ∈ B, (outside G T).Adj (s i).1 (s i).2) ∧ ∀ i ∉ B, s i = i}

structure Swap (n : ℕ) where
  G : Net n
  o : Fin n
  l : ℕ
  s : Draw n

variable {n : ℕ}

def Swap.T (u : Swap n) := ballV u.G u.o u.l
def Swap.B (u : Swap n) := boundaryE u.G u.T
def Swap.D (u : Swap n) := outside u.G u.T
def Swap.b (u : Swap n) (i : Edge n) := (u.s i).1
def Swap.c (u : Swap n) (i : Edge n) := (u.s i).2
def Swap.valid (u : Swap n) := u.s ∈ samples u.G u.o u.l
noncomputable def Swap.mu (u : Swap n) := u.B.ncard
noncomputable def Swap.r (u : Swap n) := 2*u.l+1

def pairEdge (e : Edge n) (x y : Fin n) : Prop :=
  e = (x,y) ∨ e = (y,x)

def Swap.support (u : Swap n) (i : Edge n) : Set (Fin n) :=
  {i.1, i.2, u.b i, u.c i}

def Swap.W (u : Swap n) : Set (Edge n) :=
  {i ∈ u.B | (u.support i).ncard = 4 ∧
    (∀ x ∈ u.support i, ∀ y ∈ u.support i, u.G.Adj x y ↔
      pairEdge i x y ∨ pairEdge (u.s i) x y) ∧
    ∀ j ∈ u.B, j ≠ i → (u.support i ∩ u.support j).ncard ≤ 1}

noncomputable def Swap.nu (u : Swap n) := u.W.ncard

noncomputable def Swap.aNew (u : Swap n) (i : Edge n) : Fin n :=
  if i ∈ u.W then u.c i else i.2

def Swap.hat (u : Swap n) : Net n :=
  SimpleGraph.fromRel fun x y =>
    u.D.Adj x y ∧ ¬ ∃ i ∈ u.W, pairEdge (u.s i) x y

def Swap.changed (u : Swap n) : Net n :=
  SimpleGraph.fromRel fun x y =>
    (u.G.Adj x y ∧ ¬ ∃ i ∈ u.W, pairEdge i x y ∨ pairEdge (u.s i) x y) ∨
    ∃ i ∈ u.W, (x = i.1 ∧ y = u.c i) ∨ (x = i.2 ∧ y = u.b i)

def Swap.tilde (u : Swap n) : Net n := outside u.changed u.T

noncomputable def Swap.nextData (u : Swap n) : Draw n :=
  fun j => if h : ∃ i ∈ u.B, (i.1, u.aNew i) = j then
    let i := h.choose
    if i ∈ u.W then (i.2, u.b i) else u.s i
  else j

noncomputable def Swap.nextSwap (u : Swap n) : Swap n :=
  ⟨u.changed, u.o, u.l, u.nextData⟩

def experiment (d : ℕ) (o : Fin n) (l : ℕ) : Prop :=
  (graphs n d).Nonempty ∧ ∀ G ∈ graphs n d, (samples G o l).Nonempty

noncomputable def joint (d : ℕ) (o : Fin n) (l : ℕ)
    (E : Swap n → Prop) : ℝ :=
  (∑ G ∈ (graphs n d).toFinset, chance (samples G o l) fun s =>
    E ⟨G, o, l, s⟩) / (graphs n d).ncard

def inSpace (d : ℕ) (u : Swap n) : Prop := regular u.G d ∧ u.valid

def claim_15 : Prop :=
  ∀ (N d : ℕ) (o : Fin N) (l : ℕ), experiment d o l →
    ∀ A : Set (Net N), chance (graphs N d) (· ∈ A) =
      joint d o l (fun u => u.G ∈ A)

def claim_16 : Prop :=
  ∀ (N d : ℕ) (u : Swap N), experiment d u.o u.l → inSpace d u →
    inSpace d u.nextSwap ∧
    ballV u.changed u.o u.l = u.T ∧
    ballG u.changed u.o u.l = ballG u.G u.o u.l ∧
    u.nextSwap.nextSwap = u

def claim_17 : Prop :=
  ∀ (N d : ℕ) (o : Fin N) (l : ℕ), experiment d o l →
    (∀ A : Set (Swap N), joint d o l (fun u => u.nextSwap ∈ A) =
      joint d o l (· ∈ A)) ∧
    (∀ B : Set (Net N), joint d o l (fun u => u.changed ∈ B) =
      chance (graphs N d) (· ∈ B))

noncomputable def switchedChance (G : Net n) (o : Fin n) (l : ℕ)
    (A : Set (Net n)) : ℝ :=
  chance (samples G o l) fun s => (Swap.mk G o l s).changed ∈ A

def claim_18 : Prop :=
  ∀ (N d : ℕ) (o : Fin N) (l : ℕ), experiment d o l →
    ∀ (A B C D : Set (Net N)), A ⊆ B → B ⊆ C → C ⊆ graphs N d → D ⊆ C →
      ∀ q₀ q₁ q₂ : ℝ, 0 ≤ q₀ → 0 ≤ q₁ → 0 ≤ q₂ →
        chance (graphs N d) (· ∉ C) ≤ q₀ →
        (∀ G ∈ A, switchedChance G o l (C \ B) ≤ q₁) →
        (∀ G ∈ B, switchedChance G o l (C \ D) ≤ q₂) →
        chance (graphs N d) (· ∈ A \ (A ∩ D)) ≤ q₀ + q₁ + q₂

def highDraw (G : Net n) (o : Fin n) (l : ℕ) (bound : ℝ) (P : Swap n → Prop) : Prop :=
  (samples G o l).Nonempty ∧
    chance (samples G o l) (fun s => ¬ P ⟨G, o, l, s⟩) ≤ bound

def claim_19 : Prop :=
  ∀ p : Params, p.ok → ∀ δ : ℝ, 0 < δ →
    (largeN p.d fun N => ∀ (o : Fin N) (l : ℕ), p.admits N l →
      ∀ G ∈ graphs N p.d, (samples G o l).Nonempty ∧
        ∀ i ∈ boundaryE G (ballV G o l), ∀ x ∉ ballV G o l,
          chance (samples G o l) (fun s => (s i).1 = x) =
            chance (samples G o l) (fun s => (s i).2 = x) ∧
          chance (samples G o l) (fun s => (s i).2 = x) ≤ 2 / (N : ℝ)) ∧
    (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
      largeN p.d fun N => ∀ (o : Fin N) (l : ℕ), p.admits N l →
        ∀ G ∈ graphs N p.d, highDraw G o l (ε * (N : ℝ) ^ (δ - k))
          (fun u => u.mu < u.nu + 3*k))

def Swap.badA (u : Swap n) (R : ℕ) : Set (Edge n) :=
  {i ∈ u.B | ∃ j ∈ u.B, (j ≠ i ∧ closeBy u.D i.2 j.2 (R/2)) ∨
    closeBy u.D i.2 (u.b j) (R/2)}

def Swap.badB (u : Swap n) (R : ℕ) : Set (Edge n) :=
  {i ∈ u.B | ∃ j ∈ u.B, (j ≠ i ∧ closeBy u.D (u.b i) (u.b j) (R/2)) ∨
    closeBy u.D (u.b i) j.2 (R/2)}

def Swap.nearBounds (u : Swap n) (p : Params) : Prop :=
  (u.badA (p.R n)).ncard < 3*p.w ∧ (u.badB (p.R n)).ncard < 2*p.w

def Swap.metricBounds (u : Swap n) (p : Params) : Prop :=
  (∀ x ∉ u.T, ({i ∈ u.B | closeBy u.D x (u.b i) (p.R n/2)}).ncard < p.w) ∧
  u.nearBounds p ∧
  ({i ∈ u.B | ¬ (ballG u.D (u.c i) (p.R n)).IsAcyclic}).ncard < p.w

noncomputable def Params.error (p : Params) (N : ℕ) (ε : ℝ) : ℝ :=
  ε * (N : ℝ) ^ (p.δ - p.w)

def claim_20 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε →
    largeN p.d fun N => ∀ (G : Net N) (o : Fin N) (l : ℕ),
      p.admits N l → p.bar G → highDraw G o l (p.error N ε) (fun u => u.metricBounds p)

end Audit.A7273
