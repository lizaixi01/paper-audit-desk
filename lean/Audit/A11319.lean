import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11319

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

def fewCycles {V : Type} (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsAcyclic ∧
    (G.edgeSet \ H.edgeSet).Finite ∧ (G.edgeSet \ H.edgeSet).ncard ≤ w

noncomputable def rad (d n : ℕ) (κ : ℝ) : ℕ := ⌊κ * baseLog d n⌋₊

def shortStructure {n : ℕ} (G : Net n) (w R : ℕ) (δ : ℝ) : Prop :=
  (∀ x, fewCycles (ballG G x R) w) ∧
    (({x | ¬ (ballG G x R).IsAcyclic} : Set (Fin n)).ncard : ℝ) ≤ (n : ℝ) ^ δ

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

def highDraw (G : Net n) (o : Fin n) (l : ℕ) (bound : ℝ) (P : Swap n → Prop) : Prop :=
  (samples G o l).Nonempty ∧
    chance (samples G o l) (fun s => ¬ P ⟨G, o, l, s⟩) ≤ bound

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

def Swap.pair (u : Swap n) (i : Edge n) : Set (Fin n) := {i.2, u.b i}

def nearSets {V : Type} (G : SimpleGraph V) (A B : Set V) (m : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, closeBy G x y m

-- [REPAIR] Proposition 8.2 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。两个坏指标集取印刷式严格界，半径比较按整数距离取整。
def claim_21 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N => ∀ u : Swap N,
    p.admits N u.l → p.bar u.G → u.valid → u.nearBounds p →
      (∀ i ∈ u.B \ (u.badA (p.R N) ∪ u.badB (p.R N)),
        ∀ j ∈ u.B, j ≠ i → ¬ nearSets u.tilde (u.pair i) (u.pair j) (p.R N/2)) ∧
      ∀ x ∉ u.T, ({i ∈ u.B | nearSets u.tilde {x} (u.pair i) (p.R N/4)}).ncard ≤ 5*p.w

noncomputable def logFloor (N : ℕ) : ℕ := ⌊logN N⌋₊

noncomputable def Params.M (p : Params) (N l : ℕ) : ℝ :=
  (p.d : ℝ) ^ (9*l) * logN N ^ p.δ

noncomputable def etaScale (N : ℕ) (z : ℂ) : ℝ := Real.sqrt (N*z.im)

def plusAt (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) : Prop :=
  let T := ballV G o l
  p.bar G ∧ approxOn (outside G T) p.d (2*l+1) z Tᶜ (2^10)

def Swap.similar (u : Swap n) (p : Params) (z : ℂ) (x y : Fin n) : Prop :=
  x ∉ u.T ∧ y ∉ u.T ∧ ∃ a b, closeBy u.D x a (4*u.r) ∧ closeBy u.D y b (4*u.r) ∧
    p.M n u.l / etaScale n z ≤ ‖green u.D p.d z a b‖

def Swap.aset (u : Swap n) := Prod.snd '' u.B
def Swap.sites (u : Swap n) := u.aset ∪ u.b '' u.W

def Swap.clusters (u : Swap n) (p : Params) (z : ℂ) : Set (Set (Fin n)) :=
  let R := SimpleGraph.fromRel fun x y => x ∈ u.sites ∧ y ∈ u.sites ∧
    (u.similar p z x y ∨ (x ∈ u.aset ∧ y ∈ u.aset))
  componentOf R '' u.sites

def Swap.cell (u : Swap n) (A : Set (Fin n)) : Set (Fin n) :=
  {x | ∃ y ∈ A, closeBy u.D x y (2*u.r)}

def Swap.touches (u : Swap n) (p : Params) (z : ℂ) (x : Fin n) (A : Set (Fin n)) :=
  ∃ y ∈ A, u.similar p z x y

def Swap.merged (u : Swap n) (p : Params) (z : ℂ) : Set (Set (Fin n)) :=
  let C := u.clusters p z
  let R := SimpleGraph.fromRel fun A B => A ∈ C ∧ B ∈ C ∧
    Disjoint A u.aset ∧ Disjoint B u.aset ∧ nearSets u.tilde (u.cell A) (u.cell B) (2*u.r)
  (fun A => ⋃ B ∈ componentOf R A, u.cell B) '' C

def Swap.others (u : Swap n) (i : Edge n) : Set (Fin n) :=
  Prod.snd '' (u.B \ {i}) ∪ u.b '' (u.W \ {i}) ∪ u.c '' (u.W \ {i})

def Swap.isolatedCell (u : Swap n) (p : Params) (z : ℂ) (i : Edge n) : Prop :=
  ∀ C ∈ u.merged p z, u.b i ∈ C →
    Disjoint C u.aset ∧ ¬ nearSets u.tilde C (u.others i) (p.R n / 4)

def Swap.cellInequalities (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  (∀ x ∉ u.T, ({i ∈ u.B | u.similar p z x (u.b i)}).ncard < logFloor n) ∧
  ({i ∈ u.B | ∃ j ∈ u.B, u.similar p z (u.b i) j.2 ∨
    (j ≠ i ∧ u.similar p z (u.b i) (u.b j))}).ncard < logFloor n ∧
  ({i ∈ u.W | ¬ u.isolatedCell p z i}).ncard < logFloor n + 5*p.w

def Swap.singletonAt (u : Swap n) (p : Params) (z : ℂ) (i : Edge n) : Prop :=
  (∀ x ∈ u.sites, x ≠ u.b i → ¬ u.similar p z (u.b i) x) ∧
  (∀ A ∈ u.clusters p z, u.b i ∈ u.cell A →
    Disjoint (u.cell A) (u.aset ∪ u.b '' (u.B \ {i})))

def Swap.cellConsequences (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  ({i ∈ u.B | ¬ u.singletonAt p z i}).ncard ≤ logFloor n ∧
  (∀ x ∉ u.T, ({A ∈ u.clusters p z | u.touches p z x A}).ncard ≤ logFloor n) ∧
  (∀ A ∈ u.clusters p z, ({i ∈ u.B | u.b i ∈ u.cell A}).ncard ≤ logFloor n) ∧
  (∀ C ∈ u.merged p z, ({i ∈ u.W | u.b i ∈ C}).ncard ≤ logFloor n + 5*p.w)

-- [REPAIR] Proposition 9.2 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。均匀概率的样本空间非空性在结论中明列。按定义9.1用全部a及可换的b建胞元，按原式用指标计数。
def claim_22 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      plusAt p G o l z → highDraw G o l (p.error N ε)
        (fun u => u.cellInequalities p z ∧ u.cellConsequences p z)

-- [REPAIR] Lemma 9.3 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。接近关系只看原删球图，记录样本的字段不参与。
def claim_23 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N => ∀ (u : Swap N) (z : ℂ),
    p.admits N u.l → 0 < z.im → plusAt p u.G u.o u.l z →
      ∀ x ∉ u.T, ∀ y ∉ u.T, ¬ u.similar p z x y → ¬ closeBy u.D x y (8*u.r)

-- [REPAIR] Lemma 9.4 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。均匀概率的样本空间非空性在结论中明列。采用第9节中以d为底的M。
def claim_24 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N => ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ),
    p.admits N l → 0 < z.im → plusAt p G o l z →
      ∀ x ∉ ballV G o l, ∀ i ∈ boundaryE G (ballV G o l),
        (samples G o l).Nonempty ∧
        chance (samples G o l) (fun s => (Swap.mk G o l s).similar p z (s i).1 x) ≤
          16 * ((p.d : ℝ) - 1) ^ (8*(2*l+1)) / (p.M N l)^2

def Params.localRange (p : Params) := p.rangeOK ∧ 8 ≤ p.w ∧ 3 ≤ p.d

def Params.d10 (p : Params) : Prop :=
  ((p.w : ℝ)+1)^2 * 2 ^ (2*p.w+10) ≤ scale p.d

def removeEstimate (p : Params) (G : Net n) (l : ℕ) (z : ℂ) (U : Set (Fin n)) (K : ℝ) :=
  approxOn (outside G U) p.d (2*l+1) z Uᶜ K

-- [REPAIR] Proposition 10.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。
def claim_25 : Prop :=
  ∀ p : Params, p.localRange → p.d10 → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      p.bar G → approxOn G p.d (2*l+1) z Set.univ 1 →
      removeEstimate p G l z (ballV G o l) 2

-- [REPAIR] Proposition 10.2 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。
def claim_26 : Prop :=
  ∀ p : Params, p.localRange → p.d10 → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      p.bar G → approxOn G p.d (2*l+1) z Set.univ 1 →
      ∀ U ⊆ ballV G o l, U.ncard ≤ 2*p.w+2 → removeEstimate p G l z U (3/2)

noncomputable def ratio (p : Params) (sq : Bool) (N l : ℕ) (z : ℂ) : ℝ :=
  if sq then (logFloor N : ℝ)^2 * rate p.d z ^ l
  else (logFloor N : ℝ) * rate p.d z ^ (2*l+1)

def inRegime (p : Params) (sq : Bool) (P : ℕ → ℕ → ℂ → Prop) : Prop :=
  ∀ (L : ℕ → ℕ) (Z : ℕ → ℂ),
    (∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
      p.admits N (L N) → 0 < (Z N).im → ratio p sq N (L N) (Z N) ≤ ε) →
    largeN p.d fun N => p.admits N (L N) → 0 < (Z N).im → P N (L N) (Z N)

def Params.d11 (p : Params) (K : ℝ) :=
  p.d10 ∧ 2^8 * ((p.w : ℝ)+1) * K ≤ scale p.d

def enoughEta (p : Params) (N l : ℕ) (z : ℂ) : Prop :=
  p.M N l * ((p.d : ℝ)-1)^(l+1) ≤ etaScale N z

def etaPower (p : Params) (N l : ℕ) (z : ℂ) (t : ℕ) : Prop :=
  p.M N l ≤ etaScale N z * rate p.d z ^ t

def Swap.eventF (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  u.nu + 3*p.w ≥ u.mu ∧
  closeBoundary u.G u.o p.w (p.R n) u.l ∧ u.metricBounds p ∧ u.cellInequalities p z

def Swap.separated (u : Swap n) (p : Params) (z : ℂ) (x y : Fin n) : Prop :=
  (∃ A ∈ u.clusters p z, ∃ B ∈ u.clusters p z, A ≠ B ∧ x ∈ u.cell A ∧ y ∈ u.cell B) ∨
  (∃ A ∈ u.clusters p z, y ∈ u.cell A ∧ ¬ u.touches p z x A)

def Swap.stable (u : Swap n) (p : Params) (z : ℂ) (K : ℝ) : Prop :=
  approxOn u.hat p.d u.r z u.Tᶜ (2*K) ∧
  (∀ i ∉ u.T, ∀ j ∉ u.T, u.separated p z i j →
    ‖green u.hat p.d z i j‖ ≤ 2 * p.M n u.l / etaScale n z) ∧
  approxOn u.tilde p.d u.r z u.Tᶜ (2^7 * K^3)

-- [REPAIR] Proposition 11.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。均匀概率的样本空间非空性在结论中明列。F是第11节四项条件的交。
def claim_27 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    ∀ ε : ℝ, 0 < ε → inRegime p false fun N l z =>
      enoughEta p N l z → ∀ (G : Net N) (o : Fin N), p.bar G →
        removeEstimate p G l z (ballV G o l) K →
        highDraw G o l (p.error N ε) (fun u => u.eventF p z) ∧
        ∀ s ∈ samples G o l, let u := Swap.mk G o l s
        u.eventF p z → p.bar u.changed → u.stable p z K

def Swap.pre11 (u : Swap n) (p : Params) (z : ℂ) (K : ℝ) : Prop :=
  p.bar u.G ∧ u.valid ∧ approxOn u.D p.d u.r z u.Tᶜ K ∧
  u.eventF p z ∧ p.bar u.changed

def Swap.Xone (u : Swap n) (p : Params) (z : ℂ) : Set (Fin n) :=
  {x | ∃ A ∈ u.clusters p z, ¬ Disjoint A u.aset ∧ x ∈ u.cell A}

def Swap.Xtwo (u : Swap n) (p : Params) (z : ℂ) : Set (Fin n) :=
  {x | ∃ A ∈ u.clusters p z, Disjoint A u.aset ∧ x ∈ u.cell A}

def Swap.goodJ (u : Swap n) (p : Params) (z : ℂ) : Set (Edge n) :=
  {k ∈ u.W | u.b k ∈ u.Xtwo p z ∧ u.c k ∈ u.Xtwo p z ∧
    (ballG u.D (u.c k) (p.R n)).IsAcyclic ∧ u.isolatedCell p z k}

def Swap.improved (u : Swap n) (p : Params) (z : ℂ) (K : ℝ) (J : Set (Edge n)) : Prop :=
  let q := rate p.d z
  let H := green u.tilde p.d z
  ∀ k ∈ J,
    (∀ j ∈ u.B \ J, ‖H (u.aNew j) (u.c k)‖ ≤ 2^9*K^4*‖sc z‖*q^(2*u.r+1)) ∧
    (∀ j ∈ J \ {k}, ‖H (u.aNew j) (u.c k)‖ ≤ 2^12*K^5*‖sc z‖*q^(3*u.r+2)) ∧
    ∀ i ∉ u.T, ¬ u.similar p z i (u.b k) → ↑(2*u.r) ≤ u.tilde.edist i k.2 →
      ‖H i (u.c k)‖ ≤ 2^12*K^5*‖sc z‖*q^(2*u.r+1)

-- [REPAIR] Proposition 12.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。集合大小下界移项以免自然数截断。F中树例外数依L3953回引的L3079–3081取严格小于ω。
def claim_28 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p false fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → p.bar u.G → u.valid →
        approxOn u.D p.d u.r z u.Tᶜ K → u.eventF p z → p.bar u.changed →
        ∃ J ⊆ u.W, u.nu ≤ J.ncard + logFloor N + 6*p.w ∧ u.improved p z K J

-- [REPAIR] Lemma 12.2 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。用第12节具体构造的J。
def claim_29 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p false fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K → ∀ k ∈ u.goodJ p z,
        ∀ C ∈ u.merged p z, u.c k ∈ C →
          ¬ nearSets u.tilde {u.c k} u.sites (2*u.r) ∧
          (∀ i ∉ u.T, ¬ nearSets u.tilde {i} C (2*u.r) →
             u.tilde.edist i k.2 ≤ (Swap.hat u).edist i k.2 ∧ ↑(2*u.r) ≤ u.tilde.edist i k.2) ∧
          (∀ i ∈ u.Xone p z, ↑(2*u.r) ≤ u.tilde.edist i k.2 →
             ¬ nearSets u.tilde {i} C (2*u.r))

-- [REPAIR] Proposition 12.4 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。两个最大值逐元素表述，不使用空集的默认最大值。
def claim_30 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p false fun N l z =>
      enoughEta p N l z → etaPower p N l z (2*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K → ∀ k ∈ u.goodJ p z,
        ∀ C ∈ u.merged p z, u.c k ∈ C → ∀ i : Fin N,
          ((i ∈ u.Xone p z ∧ ¬ nearSets u.tilde {i} C (2*u.r)) ∨
           (i ∈ u.Xtwo p z ∧ i ∉ C)) →
          ‖green u.tilde p.d z i (u.c k)‖ ≤
            2^9*K^4*‖sc z‖ * rate p.d z ^ (2*u.r+1)

def nearOffDiag (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) (K : ℝ) :=
  ∀ x : Fin n, x ≠ o →
    ‖green G p.d z o x - localP G p.d (2*l+1) z o x‖ ≤
      ((p.w : ℝ)+1)*2^(2*p.w+14)*K^3*‖sc z‖ * rate p.d z ^ (2*l+2)

-- [REPAIR] Proposition 13.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。
def claim_31 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p true fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
      ∀ u : Swap N, u.l = l → u.pre11 p z K →
        let H := green u.changed p.d z
        (∀ i j, ‖H i j‖ ≤ ‖H j j‖ ∧ ‖H j j‖ ≤ 2) ∧
          nearOffDiag p u.changed u.o l z K

noncomputable def ballP (G : Net n) (d : ℕ) (z : ℂ) (o : Fin n) (l : ℕ) :=
  treeP (ballG G o (3*(2*l+1))) d (fun _ => 0) z

-- [REPAIR] Lemma 13.3 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。适用任意满足局部超额条件的正则图，无需特定换边历史，按边保留重数。
def claim_32 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N =>
    ∀ (H : Net N) (o : Fin N) (l : ℕ) (z : ℂ), regular H p.d → p.admits N l →
      0 < z.im → fewCycles (ballG H o (3*(2*l+1))) p.w →
        let B := (boundaryE H (ballV H o l)).toFinset
        let P := ballP H p.d z o l
        ∀ a ≤ l, ∀ x ∈ layer H o a,
          (∑ i ∈ B, ‖P i.1 x‖) ≤
            ((p.w : ℝ)+1) * 2^(p.w+3) * (a+1) * ‖sc z‖^(l-a+1) *
              ((p.d : ℝ)-1) ^ (((l : ℝ)-a)/2+1) ∧
          ∀ b ≤ a, ∀ y ∈ layer H o b,
            (∑ i ∈ B, ‖P i.1 x‖ * ‖P i.1 y‖) ≤
              ((p.w : ℝ)+1)^2 * 2^(2*p.w+6) * ((a : ℝ)-b+2) /
                (((p.d : ℝ)-1) ^ (((a : ℝ)-b)/2-1)) * ‖sc z‖^(2*l-a-b+2)

-- [REPAIR] Lemma 13.4 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。适用任意满足局部超额条件的正则图。按引理使用G的球，以任意实阈值比较多重集各名次。
def claim_33 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), regular G p.d → p.admits N l → 0 < z.im →
      let H := ballG G o (3*(2*l+1))
      let q := rate p.d z
      fewCycles H p.w → ∀ a ≤ l, ∀ x ∈ layer G o a, ∀ t : ℝ,
        ({i ∈ layer G o l | t ≤ q ^ H.dist x i}).ncard ≤
          ∑ b ∈ Finset.range (a+1),
            if t ≤ q ^ (l+a-2*b) then 2*(p.w+1)*(p.d-1)^(l-b) else 0

noncomputable def Swap.outerP (u : Swap n) (p : Params) (z : ℂ) :=
  let B := ballG u.changed u.o (3*u.r)
  let D := outside B u.T
  treeP D p.d (fun x => deg B x - deg D x) z

def Swap.outerBounds (u : Swap n) (p : Params) (z : ℂ) (C : ℝ) : Prop :=
  let H := green u.tilde p.d z
  let P := u.outerP p z
  let B := u.B.toFinset
  let s := ‖sc z‖ * rate p.d z ^ u.r
  (∀ j ∉ u.T, closeBy u.changed u.o j (2*u.r) →
    (∑ i ∈ B, ‖H (u.aNew i) j - P (u.aNew i) j‖) ≤ C * logFloor n * s) ∧
  (∀ j ∉ u.T, ¬ closeBy u.changed u.o j (2*u.r) →
    (∑ i ∈ B, ‖H (u.aNew i) j‖) ≤ C * logFloor n * s) ∧
  (∑ i ∈ B, ∑ j ∈ B.erase i,
    ‖H (u.aNew i) (u.aNew j) - P (u.aNew i) (u.aNew j)‖) ≤
      C * (logFloor n : ℝ)^2 * s

-- [REPAIR] Proposition 13.6 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。共同常数只依赖超额上界与K。
def claim_34 : Prop :=
  ∀ (w : ℕ) (K : ℝ), 2 ≤ K → ∃ C : ℝ, 0 < C ∧
    ∀ p : Params, p.w = w → p.localRange → p.d11 K →
      inRegime p true fun N l z =>
        enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
        ∀ u : Swap N, u.l = l → u.pre11 p z K → u.outerBounds p z C

def arcs {V : Type} (G : SimpleGraph V) : Set (V × V) := {e | G.Adj e.1 e.2}

noncomputable def globalQ (H : Net n) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ e ∈ (arcs H).toFinset, green (outside H {e.1}) d z e.2 e.2) / ((n : ℂ)*d)

noncomputable def errorDiag (H : Net n) (d r : ℕ) (z : ℂ) (x : Fin n) : ℂ :=
  green H d z x x - localP H d r z x x

noncomputable def Swap.fluct (u : Swap n) (p : Params) (z : ℂ) : ℝ :=
  logN n ^ (1/2+p.δ) * ‖sc z‖ * rate p.d z ^ u.r / Real.sqrt u.mu

def Swap.concentrates (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  0 < u.mu ∧
  ‖(∑ i ∈ u.B.toFinset, errorDiag u.tilde p.d u.r z (u.aNew i)) / (u.mu : ℂ)
    - (globalQ u.changed p.d z - sc z)‖ ≤ 2 * u.fluct p z

-- [REPAIR] Proposition 14.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。均匀概率的样本空间非空性在结论中明列。均值所在事件要求μ>0。按第14节取K=2^10。
def claim_35 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → ∀ ε : ℝ, 0 < ε →
    inRegime p true fun N l z => etaPower p N l z (3*(2*l+1)+2) →
      ∀ (G : Net N) (o : Fin N), plusAt p G o l z →
        highDraw G o l (p.error N ε) fun u =>
          u.eventF p z ∧ (p.bar u.changed → u.concentrates p z)

-- [REPAIR] Lemma 14.2 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。对剩余顶点上的四种图分别作任意单点删除。
def claim_36 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d10 →
    largeN p.d fun N => ∀ (u : Swap N) (z : ℂ), p.admits N u.l →
      0 < z.im → p.bar u.G → u.valid →
      ∀ (H : Net N) (U : Set (Fin N)),
        ((U = u.Tᶜ ∧ (H = u.D ∨ H = u.hat ∨ H = u.tilde)) ∨
          (U = Set.univ ∧ H = u.changed)) →
        approxOn H p.d u.r z U K →
        ∀ x ∈ U, approxOn (outside H {x}) p.d u.r z (U \ {x}) (2*K)

def Swap.eventFprime (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  u.eventF p z ∧ 0 < u.mu ∧
  ‖(∑ i ∈ u.B.toFinset, errorDiag (outside u.D {u.b i}) p.d u.r z (u.c i)) /
    (u.mu : ℂ) - (globalQ u.D p.d z - sc z)‖ ≤ u.fluct p z

-- [REPAIR] Lemma 14.3 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。均匀概率的样本空间非空性在结论中明列。均值所在事件要求μ>0。
def claim_37 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ (G : Net N) (o : Fin N) (l : ℕ) (z : ℂ), p.admits N l → 0 < z.im →
      plusAt p G o l z → highDraw G o l (p.error N ε) (fun u => u.eventFprime p z)

def Swap.pre14 (u : Swap n) (p : Params) (z : ℂ) : Prop :=
  plusAt p u.G u.o u.l z ∧ u.valid ∧ u.eventF p z ∧ p.bar u.changed

-- [REPAIR] Lemma 14.4 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。Q保留原始Nd，按本节固定K=2^10。
def claim_38 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → inRegime p true fun N l z =>
    etaPower p N l z (3*(2*l+1)+2) →
    ∀ u : Swap N, u.l = l → u.pre14 p z →
      ‖globalQ u.D p.d z - globalQ u.changed p.d z‖ ≤
        36 * (p.d : ℝ)^(2*l+2) / (N * z.im)

-- [REPAIR] Lemma 14.5 适用范围与约定：推广至d≥3的任意有限或无限有界度简单图。按证明的相减式，删去x时的x列延拓为零；无限和要求可和。
def claim_39 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (d : ℕ), 3 ≤ d → bounded G d →
    ∀ z : ℂ, 0 < z.im →
      (∀ e ∈ arcs G, ‖green G d z e.1 e.2‖ ≤ ‖green G d z e.2 e.2‖ ∧
        ‖green G d z e.2 e.2‖ ≤ 2) →
      ∀ x : V, let f := fun e : arcs G =>
        if e.val.2 = x then (0 : ℝ) else ‖green (outside G {e.val.2}) d z e.val.1 x‖^2
      Summable f ∧ ∑' e, f e ≤ 8 * d / z.im

-- [REPAIR] Lemma 14.6 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。本节固定K=2^10。
def claim_40 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → inRegime p false fun N l z =>
    etaPower p N l z (2*(2*l+1)) →
    ∀ u : Swap N, u.l = l → u.pre14 p z → ∀ k ∈ u.goodJ p z,
      let x := u.c k
      let B := green (outside u.hat {u.b k}) p.d z x x
      ‖B - green (outside u.D {u.b k}) p.d z x x‖ ≤ 16 * rate p.d z ^ (2*u.r) ∧
      ‖green u.tilde p.d z x x - B‖ ≤ 2^10 * (2^10)^4 * ‖sc z‖ * rate p.d z ^ (2*u.r)

-- [REPAIR] Lemma 14.7 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。到集合的距离用扩展自然数下确界，K=2^10。
def claim_41 : Prop :=
  ∀ p : Params, p.localRange → p.d11 (2^10) → inRegime p false fun N l z =>
    enoughEta p N l z →
    ∀ u : Swap N, u.l = l → u.pre14 p z → ∀ k ∈ u.goodJ p z,
      let K : ℝ := 2^10
      let y := u.c k
      (⨅ x : u.sites, u.tilde.edist y x.val) ≤ (⨅ x : u.sites, u.hat.edist y x.val) ∧
      ¬ nearSets u.tilde {y} u.sites (2*u.r) ∧
      ∀ x ∈ u.sites,
        ‖green u.hat p.d z y x‖ ≤ 2*K*‖sc z‖ * rate p.d z ^ u.r ∧
        ‖green u.tilde p.d z y x‖ ≤ 2^7*K^3*‖sc z‖ * rate p.d z ^ u.r ∧
        ‖sc z‖ / 2 ≤ ‖green u.hat p.d z (u.b k) (u.b k)‖

noncomputable def nbMean (G : Net n) (o : Fin n) (d : ℕ) (z : ℂ) : ℂ :=
  (∑ x ∈ (G.neighborSet o).toFinset, green G d z o x) / (d : ℂ)

def strongAt (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) (K : ℝ) : Prop :=
  let b := (p.d : ℂ) - 1
  let μ := (boundaryE G (ballV G o l)).ncard
  let m := km p.d z
  let t := sc z
  let q := rate p.d z
  let r := 2*l + 1
  let Δ := globalQ G p.d z - t
  let s := logN n ^ (1/2 + p.δ) * ‖t‖ / Real.sqrt ((p.d : ℝ)*((p.d : ℝ)-1)^l)
  ‖errorDiag G p.d r z o - m^2 * t^(2*l) * μ / b^(l+1) * Δ‖ ≤
    2^(2*p.w+10) * K^3 * ‖t‖ * q^(r+1) ∧
  nearOffDiag p G o l z K ∧
  ((ballG G o (p.R n)).IsAcyclic →
    ‖green G p.d z o o - m - m^2 * t^(2*l) * p.d / b * Δ‖ ≤ 4*s*q^r ∧
    ‖nbMean G o p.d z + m*t/(scale p.d : ℂ) -
      (-m^2*t^(2*l-1)*(1+t^2)/(scale p.d : ℂ))*Δ‖ ≤ 16*s*q^(r+1))

-- [REPAIR] Proposition 15.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。按本结论明列的度数下界，推广到不额外要求第3.1节更大下界的情形。两项更强估计只在R球为树时要求。按L6107回引的命题11.1，F′在一般K下指L5750–5754原不等式与F之交，要求μ>0，不额外限于Ω₁⁺；K=2^10时包含原域。
def claim_42 : Prop :=
  ∀ (p : Params) (K : ℝ), p.localRange → 2 ≤ K → p.d11 K →
    inRegime p true fun N l z =>
      enoughEta p N l z → etaPower p N l z (3*(2*l+1)+2) →
        ∀ u : Swap N, u.l = l → u.pre11 p z K → u.eventFprime p z →
          strongAt p u.changed u.o l z K

def omegaEvent (p : Params) (G : Net n) (l : ℕ) (z : ℂ) : Prop :=
  p.bar G ∧ approxOn G p.d (2*l+1) z Set.univ 1

def improvedAt (p : Params) (G : Net n) (o : Fin n) (l : ℕ) (z : ℂ) : Prop :=
  p.bar G ∧ strongAt p G o l z (2^10)

def dStar (p : Params) (N : ℕ) (z : ℂ) : Prop :=
  spectral p.a N z ∧ ‖z‖ ≤ 2 * p.d

-- [REPAIR] Proposition 16.1 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。均匀概率的样本空间非空性在结论中明列。按第16节回引的第3节约定对起始半径向上取整。按L6333列出的N(ω,d,δ)对α、κ统一取阈值，小o另计精度。
def claim_43 : Prop :=
  ∀ (w d : ℕ) (δ : ℝ),
    (∀ ε : ℝ, 0 < ε → largeN d fun N =>
      ∀ a κ : ℝ, let p : Params := ⟨a,w,d,δ,κ⟩
      p.ok → (graphs N d).Nonempty ∧
        chance (graphs N d) (fun G => ¬ p.bar G) ≤ ε * (N : ℝ) ^ (δ - w)) ∧
    largeN d fun N => ∀ a κ : ℝ, let p : Params := ⟨a,w,d,δ,κ⟩
      p.ok → ∀ l, p.admits N l →
        ∀ z : ℂ, 0 < z.im → 2 * (d : ℝ) - 1 ≤ ‖z‖ →
        ∀ G : Net N, p.bar G → approxOn G d (2*l+1) z Set.univ (1/2)

-- [REPAIR] Proposition 16.2 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。均匀概率的样本空间非空性在结论中明列。以所有满足所述蕴含的样本构成最大见证事件。按明列的N(α,ω,d,δ)对κ统一取阈值。
def claim_44 : Prop :=
  ∀ (a : ℝ) (w d : ℕ) (δ : ℝ), ∀ ε : ℝ, 0 < ε → largeN d fun N =>
    ∀ κ : ℝ, let p : Params := ⟨a,w,d,δ,κ⟩
    p.ok → ∀ l, p.admits N l → ∀ z, dStar p N z →
      ∀ (G : Net N) (o : Fin N), omegaEvent p G l z →
        plusAt p G o l z ∧ highDraw G o l (p.error N ε)
          (fun u => p.bar u.changed → plusAt p u.changed o l z)

-- [REPAIR] Proposition 16.3 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。均匀概率的样本空间非空性在结论中明列。以所有满足所述蕴含的样本构成最大见证事件。按明列的N(α,ω,d,δ)对κ统一取阈值。
def claim_45 : Prop :=
  ∀ (a : ℝ) (w d : ℕ) (δ : ℝ), ∀ ε : ℝ, 0 < ε → largeN d fun N =>
    ∀ κ : ℝ, let p : Params := ⟨a,w,d,δ,κ⟩
    p.ok → ∀ l, p.admits N l → ∀ z, dStar p N z →
      ∀ (G : Net N) (o : Fin N), plusAt p G o l z →
        highDraw G o l (p.error N ε)
          (fun u => p.bar u.changed → improvedAt p u.changed o l z)

-- [REPAIR] Proposition 16.4 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。顶点1可重标为任意中心。均匀概率的样本空间非空性在结论中明列。
def claim_46 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l → ∀ z, dStar p N z → ∀ o : Fin N,
      (graphs N p.d).Nonempty ∧
      chance (graphs N p.d) (fun G => omegaEvent p G l z ∧
        ¬ (omegaEvent p G l z ∧ improvedAt p G o l z)) ≤ p.error N ε

noncomputable def factorQ (p : Params) (l : ℕ) (z : ℂ) : ℂ :=
  ((p.d : ℂ)-2) / ((p.d : ℂ)-1) * km p.d z * sc z ^ (2*l+1)

noncomputable def sqrtPower (d l : ℕ) : ℝ :=
  ((d : ℝ)-1)^(((l : ℝ)+1)/2)

-- [REPAIR] Proposition 16.5 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。按命题前紧邻的L6395–6397，图取全部改进事件的交集。按明列的N(α,ω,d,δ)对κ统一取阈值。按L742取独立于所有参数的通用大O常数。
def claim_47 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (a : ℝ) (w d : ℕ) (δ : ℝ), largeN d fun N =>
    ∀ κ : ℝ, let p : Params := ⟨a,w,d,δ,κ⟩
    p.ok → ∀ l, p.admits N l → ∀ z, dStar p N z →
      ∀ G : Net N, (∀ o, improvedAt p G o l z) →
        let Δ := globalQ G p.d z - sc z
        ‖Δ - factorQ p l z * Δ‖ ≤
          C * logN N ^ (1/2+p.δ) * ‖sc z‖ * rate p.d z ^ (2*l+1) / sqrtPower p.d l

noncomputable def epsL (p : Params) (N l : ℕ) : ℝ :=
  logN N ^ (1/2+2*p.δ) / sqrtPower p.d l

noncomputable def jouk (w : ℂ) : ℂ := -(w + w⁻¹)

def diskUp (w : ℂ) := 0 < w.im ∧ ‖w‖ < 1

noncomputable def lambdaT (p : Params) (N l : ℕ) : Set ℂ :=
  sc '' {z : ℂ | 0 < z.im ∧ epsL p N l ≤ ‖1 - factorQ p l z‖}

-- [REPAIR] Proposition 16.6 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。均匀概率的样本空间非空性在结论中明列。按明列的N(α,ω,d,δ)对κ统一取阈值。
def claim_48 : Prop :=
  ∀ (a : ℝ) (w d : ℕ) (δ : ℝ), ∀ ε : ℝ, 0 < ε → largeN d fun N =>
    ∀ κ : ℝ, let p : Params := ⟨a,w,d,δ,κ⟩
    p.ok → ∀ l, p.admits N l → ∀ z, dStar p N z →
      (graphs N p.d).Nonempty ∧
      chance (graphs N p.d) (fun G => omegaEvent p G l z ∧ ¬ ∀ o, improvedAt p G o l z) ≤
        ε * (N : ℝ)^(1+p.δ-p.w) ∧
      (z ∈ jouk '' lambdaT p N l → ∀ G : Net N, (∀ o, improvedAt p G o l z) →
        ∀ i j, ‖green G p.d z i j - localP G p.d (2*l+1) z i j‖ ≤
          ((p.w : ℝ)+1) * 2^(2*p.w+44) * ‖sc z‖ * rate p.d z ^ (2*l+2))

noncomputable def polarC (θ t : ℝ) : ℂ := Complex.exp (Complex.I * θ) * t

def domainL (p : Params) (N l : ℕ) (z : ℂ) : Prop :=
  0 < z.im ∧ ‖z‖ ≤ 2*p.d ∧
    ((p.d : ℝ)-1)^(24*l) * logN N / N ≤ z.im ∧
    4*epsL p N l ≤ ‖z-2‖ ∧ 4*epsL p N l ≤ ‖z+2‖

def domainT (p : Params) (N l : ℕ) : Set ℂ :=
  {w | diskUp w ∧ ¬ ∃ θ t : ℝ, w = polarC θ t ∧ |θ| ≤ epsL p N l ∧
    1 - epsL p N l ≤ t ∧ t < 1}

def excludedSectors (d l : ℕ) (ε : ℝ) (w : ℂ) : Prop :=
  (∃ θ t : ℝ, w = polarC θ t ∧ 0 < θ ∧ θ ≤ ε ∧ 1-ε ≤ t ∧ t < 1) ∨
  (∃ θ t : ℝ, w = polarC (Real.pi+θ) t ∧ -ε ≤ θ ∧ θ < 0 ∧ 1-ε ≤ t ∧ t < 1) ∨
  (∃ k : ℕ, 1 ≤ k ∧ k ≤ l ∧ ∃ θ t : ℝ,
    w = polarC (k*Real.pi/((l : ℝ)+1)+θ) t ∧
    |θ| ≤ 2*Real.pi / ((d : ℝ)*(l+1)) ∧ 0 < t ∧ t < 1)

-- [REPAIR] Lemma 16.7 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。按印刷定义，带波浪号的D仅去掉零角附近的区域。
def claim_49 : Prop :=
  ∀ p : Params, p.ok → largeN p.d fun N =>
    (∀ l, p.admits N l → ∀ w, diskUp w → w ∉ lambdaT p N l →
      excludedSectors p.d l (epsL p N l) w) ∧
    ∀ θ : ℝ, 0 < θ → θ < Real.pi →
      ∃ l, p.admits N l ∧ ∀ t : ℝ, 0 < t → t < 1 → polarC θ t ∈ domainT p N l →
        polarC θ t ∈ lambdaT p N l

noncomputable def finalM (p : Params) (N l : ℕ) : ℝ :=
  ((p.d : ℝ)-1) ^ (9*l) * logN N ^ p.δ

-- [REPAIR] Lemma 16.8 适用范围与约定：固定d时，大N自动有N≥2、d<N，沿Nd偶数取极限，未删去渐近尾部。按第16节印刷式，M以d−1为底。
def claim_50 : Prop :=
  ∀ p : Params, p.ok → ∀ ε : ℝ, 0 < ε → largeN p.d fun N =>
    ∀ l, p.admits N l →
      (∀ z, domainL p N l z →
        (∀ K : ℝ, K = 2 ∨ K = 2^10 → p.d11 K) ∧
        ratio p true N l z ≤ ε ∧
        0 < etaScale N z * rate p.d z ^ (3*(2*l+1)+2) ∧
        finalM p N l ≤ ε * (etaScale N z * rate p.d z ^ (3*(2*l+1)+2))) ∧
      (∀ z, dStar p N z → domainL p N l z) ∧
      (∀ z, domainL p N l z → z ∈ jouk '' domainT p N l)

def graphCover {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (π : W → V) : Prop :=
  Function.Surjective π ∧ ∀ x, Set.BijOn π (H.neighborSet x) (G.neighborSet (π x))

-- [REPAIR] Lemma B.1 适用范围与约定：推广到d≥3。取i的任意提升x。以HasSum同时要求沿纤维收敛和取指定值，不另加收敛前提。
def claim_51 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (π : W → V),
    bounded G d → bounded H d → graphCover G H π →
    ∀ z : ℂ, 0 < z.im → ∀ i j : V, ∀ x : W, π x = i →
      HasSum (fun y : {y : W // π y = j} => green H d z x y.val) (green G d z i j)

end Audit.A11319
