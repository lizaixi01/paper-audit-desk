import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6793

open scoped BigOperators

-- ============================================================================
-- Part 1: Core Definitions (Section 2–7 of arXiv:1209.2385v1)
-- ============================================================================

abbrev BlockSpace {n : ℕ} (m : Fin n → ℕ) :=
  PiLp 2 (fun i : Fin n => EuclideanSpace ℝ (Fin (m i)))

def blockSet {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))) : Set (BlockSpace m) :=
  {x | ∀ i, x i ∈ X i}

def blockUpdate {n : ℕ} {m : Fin n → ℕ} (y : BlockSpace m) (i : Fin n)
    (xi : EuclideanSpace ℝ (Fin (m i))) : BlockSpace m :=
  WithLp.toLp 2 (Function.update (WithLp.ofLp y) i xi)

def blockDir {n : ℕ} {m : Fin n → ℕ} (i : Fin n)
    (di : EuclideanSpace ℝ (Fin (m i))) : BlockSpace m :=
  WithLp.toLp 2 (Pi.single i di)

def blockSlice {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (y : BlockSpace m) (S : Finset (Fin n)) : Set (BlockSpace m) :=
  {x | x ∈ blockSet X ∧ ∀ k, k ∉ S → x k = y k}

noncomputable def dirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (x d : E) : EReal :=
  Filter.liminf (fun t : ℝ => (((f (x + t • d) - f x) / t : ℝ) : EReal))
    (nhdsWithin 0 (Set.Ioi 0))

def IsStationaryPt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → ℝ) (D : Set E) (x : E) : Prop :=
  x ∈ D ∧ ∀ d : E, x + d ∈ D → (0 : EReal) ≤ dirDeriv f x d

def IsRegularAt {n : ℕ} {m : Fin n → ℕ}
    (f : BlockSpace m → ℝ)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (z : BlockSpace m) : Prop :=
  z ∈ blockSet X ∧
  ∀ d : BlockSpace m, z + d ∈ blockSet X →
    (∀ k : Fin n, (0 : EReal) ≤ dirDeriv f z (blockDir k (d k))) →
    (0 : EReal) ≤ dirDeriv f z d

def IsQuasiconvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    (D : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ θ : ℝ, 0 < θ → θ < 1 →
    f (θ • x + (1 - θ) • y) ≤ max (f x) (f y)

def IsCoordMin {n : ℕ} {m : Fin n → ℕ}
    (f : BlockSpace m → ℝ)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (z : BlockSpace m) : Prop :=
  z ∈ blockSet X ∧
  ∀ (k : Fin n) (dk : EuclideanSpace ℝ (Fin (m k))),
    z + blockDir k dk ∈ blockSet X → f z ≤ f (z + blockDir k dk)

def SatisfiesAssumpA {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ y ∈ X, u y y = f y) ∧
  (∀ x ∈ X, ∀ y ∈ X, f x ≤ u x y) ∧
  (∀ y ∈ X, ∀ d, y + d ∈ X → dirDeriv (fun x => u x y) y d = dirDeriv f y d) ∧
  ContinuousOn (Function.uncurry u) (X ×ˢ X)

def IsSUMSeq {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  x 0 ∈ X ∧ ∀ r : ℕ, x (r + 1) ∈ X ∧ ∀ w ∈ X, u (x (r + 1)) (x r) ≤ u w (x r)

def SatisfiesAssumpB {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ) : Prop :=
  (∀ i, ∀ y ∈ blockSet X, u i (y i) y = f y) ∧
  (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f (blockUpdate y i xi) ≤ u i xi y) ∧
  (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
    dirDeriv (fun xi => u i xi y) (y i) di = dirDeriv f y (blockDir i di)) ∧
  (∀ i, ContinuousOn (Function.uncurry (u i)) (X i ×ˢ blockSet X))

def IsBSUMSeq {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    let i : Fin n := ⟨r % n, Nat.mod_lt r hn⟩
    x (r + 1) i ∈ X i ∧
    (∀ xi ∈ X i, u i (x (r + 1) i) (x r) ≤ u i xi (x r)) ∧
    (∀ k : Fin n, k ≠ i → x (r + 1) k = x r k)

def IsMISUMSeq {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ, ∃ k : Fin n,
    x (r + 1) k ∈ X k ∧
    (∀ i : Fin n, ∀ xi ∈ X i, u k (x (r + 1) k) (x r) ≤ u i xi (x r)) ∧
    (∀ i : Fin n, i ≠ k → x (r + 1) i = x r i)

def IsBSCASeq {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (h : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    let i : Fin n := ⟨r % n, Nat.mod_lt r hn⟩
    ∃ (yi : EuclideanSpace ℝ (Fin (m i))) (jr : ℕ),
      yi ∈ X i ∧
      (∀ xi ∈ X i, h i yi (x r) ≤ h i xi (x r)) ∧
      let d := blockDir i (yi - x r i)
      let α := αinit * β ^ jr
      f (x r) - f (x r + α • d) ≥ -σ * α * fderiv ℝ f (x r) d ∧
      (∀ j < jr, f (x r) - f (x r + (αinit * β ^ j) • d) <
        -σ * (αinit * β ^ j) * fderiv ℝ f (x r) d) ∧
      x (r + 1) = x r + α • d ∧
      x (r + 1) ∈ blockSet X

def IsOverlappingEssCyclic {n : ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n)) : Prop :=
  0 < T ∧
  (∀ r, (ϑ r).Nonempty) ∧
  (∀ r, (Finset.range T).biUnion (fun t => ϑ (r + t)) = Finset.univ)

def SatisfiesAssumpBOverlap {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ) : Prop :=
  (∀ S, ∀ y ∈ blockSet X, u S y y = f y) ∧
  (∀ S, ∀ y ∈ blockSet X, ∀ x ∈ blockSlice X y S, f x ≤ u S x y) ∧
  (∀ S, ∀ y ∈ blockSet X, ∀ d, y + d ∈ blockSlice X y S →
    dirDeriv (fun x => u S x y) y d = dirDeriv f y d) ∧
  (∀ S, ContinuousOn (Function.uncurry (u S)) (blockSet X ×ˢ blockSet X))

def IsBSUMOverlapSeq {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (ϑ : ℕ → Finset (Fin n))
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    x (r + 1) ∈ blockSlice X (x r) (ϑ r) ∧
    ∀ w ∈ blockSlice X (x r) (ϑ r), u (ϑ r) (x (r + 1)) (x r) ≤ u (ϑ r) w (x r)

def IsBSCAOverlapSeq {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (ϑ : ℕ → Finset (Fin n))
    (f : BlockSpace m → ℝ)
    (h : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m) : Prop :=
  x 0 ∈ blockSet X ∧
  ∀ r : ℕ,
    ∃ (yr : BlockSpace m) (jr : ℕ),
      yr ∈ blockSlice X (x r) (ϑ r) ∧
      (∀ w ∈ blockSlice X (x r) (ϑ r), h (ϑ r) yr (x r) ≤ h (ϑ r) w (x r)) ∧
      let d := yr - x r
      let α := αinit * β ^ jr
      f (x r) - f (x r + α • d) ≥ -σ * α * fderiv ℝ f (x r) d ∧
      (∀ j < jr, f (x r) - f (x r + (αinit * β ^ j) • d) <
        -σ * (αinit * β ^ j) * fderiv ℝ f (x r) d) ∧
      x (r + 1) = x r + α • d ∧
      x (r + 1) ∈ blockSet X

-- ============================================================================
-- Part 2: Formalized Claims (All 11 Claims Covering All 9 Results of 1209.2385v1)
-- ============================================================================

-- Claim 1: Proposition 1
def claim_1 : Prop :=
  ∀ {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (f₀ f₁ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ),
    IsClosed X → Convex ℝ X →
    ContDiff ℝ 1 f₀ →
    ContDiff ℝ 1 (Function.uncurry u₀) →
    (∀ x ∈ X, ∀ d, x + d ∈ X →
      ∃ L : ℝ, Filter.Tendsto (fun t : ℝ => (f₁ (x + t • d) - f₁ x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) →
    (∀ y ∈ X, u₀ y y = f₀ y) →
    (∀ x ∈ X, ∀ y ∈ X, f₀ x ≤ u₀ x y) →
    let f := fun x => f₀ x + f₁ x
    let u := fun x y => u₀ x y + f₁ x
    (∀ y ∈ X, u y y = f y) ∧
    (∀ x ∈ X, ∀ y ∈ X, f x ≤ u x y) ∧
    (∀ y ∈ X, ∀ d, y + d ∈ X → dirDeriv (fun x => u x y) y d = dirDeriv f y d)

-- Claim 2: Theorem 1
def claim_2 : Prop :=
  ∀ {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin m)),
    IsClosed X → Convex ℝ X →
    SatisfiesAssumpA X f u →
    IsSUMSeq X u x →
    ∀ z : EuclideanSpace ℝ (Fin m),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsStationaryPt f X z

-- Claim 3: Corollary 1
def claim_3 : Prop :=
  ∀ {m : ℕ} (X : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin m)),
    IsClosed X → Convex ℝ X →
    SatisfiesAssumpA X f u →
    IsSUMSeq X u x →
    IsCompact {w ∈ X | f w ≤ f (x 0)} →
    Filter.Tendsto (fun r => Metric.infDist (x r) {z | IsStationaryPt f X z})
      Filter.atTop (nhds 0)

-- Claim 4: Proposition 2
def claim_4 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f₀ f₁ : BlockSpace m → ℝ)
    (u₀ : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    ContDiff ℝ 1 f₀ →
    (∀ i, ContDiff ℝ 1 (Function.uncurry (u₀ i))) →
    (∀ x ∈ blockSet X, ∀ i : Fin n, ∀ di, x i + di ∈ X i →
      ∃ L : ℝ, Filter.Tendsto (fun t : ℝ => (f₁ (x + t • blockDir i di) - f₁ x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) →
    (∀ i, ∀ y ∈ blockSet X, u₀ i (y i) y = f₀ y) →
    (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f₀ (blockUpdate y i xi) ≤ u₀ i xi y) →
    let f := fun x => f₀ x + f₁ x
    let u := fun i xi y => u₀ i xi y + f₁ (blockUpdate y i xi)
    (∀ i, ∀ y ∈ blockSet X, u i (y i) y = f y) ∧
    (∀ i, ∀ xi ∈ X i, ∀ y ∈ blockSet X, f (blockUpdate y i xi) ≤ u i xi y) ∧
    (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
      dirDeriv (fun xi => u i xi y) (y i) di = dirDeriv f y (blockDir i di))

-- Claim 5: Theorem 2(a)
def claim_5 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    SatisfiesAssumpB X f u →
    (∀ i, ∀ y ∈ blockSet X, IsQuasiconvexOn (X i) (fun xi => u i xi y)) →
    (∀ i, ∀ y ∈ blockSet X, ∃! xi, xi ∈ X i ∧ ∀ wi ∈ X i, u i xi y ≤ u i wi y) →
    IsBSUMSeq hn X u x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsCoordMin f X z ∧ (IsRegularAt f X z → IsStationaryPt f (blockSet X) z)

-- Claim 6: Theorem 2(b)
def claim_6 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    SatisfiesAssumpB X f u →
    IsBSUMSeq hn X u x →
    IsCompact {w ∈ blockSet X | f w ≤ f (x 0)} →
    (∃ S : Finset (Fin n), n - 1 ≤ S.card ∧
      ∀ i ∈ S, ∀ y ∈ blockSet X, ∃! xi, xi ∈ X i ∧ ∀ wi ∈ X i, u i xi y ≤ u i wi y) →
    (∀ z, IsStationaryPt f (blockSet X) z → IsRegularAt f X z) →
    Filter.Tendsto (fun r => Metric.infDist (x r) {z | IsStationaryPt f (blockSet X) z})
      Filter.atTop (nhds 0)

-- Claim 7: Theorem 3 (MISUM)
def claim_7 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ}
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    SatisfiesAssumpB X f u →
    IsMISUMSeq X u x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsCoordMin f X z ∧ (IsRegularAt f X z → IsStationaryPt f (blockSet X) z)

-- Claim 8: Theorem 4 (BSCA)
def claim_8 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (hn : 0 < n)
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (h : ∀ i : Fin n, EuclideanSpace ℝ (Fin (m i)) → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    ContDiff ℝ 1 f →
    (∀ i, ∀ y ∈ blockSet X, ∀ di, y i + di ∈ X i →
      dirDeriv (fun xi => h i xi y) (y i) di = dirDeriv f y (blockDir i di)) →
    (∀ i, ∀ y ∈ blockSet X, StrictConvexOn ℝ (X i) (fun xi => h i xi y)) →
    (∀ i, ContinuousOn (Function.uncurry (h i)) (X i ×ˢ blockSet X)) →
    0 < σ → σ < 1 → 0 < β → β < 1 → 0 < αinit →
    IsBSCASeq hn X f h σ β αinit x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsStationaryPt f (blockSet X) z

-- Claim 9: Corollary 2(a) (Overlapping Essentially Cyclic BSUM, Part a)
def claim_9 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    IsOverlappingEssCyclic T ϑ →
    SatisfiesAssumpBOverlap X f u →
    (∀ S, ∀ y ∈ blockSet X, IsQuasiconvexOn (blockSlice X y S) (fun w => u S w y)) →
    (∀ r, ∀ y ∈ blockSet X, ∃! w, w ∈ blockSlice X y (ϑ r) ∧
      ∀ v ∈ blockSlice X y (ϑ r), u (ϑ r) w y ≤ u (ϑ r) v y) →
    IsBSUMOverlapSeq X ϑ u x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsCoordMin f X z ∧ (IsRegularAt f X z → IsStationaryPt f (blockSet X) z)

-- Claim 10: Corollary 2(b) (Overlapping Essentially Cyclic BSUM, Part b)
def claim_10 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (u : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    IsOverlappingEssCyclic T ϑ →
    SatisfiesAssumpBOverlap X f u →
    IsBSUMOverlapSeq X ϑ u x →
    IsCompact {w ∈ blockSet X | f w ≤ f (x 0)} →
    (∀ r, ∀ y ∈ blockSet X, ∃! w, w ∈ blockSlice X y (ϑ r) ∧
      ∀ v ∈ blockSlice X y (ϑ r), u (ϑ r) w y ≤ u (ϑ r) v y) →
    (∀ z, IsStationaryPt f (blockSet X) z → IsRegularAt f X z) →
    Filter.Tendsto (fun r => Metric.infDist (x r) {z | IsStationaryPt f (blockSet X) z})
      Filter.atTop (nhds 0)

-- Claim 11: Corollary 3 (Overlapping Essentially Cyclic BSCA)
def claim_11 : Prop :=
  ∀ {n : ℕ} {m : Fin n → ℕ} (T : ℕ) (ϑ : ℕ → Finset (Fin n))
    (X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i))))
    (f : BlockSpace m → ℝ)
    (h : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ)
    (σ β αinit : ℝ) (x : ℕ → BlockSpace m),
    (∀ i, IsClosed (X i)) → (∀ i, Convex ℝ (X i)) →
    IsOverlappingEssCyclic T ϑ →
    ContDiff ℝ 1 f →
    (∀ S, ∀ y ∈ blockSet X, ∀ d, y + d ∈ blockSlice X y S →
      dirDeriv (fun w => h S w y) y d = dirDeriv f y d) →
    (∀ S, ∀ y ∈ blockSet X, StrictConvexOn ℝ (blockSlice X y S) (fun w => h S w y)) →
    (∀ S, ContinuousOn (Function.uncurry (h S)) (blockSet X ×ˢ blockSet X)) →
    0 < σ → σ < 1 → 0 < β → β < 1 → 0 < αinit →
    IsBSCAOverlapSeq X ϑ f h σ β αinit x →
    ∀ z : BlockSpace m,
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) →
      IsStationaryPt f (blockSet X) z

-- ============================================================================
-- Part 3: Shared Analysis & Block-Space Helpers
-- ============================================================================

private lemma blockUpdate_apply_self {n : ℕ} {m : Fin n → ℕ}
    (y : BlockSpace m) (i : Fin n) (xi : EuclideanSpace ℝ (Fin (m i))) :
    blockUpdate y i xi i = xi := by
  simp [blockUpdate]

private lemma blockUpdate_apply_ne {n : ℕ} {m : Fin n → ℕ}
    (y : BlockSpace m) {i k : Fin n} (hki : k ≠ i) (xi : EuclideanSpace ℝ (Fin (m i))) :
    blockUpdate y i xi k = y k := by
  simp [blockUpdate, hki]

private lemma blockUpdate_self {n : ℕ} {m : Fin n → ℕ} (y : BlockSpace m) (i : Fin n) :
    blockUpdate y i (y i) = y := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockUpdate]
  · simp [blockUpdate]

private lemma blockDir_apply_self {n : ℕ} {m : Fin n → ℕ}
    (i : Fin n) (di : EuclideanSpace ℝ (Fin (m i))) :
    blockDir i di i = di := by
  simp [blockDir]

private lemma blockDir_apply_ne {n : ℕ} {m : Fin n → ℕ}
    {i k : Fin n} (hki : k ≠ i) (di : EuclideanSpace ℝ (Fin (m i))) :
    blockDir i di k = 0 := by
  simp [blockDir, Pi.single_eq_of_ne hki]

private lemma add_blockDir_eq_blockUpdate {n : ℕ} {m : Fin n → ℕ}
    (y : BlockSpace m) (i : Fin n) (di : EuclideanSpace ℝ (Fin (m i))) :
    y + blockDir i di = blockUpdate y i (y i + di) := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockDir, blockUpdate]
  · simp [blockDir, blockUpdate, hki]

private lemma smul_blockDir {n : ℕ} {m : Fin n → ℕ}
    (t : ℝ) (i : Fin n) (di : EuclideanSpace ℝ (Fin (m i))) :
    t • blockDir i di = blockDir i (t • di) := by
  ext k j
  by_cases hki : k = i
  · subst hki; simp [blockDir]
  · simp [blockDir, Pi.single_eq_of_ne hki]

private lemma sum_blockDir {n : ℕ} {m : Fin n → ℕ} (d : BlockSpace m) :
    ∑ i : Fin n, blockDir i (d i) = d := by
  ext k j
  have h1 : ∀ s : Finset (Fin n), (∑ i ∈ s, blockDir i (d i)) k = ∑ i ∈ s, blockDir i (d i) k := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  rw [h1 Finset.univ, Finset.sum_eq_single k]
  · simp [blockDir]
  · intro i _ hik; simp [blockDir, Pi.single_eq_of_ne (Ne.symm hik)]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma isClosed_blockSet {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, IsClosed (X i)) : IsClosed (blockSet X) := by
  have heq : blockSet X = ⋂ i : Fin n, (fun x : BlockSpace m => x i) ⁻¹' X i := by
    ext x; simp [blockSet]
  rw [heq]
  exact isClosed_iInter fun i => (hX i).preimage (PiLp.continuous_apply 2 _ i)

private lemma convex_blockSet {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, Convex ℝ (X i)) : Convex ℝ (blockSet X) := by
  intro x hx y hy a b ha hb hab i
  exact hX i (hx i) (hy i) ha hb hab

private lemma isClosed_blockSlice {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, IsClosed (X i)) (y : BlockSpace m) (S : Finset (Fin n)) :
    IsClosed (blockSlice X y S) := by
  have heq : blockSlice X y S =
      blockSet X ∩ ⋂ (k : Fin n) (_ : k ∉ S), {x : BlockSpace m | x k = y k} := by
    ext x; simp [blockSlice]
  rw [heq]
  refine (isClosed_blockSet hX).inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
  exact isClosed_eq (PiLp.continuous_apply 2 _ k) continuous_const

private lemma convex_blockSlice {n : ℕ} {m : Fin n → ℕ}
    {X : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (m i)))}
    (hX : ∀ i, Convex ℝ (X i)) (y : BlockSpace m) (S : Finset (Fin n)) :
    Convex ℝ (blockSlice X y S) := by
  intro x hx w hw a b ha hb hab
  refine ⟨convex_blockSet hX hx.1 hw.1 ha hb hab, fun k hk => ?_⟩
  change a • x k + b • w k = y k
  rw [hx.2 k hk, hw.2 k hk, ← add_smul, hab, one_smul]

private lemma dirDeriv_eq_of_tendsto {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} {x d : E} {L : ℝ}
    (h : Filter.Tendsto (fun t : ℝ => (f (x + t • d) - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L)) :
    dirDeriv f x d = (L : EReal) := by
  have hcont : Continuous (fun r : ℝ => (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
  exact (hcont.continuousAt.tendsto.comp h).liminf_eq

private lemma tendsto_slope_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (d : E) :
    Filter.Tendsto (fun t : ℝ => (f (x + t • d) - f x) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f' d)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    rwa [one_smul] at h1
  have hcomp : HasDerivAt (fun t : ℝ => f (x + t • d)) (f' d) 0 := by
    have h0 : x + (0 : ℝ) • d = x := by simp
    rw [← h0] at hf
    exact hf.comp_hasDerivAt 0 hline
  have hslope := hcomp.tendsto_slope_zero_right
  exact hslope.congr fun t => by
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]

private lemma dirDeriv_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (d : E) :
    dirDeriv f x d = (f' d : EReal) :=
  dirDeriv_eq_of_tendsto (tendsto_slope_of_hasFDerivAt hf d)

private lemma dirDeriv_nonneg_of_min {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hconv : Convex ℝ D) {f : E → ℝ} {x d : E}
    (hx : x ∈ D) (hxd : x + d ∈ D) (hmin : ∀ w ∈ D, f x ≤ f w) :
    (0 : EReal) ≤ dirDeriv f x d := by
  unfold dirDeriv
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
  have hmem : x + t • d ∈ D := by
    have heq : x + t • d = (1 - t) • x + t • (x + d) := by
      rw [smul_add, sub_smul, one_smul]; abel
    rw [heq]
    exact hconv hx hxd (by linarith [ht.2]) ht.1.le (by ring)
  have hnonneg : 0 ≤ (f (x + t • d) - f x) / t :=
    div_nonneg (sub_nonneg.mpr (hmin _ hmem)) ht.1.le
  exact_mod_cast hnonneg

private lemma antitone_tendsto_of_subseq {a : ℕ → ℝ} (hanti : Antitone a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {L : ℝ}
    (hlim : Filter.Tendsto (a ∘ φ) Filter.atTop (nhds L)) :
    Filter.Tendsto a Filter.atTop (nhds L) := by
  have hge : ∀ r, L ≤ a r := by
    intro r
    have hle : ∀ j, r ≤ φ j → a (φ j) ≤ a r := fun j hj => hanti hj
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop r] with j hj
    exact hle j (hj.trans (hφ.id_le j))
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨φ N, fun r hr => ?_⟩
  have h1 : a r ≤ a (φ N) := hanti hr
  have h2 : L ≤ a r := hge r
  have h3 := hN N (le_refl N)
  rw [Function.comp_apply, Real.dist_eq, abs_lt] at h3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_infDist_zero_of_compact {E : Type*} [PseudoMetricSpace E]
    {K S : Set E} (hK : IsCompact K) {x : ℕ → E} (hx : ∀ r, x r ∈ K)
    (hlim : ∀ z, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z)) → z ∈ S) :
    Filter.Tendsto (fun r => Metric.infDist (x r) S) Filter.atTop (nhds 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  rcases hnot with ⟨γ, hγ, hfreq⟩
  have hex : ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ γ ≤ Metric.infDist (x r) S := by
    intro k
    obtain ⟨r, hr, hdist⟩ := hfreq k
    refine ⟨r, hr, ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hdist
  have hsub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, γ ≤ Metric.infDist (x (ψ k)) S := by
    choose g hg_ge hg_dist using hex
    let ψ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev => g (prev + 1))
    refine ⟨ψ, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
    · exact Nat.lt_of_succ_le (hg_ge (ψ k + 1))
    · cases k with
      | zero => exact hg_dist 0
      | succ k => exact hg_dist (ψ k + 1)
  rcases hsub with ⟨ψ, hψ_mono, hψ_dist⟩
  obtain ⟨z, _, τ, hτ_mono, hτ_lim⟩ := hK.tendsto_subseq (fun k => hx (ψ k))
  have hzS : z ∈ S := hlim z ⟨ψ ∘ τ, hψ_mono.comp hτ_mono, hτ_lim⟩
  have hdist_lim : Filter.Tendsto (fun k => Metric.infDist (x (ψ (τ k))) S) Filter.atTop
      (nhds (Metric.infDist z S)) :=
    (Metric.continuous_infDist_pt S).continuousAt.tendsto.comp hτ_lim
  rw [Metric.infDist_zero_of_mem hzS] at hdist_lim
  have hγ_le : γ ≤ 0 := ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun k => hψ_dist (τ k))
  linarith

private lemma fderiv_eq_of_tight_upper_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hconv : Convex ℝ D)
    {f₀ : E → ℝ} {u₀ : E → E → ℝ}
    (hf₀ : ContDiff ℝ 1 f₀) (hu₀ : ContDiff ℝ 1 (Function.uncurry u₀))
    (htight : ∀ y ∈ D, u₀ y y = f₀ y)
    (hub : ∀ x ∈ D, ∀ y ∈ D, f₀ x ≤ u₀ x y)
    {y d : E} (hy : y ∈ D) (hyd : y + d ∈ D) :
    fderiv ℝ (fun x => u₀ x y) y d = fderiv ℝ f₀ y d := by
  have hu_at : ∀ z : E, HasFDerivAt (fun x => u₀ x z)
      ((fderiv ℝ (Function.uncurry u₀) (z, z)).comp (ContinuousLinearMap.inl ℝ E E)) z := by
    intro z
    have hdiff := (hu₀.differentiable (by simp) (z, z)).hasFDerivAt
    have hinl : HasFDerivAt (fun x : E => (x, z)) (ContinuousLinearMap.inl ℝ E E) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const z z)
    exact hdiff.comp (f := fun x : E => (x, z)) z hinl
  have hmid : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0) =
        fderiv ℝ f₀ (y + α • d) d := by
    intro α hα
    set z := y + α • d
    have hzD : z ∈ D := by
      have heq : z = (1 - α) • y + α • (y + d) := by
        dsimp only [z]; rw [smul_add, sub_smul, one_smul]; abel
      rw [heq]; exact hconv hy hyd (by linarith [hα.2]) hα.1.le (by ring)
    have hfu := hu_at z
    have hff := (hf₀.differentiable (by simp) z).hasFDerivAt
    have hge : fderiv ℝ f₀ z d ≤ fderiv ℝ (Function.uncurry u₀) (z, z) (d, 0) := by
      have h1 := tendsto_slope_of_hasFDerivAt hff d
      have h2 := tendsto_slope_of_hasFDerivAt hfu d
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hα.2)] with t ht
      have hztD : z + t • d ∈ D := by
        have heq : z + t • d = (1 - (α + t)) • y + (α + t) • (y + d) := by
          dsimp only [z]; rw [smul_add, sub_smul, one_smul, add_smul, add_smul]; abel
        rw [heq]
        exact hconv hy hyd (by linarith [ht.2]) (by linarith [hα.1, ht.1]) (by ring)
      have hle := hub (z + t • d) hztD z hzD
      rw [htight z hzD]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hle _) ht.1.le
    have hle : fderiv ℝ (Function.uncurry u₀) (z, z) (d, 0) ≤ fderiv ℝ f₀ z d := by
      have h1 := tendsto_slope_of_hasFDerivAt hff (-d)
      have h2 := tendsto_slope_of_hasFDerivAt hfu (-d)
      have hneg : fderiv ℝ f₀ z (-d) ≤ fderiv ℝ (Function.uncurry u₀) (z, z) (-d, 0) := by
        refine le_of_tendsto_of_tendsto h1 h2 ?_
        filter_upwards [Ioo_mem_nhdsGT hα.1] with t ht
        have hztD : z + t • (-d) ∈ D := by
          have heq : z + t • (-d) = (1 - (α - t)) • y + (α - t) • (y + d) := by
            dsimp only [z]; rw [smul_add, sub_smul, one_smul, sub_smul, smul_neg, sub_smul]; abel
          rw [heq]
          exact hconv hy hyd (by linarith [hα.2, ht.1]) (by linarith [ht.2]) (by ring)
        have hle' := hub (z + t • (-d)) hztD z hzD
        rw [htight z hzD]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hle' _) ht.1.le
      have hm1 : fderiv ℝ f₀ z (-d) = -fderiv ℝ f₀ z d := map_neg _ _
      have hm2 : fderiv ℝ (Function.uncurry u₀) (z, z) (-d, 0) =
          -fderiv ℝ (Function.uncurry u₀) (z, z) (d, 0) := by
        have : ((-d : E), (0 : E)) = -((d, 0) : E × E) := by ext <;> simp
        rw [this, map_neg]
      linarith
    exact le_antisymm hle hge
  have hcont_u : Continuous (fun α : ℝ =>
      fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0)) := by
    have hc1 : Continuous (fun α : ℝ => (y + α • d, y + α • d)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).prodMk
        (continuous_const.add (continuous_id.smul continuous_const))
    exact ((hu₀.continuous_fderiv (by simp)).comp hc1).clm_apply continuous_const
  have hcont_f : Continuous (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d) := by
    have hc1 : Continuous (fun α : ℝ => y + α • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ((hf₀.continuous_fderiv (by simp)).comp hc1).clm_apply continuous_const
  have h0y : y + (0 : ℝ) • d = y := by simp
  have ht1 : Filter.Tendsto (fun α : ℝ =>
      fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fderiv ℝ (Function.uncurry u₀) (y, y) (d, 0))) := by
    have h : Filter.Tendsto (fun α : ℝ =>
        fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ (Function.uncurry u₀) (y + (0 : ℝ) • d, y + (0 : ℝ) • d) (d, 0))) :=
      (hcont_u.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0y] at h
  have ht2 : Filter.Tendsto (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f₀ y d)) := by
    have h : Filter.Tendsto (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f₀ (y + (0 : ℝ) • d) d)) :=
      (hcont_f.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0y] at h
  have hev : (fun α : ℝ => fderiv ℝ (Function.uncurry u₀) (y + α • d, y + α • d) (d, 0)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun α : ℝ => fderiv ℝ f₀ (y + α • d) d) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with α hα
    exact hmid α hα
  have heq : fderiv ℝ (Function.uncurry u₀) (y, y) (d, 0) = fderiv ℝ f₀ y d :=
    tendsto_nhds_unique (ht1.congr' hev) ht2
  rw [(hu_at y).fderiv]
  exact heq

-- ============================================================================
-- Part 4: Proofs of Claims 1, 2, 3, 4 (Prop 1, Thm 1, Cor 1, Prop 2)
-- ============================================================================

theorem prove_claim_1 : claim_1 := by
  intro m X f₀ f₁ u₀ _ hconv hf₀ hu₀ hf₁ htight hub
  refine ⟨fun y hy => ?_, fun x hx y hy => ?_, fun y hy d hyd => ?_⟩
  · dsimp only; rw [htight y hy]
  · dsimp only; linarith [hub x hx y hy]
  · obtain ⟨L₁, hL₁⟩ := hf₁ y hy d hyd
    have hfu : HasFDerivAt (fun x => u₀ x y) (fderiv ℝ (fun x => u₀ x y) y) y := by
      have hdiff := (hu₀.differentiable (by simp) (y, y)).hasFDerivAt
      have hinl : HasFDerivAt (fun x => (x, y)) (ContinuousLinearMap.inl ℝ _ _) y :=
        (hasFDerivAt_id y).prodMk (hasFDerivAt_const y y)
      exact (hdiff.comp (f := fun x => (x, y)) y hinl).differentiableAt.hasFDerivAt
    have hff : HasFDerivAt f₀ (fderiv ℝ f₀ y) y := (hf₀.differentiable (by simp) y).hasFDerivAt
    have htu := tendsto_slope_of_hasFDerivAt hfu d
    have htf := tendsto_slope_of_hasFDerivAt hff d
    have hsum_u : Filter.Tendsto
        (fun t : ℝ => ((u₀ (y + t • d) y + f₁ (y + t • d)) - (u₀ y y + f₁ y)) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ (fun x => u₀ x y) y d + L₁)) := by
      have hadd := htu.add hL₁
      refine hadd.congr fun t => ?_
      ring
    have hsum_f : Filter.Tendsto
        (fun t : ℝ => ((f₀ (y + t • d) + f₁ (y + t • d)) - (f₀ y + f₁ y)) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ f₀ y d + L₁)) := by
      have hadd := htf.add hL₁
      refine hadd.congr fun t => ?_
      ring
    change dirDeriv (fun x => u₀ x y + f₁ x) y d = dirDeriv (fun x => f₀ x + f₁ x) y d
    rw [dirDeriv_eq_of_tendsto (f := fun x => u₀ x y + f₁ x) hsum_u,
      dirDeriv_eq_of_tendsto (f := fun x => f₀ x + f₁ x) hsum_f,
      fderiv_eq_of_tight_upper_bound hconv hf₀ hu₀ htight hub hy hyd]

theorem prove_claim_2 : claim_2 := by
  intro m X f u x hclosed hconv hA hSUM z ⟨φ, hφ_mono, hφ_lim⟩
  rcases hA with ⟨hA1, hA2, hA3, hA4⟩
  rcases hSUM with ⟨hx0, hstep⟩
  have hx_mem : ∀ r, x r ∈ X := fun r => by
    cases r with
    | zero => exact hx0
    | succ r => exact (hstep r).1
  have hz_mem : z ∈ X := hclosed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun j => hx_mem (φ j))
  have hanti : Antitone (fun r => f (x r)) := antitone_nat_of_succ_le fun r => by
    calc f (x (r + 1)) ≤ u (x (r + 1)) (x r) := hA2 _ (hx_mem (r + 1)) _ (hx_mem r)
      _ ≤ u (x r) (x r) := (hstep r).2 (x r) (hx_mem r)
      _ = f (x r) := hA1 _ (hx_mem r)
  have hmin : ∀ w ∈ X, u z z ≤ u w z := by
    intro w hw
    have h1 : ∀ j, u (x (φ (j + 1))) (x (φ (j + 1))) ≤ u w (x (φ j)) := fun j => by
      have hle : φ j + 1 ≤ φ (j + 1) := hφ_mono (Nat.lt_succ_self j)
      calc u (x (φ (j + 1))) (x (φ (j + 1)))
          = f (x (φ (j + 1))) := hA1 _ (hx_mem (φ (j + 1)))
        _ ≤ f (x (φ j + 1)) := hanti hle
        _ ≤ u (x (φ j + 1)) (x (φ j)) := hA2 _ (hx_mem (φ j + 1)) _ (hx_mem (φ j))
        _ ≤ u w (x (φ j)) := (hstep (φ j)).2 w hw
    have hlhs : Filter.Tendsto (fun j => u (x (φ (j + 1))) (x (φ (j + 1)))) Filter.atTop (nhds (u z z)) := by
      have hpair : Filter.Tendsto (fun j => (x (φ (j + 1)), x (φ (j + 1)))) Filter.atTop
          (nhdsWithin (z, z) (X ×ˢ X)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(hφ_lim.comp (Filter.tendsto_add_atTop_nat 1)).prodMk_nhds
          (hφ_lim.comp (Filter.tendsto_add_atTop_nat 1)),
          Filter.Eventually.of_forall fun j => ⟨hx_mem _, hx_mem _⟩⟩
      exact (hA4 (z, z) ⟨hz_mem, hz_mem⟩).tendsto.comp hpair
    have hrhs : Filter.Tendsto (fun j => u w (x (φ j))) Filter.atTop (nhds (u w z)) := by
      have hpair : Filter.Tendsto (fun j => (w, x (φ j))) Filter.atTop
          (nhdsWithin (w, z) (X ×ˢ X)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.prodMk_nhds hφ_lim,
          Filter.Eventually.of_forall fun j => ⟨hw, hx_mem _⟩⟩
      exact (hA4 (w, z) ⟨hw, hz_mem⟩).tendsto.comp hpair
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall h1)
  refine ⟨hz_mem, fun d hd => ?_⟩
  rw [← hA3 z hz_mem d hd]
  exact dirDeriv_nonneg_of_min hconv hz_mem hd hmin

theorem prove_claim_3 : claim_3 := by
  intro m X f u x hclosed hconv hA hSUM hcomp
  rcases hA with ⟨hA1, hA2, hA3, hA4⟩
  rcases hSUM with ⟨hx0, hstep⟩
  have hx_mem : ∀ r, x r ∈ X := fun r => by
    cases r with
    | zero => exact hx0
    | succ r => exact (hstep r).1
  have hanti : Antitone (fun r => f (x r)) := antitone_nat_of_succ_le fun r => by
    calc f (x (r + 1)) ≤ u (x (r + 1)) (x r) := hA2 _ (hx_mem (r + 1)) _ (hx_mem r)
      _ ≤ u (x r) (x r) := (hstep r).2 (x r) (hx_mem r)
      _ = f (x r) := hA1 _ (hx_mem r)
  have hxK : ∀ r, x r ∈ {w ∈ X | f w ≤ f (x 0)} := fun r => ⟨hx_mem r, hanti (Nat.zero_le r)⟩
  exact tendsto_infDist_zero_of_compact hcomp hxK fun z hz =>
    prove_claim_2 X f u x hclosed hconv ⟨hA1, hA2, hA3, hA4⟩ ⟨hx0, hstep⟩ z hz

theorem prove_claim_4 : claim_4 := by
  intro n m X f₀ f₁ u₀ _ hconv hf₀ hu₀ hf₁ htight hub
  refine ⟨fun i y hy => ?_, fun i xi hxi y hy => ?_, fun i y hy di hdi => ?_⟩
  · dsimp only; rw [blockUpdate_self, htight i y hy]
  · dsimp only; linarith [hub i xi hxi y hy]
  · obtain ⟨L₁, hL₁⟩ := hf₁ y hy i di hdi
    let emb : EuclideanSpace ℝ (Fin (m i)) → BlockSpace m := fun xi => blockUpdate y i xi
    have hemb_add : ∀ (a b : EuclideanSpace ℝ (Fin (m i))),
        emb (a + b) = emb a + blockDir i b := by
      intro a b
      ext k j
      by_cases hki : k = i
      · subst hki; simp [emb, blockUpdate, blockDir]
      · simp [emb, blockUpdate, blockDir, hki, Pi.single_eq_of_ne hki]
    have hemb_cd : ContDiff ℝ 1 emb := by
      have heq : emb = fun xi => y + blockDir i (xi - y i) := by
        ext xi k j
        by_cases hki : k = i
        · subst hki; simp [emb, blockUpdate, blockDir]
        · simp [emb, blockUpdate, blockDir, hki]
      rw [heq]
      have hlin : ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin (m i)) => blockDir i v) := by
        let L : EuclideanSpace ℝ (Fin (m i)) →ₗ[ℝ] BlockSpace m :=
          { toFun := blockDir i
            map_add' := fun a b => by
              ext k j
              by_cases hki : k = i
              · subst hki; simp [blockDir]
              · simp [blockDir, Pi.single_eq_of_ne hki]
            map_smul' := fun t a => (smul_blockDir t i a).symm }
        exact L.toContinuousLinearMap.contDiff
      exact contDiff_const.add (hlin.comp (contDiff_id.sub contDiff_const))
    let g₀ : EuclideanSpace ℝ (Fin (m i)) → ℝ := fun xi => f₀ (emb xi)
    let w₀ : EuclideanSpace ℝ (Fin (m i)) → EuclideanSpace ℝ (Fin (m i)) → ℝ :=
      fun xi yi => u₀ i xi (emb yi)
    have hg₀_cd : ContDiff ℝ 1 g₀ := hf₀.comp hemb_cd
    have hw₀_cd : ContDiff ℝ 1 (Function.uncurry w₀) :=
      (hu₀ i).comp (contDiff_fst.prodMk (hemb_cd.comp contDiff_snd))
    have hgtight : ∀ yi ∈ X i, w₀ yi yi = g₀ yi := fun yi hyi => by
      have hemb_mem : emb yi ∈ blockSet X := fun k => by
        by_cases hki : k = i
        · subst hki; change blockUpdate y k yi k ∈ X k; rwa [blockUpdate_apply_self]
        · simp [emb, blockUpdate_apply_ne y hki, hy k]
      have h := htight i (emb yi) hemb_mem
      simpa [w₀, g₀, emb, blockUpdate_apply_self] using h
    have hgub : ∀ xi ∈ X i, ∀ yi ∈ X i, g₀ xi ≤ w₀ xi yi := fun xi hxi yi hyi => by
      have hemb_mem : emb yi ∈ blockSet X := fun k => by
        by_cases hki : k = i
        · subst hki; change blockUpdate y k yi k ∈ X k; rwa [blockUpdate_apply_self]
        · simp [emb, blockUpdate_apply_ne y hki, hy k]
      have h := hub i xi hxi (emb yi) hemb_mem
      have hupd : blockUpdate (emb yi) i xi = emb xi := by
        ext k j
        by_cases hki : k = i
        · subst hki; simp [emb, blockUpdate]
        · simp [emb, blockUpdate, hki]
      rwa [hupd] at h
    have hfdeq : fderiv ℝ (fun xi => w₀ xi (y i)) (y i) di = fderiv ℝ g₀ (y i) di :=
      fderiv_eq_of_tight_upper_bound (hconv i) hg₀_cd hw₀_cd hgtight hgub (hy i) hdi
    have hfu : HasFDerivAt (fun xi => u₀ i xi y) (fderiv ℝ (fun xi => w₀ xi (y i)) (y i)) (y i) := by
      have heq : (fun xi => u₀ i xi y) = (fun xi => w₀ xi (y i)) := by
        ext xi; simp [w₀, emb, blockUpdate_self]
      rw [heq]
      have hdiff := (hw₀_cd.differentiable (by simp) (y i, y i)).hasFDerivAt
      have hinl : HasFDerivAt (fun xi => (xi, y i)) (ContinuousLinearMap.inl ℝ _ _) (y i) :=
        (hasFDerivAt_id (y i)).prodMk (hasFDerivAt_const (y i) (y i))
      exact (hdiff.comp (f := fun xi => (xi, y i)) (y i) hinl).differentiableAt.hasFDerivAt
    have hfg : HasFDerivAt g₀ (fderiv ℝ g₀ (y i)) (y i) :=
      (hg₀_cd.differentiable (by simp) (y i)).hasFDerivAt
    have htu := tendsto_slope_of_hasFDerivAt hfu di
    have htg := tendsto_slope_of_hasFDerivAt hfg di
    have hsum_u : Filter.Tendsto
        (fun t : ℝ => ((u₀ i (y i + t • di) y + f₁ (blockUpdate y i (y i + t • di))) -
          (u₀ i (y i) y + f₁ (blockUpdate y i (y i)))) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ (fun xi => w₀ xi (y i)) (y i) di + L₁)) := by
      refine (htu.add hL₁).congr fun t => ?_
      rw [blockUpdate_self, ← add_blockDir_eq_blockUpdate, ← smul_blockDir]
      ring
    have hsum_f : Filter.Tendsto
        (fun t : ℝ => ((f₀ (y + t • blockDir i di) + f₁ (y + t • blockDir i di)) -
          (f₀ y + f₁ y)) / t)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ g₀ (y i) di + L₁)) := by
      refine (htg.add hL₁).congr fun t => ?_
      have heq1 : g₀ (y i + t • di) = f₀ (y + t • blockDir i di) := by
        simp only [g₀, emb, ← add_blockDir_eq_blockUpdate, ← smul_blockDir]
      have heq0 : g₀ (y i) = f₀ y := by simp only [g₀, emb, blockUpdate_self]
      rw [heq1, heq0]
      ring
    change dirDeriv (fun xi => u₀ i xi y + f₁ (blockUpdate y i xi)) (y i) di =
      dirDeriv (fun x => f₀ x + f₁ x) y (blockDir i di)
    rw [dirDeriv_eq_of_tendsto (f := fun xi => u₀ i xi y + f₁ (blockUpdate y i xi)) hsum_u,
      dirDeriv_eq_of_tendsto (f := fun x => f₀ x + f₁ x) hsum_f, hfdeq]

-- ============================================================================
-- Part 5: Refutations of Claims 5, 7, 9 (Theorem 2(a), Theorem 3, Corollary 2(a))
-- Genuine printed bug: limit point z = (0,0) of f(x1,x2) = -x1^2 - x2^2 on [-1,1]^2
-- with u_i(x_i, y) = f(y_{-i}, x_i) + 2(x_i - y_i)^2 is a strict maximum, NOT a
-- coordinatewise minimum (Section 2 definition: f(z + d_k^0) >= f(z)).
-- ============================================================================

private lemma dirDeriv_add_zero_deriv_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g q : E → ℝ} {y d : E}
    (hq : Filter.Tendsto (fun t : ℝ => (q (y + t • d) - q y) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    dirDeriv g y d ≤ dirDeriv (fun x => g x + q x) y d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r₁, hq_lt, hr1_lt⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨r₂, hr12, hr2_lt⟩ := EReal.exists_between_coe_real hr1_lt
  have hr12' : r₁ < r₂ := EReal.coe_lt_coe_iff.mp hr12
  have hε : 0 < r₂ - r₁ := sub_pos.mpr hr12'
  have hev_g : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (r₂ : EReal) < (((g (y + t • d) - g y) / t : ℝ) : EReal) :=
    Filter.eventually_lt_of_lt_liminf hr2_lt (by isBoundedDefault)
  have hev_q : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      |(q (y + t • d) - q y) / t| < r₂ - r₁ := by
    have hball := hq.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    filter_upwards [hball] with t ht
    rw [Real.dist_eq, sub_zero] at ht
    exact ht
  have hle : (r₁ : EReal) ≤ dirDeriv (fun x => g x + q x) y d := by
    unfold dirDeriv
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_g, hev_q] with t hg hqt
    have hg' : r₂ < (g (y + t • d) - g y) / t := EReal.coe_lt_coe_iff.mp hg
    have hqt' : -(r₂ - r₁) < (q (y + t • d) - q y) / t := (abs_lt.mp hqt).1
    have hsum : r₁ ≤ ((g (y + t • d) + q (y + t • d)) - (g y + q y)) / t := by
      have hdiv : ((g (y + t • d) + q (y + t • d)) - (g y + q y)) / t =
          (g (y + t • d) - g y) / t + (q (y + t • d) - q y) / t := by ring
      linarith
    exact_mod_cast hsum
  exact not_lt_of_ge hle hq_lt

private lemma dirDeriv_add_zero_deriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g q : E → ℝ} {y d : E}
    (hq : Filter.Tendsto (fun t : ℝ => (q (y + t • d) - q y) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    dirDeriv (fun x => g x + q x) y d = dirDeriv g y d := by
  refine le_antisymm ?_ (dirDeriv_add_zero_deriv_le hq)
  have hneg : Filter.Tendsto (fun t : ℝ => ((-q (y + t • d)) - (-q y)) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := hq.neg
    rw [neg_zero] at h
    refine h.congr fun t => ?_
    ring
  have hle := dirDeriv_add_zero_deriv_le (g := fun x => g x + q x) (q := fun x => -q x) hneg
  have heq : (fun x => g x + q x + -q x) = g := by ext x; ring
  rwa [heq] at hle

private abbrev Box2Space := BlockSpace (fun _ : Fin 2 => 1)

private def box2X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)) :=
  fun _ => {v | v 0 ∈ Set.Icc (-1 : ℝ) 1}

private lemma box2X_closed (i : Fin 2) : IsClosed (box2X i) :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)

private lemma box2X_convex (i : Fin 2) : Convex ℝ (box2X i) := by
  intro x hx y hy a b ha hb hab
  change a * x 0 + b * y 0 ∈ Set.Icc (-1 : ℝ) 1
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

private lemma box2X_compact (i : Fin 2) : IsCompact (box2X i) := by
  have hsub : box2X i ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖v‖ = |v 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [hnorm]
    exact abs_le.mpr hv
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    (box2X_closed i) hsub

private lemma box2Set_compact : IsCompact (blockSet box2X) := by
  have hsub : blockSet box2X ⊆ Metric.closedBall (0 : Box2Space) 2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin 2, ‖x i‖ ^ 2 ≤ 4 := by
      rw [Fin.sum_univ_two]
      have h0 : ‖x 0‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
          sq_abs]
        nlinarith [(hx 0).1, (hx 0).2]
      have h1 : ‖x 1‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
          sq_abs]
        nlinarith [(hx 1).1, (hx 1).2]
      linarith
    calc Real.sqrt (∑ i : Fin 2, ‖x i‖ ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsum
      _ = 2 := by norm_num
  exact (isCompact_closedBall (0 : Box2Space) 2).of_isClosed_subset
    (isClosed_blockSet box2X_closed) hsub

private lemma box2_zero_mem : (0 : Box2Space) ∈ blockSet box2X := fun _ => by
  change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num

private def ce1_f (x : Box2Space) : ℝ :=
  -((x 0 0) ^ 2 + (x 1 0) ^ 2)

private def ce1_u (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) (y : Box2Space) : ℝ :=
  ce1_f (blockUpdate y i xi) + 2 * (xi 0 - y i 0) ^ 2

private lemma ce1_u_formula (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) (y : Box2Space) :
    ce1_u i xi y = (xi 0) ^ 2 - 4 * (y i 0) * (xi 0) + 2 * (y i 0) ^ 2 -
      (y (1 - i) 0) ^ 2 := by
  fin_cases i
  · simp [ce1_u, ce1_f, blockUpdate]; ring
  · simp [ce1_u, ce1_f, blockUpdate]; ring

private lemma ce1_quad_unique_min (a : ℝ) :
    ∃! t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, t ^ 2 - 4 * a * t ≤ s ^ 2 - 4 * a * s := by
  let t0 : ℝ := max (-1) (min 1 (2 * a))
  have ht0_mem : t0 ∈ Set.Icc (-1 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hstrict : ∀ s ∈ Set.Icc (-1 : ℝ) 1, s ≠ t0 →
      t0 ^ 2 - 4 * a * t0 < s ^ 2 - 4 * a * s := by
    intro s hs hne
    have hsq : 0 < (s - t0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hident : (s ^ 2 - 4 * a * s) - (t0 ^ 2 - 4 * a * t0) =
        (s - t0) ^ 2 + 2 * (t0 - 2 * a) * (s - t0) := by ring
    have hterm : 0 ≤ (t0 - 2 * a) * (s - t0) := by
      by_cases h1 : 2 * a ≤ -1
      · have : t0 = -1 := by
          dsimp only [t0]
          rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this]; nlinarith [hs.1]
      · by_cases h2 : 1 ≤ 2 * a
        · have : t0 = 1 := by
            dsimp only [t0]
            rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this]; nlinarith [hs.2]
        · have : t0 = 2 * a := by
            dsimp only [t0]
            rw [min_eq_right (by linarith), max_eq_right (by linarith)]
          rw [this]; nlinarith
    linarith
  refine ⟨t0, ⟨ht0_mem, fun s hs => ?_⟩, fun s ⟨hs_mem, hs_min⟩ => ?_⟩
  · by_cases h : s = t0
    · rw [h]
    · exact (hstrict s hs h).le
  · by_contra hne
    linarith [hstrict s hs_mem hne, hs_min t0 ht0_mem]

private lemma ce1_assumpB : SatisfiesAssumpB box2X ce1_f ce1_u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i y _; simp [ce1_u, blockUpdate_self]
  · intro i xi _ y _; dsimp only [ce1_u]; linarith [sq_nonneg (xi 0 - y i 0)]
  · intro i y _ di _
    have hq : Filter.Tendsto
        (fun t : ℝ => (2 * ((y i + t • di) 0 - y i 0) ^ 2 - 2 * (y i 0 - y i 0) ^ 2) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => 2 * (di 0) ^ 2 * t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul (2 * (di 0) ^ 2))
        rwa [mul_zero] at h
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hcoord : (y i + t • di) 0 = y i 0 + t * di 0 := rfl
      rw [hcoord]
      field_simp [ht.ne']
      ring
    have heq := dirDeriv_add_zero_deriv (g := fun xi => ce1_f (blockUpdate y i xi))
      (q := fun xi => 2 * (xi 0 - y i 0) ^ 2) hq
    rw [show (fun xi => ce1_u i xi y) = (fun xi => ce1_f (blockUpdate y i xi) +
        2 * (xi 0 - y i 0) ^ 2) from rfl, heq]
    unfold dirDeriv
    congr 1
    funext t
    dsimp only
    have h1 : blockUpdate y i (y i + t • di) = y + t • blockDir (m := fun _ : Fin 2 => 1) i di := by
      rw [← add_blockDir_eq_blockUpdate, smul_blockDir]
    rw [blockUpdate_self y i, h1]
  · intro i
    have hcont : Continuous (Function.uncurry (ce1_u i)) := by
      have heq : Function.uncurry (ce1_u i) = fun p =>
          (p.1 0) ^ 2 - 4 * (p.2 i 0) * (p.1 0) + 2 * (p.2 i 0) ^ 2 - (p.2 (1 - i) 0) ^ 2 := by
        ext p; exact ce1_u_formula i p.1 p.2
      rw [heq]
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.1 0) :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.2 i 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
      have hc3 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.2 (1 - i) 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ (1 - i)).comp continuous_snd)
      fun_prop
    exact hcont.continuousOn

private lemma ce1_quasiconvex (i : Fin 2) (y : Box2Space) :
    IsQuasiconvexOn (box2X i) (fun xi => ce1_u i xi y) := by
  intro a _ b _ θ hθ0 hθ1
  dsimp only
  rw [ce1_u_formula, ce1_u_formula, ce1_u_formula]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hconv : (θ * a 0 + (1 - θ) * b 0) ^ 2 - 4 * y i 0 * (θ * a 0 + (1 - θ) * b 0) ≤
      θ * ((a 0) ^ 2 - 4 * y i 0 * a 0) + (1 - θ) * ((b 0) ^ 2 - 4 * y i 0 * b 0) := by
    have : θ * ((a 0) ^ 2 - 4 * y i 0 * a 0) + (1 - θ) * ((b 0) ^ 2 - 4 * y i 0 * b 0) -
        ((θ * a 0 + (1 - θ) * b 0) ^ 2 - 4 * y i 0 * (θ * a 0 + (1 - θ) * b 0)) =
        θ * (1 - θ) * (a 0 - b 0) ^ 2 := by ring
    have hnn : 0 ≤ θ * (1 - θ) * (a 0 - b 0) ^ 2 :=
      mul_nonneg (mul_nonneg hθ0.le (by linarith)) (sq_nonneg _)
    linarith
  have hmax : θ * ((a 0) ^ 2 - 4 * y i 0 * a 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) +
      (1 - θ) * ((b 0) ^ 2 - 4 * y i 0 * b 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) ≤
      max ((a 0) ^ 2 - 4 * y i 0 * a 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2)
        ((b 0) ^ 2 - 4 * y i 0 * b 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) := by
    rcases le_total
      ((a 0) ^ 2 - 4 * y i 0 * a 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2)
      ((b 0) ^ 2 - 4 * y i 0 * b 0 + 2 * (y i 0) ^ 2 - (y (1 - i) 0) ^ 2) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  linarith

private lemma ce1_unique (i : Fin 2) (y : Box2Space) :
    ∃! xi, xi ∈ box2X i ∧ ∀ wi ∈ box2X i, ce1_u i xi y ≤ ce1_u i wi y := by
  obtain ⟨t0, ⟨ht0_mem, ht0_min⟩, ht0_uniq⟩ := ce1_quad_unique_min (y i 0)
  let x0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t0)
  refine ⟨x0, ⟨ht0_mem, fun wi hwi => ?_⟩, fun wi ⟨hwi_mem, hwi_min⟩ => ?_⟩
  · rw [ce1_u_formula, ce1_u_formula]
    have hx0 : x0 0 = t0 := rfl
    rw [hx0]
    linarith [ht0_min (wi 0) hwi]
  · have hwi0 : wi 0 = t0 := ht0_uniq (wi 0) ⟨hwi_mem, fun s hs => by
      let ws : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => s)
      have h := hwi_min ws hs
      rw [ce1_u_formula, ce1_u_formula] at h
      have hws : ws 0 = s := rfl
      rw [hws] at h
      linarith⟩
    ext j
    fin_cases j
    exact hwi0

private lemma ce1_not_coordMin : ¬ IsCoordMin ce1_f box2X (0 : Box2Space) := by
  intro ⟨_, hmin⟩
  let d0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have hmem : (0 : Box2Space) + blockDir 0 d0 ∈ blockSet box2X := fun k => by
    fin_cases k
    · change (0 + 1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
    · change (0 + 0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
  have hle := hmin 0 d0 hmem
  have h0 : ce1_f 0 = 0 := by simp [ce1_f]
  have h1 : ce1_f ((0 : Box2Space) + blockDir 0 d0) = -1 := by
    simp [ce1_f, blockDir, d0]
  linarith

theorem refute_claim_5 : ¬ claim_5 := by
  intro hclaim
  have hBSUM : IsBSUMSeq (by norm_num : 0 < 2) box2X ce1_u (fun _ => (0 : Box2Space)) := by
    refine ⟨box2_zero_mem, fun r => ?_⟩
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    refine ⟨box2_zero_mem i, fun xi _ => ?_, fun _ _ => rfl⟩
    rw [ce1_u_formula, ce1_u_formula]
    have hz : ∀ k : Fin 2, (0 : Box2Space) k 0 = 0 := fun _ => rfl
    simp [hz]
    exact sq_nonneg _
  have hres := hclaim (by norm_num : 0 < 2) box2X ce1_f ce1_u (fun _ => 0)
    box2X_closed box2X_convex ce1_assumpB (fun i y _ => ce1_quasiconvex i y)
    (fun i y _ => ce1_unique i y) hBSUM 0 ⟨id, strictMono_id, tendsto_const_nhds⟩
  exact ce1_not_coordMin hres.1

theorem refute_claim_7 : ¬ claim_7 := by
  intro hclaim
  have hMISUM : IsMISUMSeq box2X ce1_u (fun _ => (0 : Box2Space)) := by
    refine ⟨box2_zero_mem, fun _ => ⟨0, box2_zero_mem 0, fun i xi _ => ?_, fun _ _ => rfl⟩⟩
    rw [ce1_u_formula, ce1_u_formula]
    have hz : ∀ k : Fin 2, (0 : Box2Space) k 0 = 0 := fun _ => rfl
    simp [hz]
    exact sq_nonneg _
  have hres := hclaim box2X ce1_f ce1_u (fun _ => 0)
    box2X_closed box2X_convex ce1_assumpB hMISUM 0 ⟨id, strictMono_id, tendsto_const_nhds⟩
  exact ce1_not_coordMin hres.1

private def cyclic2 (r : ℕ) : Finset (Fin 2) :=
  {⟨r % 2, Nat.mod_lt r (by norm_num)⟩}

private lemma cyclic2_oec : IsOverlappingEssCyclic 2 cyclic2 := by
  refine ⟨by norm_num, fun r => Finset.singleton_nonempty _, fun r => ?_⟩
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, cyclic2,
    Finset.mem_singleton]
  fin_cases i <;> dsimp
  · by_cases h : r % 2 = 0
    · exact ⟨0, by norm_num, Fin.ext (show (0 : ℕ) = (r + 0) % 2 by omega)⟩
    · exact ⟨1, by norm_num, Fin.ext (show (0 : ℕ) = (r + 1) % 2 by omega)⟩
  · by_cases h : r % 2 = 0
    · exact ⟨1, by norm_num, Fin.ext (show (1 : ℕ) = (r + 1) % 2 by omega)⟩
    · exact ⟨0, by norm_num, Fin.ext (show (1 : ℕ) = (r + 0) % 2 by omega)⟩

private def ce1_uOverlap (_ : Finset (Fin 2)) (x y : Box2Space) : ℝ :=
  ce1_f x + 2 * ((x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2)

private lemma ce1_uOverlap_formula (S : Finset (Fin 2)) (x y : Box2Space) :
    ce1_uOverlap S x y =
      ((x 0 0) ^ 2 - 4 * y 0 0 * x 0 0 + 2 * (y 0 0) ^ 2) +
      ((x 1 0) ^ 2 - 4 * y 1 0 * x 1 0 + 2 * (y 1 0) ^ 2) := by
  dsimp only [ce1_uOverlap, ce1_f]; ring

theorem refute_claim_9 : ¬ claim_9 := by
  intro hclaim
  have hB : SatisfiesAssumpBOverlap box2X ce1_f ce1_uOverlap := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S y _; simp [ce1_uOverlap]
    · intro S y _ x _; dsimp only [ce1_uOverlap]; nlinarith [sq_nonneg (x 0 0 - y 0 0), sq_nonneg (x 1 0 - y 1 0)]
    · intro S y _ d _
      have hq : Filter.Tendsto
          (fun t : ℝ => (2 * (((y + t • d) 0 0 - y 0 0) ^ 2 + ((y + t • d) 1 0 - y 1 0) ^ 2) -
            2 * ((y 0 0 - y 0 0) ^ 2 + (y 1 0 - y 1 0) ^ 2)) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Filter.Tendsto (fun t : ℝ => 2 * ((d 0 0) ^ 2 + (d 1 0) ^ 2) * t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
            ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul (2 * ((d 0 0) ^ 2 + (d 1 0) ^ 2)))
          rwa [mul_zero] at h
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have h0c : (y + t • d) 0 0 = y 0 0 + t * d 0 0 := rfl
        have h1c : (y + t • d) 1 0 = y 1 0 + t * d 1 0 := rfl
        rw [h0c, h1c]
        field_simp [ht.ne']
        ring
      exact dirDeriv_add_zero_deriv (g := ce1_f)
        (q := fun x => 2 * ((x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2)) hq
    · intro S
      have hcont : Continuous (Function.uncurry (ce1_uOverlap S)) := by
        have heq : Function.uncurry (ce1_uOverlap S) = fun p =>
            -((p.1 0 0) ^ 2 + (p.1 1 0) ^ 2) +
            2 * ((p.1 0 0 - p.2 0 0) ^ 2 + (p.1 1 0 - p.2 1 0) ^ 2) := rfl
        rw [heq]
        have ha0 : Continuous (fun p : Box2Space × Box2Space => p.1 0 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
        have ha1 : Continuous (fun p : Box2Space × Box2Space => p.1 1 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
        have hb0 : Continuous (fun p : Box2Space × Box2Space => p.2 0 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
        have hb1 : Continuous (fun p : Box2Space × Box2Space => p.2 1 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
        fun_prop
      exact hcont.continuousOn
  have hqc : ∀ S, ∀ y ∈ blockSet box2X,
      IsQuasiconvexOn (blockSlice box2X y S) (fun w => ce1_uOverlap S w y) := by
    intro S y _ a _ b _ θ hθ0 hθ1
    dsimp only
    rw [ce1_uOverlap_formula, ce1_uOverlap_formula, ce1_uOverlap_formula]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hconv : ce1_uOverlap S (θ • a + (1 - θ) • b) y ≤
        θ * ce1_uOverlap S a y + (1 - θ) * ce1_uOverlap S b y := by
      rw [ce1_uOverlap_formula, ce1_uOverlap_formula, ce1_uOverlap_formula]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hdiff : θ * (((a 0 0) ^ 2 - 4 * y 0 0 * a 0 0 + 2 * (y 0 0) ^ 2) +
            ((a 1 0) ^ 2 - 4 * y 1 0 * a 1 0 + 2 * (y 1 0) ^ 2)) +
          (1 - θ) * (((b 0 0) ^ 2 - 4 * y 0 0 * b 0 0 + 2 * (y 0 0) ^ 2) +
            ((b 1 0) ^ 2 - 4 * y 1 0 * b 1 0 + 2 * (y 1 0) ^ 2)) -
          (((θ * a 0 0 + (1 - θ) * b 0 0) ^ 2 - 4 * y 0 0 * (θ * a 0 0 + (1 - θ) * b 0 0) +
              2 * (y 0 0) ^ 2) +
            ((θ * a 1 0 + (1 - θ) * b 1 0) ^ 2 - 4 * y 1 0 * (θ * a 1 0 + (1 - θ) * b 1 0) +
              2 * (y 1 0) ^ 2)) =
          θ * (1 - θ) * ((a 0 0 - b 0 0) ^ 2 + (a 1 0 - b 1 0) ^ 2) := by ring
      have hnn : 0 ≤ θ * (1 - θ) * ((a 0 0 - b 0 0) ^ 2 + (a 1 0 - b 1 0) ^ 2) :=
        mul_nonneg (mul_nonneg hθ0.le (by linarith))
          (add_nonneg (sq_nonneg _) (sq_nonneg _))
      linarith
    rw [ce1_uOverlap_formula, ce1_uOverlap_formula, ce1_uOverlap_formula] at hconv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hconv
    rcases le_total
      (((a 0 0) ^ 2 - 4 * y 0 0 * a 0 0 + 2 * (y 0 0) ^ 2) +
        ((a 1 0) ^ 2 - 4 * y 1 0 * a 1 0 + 2 * (y 1 0) ^ 2))
      (((b 0 0) ^ 2 - 4 * y 0 0 * b 0 0 + 2 * (y 0 0) ^ 2) +
        ((b 1 0) ^ 2 - 4 * y 1 0 * b 1 0 + 2 * (y 1 0) ^ 2)) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have huniq : ∀ r, ∀ y ∈ blockSet box2X,
      ∃! w, w ∈ blockSlice box2X y (cyclic2 r) ∧
        ∀ v ∈ blockSlice box2X y (cyclic2 r), ce1_uOverlap (cyclic2 r) w y ≤ ce1_uOverlap (cyclic2 r) v y := by
    intro r y hy
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    obtain ⟨xi0, ⟨hxi0_mem, hxi0_min⟩, hxi0_uniq⟩ := ce1_unique i y
    let w0 : Box2Space := blockUpdate y i xi0
    have hw0_slice : w0 ∈ blockSlice box2X y (cyclic2 r) := by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · by_cases hki : k = i
        · rw [hki]; change blockUpdate y i xi0 i ∈ box2X i; rwa [blockUpdate_apply_self]
        · simp [w0, blockUpdate_apply_ne y hki, hy k]
      · have hne : k ≠ i := fun h => hk (by simp [cyclic2, i, h])
        exact blockUpdate_apply_ne y hne xi0
    have hval_eq : ∀ v ∈ blockSlice box2X y (cyclic2 r),
        ce1_uOverlap (cyclic2 r) v y = ce1_u i (v i) y := by
      intro v hv
      have hsame : v = blockUpdate y i (v i) := by
        ext k j
        by_cases hki : k = i
        · subst hki; simp [blockUpdate]
        · have hnot : k ∉ cyclic2 r := by simp [cyclic2, i, hki]
          simp [blockUpdate, hki, hv.2 k hnot]
      have hquad : (v 0 0 - y 0 0) ^ 2 + (v 1 0 - y 1 0) ^ 2 = (v i 0 - y i 0) ^ 2 := by
        have hcases : i = 0 ∨ i = 1 := by
          rcases i with ⟨val, hlt⟩
          interval_cases val
          · left; rfl
          · right; rfl
        rcases hcases with hi | hi
        · have h1 : v 1 = y 1 := hv.2 1 (by
            simp only [cyclic2, Finset.mem_singleton]
            change (1 : Fin 2) ≠ i
            rw [hi]; decide)
          rw [hi, h1]; ring
        · have h0 : v 0 = y 0 := hv.2 0 (by
            simp only [cyclic2, Finset.mem_singleton]
            change (0 : Fin 2) ≠ i
            rw [hi]; decide)
          rw [hi, h0]; ring
      dsimp only [ce1_uOverlap, ce1_u]
      rw [← hsame, hquad]
    refine ⟨w0, ⟨hw0_slice, fun v hv => ?_⟩, fun v ⟨hv_slice, hv_min⟩ => ?_⟩
    · rw [hval_eq w0 hw0_slice, hval_eq v hv]
      have : w0 i = xi0 := blockUpdate_apply_self y i xi0
      rw [this]
      exact hxi0_min (v i) (hv.1 i)
    · have hvi : v i = xi0 := hxi0_uniq (v i) ⟨hv_slice.1 i, fun wi hwi => by
        let wv : Box2Space := blockUpdate y i wi
        have hwv_slice : wv ∈ blockSlice box2X y (cyclic2 r) := by
          refine ⟨fun k => ?_, fun k hk => ?_⟩
          · by_cases hki : k = i
            · rw [hki]; change blockUpdate y i wi i ∈ box2X i; rwa [blockUpdate_apply_self]
            · simp [wv, blockUpdate_apply_ne y hki, hy k]
          · have hne : k ≠ i := fun h => hk (by simp [cyclic2, i, h])
            exact blockUpdate_apply_ne y hne wi
        have hle := hv_min wv hwv_slice
        rw [hval_eq v hv_slice, hval_eq wv hwv_slice, blockUpdate_apply_self] at hle
        exact hle⟩
      ext k j
      by_cases hki : k = i
      · subst hki; rw [hvi, blockUpdate_apply_self]
      · have hnot : k ∉ cyclic2 r := by simp [cyclic2, i, hki]
        rw [hv_slice.2 k hnot, blockUpdate_apply_ne y hki]
  have hseq : IsBSUMOverlapSeq box2X cyclic2 ce1_uOverlap (fun _ => (0 : Box2Space)) := by
    refine ⟨box2_zero_mem, fun r => ⟨⟨box2_zero_mem, fun _ _ => rfl⟩, fun w _ => ?_⟩⟩
    rw [ce1_uOverlap_formula, ce1_uOverlap_formula]
    have hz : ∀ k : Fin 2, (0 : Box2Space) k 0 = 0 := fun _ => rfl
    simp [hz]
    nlinarith [sq_nonneg (w 0 0), sq_nonneg (w 1 0)]
  have hres := hclaim 2 cyclic2 box2X ce1_f ce1_uOverlap (fun _ => 0)
    box2X_closed box2X_convex cyclic2_oec hB hqc huniq hseq 0
    ⟨id, strictMono_id, tendsto_const_nhds⟩
  exact ce1_not_coordMin hres.1

-- ============================================================================
-- Part 6: Refutations of Claims 6 & 10 (Theorem 2(b), Corollary 2(b))
-- Genuine printed bug: f(x1,x2) = max(x2 - 2*x1, x1 - 2*x2, -1/2 - 1/8*(x1 + x2))
-- on [-1,1]^2 is convex, has unique stationary point X* = {(1,1)} where f is affine
-- (hence regular at every point in X*), strict-convex u_i gives unique minimizers
-- for ALL blocks, yet BSUM started at (0,0) stays at (0,0) forever with dist = sqrt 2.
-- ============================================================================

private noncomputable def ce2_f (x : Box2Space) : ℝ :=
  max (max (x 1 0 - 2 * x 0 0) (x 0 0 - 2 * x 1 0))
    (-(1 / 2 : ℝ) - (1 / 8 : ℝ) * (x 0 0 + x 1 0))

private noncomputable def ce2_u (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) (y : Box2Space) : ℝ :=
  ce2_f (blockUpdate y i xi) + (xi 0 - y i 0) ^ 2

private noncomputable def ce2_uOverlap (_ : Finset (Fin 2)) (x y : Box2Space) : ℝ :=
  ce2_f x + ((x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2)

private def ce2_onePt : Box2Space :=
  WithLp.toLp 2 (fun _ => WithLp.toLp 2 (fun _ => (1 : ℝ)))

private lemma ce2_f_continuous : Continuous ce2_f := by
  have hc0 : Continuous (fun x : Box2Space => x 0 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 0)
  have hc1 : Continuous (fun x : Box2Space => x 1 0) :=
    (PiLp.continuous_apply 2 _ 0).comp (PiLp.continuous_apply 2 _ 1)
  unfold ce2_f
  exact ((hc1.sub (continuous_const.mul hc0)).max (hc0.sub (continuous_const.mul hc1))).max
    (continuous_const.sub (continuous_const.mul (hc0.add hc1)))

private lemma ce2_f_convex : ConvexOn ℝ (blockSet box2X) ce2_f := by
  refine ⟨convex_blockSet box2X_convex, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have h0 : (a • x + b • y) 0 0 = a * x 0 0 + b * y 0 0 := rfl
  have h1 : (a • x + b • y) 1 0 = a * x 1 0 + b * y 1 0 := rfl
  unfold ce2_f
  rw [h0, h1]
  have hx1 : x 1 0 - 2 * x 0 0 ≤ ce2_f x :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hx2 : x 0 0 - 2 * x 1 0 ≤ ce2_f x :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hx3 : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (x 0 0 + x 1 0) ≤ ce2_f x := le_max_right _ _
  have hy1 : y 1 0 - 2 * y 0 0 ≤ ce2_f y :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hy2 : y 0 0 - 2 * y 1 0 ≤ ce2_f y :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hy3 : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (y 0 0 + y 1 0) ≤ ce2_f y := le_max_right _ _
  unfold ce2_f at hx1 hx2 hx3 hy1 hy2 hy3
  apply max_le
  · apply max_le <;> nlinarith
  · nlinarith

private lemma ce2_onePt_mem : ce2_onePt ∈ blockSet box2X := fun _ => by
  change (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num

private lemma ce2_f_onePt : ce2_f ce2_onePt = -(3 / 4 : ℝ) := by
  have h0 : ce2_onePt 0 0 = 1 := rfl
  have h1 : ce2_onePt 1 0 = 1 := rfl
  unfold ce2_f; rw [h0, h1]; norm_num

private lemma ce2_f_ge_onePt {x : Box2Space} (hx : x ∈ blockSet box2X) :
    ce2_f ce2_onePt ≤ ce2_f x := by
  rw [ce2_f_onePt]
  have hle : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (x 0 0 + x 1 0) ≤ ce2_f x := le_max_right _ _
  linarith [(hx 0).2, (hx 1).2]

private lemma ce2_stationary_iff (z : Box2Space) :
    IsStationaryPt ce2_f (blockSet box2X) z ↔ z = ce2_onePt := by
  constructor
  · intro ⟨hz_mem, hz_stat⟩
    by_contra hne
    have hlt : ce2_f ce2_onePt < ce2_f z := by
      have hnot_both : ¬ (z 0 0 = 1 ∧ z 1 0 = 1) := by
        intro ⟨h0, h1⟩
        apply hne
        ext k j
        fin_cases k <;> fin_cases j
        · exact h0
        · exact h1
      have hsum : z 0 0 + z 1 0 < 2 := by
        have h0le := (hz_mem 0).2
        have h1le := (hz_mem 1).2
        by_contra hge
        push Not at hge
        exact hnot_both ⟨by linarith, by linarith⟩
      have hge3 : -(1 / 2 : ℝ) - (1 / 8 : ℝ) * (z 0 0 + z 1 0) ≤ ce2_f z := le_max_right _ _
      rw [ce2_f_onePt]; linarith
    have hdir_mem : z + (ce2_onePt - z) ∈ blockSet box2X := by
      simpa using ce2_onePt_mem
    have hnonneg := hz_stat (ce2_onePt - z) hdir_mem
    have hupper : dirDeriv ce2_f z (ce2_onePt - z) ≤ ((ce2_f ce2_onePt - ce2_f z : ℝ) : EReal) := by
      unfold dirDeriv
      refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
      intro b hb
      obtain ⟨t, ht_le, ht_mem⟩ := (hb.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
      refine ht_le.trans ?_
      have heq : z + t • (ce2_onePt - z) = (1 - t) • z + t • ce2_onePt := by
        rw [smul_sub, sub_smul, one_smul]; abel
      have hconv := ce2_f_convex.2 hz_mem ce2_onePt_mem
        (by linarith [ht_mem.2] : (0 : ℝ) ≤ 1 - t) (ht_mem.1.le : (0 : ℝ) ≤ t) (by ring)
      simp only [smul_eq_mul] at hconv
      rw [← heq] at hconv
      have hslope : (ce2_f (z + t • (ce2_onePt - z)) - ce2_f z) / t ≤ ce2_f ce2_onePt - ce2_f z := by
        rw [div_le_iff₀ ht_mem.1]; linarith
      exact_mod_cast hslope
    have hneg : ((ce2_f ce2_onePt - ce2_f z : ℝ) : EReal) < 0 := by
      exact_mod_cast sub_neg.mpr hlt
    exact not_lt_of_ge (hnonneg.trans hupper) hneg
  · intro hz
    subst hz
    exact ⟨ce2_onePt_mem, fun d hd =>
      dirDeriv_nonneg_of_min (convex_blockSet box2X_convex) ce2_onePt_mem hd
        (fun w hw => ce2_f_ge_onePt hw)⟩

private lemma ce2_assumpB : SatisfiesAssumpB box2X ce2_f ce2_u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i y _; simp [ce2_u, blockUpdate_self]
  · intro i xi _ y _; dsimp only [ce2_u]; linarith [sq_nonneg (xi 0 - y i 0)]
  · intro i y _ di _
    have hq : Filter.Tendsto
        (fun t : ℝ => (((y i + t • di) 0 - y i 0) ^ 2 - (y i 0 - y i 0) ^ 2) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto (fun t : ℝ => (di 0) ^ 2 * t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul ((di 0) ^ 2))
        rwa [mul_zero] at h
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hcoord : (y i + t • di) 0 = y i 0 + t * di 0 := rfl
      rw [hcoord]
      field_simp [ht.ne']
      ring
    have heq := dirDeriv_add_zero_deriv (g := fun xi => ce2_f (blockUpdate y i xi))
      (q := fun xi => (xi 0 - y i 0) ^ 2) hq
    rw [show (fun xi => ce2_u i xi y) = (fun xi => ce2_f (blockUpdate y i xi) +
        (xi 0 - y i 0) ^ 2) from rfl, heq]
    unfold dirDeriv
    congr 1
    funext t
    dsimp only
    have h1 : blockUpdate y i (y i + t • di) = y + t • blockDir (m := fun _ : Fin 2 => 1) i di := by
      rw [← add_blockDir_eq_blockUpdate, smul_blockDir]
    rw [blockUpdate_self y i, h1]
  · intro i
    have hcont_upd : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
        blockUpdate p.2 i p.1) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      by_cases hki : k = i
      · subst hki
        have : (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
            Function.update (WithLp.ofLp p.2) k p.1 k) = Prod.fst := by
          ext p j; simp
        rw [this]; exact continuous_fst
      · have : (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
            Function.update (WithLp.ofLp p.2) i p.1 k) = fun p => p.2 k := by
          ext p j; simp [hki]
        rw [this]; exact (PiLp.continuous_apply 2 _ k).comp continuous_snd
    have hcont_sq : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space =>
        (p.1 0 - p.2 i 0) ^ 2) := by
      have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.1 0) :=
        (PiLp.continuous_apply 2 _ 0).comp continuous_fst
      have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × Box2Space => p.2 i 0) :=
        (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)
      fun_prop
    exact ((ce2_f_continuous.comp hcont_upd).add hcont_sq).continuousOn

private lemma ce2_unique (i : Fin 2) {y : Box2Space} (hy : y ∈ blockSet box2X) :
    ∃! xi, xi ∈ box2X i ∧ ∀ wi ∈ box2X i, ce2_u i xi y ≤ ce2_u i wi y := by
  have hcont : ContinuousOn (fun xi => ce2_u i xi y) (box2X i) := by
    have h1 := ce2_assumpB.2.2.2 i
    change ContinuousOn (Function.uncurry (ce2_u i) ∘ fun xi => (xi, y)) (box2X i)
    exact h1.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun xi hxi => ⟨hxi, hy⟩)
  obtain ⟨x0, hx0_mem, hx0_min⟩ := (box2X_compact i).exists_isMinOn
    ⟨y i, hy i⟩ hcont
  refine ⟨x0, ⟨hx0_mem, fun wi hwi => hx0_min hwi⟩, fun wi ⟨hwi_mem, hwi_min⟩ => ?_⟩
  by_contra hne
  have hne0 : wi 0 ≠ x0 0 := fun heq => hne (by ext j; fin_cases j; exact heq)
  let mid : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • wi + (1 / 2 : ℝ) • x0
  have hmid_mem : mid ∈ box2X i :=
    box2X_convex i hwi_mem hx0_mem (by norm_num) (by norm_num) (by norm_num)
  have hupd_mid : blockUpdate y i mid =
      (1 / 2 : ℝ) • blockUpdate y i wi + (1 / 2 : ℝ) • blockUpdate y i x0 := by
    ext k j
    by_cases hki : k = i
    · subst hki; simp [mid, blockUpdate]
    · simp only [blockUpdate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Function.update_of_ne hki]
      ring
  have hupd_wi : blockUpdate y i wi ∈ blockSet box2X := fun k => by
    by_cases hki : k = i
    · rw [hki]; change blockUpdate y i wi i ∈ box2X i; rwa [blockUpdate_apply_self]
    · simp [blockUpdate_apply_ne y hki, hy k]
  have hupd_x0 : blockUpdate y i x0 ∈ blockSet box2X := fun k => by
    by_cases hki : k = i
    · rw [hki]; change blockUpdate y i x0 i ∈ box2X i; rwa [blockUpdate_apply_self]
    · simp [blockUpdate_apply_ne y hki, hy k]
  have hf_mid := ce2_f_convex.2 hupd_wi hupd_x0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hf_mid
  rw [← hupd_mid] at hf_mid
  have hsq_mid : (mid 0 - y i 0) ^ 2 < (1 / 2 : ℝ) * (wi 0 - y i 0) ^ 2 +
      (1 / 2 : ℝ) * (x0 0 - y i 0) ^ 2 := by
    have hmc : mid 0 = (1 / 2 : ℝ) * wi 0 + (1 / 2 : ℝ) * x0 0 := rfl
    rw [hmc]
    have hpos : 0 < (wi 0 - x0 0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne0)
    nlinarith
  have hstrict : ce2_u i mid y < (1 / 2 : ℝ) * ce2_u i wi y + (1 / 2 : ℝ) * ce2_u i x0 y := by
    dsimp only [ce2_u]; linarith
  have hle1 : ce2_u i wi y ≤ ce2_u i mid y := hwi_min mid hmid_mem
  have hle2 : ce2_u i x0 y ≤ ce2_u i mid y := hx0_min hmid_mem
  linarith

private lemma ce2_zero_block_min (i : Fin 2) (xi : EuclideanSpace ℝ (Fin 1)) :
    ce2_u i 0 (0 : Box2Space) ≤ ce2_u i xi (0 : Box2Space) := by
  have h0 : ce2_u i 0 (0 : Box2Space) = 0 := by
    have hupd : blockUpdate (0 : Box2Space) i 0 = 0 := blockUpdate_self 0 i
    dsimp only [ce2_u]
    rw [hupd]
    have hz : ∀ k : Fin 2, (0 : Box2Space) k 0 = 0 := fun _ => rfl
    unfold ce2_f; simp [hz]
  rw [h0]
  have hf_nn : 0 ≤ ce2_f (blockUpdate (0 : Box2Space) i xi) := by
    fin_cases i <;> dsimp
    · have h1 : (blockUpdate (0 : Box2Space) 0 xi) 0 0 = xi 0 := rfl
      have h2 : (blockUpdate (0 : Box2Space) 0 xi) 1 0 = 0 := rfl
      unfold ce2_f; rw [h1, h2]
      by_cases h : 0 ≤ xi 0
      · exact le_trans (by linarith : (0 : ℝ) ≤ xi 0 - 2 * 0)
          ((le_max_right _ _).trans (le_max_left _ _))
      · exact le_trans (by linarith : (0 : ℝ) ≤ 0 - 2 * xi 0)
          ((le_max_left _ _).trans (le_max_left _ _))
    · have h1 : (blockUpdate (0 : Box2Space) 1 xi) 0 0 = 0 := rfl
      have h2 : (blockUpdate (0 : Box2Space) 1 xi) 1 0 = xi 0 := rfl
      unfold ce2_f; rw [h1, h2]
      by_cases h : 0 ≤ xi 0
      · exact le_trans (by linarith : (0 : ℝ) ≤ xi 0 - 2 * 0)
          ((le_max_left _ _).trans (le_max_left _ _))
      · exact le_trans (by linarith : (0 : ℝ) ≤ 0 - 2 * xi 0)
          ((le_max_right _ _).trans (le_max_left _ _))
  dsimp only [ce2_u]
  linarith [sq_nonneg (xi 0 - (0 : Box2Space) i 0)]

private lemma ce2_infDist_pos :
    0 < Metric.infDist (0 : Box2Space) {z | IsStationaryPt ce2_f (blockSet box2X) z} := by
  have hset : {z | IsStationaryPt ce2_f (blockSet box2X) z} = {ce2_onePt} := by
    ext z; exact ce2_stationary_iff z
  rw [hset, Metric.infDist_singleton]
  have hne : (0 : Box2Space) ≠ ce2_onePt := by
    intro h
    have h0 : (0 : Box2Space) 0 0 = ce2_onePt 0 0 :=
      congrFun (congrArg WithLp.ofLp (congrFun (congrArg WithLp.ofLp h) 0)) 0
    have hl : (0 : Box2Space) 0 0 = 0 := rfl
    have hr : ce2_onePt 0 0 = 1 := rfl
    linarith
  exact dist_pos.mpr hne

theorem refute_claim_6 : ¬ claim_6 := by
  intro hclaim
  have hBSUM : IsBSUMSeq (by norm_num : 0 < 2) box2X ce2_u (fun _ => (0 : Box2Space)) := by
    refine ⟨box2_zero_mem, fun r => ?_⟩
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    exact ⟨box2_zero_mem i, fun xi _ => ce2_zero_block_min i xi, fun _ _ => rfl⟩
  have hcomp : IsCompact {w ∈ blockSet box2X | ce2_f w ≤ ce2_f (0 : Box2Space)} :=
    box2Set_compact.of_isClosed_subset
      ((isClosed_blockSet box2X_closed).inter (isClosed_le ce2_f_continuous continuous_const))
      (fun _ hw => hw.1)
  have huniq : ∃ S : Finset (Fin 2), 2 - 1 ≤ S.card ∧
      ∀ i ∈ S, ∀ y ∈ blockSet box2X, ∃! xi, xi ∈ box2X i ∧ ∀ wi ∈ box2X i, ce2_u i xi y ≤ ce2_u i wi y :=
    ⟨Finset.univ, by decide, fun i _ y hy => ce2_unique i hy⟩
  have hreg : ∀ z, IsStationaryPt ce2_f (blockSet box2X) z → IsRegularAt ce2_f box2X z :=
    fun z hz => ⟨hz.1, fun d hd _ => hz.2 d hd⟩
  have htend := hclaim (by norm_num : 0 < 2) box2X ce2_f ce2_u (fun _ => 0)
    box2X_closed box2X_convex ce2_assumpB hBSUM hcomp huniq hreg
  have heq : Metric.infDist (0 : Box2Space) {z | IsStationaryPt ce2_f (blockSet box2X) z} = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend
  linarith [ce2_infDist_pos]

theorem refute_claim_10 : ¬ claim_10 := by
  intro hclaim
  have hB : SatisfiesAssumpBOverlap box2X ce2_f ce2_uOverlap := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S y _; simp [ce2_uOverlap]
    · intro S y _ x _; dsimp only [ce2_uOverlap]; nlinarith [sq_nonneg (x 0 0 - y 0 0), sq_nonneg (x 1 0 - y 1 0)]
    · intro S y _ d _
      have hq : Filter.Tendsto
          (fun t : ℝ => ((((y + t • d) 0 0 - y 0 0) ^ 2 + ((y + t • d) 1 0 - y 1 0) ^ 2) -
            ((y 0 0 - y 0 0) ^ 2 + (y 1 0 - y 1 0) ^ 2)) / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h0 : Filter.Tendsto (fun t : ℝ => ((d 0 0) ^ 2 + (d 1 0) ^ 2) * t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
            ((Filter.tendsto_id (x := nhds (0 : ℝ))).const_mul ((d 0 0) ^ 2 + (d 1 0) ^ 2))
          rwa [mul_zero] at h
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        have h0c : (y + t • d) 0 0 = y 0 0 + t * d 0 0 := rfl
        have h1c : (y + t • d) 1 0 = y 1 0 + t * d 1 0 := rfl
        rw [h0c, h1c]
        field_simp [ht.ne']
        ring
      exact dirDeriv_add_zero_deriv (g := ce2_f)
        (q := fun x => (x 0 0 - y 0 0) ^ 2 + (x 1 0 - y 1 0) ^ 2) hq
    · intro S
      have hcont_sq : Continuous (fun p : Box2Space × Box2Space =>
          (p.1 0 0 - p.2 0 0) ^ 2 + (p.1 1 0 - p.2 1 0) ^ 2) := by
        have ha0 : Continuous (fun p : Box2Space × Box2Space => p.1 0 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)
        have ha1 : Continuous (fun p : Box2Space × Box2Space => p.1 1 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_fst)
        have hb0 : Continuous (fun p : Box2Space × Box2Space => p.2 0 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
        have hb1 : Continuous (fun p : Box2Space × Box2Space => p.2 1 0) :=
          (PiLp.continuous_apply 2 _ 0).comp ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
        fun_prop
      exact ((ce2_f_continuous.comp continuous_fst).add hcont_sq).continuousOn
  have hval_eq : ∀ r (y v : Box2Space), v ∈ blockSlice box2X y (cyclic2 r) →
      ce2_uOverlap (cyclic2 r) v y = ce2_u ⟨r % 2, Nat.mod_lt r (by norm_num)⟩ (v ⟨r % 2, Nat.mod_lt r (by norm_num)⟩) y := by
    intro r y v hv
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    have hsame : v = blockUpdate y i (v i) := by
      ext k j
      by_cases hki : k = i
      · subst hki; simp [blockUpdate]
      · have hnot : k ∉ cyclic2 r := by simp [cyclic2, i, hki]
        simp [blockUpdate, hki, hv.2 k hnot]
    have hquad : (v 0 0 - y 0 0) ^ 2 + (v 1 0 - y 1 0) ^ 2 = (v i 0 - y i 0) ^ 2 := by
      have hcases : i = 0 ∨ i = 1 := by
        rcases i with ⟨val, hlt⟩
        interval_cases val
        · left; rfl
        · right; rfl
      rcases hcases with hi | hi
      · have h1 : v 1 = y 1 := hv.2 1 (by
          simp only [cyclic2, Finset.mem_singleton]
          change (1 : Fin 2) ≠ i
          rw [hi]; decide)
        rw [hi, h1]; ring
      · have h0 : v 0 = y 0 := hv.2 0 (by
          simp only [cyclic2, Finset.mem_singleton]
          change (0 : Fin 2) ≠ i
          rw [hi]; decide)
        rw [hi, h0]; ring
    dsimp only [ce2_uOverlap, ce2_u]
    rw [← hsame, hquad]
  have hseq : IsBSUMOverlapSeq box2X cyclic2 ce2_uOverlap (fun _ => (0 : Box2Space)) := by
    refine ⟨box2_zero_mem, fun r => ⟨⟨box2_zero_mem, fun _ _ => rfl⟩, fun w hw => ?_⟩⟩
    rw [hval_eq r 0 0 ⟨box2_zero_mem, fun _ _ => rfl⟩, hval_eq r 0 w hw]
    exact ce2_zero_block_min ⟨r % 2, Nat.mod_lt r (by norm_num)⟩ (w ⟨r % 2, Nat.mod_lt r (by norm_num)⟩)
  have hcomp : IsCompact {w ∈ blockSet box2X | ce2_f w ≤ ce2_f (0 : Box2Space)} :=
    box2Set_compact.of_isClosed_subset
      ((isClosed_blockSet box2X_closed).inter (isClosed_le ce2_f_continuous continuous_const))
      (fun _ hw => hw.1)
  have huniq : ∀ r, ∀ y ∈ blockSet box2X,
      ∃! w, w ∈ blockSlice box2X y (cyclic2 r) ∧
        ∀ v ∈ blockSlice box2X y (cyclic2 r), ce2_uOverlap (cyclic2 r) w y ≤ ce2_uOverlap (cyclic2 r) v y := by
    intro r y hy
    let i : Fin 2 := ⟨r % 2, Nat.mod_lt r (by norm_num)⟩
    obtain ⟨xi0, ⟨hxi0_mem, hxi0_min⟩, hxi0_uniq⟩ := ce2_unique i hy
    let w0 : Box2Space := blockUpdate y i xi0
    have hw0_slice : w0 ∈ blockSlice box2X y (cyclic2 r) := by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · by_cases hki : k = i
        · rw [hki]; change blockUpdate y i xi0 i ∈ box2X i; rwa [blockUpdate_apply_self]
        · simp [w0, blockUpdate_apply_ne y hki, hy k]
      · have hne : k ≠ i := fun h => hk (by simp [cyclic2, i, h])
        exact blockUpdate_apply_ne y hne xi0
    refine ⟨w0, ⟨hw0_slice, fun v hv => ?_⟩, fun v ⟨hv_slice, hv_min⟩ => ?_⟩
    · rw [hval_eq r y w0 hw0_slice, hval_eq r y v hv]
      have : w0 i = xi0 := blockUpdate_apply_self y i xi0
      rw [this]; exact hxi0_min (v i) (hv.1 i)
    · have hvi : v i = xi0 := hxi0_uniq (v i) ⟨hv_slice.1 i, fun wi hwi => by
        let wv : Box2Space := blockUpdate y i wi
        have hwv_slice : wv ∈ blockSlice box2X y (cyclic2 r) := by
          refine ⟨fun k => ?_, fun k hk => ?_⟩
          · by_cases hki : k = i
            · rw [hki]; change blockUpdate y i wi i ∈ box2X i; rwa [blockUpdate_apply_self]
            · simp [wv, blockUpdate_apply_ne y hki, hy k]
          · have hne : k ≠ i := fun h => hk (by simp [cyclic2, i, h])
            exact blockUpdate_apply_ne y hne wi
        have hle := hv_min wv hwv_slice
        rw [hval_eq r y v hv_slice, hval_eq r y wv hwv_slice, blockUpdate_apply_self] at hle
        exact hle⟩
      ext k j
      by_cases hki : k = i
      · subst hki; rw [hvi, blockUpdate_apply_self]
      · have hnot : k ∉ cyclic2 r := by simp [cyclic2, i, hki]
        rw [hv_slice.2 k hnot, blockUpdate_apply_ne y hki]
  have hreg : ∀ z, IsStationaryPt ce2_f (blockSet box2X) z → IsRegularAt ce2_f box2X z :=
    fun z hz => ⟨hz.1, fun d hd _ => hz.2 d hd⟩
  have htend := hclaim 2 cyclic2 box2X ce2_f ce2_uOverlap (fun _ => 0)
    box2X_closed box2X_convex cyclic2_oec hB hseq hcomp huniq hreg
  have heq : Metric.infDist (0 : Box2Space) {z | IsStationaryPt ce2_f (blockSet box2X) z} = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend
  linarith [ce2_infDist_pos]

-- ============================================================================
-- Part 7: Proofs of Claims 11 & 8 (Corollary 3 & Theorem 4 — BSCA)
-- ============================================================================

private lemma strictConvex_gt_add_dirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} (hg : StrictConvexOn ℝ D g)
    {x d : E} (hx : x ∈ D) (hxd : x + d ∈ D) (hd : d ≠ 0) {L : ℝ}
    (hL : dirDeriv g x d = (L : EReal)) :
    g x + L < g (x + d) := by
  have hne : x ≠ x + d := fun h => hd (by simpa using h.symm)
  have hmid : g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + d)) <
      (1 / 2 : ℝ) * g x + (1 / 2 : ℝ) * g (x + d) := by
    have h := hg.2 hx hxd hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa only [smul_eq_mul] using h
  have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + d) = x + (1 / 2 : ℝ) • d := by
    rw [smul_add, ← add_assoc, ← add_smul]; norm_num
  rw [hmid_eq] at hmid
  have hmid_mem : x + (1 / 2 : ℝ) • d ∈ D := by
    rw [← hmid_eq]
    exact hg.1 hx hxd (by norm_num) (by norm_num) (by norm_num)
  have hupper : dirDeriv g x d ≤ ((2 * (g (x + (1 / 2 : ℝ) • d) - g x) : ℝ) : EReal) := by
    unfold dirDeriv
    refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨t, ht_le, ht_mem⟩ := (hb.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ht_le.trans ?_
    have heq : x + t • d = (1 - 2 * t) • x + (2 * t) • (x + (1 / 2 : ℝ) • d) := by
      rw [smul_add, smul_smul, sub_smul, one_smul]
      have h2 : (2 * t) * (1 / 2 : ℝ) = t := by ring
      rw [h2]; abel
    have hconv := hg.convexOn.2 hx hmid_mem (by linarith [ht_mem.2] : 0 ≤ 1 - 2 * t)
      (by linarith [ht_mem.1] : 0 ≤ 2 * t) (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← heq] at hconv
    have hslope : (g (x + t • d) - g x) / t ≤ 2 * (g (x + (1 / 2 : ℝ) • d) - g x) := by
      rw [div_le_iff₀ ht_mem.1]; linarith
    exact_mod_cast hslope
  rw [hL] at hupper
  have hL_le : L ≤ 2 * (g (x + (1 / 2 : ℝ) • d) - g x) := EReal.coe_le_coe_iff.mp hupper
  linarith

theorem prove_claim_11 : claim_11 := by
  intro n m T ϑ X f h σ β αinit x hclosed hconv hoec hf h18 hstrict hcont
    hσ0 hσ1 hβ0 hβ1 hα0 hBSCA z ⟨φ, hφ_mono, hφ_lim⟩
  rcases hBSCA with ⟨hx0, hstep⟩
  choose yr jr hyr_slice hyr_min harm hmin_j hupd hx_next using hstep
  have hx_mem : ∀ r, x r ∈ blockSet X := fun r => by
    cases r with
    | zero => exact hx0
    | succ r => exact hx_next r
  have hz_mem : z ∈ blockSet X :=
    (isClosed_blockSet hclosed).mem_of_tendsto hφ_lim
      (Filter.Eventually.of_forall fun j => hx_mem (φ j))
  let dr : ℕ → BlockSpace m := fun r => yr r - x r
  let αr : ℕ → ℝ := fun r => αinit * β ^ jr r
  have hαr_pos : ∀ r, 0 < αr r := fun r => mul_pos hα0 (pow_pos hβ0 _)
  have hαr_le : ∀ r, αr r ≤ αinit := fun r => by
    have hpow : β ^ jr r ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    nlinarith
  have hfd_nonpos : ∀ r, fderiv ℝ f (x r) (dr r) ≤ 0 := by
    intro r
    have hxr_slice : x r ∈ blockSlice X (x r) (ϑ r) := ⟨hx_mem r, fun _ _ => rfl⟩
    have hadd_slice : x r + dr r ∈ blockSlice X (x r) (ϑ r) := by
      simpa [dr] using hyr_slice r
    have hdd : dirDeriv (fun w => h (ϑ r) w (x r)) (x r) (dr r) =
        (fderiv ℝ f (x r) (dr r) : EReal) := by
      rw [h18 (ϑ r) (x r) (hx_mem r) (dr r) hadd_slice]
      exact dirDeriv_of_hasFDerivAt (hf.differentiable (by simp) (x r)).hasFDerivAt (dr r)
    have hle0 : dirDeriv (fun w => h (ϑ r) w (x r)) (x r) (dr r) ≤ 0 := by
      unfold dirDeriv
      refine Filter.liminf_le_of_le (by isBoundedDefault) ?_
      intro b hb
      obtain ⟨t, ht_le, ht_mem⟩ := (hb.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
      refine ht_le.trans ?_
      have heq : x r + t • dr r = (1 - t) • x r + t • yr r := by
        dsimp only [dr]; rw [smul_sub, sub_smul, one_smul]; abel
      have hconv_h := (hstrict (ϑ r) (x r) (hx_mem r)).convexOn.2 hxr_slice (hyr_slice r)
        (by linarith [ht_mem.2] : (0 : ℝ) ≤ 1 - t) (ht_mem.1.le : (0 : ℝ) ≤ t) (by ring)
      simp only [smul_eq_mul] at hconv_h
      rw [← heq] at hconv_h
      have hmin_x := hyr_min r (x r) hxr_slice
      have hslope : (h (ϑ r) (x r + t • dr r) (x r) - h (ϑ r) (x r) (x r)) / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht_mem.1.le
      exact_mod_cast hslope
    rw [hdd] at hle0
    exact EReal.coe_le_coe_iff.mp hle0
  have hanti : Antitone (fun r => f (x r)) := antitone_nat_of_succ_le fun r => by
    have ha := harm r
    rw [← hupd r] at ha
    have hprod_nonneg : 0 ≤ -σ * αr r * fderiv ℝ f (x r) (dr r) := by
      have h1 : 0 ≤ -fderiv ℝ f (x r) (dr r) := neg_nonneg.mpr (hfd_nonpos r)
      have h2 : 0 ≤ σ * αr r := mul_nonneg hσ0.le (hαr_pos r).le
      nlinarith
    linarith
  have hf_lim : Filter.Tendsto (fun r => f (x r)) Filter.atTop (nhds (f z)) :=
    antitone_tendsto_of_subseq hanti hφ_mono (hf.continuous.continuousAt.tendsto.comp hφ_lim)
  have hαfd_zero : Filter.Tendsto (fun r => αr r * fderiv ℝ f (x r) (dr r))
      Filter.atTop (nhds 0) := by
    have hdiff_zero : Filter.Tendsto (fun r => f (x r) - f (x (r + 1))) Filter.atTop (nhds 0) := by
      simpa using hf_lim.sub (hf_lim.comp (Filter.tendsto_add_atTop_nat 1))
    have hneg_zero : Filter.Tendsto (fun r => -σ * αr r * fderiv ℝ f (x r) (dr r))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_zero
        (fun r => by
          have h1 : 0 ≤ -fderiv ℝ f (x r) (dr r) := neg_nonneg.mpr (hfd_nonpos r)
          have h2 : 0 ≤ σ * αr r := mul_nonneg hσ0.le (hαr_pos r).le
          nlinarith)
        (fun r => by
          have ha := harm r
          rw [← hupd r] at ha
          linarith)
    have hdiv := hneg_zero.const_mul (-σ⁻¹)
    simp only [mul_zero] at hdiv
    refine hdiv.congr fun r => ?_
    field_simp [hσ0.ne']
  have hstep_lim : ∀ (S0 : Finset (Fin n)) (ψ : ℕ → ℕ),
      StrictMono ψ →
      Filter.Tendsto (fun j => x (ψ j)) Filter.atTop (nhds z) →
      (∀ j, ϑ (ψ j) = S0) →
      Filter.Tendsto (fun j => x (ψ j + 1)) Filter.atTop (nhds z) ∧
      (∀ v : BlockSpace m, z + v ∈ blockSlice X z S0 → 0 ≤ fderiv ℝ f z v) := by
    intro S0 ψ hψ_mono hψ_lim hψ_S0
    have hdr_zero : Filter.Tendsto (fun j => dr (ψ j)) Filter.atTop (nhds 0) := by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot
      push Not at hnot
      rcases hnot with ⟨δ, hδ_pos, hfreq⟩
      have hex : ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧ δ ≤ ‖dr (ψ j)‖ := by
        intro k
        obtain ⟨j, hj, hdist⟩ := hfreq k
        exact ⟨j, hj, by simpa [dist_zero_right] using hdist⟩
      choose g hg_ge hg_norm using hex
      let τ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev => g (prev + 1))
      have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k =>
        Nat.lt_of_succ_le (hg_ge (τ k + 1))
      have hτ_norm : ∀ k, δ ≤ ‖dr (ψ (τ k))‖ := fun k => by
        cases k with
        | zero => exact hg_norm 0
        | succ k => exact hg_norm (τ k + 1)
      let p : ℕ → BlockSpace m := fun k => (‖dr (ψ (τ k))‖)⁻¹ • dr (ψ (τ k))
      have hp_norm : ∀ k, ‖p k‖ = 1 := fun k => by
        have hpos : 0 < ‖dr (ψ (τ k))‖ := lt_of_lt_of_le hδ_pos (hτ_norm k)
        simp [p, norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have hsphere : IsCompact (Metric.sphere (0 : BlockSpace m) 1) := isCompact_sphere 0 1
      obtain ⟨pbar, hpbar_mem, κ, hκ_mono, hκ_lim⟩ :=
        hsphere.tendsto_subseq (fun k => by simpa [Metric.mem_sphere, dist_zero_right] using hp_norm k)
      have hpbar_norm : ‖pbar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hpbar_mem
      have hpbar_ne : pbar ≠ 0 := fun h0 => by rw [h0, norm_zero] at hpbar_norm; norm_num at hpbar_norm
      let r : ℕ → ℕ := fun l => ψ (τ (κ l))
      have hr_mono : StrictMono r := hψ_mono.comp (hτ_mono.comp hκ_mono)
      have hr_lim : Filter.Tendsto (fun l => x (r l)) Filter.atTop (nhds z) :=
        hψ_lim.comp (hτ_mono.comp hκ_mono).tendsto_atTop
      have hr_norm : ∀ l, δ ≤ ‖dr (r l)‖ := fun l => hτ_norm (κ l)
      have hr_S0 : ∀ l, ϑ (r l) = S0 := fun l => hψ_S0 (τ (κ l))
      have hpt_slice : ∀ l, x (r l) + δ • p (κ l) ∈ blockSlice X (x (r l)) S0 := by
        intro l
        have hpos : 0 < ‖dr (r l)‖ := lt_of_lt_of_le hδ_pos (hr_norm l)
        set t := δ / ‖dr (r l)‖
        have ht0 : 0 ≤ t := div_nonneg hδ_pos.le hpos.le
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr (hr_norm l)
        have heq : x (r l) + δ • p (κ l) = (1 - t) • x (r l) + t • yr (r l) := by
          have hsm : δ • p (κ l) = t • dr (r l) := by
            simp only [p, t, r, smul_smul, div_eq_mul_inv]
          rw [hsm]; dsimp only [dr]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        have hxr_sl : x (r l) ∈ blockSlice X (x (r l)) S0 := ⟨hx_mem (r l), fun _ _ => rfl⟩
        have hyr_sl : yr (r l) ∈ blockSlice X (x (r l)) S0 := by
          rw [← hr_S0 l]; exact hyr_slice (r l)
        exact convex_blockSlice hconv (x (r l)) S0 hxr_sl hyr_sl (by linarith) ht0 (by ring)
      have hpt_lim : Filter.Tendsto (fun l => x (r l) + δ • p (κ l)) Filter.atTop
          (nhds (z + δ • pbar)) :=
        hr_lim.add (hκ_lim.const_smul δ)
      have hzd_slice : z + δ • pbar ∈ blockSlice X z S0 := by
        refine ⟨(isClosed_blockSet hclosed).mem_of_tendsto hpt_lim
          (Filter.Eventually.of_forall fun l => (hpt_slice l).1), fun k hk => ?_⟩
        have h1 : Filter.Tendsto (fun l => (x (r l) + δ • p (κ l)) k) Filter.atTop
            (nhds ((z + δ • pbar) k)) :=
          (PiLp.continuous_apply 2 _ k).continuousAt.tendsto.comp hpt_lim
        have h2 : Filter.Tendsto (fun l => (x (r l)) k) Filter.atTop (nhds (z k)) :=
          (PiLp.continuous_apply 2 _ k).continuousAt.tendsto.comp hr_lim
        have heq : (fun l => (x (r l) + δ • p (κ l)) k) = fun l => (x (r l)) k := by
          funext l; exact (hpt_slice l).2 k hk
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      have hh_le : h S0 (z + δ • pbar) z ≤ h S0 z z := by
        have hstep_le : ∀ l, h S0 (x (r l) + δ • p (κ l)) (x (r l)) ≤ h S0 (x (r l)) (x (r l)) := by
          intro l
          have hpos : 0 < ‖dr (r l)‖ := lt_of_lt_of_le hδ_pos (hr_norm l)
          set t := δ / ‖dr (r l)‖
          have ht0 : 0 ≤ t := div_nonneg hδ_pos.le hpos.le
          have ht1 : t ≤ 1 := (div_le_one hpos).mpr (hr_norm l)
          have heq : x (r l) + δ • p (κ l) = (1 - t) • x (r l) + t • yr (r l) := by
            have hsm : δ • p (κ l) = t • dr (r l) := by
              simp only [p, t, r, smul_smul, div_eq_mul_inv]
            rw [hsm]; dsimp only [dr]; rw [smul_sub, sub_smul, one_smul]; abel
          rw [heq]
          have hxr_sl : x (r l) ∈ blockSlice X (x (r l)) S0 := ⟨hx_mem (r l), fun _ _ => rfl⟩
          have hyr_sl : yr (r l) ∈ blockSlice X (x (r l)) S0 := by
            rw [← hr_S0 l]; exact hyr_slice (r l)
          have hcv := (hstrict S0 (x (r l)) (hx_mem (r l))).convexOn.2 hxr_sl hyr_sl
            (by linarith : (0 : ℝ) ≤ 1 - t) (ht0 : (0 : ℝ) ≤ t) (by ring)
          simp only [smul_eq_mul] at hcv
          have hmn : h S0 (yr (r l)) (x (r l)) ≤ h S0 (x (r l)) (x (r l)) := by
            rw [← hr_S0 l]
            exact hyr_min (r l) (x (r l)) ⟨hx_mem (r l), fun _ _ => rfl⟩
          nlinarith
        have hlhs : Filter.Tendsto (fun l => h S0 (x (r l) + δ • p (κ l)) (x (r l))) Filter.atTop
            (nhds (h S0 (z + δ • pbar) z)) := by
          have hp : Filter.Tendsto (fun l => (x (r l) + δ • p (κ l), x (r l))) Filter.atTop
              (nhdsWithin (z + δ • pbar, z) (blockSet X ×ˢ blockSet X)) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨hpt_lim.prodMk_nhds hr_lim,
              Filter.Eventually.of_forall fun l => ⟨(hpt_slice l).1, hx_mem (r l)⟩⟩
          exact (hcont S0 (z + δ • pbar, z) ⟨hzd_slice.1, hz_mem⟩).tendsto.comp hp
        have hrhs : Filter.Tendsto (fun l => h S0 (x (r l)) (x (r l))) Filter.atTop
            (nhds (h S0 z z)) := by
          have hp : Filter.Tendsto (fun l => (x (r l), x (r l))) Filter.atTop
              (nhdsWithin (z, z) (blockSet X ×ˢ blockSet X)) := by
            rw [tendsto_nhdsWithin_iff]
            exact ⟨hr_lim.prodMk_nhds hr_lim,
              Filter.Eventually.of_forall fun l => ⟨hx_mem (r l), hx_mem (r l)⟩⟩
          exact (hcont S0 (z, z) ⟨hz_mem, hz_mem⟩).tendsto.comp hp
        exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hstep_le)
      have hfd_nonneg : 0 ≤ fderiv ℝ f z pbar := by
        by_contra hneg
        push Not at hneg
        have hfd_lim : Filter.Tendsto (fun l => fderiv ℝ f (x (r l)) (p (κ l)))
            Filter.atTop (nhds (fderiv ℝ f z pbar)) := by
          have hA : Filter.Tendsto (fun l => fderiv ℝ f (x (r l))) Filter.atTop (nhds (fderiv ℝ f z)) :=
            ((hf.continuous_fderiv (by simp)).continuousAt (x := z)).tendsto.comp hr_lim
          exact (isBoundedBilinearMap_apply.continuous.continuousAt (x := (fderiv ℝ f z, pbar))).tendsto.comp
            (hA.prodMk_nhds hκ_lim)
        have hfd_ev : ∀ᶠ l in Filter.atTop,
            fderiv ℝ f (x (r l)) (p (κ l)) < (1 / 2 : ℝ) * fderiv ℝ f z pbar :=
          hfd_lim.eventually (Iio_mem_nhds (by linarith))
        have hαd_zero : Filter.Tendsto (fun l => αr (r l) * ‖dr (r l)‖) Filter.atTop (nhds 0) := by
          have hprod_z : Filter.Tendsto
              (fun l => (αr (r l) * ‖dr (r l)‖) * fderiv ℝ f (x (r l)) (p (κ l)))
              Filter.atTop (nhds 0) := by
            have hsub := hαfd_zero.comp hr_mono.tendsto_atTop
            refine hsub.congr fun l => ?_
            have hpos : 0 < ‖dr (r l)‖ := lt_of_lt_of_le hδ_pos (hr_norm l)
            have hsm : ‖dr (r l)‖ • p (κ l) = dr (r l) := by
              simp only [p, r, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
            calc αr (r l) * fderiv ℝ f (x (r l)) (dr (r l))
                = αr (r l) * fderiv ℝ f (x (r l)) (‖dr (r l)‖ • p (κ l)) := by rw [hsm]
              _ = (αr (r l) * ‖dr (r l)‖) * fderiv ℝ f (x (r l)) (p (κ l)) := by
                  rw [map_smul, smul_eq_mul]; ring
          have hdiv := hprod_z.div hfd_lim hneg.ne
          simp only [zero_div] at hdiv
          refine hdiv.congr' ?_
          filter_upwards [hfd_ev] with l hl
          have hne : fderiv ℝ f (x (r l)) (p (κ l)) ≠ 0 := by linarith
          exact mul_div_cancel_right₀ _ hne
        have hα_zero : Filter.Tendsto (fun l => αr (r l)) Filter.atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using hαd_zero.div_const δ) (fun l => (hαr_pos (r l)).le) (fun l => ?_)
          rw [le_div_iff₀ hδ_pos]
          exact mul_le_mul_of_nonneg_left (hr_norm l) (hαr_pos (r l)).le
        have hα_lt_ev : ∀ᶠ l in Filter.atTop, αr (r l) < αinit :=
          hα_zero.eventually (Iio_mem_nhds hα0)
        have hs_zero : Filter.Tendsto (fun l => αr (r l) * ‖dr (r l)‖ / β) Filter.atTop (nhds 0) := by
          simpa using hαd_zero.div_const β
        have hmvt : ∀ᶠ l in Filter.atTop, ∃ ξ : ℝ,
            0 < ξ ∧ ξ < αr (r l) * ‖dr (r l)‖ / β ∧
            σ * fderiv ℝ f (x (r l)) (p (κ l)) <
              fderiv ℝ f (x (r l) + ξ • p (κ l)) (p (κ l)) := by
          filter_upwards [hα_lt_ev] with l hαlt
          have hj_pos : 0 < jr (r l) := by
            by_contra h0
            have hj0 : jr (r l) = 0 := Nat.eq_zero_of_not_pos h0
            have : αr (r l) = αinit := by simp [αr, hj0]
            linarith
          have hlt_j : jr (r l) - 1 < jr (r l) := Nat.sub_lt hj_pos Nat.one_pos
          have hrej := hmin_j (r l) (jr (r l) - 1) hlt_j
          have hβ_eq : αinit * β ^ (jr (r l) - 1) = αr (r l) / β := by
            dsimp only [αr]
            have hpow : β ^ jr (r l) = β ^ (jr (r l) - 1) * β := by
              rw [← pow_succ, Nat.sub_add_cancel hj_pos]
            rw [hpow]
            field_simp [hβ0.ne']
          rw [hβ_eq] at hrej
          have hpos_d : 0 < ‖dr (r l)‖ := lt_of_lt_of_le hδ_pos (hr_norm l)
          set s := αr (r l) * ‖dr (r l)‖ / β
          have hs_pos : 0 < s := div_pos (mul_pos (hαr_pos (r l)) hpos_d) hβ0
          have hsm_d : (αr (r l) / β) • dr (r l) = s • p (κ l) := by
            change (αr (r l) / β) • dr (r l) = s • (‖dr (r l)‖⁻¹ • dr (r l))
            rw [smul_smul]
            dsimp only [s]
            congr 1; field_simp [hpos_d.ne', hβ0.ne']
          have hfd_d : (αr (r l) / β) * fderiv ℝ f (x (r l)) (dr (r l)) =
              s * fderiv ℝ f (x (r l)) (p (κ l)) := by
            have hsm1 : ‖dr (r l)‖ • p (κ l) = dr (r l) := by
              simp only [p, r, smul_smul, mul_inv_cancel₀ hpos_d.ne', one_smul]
            rw [← hsm1, map_smul, smul_eq_mul]
            dsimp only [s]; ring
          rw [hsm_d, mul_assoc, hfd_d] at hrej
          let γ : ℝ → ℝ := fun t => f (x (r l) + t • p (κ l))
          have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (fderiv ℝ f (x (r l) + t • p (κ l)) (p (κ l))) t := by
            intro t
            have hline : HasDerivAt (fun u : ℝ => x (r l) + u • p (κ l)) (p (κ l)) t := by
              have h1 := ((hasDerivAt_id t).smul_const (p (κ l))).const_add (x (r l))
              rwa [one_smul] at h1
            exact (hf.differentiable (by simp) (x (r l) + t • p (κ l))).hasFDerivAt.comp_hasDerivAt t hline
          obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope γ
            (fun t => fderiv ℝ f (x (r l) + t • p (κ l)) (p (κ l))) hs_pos
            (fun t _ => (hγ_deriv t).continuousAt.continuousWithinAt)
            (fun t _ => hγ_deriv t)
          refine ⟨ξ, hξ_mem.1, hξ_mem.2, ?_⟩
          have hγ0 : γ 0 = f (x (r l)) := by simp [γ]
          have hγs : γ s = f (x (r l) + s • p (κ l)) := rfl
          rw [hγs, hγ0, sub_zero] at hξ_eq
          have hgt : σ * fderiv ℝ f (x (r l)) (p (κ l)) <
              (f (x (r l) + s • p (κ l)) - f (x (r l))) / s := by
            rw [lt_div_iff₀ hs_pos]; linarith
          rwa [hξ_eq]
        rcases Filter.eventually_atTop.mp hmvt with ⟨L0, hL0⟩
        let ξseq : ℕ → ℝ := fun l => if h : L0 ≤ l then (hL0 l h).choose else 0
        have hξ_pos : ∀ l, L0 ≤ l → 0 < ξseq l := fun l hl => by
          simp only [ξseq, dif_pos hl]; exact (hL0 l hl).choose_spec.1
        have hξ_lt : ∀ l, L0 ≤ l → ξseq l < αr (r l) * ‖dr (r l)‖ / β := fun l hl => by
          simp only [ξseq, dif_pos hl]; exact (hL0 l hl).choose_spec.2.1
        have hξ_ineq : ∀ l, L0 ≤ l →
            σ * fderiv ℝ f (x (r l)) (p (κ l)) <
              fderiv ℝ f (x (r l) + ξseq l • p (κ l)) (p (κ l)) := fun l hl => by
          simp only [ξseq, dif_pos hl]; exact (hL0 l hl).choose_spec.2.2
        have hξ_zero : Filter.Tendsto ξseq Filter.atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs_zero ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop L0] with l hl
            exact (hξ_pos l hl).le
          · filter_upwards [Filter.eventually_ge_atTop L0] with l hl
            exact (hξ_lt l hl).le
        have hpt_z : Filter.Tendsto (fun l => x (r l) + ξseq l • p (κ l)) Filter.atTop (nhds z) := by
          have h := hr_lim.add (hξ_zero.smul hκ_lim)
          rwa [zero_smul, add_zero] at h
        have hrhs_lim : Filter.Tendsto
            (fun l => fderiv ℝ f (x (r l) + ξseq l • p (κ l)) (p (κ l)))
            Filter.atTop (nhds (fderiv ℝ f z pbar)) := by
          have hA : Filter.Tendsto (fun l => fderiv ℝ f (x (r l) + ξseq l • p (κ l)))
              Filter.atTop (nhds (fderiv ℝ f z)) :=
            ((hf.continuous_fderiv (by simp)).continuousAt (x := z)).tendsto.comp hpt_z
          exact (isBoundedBilinearMap_apply.continuous.continuousAt (x := (fderiv ℝ f z, pbar))).tendsto.comp
            (hA.prodMk_nhds hκ_lim)
        have hlhs_lim : Filter.Tendsto (fun l => σ * fderiv ℝ f (x (r l)) (p (κ l)))
            Filter.atTop (nhds (σ * fderiv ℝ f z pbar)) :=
          hfd_lim.const_mul σ
        have hle_lim : σ * fderiv ℝ f z pbar ≤ fderiv ℝ f z pbar :=
          le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
            (by filter_upwards [Filter.eventually_ge_atTop L0] with l hl; exact (hξ_ineq l hl).le)
        nlinarith
      have hdd_eq : dirDeriv (fun w => h S0 w z) z (δ • pbar) =
          ((δ * fderiv ℝ f z pbar : ℝ) : EReal) := by
        rw [h18 S0 z hz_mem (δ • pbar) hzd_slice,
          dirDeriv_of_hasFDerivAt (hf.differentiable (by simp) z).hasFDerivAt (δ • pbar),
          map_smul, smul_eq_mul]
      have hne_d : δ • pbar ≠ 0 := smul_ne_zero hδ_pos.ne' hpbar_ne
      have hstrict_gt := strictConvex_gt_add_dirDeriv (hstrict S0 z hz_mem)
        ⟨hz_mem, fun _ _ => rfl⟩ hzd_slice hne_d hdd_eq
      nlinarith
    have hx_next_lim : Filter.Tendsto (fun j => x (ψ j + 1)) Filter.atTop (nhds z) := by
      have hsm_zero : Filter.Tendsto (fun j => αr (ψ j) • dr (ψ j)) Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hdr_zero).const_mul αinit)
          (fun _ => norm_nonneg _)
          (fun j => by
            rw [norm_smul, Real.norm_of_nonneg (hαr_pos (ψ j)).le]
            exact mul_le_mul_of_nonneg_right (hαr_le (ψ j)) (norm_nonneg _))
      have hsum : Filter.Tendsto (fun j => x (ψ j) + αr (ψ j) • dr (ψ j)) Filter.atTop (nhds z) := by
        simpa using hψ_lim.add hsm_zero
      refine hsum.congr fun j => (hupd (ψ j)).symm
    have hyr_lim : Filter.Tendsto (fun j => yr (ψ j)) Filter.atTop (nhds z) := by
      have hsum : Filter.Tendsto (fun j => x (ψ j) + dr (ψ j)) Filter.atTop (nhds z) := by
        simpa using hψ_lim.add hdr_zero
      refine hsum.congr fun j => by simp [dr]
    have hmin_z : ∀ w ∈ blockSlice X z S0, h S0 z z ≤ h S0 w z := by
      intro w hw
      let wj : ℕ → BlockSpace m := fun j =>
        WithLp.toLp 2 (fun k => if k ∈ S0 then w k else x (ψ j) k)
      have hwj_slice : ∀ j, wj j ∈ blockSlice X (x (ψ j)) S0 := fun j => by
        refine ⟨fun k => ?_, fun k hk => ?_⟩
        · change (if k ∈ S0 then w k else x (ψ j) k) ∈ X k
          split_ifs
          · exact hw.1 k
          · exact hx_mem (ψ j) k
        · change (if k ∈ S0 then w k else x (ψ j) k) = x (ψ j) k
          simp [hk]
      have hwj_lim : Filter.Tendsto wj Filter.atTop (nhds w) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hxz : Filter.Tendsto (fun j => ‖x (ψ j) - z‖) Filter.atTop (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hxz
          (fun _ => norm_nonneg _) (fun j => ?_)
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
        by_cases hk : k ∈ S0
        · have h0 : (wj j - w) k = 0 := by
            change (if k ∈ S0 then w k else x (ψ j) k) - w k = 0
            simp [hk]
          rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
          exact sq_nonneg _
        · have heq : (wj j - w) k = (x (ψ j) - z) k := by
            change (if k ∈ S0 then w k else x (ψ j) k) - w k = x (ψ j) k - z k
            simp [hk, hw.2 k hk]
          rw [heq]
      have hlhs : Filter.Tendsto (fun j => h S0 (yr (ψ j)) (x (ψ j))) Filter.atTop (nhds (h S0 z z)) := by
        have hp : Filter.Tendsto (fun j => (yr (ψ j), x (ψ j))) Filter.atTop
            (nhdsWithin (z, z) (blockSet X ×ˢ blockSet X)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hyr_lim.prodMk_nhds hψ_lim,
            Filter.Eventually.of_forall fun j => ⟨(hyr_slice (ψ j)).1, hx_mem (ψ j)⟩⟩
        exact (hcont S0 (z, z) ⟨hz_mem, hz_mem⟩).tendsto.comp hp
      have hrhs : Filter.Tendsto (fun j => h S0 (wj j) (x (ψ j))) Filter.atTop (nhds (h S0 w z)) := by
        have hp : Filter.Tendsto (fun j => (wj j, x (ψ j))) Filter.atTop
            (nhdsWithin (w, z) (blockSet X ×ˢ blockSet X)) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hwj_lim.prodMk_nhds hψ_lim,
            Filter.Eventually.of_forall fun j => ⟨(hwj_slice j).1, hx_mem (ψ j)⟩⟩
        exact (hcont S0 (w, z) ⟨hw.1, hz_mem⟩).tendsto.comp hp
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun j => by
        rw [← hψ_S0 j]
        exact hyr_min (ψ j) (wj j) (by rw [hψ_S0 j]; exact hwj_slice j))
    refine ⟨hx_next_lim, fun v hv => ?_⟩
    have hnn := dirDeriv_nonneg_of_min (convex_blockSlice hconv z S0)
      ⟨hz_mem, fun _ _ => rfl⟩ hv hmin_z
    rw [h18 S0 z hz_mem v hv,
      dirDeriv_of_hasFDerivAt (hf.differentiable (by simp) z).hasFDerivAt v] at hnn
    exact EReal.coe_le_coe_iff.mp hnn
  -- Pigeonhole on T-tuples of block subsets along φ
  let tup : ℕ → (Fin T → Finset (Fin n)) := fun j t => ϑ (φ j + t.1)
  obtain ⟨S, hS_inf⟩ := Finite.exists_infinite_fiber tup
  have hfreq_S : ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧ tup j = S := by
    intro k
    have hne : ((tup ⁻¹' {S}) \ (Finset.range k : Set ℕ)).Nonempty :=
      ((Set.infinite_coe_iff.mp hS_inf).diff (Finset.finite_toSet (Finset.range k))).nonempty
    obtain ⟨j, hj1, hj2⟩ := hne
    refine ⟨j, ?_, hj1⟩
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hj2
    exact hj2
  choose gS hgS_ge hgS_eq using hfreq_S
  let τ : ℕ → ℕ := Nat.rec (gS 0) (fun _ prev => gS (prev + 1))
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hgS_ge (τ k + 1))
  have hτ_eq : ∀ k (t : Fin T), ϑ (φ (τ k) + t.1) = S t := fun k t => by
    have h : tup (τ k) = S := by
      cases k with
      | zero => exact hgS_eq 0
      | succ k => exact hgS_eq (τ k + 1)
    exact congrFun h t
  let ψ : ℕ → ℕ := φ ∘ τ
  have hψ_mono : StrictMono ψ := hφ_mono.comp hτ_mono
  have hψ_lim : Filter.Tendsto (fun j => x (ψ j)) Filter.atTop (nhds z) :=
    hφ_lim.comp hτ_mono.tendsto_atTop
  -- Induct across t = 0, 1, ..., T-1
  have hind : ∀ t : ℕ, t ≤ T →
      Filter.Tendsto (fun j => x (ψ j + t)) Filter.atTop (nhds z) ∧
      (∀ s : Fin T, s.1 < t → ∀ v : BlockSpace m, z + v ∈ blockSlice X z (S s) →
        0 ≤ fderiv ℝ f z v) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨by simpa using hψ_lim, fun s hs => absurd hs (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨hlim_t, hopt_t⟩ := ih (Nat.le_of_succ_le ht)
      let st : Fin T := ⟨t, ht⟩
      have hmono_t : StrictMono (fun j => ψ j + t) := fun a b hab => Nat.add_lt_add_right (hψ_mono hab) t
      obtain ⟨hlim_succ, hopt_st⟩ := hstep_lim (S st) (fun j => ψ j + t) hmono_t hlim_t
        (fun j => hτ_eq j st)
      refine ⟨by simpa [Nat.add_assoc] using hlim_succ, fun s hs v hv => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
      · exact hopt_t s hlt v hv
      · have hse : s = st := Fin.ext heq
        rw [hse] at hv
        exact hopt_st v hv
  have hopt_all : ∀ s : Fin T, ∀ v : BlockSpace m, z + v ∈ blockSlice X z (S s) →
      0 ≤ fderiv ℝ f z v := fun s => (hind T (le_refl T)).2 s s.2
  have hcov : ∀ k : Fin n, ∃ s : Fin T, k ∈ S s := by
    intro k
    have hmem : k ∈ (Finset.range T).biUnion (fun t => ϑ (ψ 0 + t)) := by
      rw [hoec.2.2 (ψ 0)]; exact Finset.mem_univ k
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨t, ht_range, hk_mem⟩ := hmem
    rw [Finset.mem_range] at ht_range
    refine ⟨⟨t, ht_range⟩, ?_⟩
    rwa [← hτ_eq 0 ⟨t, ht_range⟩]
  refine ⟨hz_mem, fun d hd => ?_⟩
  rw [dirDeriv_of_hasFDerivAt (hf.differentiable (by simp) z).hasFDerivAt d]
  have hnonneg : 0 ≤ fderiv ℝ f z d := by
    rw [← sum_blockDir d, map_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    obtain ⟨s, hks⟩ := hcov k
    have hslice : z + blockDir k (d k) ∈ blockSlice X z (S s) := by
      refine ⟨fun j => ?_, fun j hj => ?_⟩
      · by_cases hjk : j = k
        · subst hjk
          have heq : (z + blockDir j (d j)) j = (z + d) j := by
            simp [blockDir_apply_self]
          rw [heq]; exact hd j
        · have heq : (z + blockDir k (d k)) j = z j := by
            simp [blockDir_apply_ne hjk]
          rw [heq]; exact hz_mem j
      · have hne : j ≠ k := fun h => hj (h ▸ hks)
        simp [blockDir_apply_ne hne]
    exact hopt_all s (blockDir k (d k)) hslice
  exact_mod_cast hnonneg

theorem prove_claim_8 : claim_8 := by
  intro n m hn X f h σ β αinit x hclosed hconv hf h18 hstrict hcont
    hσ0 hσ1 hβ0 hβ1 hα0 hBSCA z hz
  let ϑ : ℕ → Finset (Fin n) := fun r => {⟨r % n, Nat.mod_lt r hn⟩}
  have hoec : IsOverlappingEssCyclic n ϑ := by
    refine ⟨hn, fun r => Finset.singleton_nonempty _, fun r => ?_⟩
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true, ϑ,
      Finset.mem_singleton]
    let t := (i.1 + n - r % n) % n
    refine ⟨t, Nat.mod_lt _ hn, Fin.ext ?_⟩
    have h1 : r % n < n := Nat.mod_lt r hn
    have h2 : i.1 < n := i.2
    change i.1 = (r + t) % n
    have hmod : (r + t) % n = i.1 := by
      dsimp only [t]
      have hsum : r % n + (i.1 + n - r % n) = i.1 + n := by omega
      calc (r + (i.1 + n - r % n) % n) % n
          = (r % n + (i.1 + n - r % n) % n % n) % n := Nat.add_mod _ _ _
        _ = ((r % n) % n + (i.1 + n - r % n) % n) % n := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (r % n + (i.1 + n - r % n)) % n := (Nat.add_mod _ _ _).symm
        _ = (i.1 + n) % n := by rw [hsum]
        _ = i.1 % n := Nat.add_mod_right _ _
        _ = i.1 := Nat.mod_eq_of_lt h2
    exact hmod.symm
  let hOv : Finset (Fin n) → BlockSpace m → BlockSpace m → ℝ := fun S w y =>
    if hS : ∃ i : Fin n, S = {i} then
      h hS.choose (w hS.choose) y
    else
      f y + fderiv ℝ f y (w - y) + ‖w - y‖ ^ 2
  have hOv_single : ∀ (i : Fin n) (w y : BlockSpace m), hOv {i} w y = h i (w i) y := by
    intro i w y
    have hex : ∃ j : Fin n, ({i} : Finset (Fin n)) = {j} := ⟨i, rfl⟩
    dsimp only [hOv]
    rw [dif_pos hex]
    have heq : hex.choose = i := Finset.singleton_injective hex.choose_spec.symm
    generalize hex.choose = j at heq ⊢
    subst heq
    rfl
  have h18_ov : ∀ S, ∀ y ∈ blockSet X, ∀ d, y + d ∈ blockSlice X y S →
      dirDeriv (fun w => hOv S w y) y d = dirDeriv f y d := by
    intro S y hy d hd
    by_cases hS : ∃ i : Fin n, S = {i}
    · rcases hS with ⟨i, rfl⟩
      have hd_eq : d = blockDir i (d i) := by
        ext k j
        by_cases hki : k = i
        · subst hki; simp [blockDir]
        · have hnot : k ∉ ({i} : Finset (Fin n)) := by simp [hki]
          have hzk : (y + d) k = y k := hd.2 k hnot
          have hdk : d k = 0 := by
            have h1 : y k + d k = y k := hzk
            simpa using add_left_cancel (h1.trans (add_zero (y k)).symm)
          simp [blockDir, Pi.single_eq_of_ne hki, hdk]
      have hdi_mem : y i + d i ∈ X i := by
        have := hd.1 i
        simpa using this
      have hfun : (fun w => hOv {i} w y) = fun w => h i (w i) y := by
        ext w; exact hOv_single i w y
      rw [hfun, hd_eq, ← h18 i y hy (d i) hdi_mem]
      unfold dirDeriv
      congr 1; funext t
      have hcoord : (y + t • blockDir i (d i)) i = y i + t • d i := by
        simp [blockDir_apply_self]
      exact congrArg (fun u => (((h i u y - h i (y i) y) / t : ℝ) : EReal)) hcoord
    · have hfun : (fun w => hOv S w y) = fun w => f y + fderiv ℝ f y (w - y) + ‖w - y‖ ^ 2 := by
        ext w; simp [hOv, hS]
      rw [hfun]
      have hlin : Filter.Tendsto
          (fun t : ℝ => (((f y + fderiv ℝ f y ((y + t • d) - y) + ‖(y + t • d) - y‖ ^ 2) -
            (f y + fderiv ℝ f y (y - y) + ‖y - y‖ ^ 2)) / t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f y d)) := by
        have h0 : Filter.Tendsto (fun t : ℝ => fderiv ℝ f y d + t * ‖d‖ ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f y d)) := by
          have ht := (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
            ((Filter.tendsto_id (x := nhds (0 : ℝ))).mul_const (‖d‖ ^ 2))).const_add (fderiv ℝ f y d)
          rwa [zero_mul, add_zero] at ht
        refine h0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        simp only [add_sub_cancel_left, sub_self, map_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          add_zero, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
        field_simp [ht.ne']
        ring
      rw [dirDeriv_eq_of_tendsto (f := fun w => f y + fderiv ℝ f y (w - y) + ‖w - y‖ ^ 2) hlin,
        dirDeriv_of_hasFDerivAt (hf.differentiable (by simp) y).hasFDerivAt d]
  have hstrict_ov : ∀ S, ∀ y ∈ blockSet X, StrictConvexOn ℝ (blockSlice X y S) (fun w => hOv S w y) := by
    intro S y hy
    by_cases hS : ∃ i : Fin n, S = {i}
    · rcases hS with ⟨i, rfl⟩
      refine ⟨convex_blockSlice hconv y {i}, fun a ha b hb hab u v hu hv huv => ?_⟩
      dsimp only
      rw [hOv_single, hOv_single, hOv_single]
      have hne_i : a i ≠ b i := by
        intro heq
        apply hab
        ext k j
        by_cases hki : k = i
        · subst hki; exact congrFun (congrArg WithLp.ofLp heq) j
        · have hnot : k ∉ ({i} : Finset (Fin n)) := by simp [hki]
          have hkeq : a k = b k := (ha.2 k hnot).trans (hb.2 k hnot).symm
          exact congrFun (congrArg WithLp.ofLp hkeq) j
      have hsc := (hstrict i y hy).2 (ha.1 i) (hb.1 i) hne_i hu hv huv
      simpa [PiLp.add_apply, PiLp.smul_apply] using hsc
    · refine ⟨convex_blockSlice hconv y S, fun a _ b _ hab u v hu hv huv => ?_⟩
      simp only [hOv, dif_neg hS, smul_eq_mul]
      have hlin_comb : (u • a + v • b) - y = u • (a - y) + v • (b - y) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, huv, one_smul]
      rw [hlin_comb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hnorm_strict : ‖u • (a - y) + v • (b - y)‖ ^ 2 < u * ‖a - y‖ ^ 2 + v * ‖b - y‖ ^ 2 := by
        have hpos : 0 < ‖a - b‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
        have hsub : (a - y) - (b - y) = a - b := by abel
        -- Use strict convexity of ‖·‖^2 on inner product space (BlockSpace m)
        have hinner : ∀ (p q : BlockSpace m),
            ‖u • p + v • q‖ ^ 2 + u * v * ‖p - q‖ ^ 2 = u * ‖p‖ ^ 2 + v * ‖q‖ ^ 2 := by
          intro p q
          have hv1 : v = 1 - u := by linarith
          have hsum_sq : ∀ r : BlockSpace m, ‖r‖ ^ 2 = ∑ k : Fin n, ‖r k‖ ^ 2 := fun r => by
            rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          rw [hsum_sq, hsum_sq, hsum_sq, hsum_sq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcoord : ∀ s : EuclideanSpace ℝ (Fin (m k)),
              ‖s‖ ^ 2 = ∑ j : Fin (m k), (s j) ^ 2 := fun s => by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            refine Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
          rw [hcoord, hcoord, hcoord, hcoord, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          change (u * p k j + v * q k j) ^ 2 + u * v * (p k j - q k j) ^ 2 =
            u * (p k j) ^ 2 + v * (q k j) ^ 2
          rw [hv1]; ring
        have heq := hinner (a - y) (b - y)
        rw [hsub] at heq
        nlinarith [mul_pos hu hv]
      have hfy : u * f y + v * f y = f y := by rw [← add_mul, huv, one_mul]
      linarith
  have hcont_ov : ∀ S, ContinuousOn (Function.uncurry (hOv S)) (blockSet X ×ˢ blockSet X) := by
    intro S
    by_cases hS : ∃ i : Fin n, S = {i}
    · rcases hS with ⟨i, rfl⟩
      have hfun : Function.uncurry (hOv {i}) =
          (Function.uncurry (h i)) ∘ (fun p : BlockSpace m × BlockSpace m => (p.1 i, p.2)) := by
        ext ⟨w, y⟩; exact hOv_single i w y
      rw [hfun]
      have hg : Continuous (fun p : BlockSpace m × BlockSpace m => (p.1 i, p.2)) :=
        ((PiLp.continuous_apply 2 _ i).comp continuous_fst).prodMk continuous_snd
      exact (hcont i).comp hg.continuousOn (fun p hp => ⟨hp.1 i, hp.2⟩)
    · have hfun : Function.uncurry (hOv S) =
          fun p => f p.2 + fderiv ℝ f p.2 (p.1 - p.2) + ‖p.1 - p.2‖ ^ 2 := by
        ext ⟨w, y⟩; simp [Function.uncurry, hOv, hS]
      rw [hfun]
      have h1 : Continuous (fun p : BlockSpace m × BlockSpace m => f p.2) :=
        hf.continuous.comp continuous_snd
      have h2 : Continuous (fun p : BlockSpace m × BlockSpace m => fderiv ℝ f p.2 (p.1 - p.2)) :=
        isBoundedBilinearMap_apply.continuous.comp
          (((hf.continuous_fderiv (by simp)).comp continuous_snd).prodMk
            (continuous_fst.sub continuous_snd))
      have h3 : Continuous (fun p : BlockSpace m × BlockSpace m => ‖p.1 - p.2‖ ^ 2) :=
        ((continuous_fst.sub continuous_snd).norm).pow 2
      exact ((h1.add h2).add h3).continuousOn
  have hBSCA_ov : IsBSCAOverlapSeq X ϑ f hOv σ β αinit x := by
    refine ⟨hBSCA.1, fun r => ?_⟩
    obtain ⟨yi, jr, hyi_mem, hyi_min, harm, hmin_j, hupd, hx_next⟩ := hBSCA.2 r
    let i : Fin n := ⟨r % n, Nat.mod_lt r hn⟩
    let yr : BlockSpace m := blockUpdate (x r) i yi
    have hx_mem_r : x r ∈ blockSet X := by
      cases r with
      | zero => exact hBSCA.1
      | succ r' =>
        obtain ⟨_, _, _, _, _, _, _, hnx⟩ := hBSCA.2 r'
        exact hnx
    have hyr_slice : yr ∈ blockSlice X (x r) (ϑ r) := by
      refine ⟨fun k => ?_, fun k hk => ?_⟩
      · by_cases hki : k = i
        · subst hki
          rw [show yr i = yi from blockUpdate_apply_self (x r) i yi]
          exact hyi_mem
        · rw [show yr k = x r k from blockUpdate_apply_ne (x r) hki yi]
          exact hx_mem_r k
      · have hne : k ≠ i := fun h => hk (by simp [ϑ, i, h])
        exact blockUpdate_apply_ne (x r) hne yi
    have hd_eq : yr - x r = blockDir i (yi - x r i) := by
      ext k j
      have hk_eq : (yr - x r) k = (blockDir i (yi - x r i)) k := by
        by_cases hki : k = i
        · subst hki
          change yr i - x r i = blockDir i (yi - x r i) i
          rw [blockUpdate_apply_self, blockDir_apply_self]
        · change yr k - x r k = blockDir i (yi - x r i) k
          rw [blockUpdate_apply_ne (x r) hki, sub_self]
          simp [blockDir, Pi.single_eq_of_ne hki]
      exact congrFun (congrArg WithLp.ofLp hk_eq) j
    refine ⟨yr, jr, hyr_slice, fun w hw => ?_, ?_, ?_, ?_, hx_next⟩
    · change hOv {i} yr (x r) ≤ hOv {i} w (x r)
      rw [hOv_single, hOv_single, blockUpdate_apply_self]
      exact hyi_min (w i) (hw.1 i)
    · rw [hd_eq]; exact harm
    · intro j hj; rw [hd_eq]; exact hmin_j j hj
    · rw [hd_eq]; exact hupd
  exact prove_claim_11 n ϑ X f hOv σ β αinit x hclosed hconv hoec hf
    h18_ov hstrict_ov hcont_ov hσ0 hσ1 hβ0 hβ1 hα0 hBSCA_ov z hz

end Audit.A6793
