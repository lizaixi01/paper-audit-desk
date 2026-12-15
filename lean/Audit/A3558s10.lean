import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s10

open scoped Topology

noncomputable def gradVec {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ h x)

noncomputable def subdiffTop {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → WithTop ℝ) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ x' : EuclideanSpace ℝ (Fin d), g x + (inner ℝ z (x' - x) : WithTop ℝ) ≤ g x'}

def normalConeOf {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ y : EuclideanSpace ℝ (Fin d), y ∈ X → inner ℝ z (y - x) ≤ 0}

def convexTop {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → WithTop ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    h (a • x + b • y) ≤ (a : WithTop ℝ) * h x + (b : WithTop ℝ) * h y

noncomputable def smoothWith {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  (∀ x : EuclideanSpace ℝ (Fin d), DifferentiableAt ℝ h x) ∧
    ∀ x x' : EuclideanSpace ℝ (Fin d), h x ≤ h x' + inner ℝ (gradVec h x') (x - x') + L / 2 * ‖x' - x‖ ^ 2

def weakConvexWith {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin d) => h x + ρ / 2 * ‖x‖ ^ 2)

noncomputable def cVec {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j => c j x)

noncomputable def fVec {d m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => f i x)

noncomputable def posPartVec {d m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => max (f i x) 0)

def lamAtVec {d m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (βk : ℝ) : Fin m → ℝ :=
  fun i => βk * max (f i x) 0

def yAtVec {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (βk : ℝ) : Fin n → ℝ :=
  fun j => βk * c j x

noncomputable def SAt {d m n : ℕ} (g : EuclideanSpace ℝ (Fin d) → WithTop ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (βk : ℝ) : ℝ :=
  Metric.infDist
    (gradVec f0 x + ∑ i : Fin m, (lamAtVec f x βk i) • gradVec (f i) x +
      ∑ j : Fin n, (yAtVec c x βk j) • gradVec (c j) x)
    ((fun z => -z) '' subdiffTop g x)

noncomputable def FAt {d m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖cVec c x‖ ^ 2 + ‖posPartVec f x‖ ^ 2)

def CAt {d m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (βk : ℝ) : ℝ :=
  ∑ i : Fin m, |(lamAtVec f x βk i) * f i x|

noncomputable def maxSFCAt {d m n : ℕ} (g : EuclideanSpace ℝ (Fin d) → WithTop ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (βk : ℝ) : ℝ :=
  max (SAt g f0 f c x βk) (max (FAt f c x) (CAt f x βk))

noncomputable def epsStationaryPt {d m n : ℕ} (g : EuclideanSpace ℝ (Fin d) → WithTop ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  ∃ ξ : EuclideanSpace ℝ (Fin d), ξ ∈ subdiffTop g x ∧
    ∃ lam : Fin m → ℝ, ∃ y : Fin n → ℝ,
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, f i x < 0 → lam i = 0) ∧
      ‖gradVec f0 x + ∑ i : Fin m, lam i • gradVec (f i) x + ∑ j : Fin n, y j • gradVec (c j) x + ξ‖ ≤ ε ∧
      Real.sqrt (‖cVec c x‖ ^ 2 + ‖posPartVec f x‖ ^ 2) ≤ ε ∧
      (∑ i : Fin m, |lam i * f i x|) ≤ ε

def rhoCVal {m n : ℕ} (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) : ℝ :=
  (∑ i : Fin m, ρseq i * Bf i) + ∑ j : Fin n, σseq j * Bc j

noncomputable def betaSeqVal (β : ℝ) (k : ℕ) : ℝ :=
  β * ((k : ℝ) + 1) ^ ((1 : ℝ) / 3)

noncomputable def gammaSeqVal (ρ0 ρc β : ℝ) (k : ℕ) : ℝ :=
  2 * (ρ0 + betaSeqVal β k * ρc)

noncomputable def epsHatSeqVal (β : ℝ) (k : ℕ) : ℝ :=
  1 / (β * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3))

noncomputable def phiKVal {d m n : ℕ} (f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (xbar : ℕ → EuclideanSpace ℝ (Fin d)) (γk βk : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => f0 x + γk / 2 * ‖x - xbar k‖ ^ 2 + βk / 2 * (‖cVec c x‖ ^ 2 + ‖posPartVec f x‖ ^ 2)

noncomputable def omegaMeas {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist (gradVec φ x) ((fun z => -z) '' subdiffTop g x)

noncomputable def KprimeVal (ρ0 ρc ν β : ℝ) : ℕ :=
  ⌈max ((32 * ρ0 / (3 * ν ^ 2 * β)) ^ ((3 : ℝ) / 4)) (32 * ρc / (3 * ν ^ 2))⌉₊ - 1

noncomputable def C2Val {d m n : ℕ} (Bf0 G D M ρ0 ρc ν β : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  4 * (2 * Bf0 + 2 * G + β / 2 * ‖cVec c x0‖ ^ 2 + β / 2 * ‖posPartVec f x0‖ ^ 2 +
      8 / (3 * ν ^ 2 * β) * (1 / β + Bf0 + M) ^ 2 + 4 * D / β) +
    ∑ k ∈ Finset.range (KprimeVal ρ0 ρc ν β),
      8 * (gammaSeqVal ρ0 ρc β k) ^ 2 * D ^ 2 / (3 * ν ^ 2 * β * ((k : ℝ) + 1) ^ ((4 : ℝ) / 3))

noncomputable def C2Of {d m n : ℕ} (Bf0 G D M ρ0 : ℝ) (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) (ν β : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C2Val Bf0 G D M ρ0 (rhoCVal ρseq σseq Bf Bc) ν β f c x0

noncomputable def K3Val {d m n : ℕ} (Bf0 G D M ρ0 : ℝ) (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) (ν β ε : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  3 / ε * (4 / β + 4 / (ν * β ^ 2) + 9 / (2 * ν ^ 2 * β ^ 3) +
    6 * C2Of Bf0 G D M ρ0 ρseq σseq Bf Bc ν β f c x0 * (ρ0 / β + rhoCVal ρseq σseq Bf Bc) / ν ^ 2)

noncomputable def K4Val {d m n : ℕ} (Bf0 G D M ρ0 : ℝ) (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) (ν β ε : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  18 * ρ0 * C2Of Bf0 G D M ρ0 ρseq σseq Bf Bc ν β f c x0 / ε ^ 2 * (1 + 1 / (ν * β)) ^ 2

noncomputable def K5Val {d m n : ℕ} (Bf0 G D M ρ0 : ℝ) (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) (ν β ε : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  27 / ε ^ 3 * ((1 + 1 / (ν * β)) * Real.sqrt (2 * β * rhoCVal ρseq σseq Bf Bc * C2Of Bf0 G D M ρ0 ρseq σseq Bf Bc ν β f c x0) +
    (3 * Bf0 + 3 * M) / (2 * ν * β) + 9 * (Bf0 + M) ^ 2 / (2 * ν ^ 2 * β)) ^ 3

noncomputable def KOfVal {d m n : ℕ} (Bf0 G D M ρ0 : ℝ) (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) (ν β ε : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℕ :=
  ⌈max (K3Val Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c x0)
      (max (K4Val Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c x0) (K5Val Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c x0))⌉₊

def TildeOInvCube (T : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    T ε ≤ C * (ε ^ 3)⁻¹ * (1 + |Real.log ε|) ^ p

noncomputable def claim_1 : Prop :=
  ∀ (d m n : ℕ)
    (f0 : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → WithTop ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (D G M Bf0 ρ0 : ℝ)
    (Lf0 : ℝ) (Lf : Fin m → ℝ) (Lc : Fin n → ℝ)
    (Bf : Fin m → ℝ) (Bc : Fin n → ℝ)
    (ρseq : Fin m → ℝ) (σseq : Fin n → ℝ)
    (β ν : ℝ)
    (xbar : ℕ → EuclideanSpace ℝ (Fin d))
    (Rseq : ℕ → ℕ),
    X = {x : EuclideanSpace ℝ (Fin d) | g x < ⊤} →
    (∃ x : EuclideanSpace ℝ (Fin d), g x ≠ ⊤) → LowerSemicontinuous g → convexTop g →
    IsCompact X → 0 ≤ D → (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) →
    (∃ x ∈ X, ∃ y ∈ X, ‖x - y‖ = D) →
    (∀ x ∈ X, ∃ r : ℝ, g x = (r : WithTop ℝ) ∧ |r| ≤ G) →
    (∀ x ∈ X, subdiffTop g x ≠ ∅) →
    (∀ x ∈ X, ∀ z ∈ subdiffTop g x, ∃ w ∈ normalConeOf X x, ‖z - w‖ ≤ M) →
    (∃ P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ z : EuclideanSpace ℝ (Fin d),
        g (P x) + ((1 / 2 * ‖P x - x‖ ^ 2 : ℝ) : WithTop ℝ) ≤ g z + ((1 / 2 * ‖z - x‖ ^ 2 : ℝ) : WithTop ℝ)) →
    0 ≤ Lf0 ∧ smoothWith f0 Lf0 →
    (∀ i : Fin m, 0 ≤ Lf i ∧ smoothWith (f i) (Lf i)) →
    (∀ j : Fin n, 0 ≤ Lc j ∧ smoothWith (c j) (Lc j)) →
    (∀ x ∈ X, |f0 x| ≤ Bf0 ∧ ‖gradVec f0 x‖ ≤ Bf0) →
    (∀ i : Fin m, ∀ x ∈ X, |f i x| ≤ Bf i ∧ ‖gradVec (f i) x‖ ≤ Bf i) →
    (∀ j : Fin n, ∀ x ∈ X, |c j x| ≤ Bc j ∧ ‖gradVec (c j) x‖ ≤ Bc j) →
    0 ≤ ρ0 → (∀ i : Fin m, 0 ≤ ρseq i) → (∀ j : Fin n, 0 ≤ σseq j) →
    weakConvexWith f0 ρ0 →
    (∀ i : Fin m, weakConvexWith (f i) (ρseq i)) →
    (∀ j : Fin n, weakConvexWith (c j) (σseq j)) →
    0 < β → 0 < ν →
    (∀ x ∈ X, ν * Real.sqrt (‖posPartVec f x‖ ^ 2 + ‖cVec c x‖ ^ 2) ≤
      Metric.infDist
        ((∑ j : Fin n, c j x • gradVec (c j) x) + ∑ i : Fin m, max (f i x) 0 • gradVec (f i) x)
        ((fun z => -z) '' normalConeOf X x)) →
    (∀ k : ℕ, omegaMeas (phiKVal f0 f c xbar (gammaSeqVal ρ0 (rhoCVal ρseq σseq Bf Bc) β k) (betaSeqVal β k) k) g (xbar (k + 1)) ≤ epsHatSeqVal β k) →
    (∀ K : ℕ, 1 ≤ K → 1 ≤ Rseq K ∧ Rseq K ≤ K ∧
      ∀ l : ℕ, 1 ≤ l → l ≤ K →
        maxSFCAt g f0 f c (xbar (Rseq K)) (betaSeqVal β (Rseq K - 1)) ≤
          maxSFCAt g f0 f c (xbar l) (betaSeqVal β (l - 1))) →
    (∀ ε : ℝ, 0 < ε →
      maxSFCAt g f0 f c (xbar (Rseq (KOfVal Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c (xbar 0))))
        (betaSeqVal β (Rseq (KOfVal Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c (xbar 0)) - 1)) ≤ ε ∧
      epsStationaryPt g f0 f c
        (xbar (Rseq (KOfVal Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c (xbar 0)))) ε) ∧
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi (0 : ℝ)))
      (fun ε => (KOfVal Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c (xbar 0) : ℝ))
      (fun ε => (ε ^ 3)⁻¹) ∧
    TildeOInvCube (fun ε => (KOfVal Bf0 G D M ρ0 ρseq σseq Bf Bc ν β ε f c (xbar 0) : ℝ))

end Audit.A3558s10
