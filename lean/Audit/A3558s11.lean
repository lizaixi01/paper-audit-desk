import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s11

def Subdifferential {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ x', g x' ≥ g x + ∑ i, z i * (x' i - x i)}

def NormalCone {d : ℕ} (X : Set (Fin d → ℝ)) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y | ∀ z ∈ X, ∑ i, y i * (z i - x i) ≤ 0}

def Ball {d : ℕ} (M : ℝ) : Set (Fin d → ℝ) :=
  {y | ‖y‖ ≤ M}

def LSmooth {d : ℕ} (h : (Fin d → ℝ) → ℝ) (grad : (Fin d → ℝ) → (Fin d → ℝ)) (L : ℝ) : Prop :=
  L ≥ 0 ∧ ∀ x x',
    h x ≤ h x' + ∑ i, grad x' i * (x i - x' i) + (L / 2) * ‖x - x'‖ ^ 2

def WeaklyConvex {d : ℕ} (h : (Fin d → ℝ) → ℝ) (rho : ℝ) : Prop :=
  rho ≥ 0 ∧ ConvexOn ℝ Set.univ (fun x => h x + (rho / 2) * ‖x‖ ^ 2)

def JacobianTransposeProduct {m d : ℕ}
    (grad : (Fin d → ℝ) → Fin m → (Fin d → ℝ)) (weights : Fin m → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => ∑ j, weights j * grad x j i

noncomputable def SOf {d m n : ℕ}
    (gradf0 : (Fin d → ℝ) → (Fin d → ℝ))
    (gradf : (Fin d → ℝ) → Fin m → (Fin d → ℝ))
    (gradc : (Fin d → ℝ) → Fin n → (Fin d → ℝ))
    (g : (Fin d → ℝ) → ℝ)
    (beta : ℝ)
    (f : Fin m → ((Fin d → ℝ) → ℝ))
    (c : Fin n → ((Fin d → ℝ) → ℝ))
    (x : Fin d → ℝ) : ℝ :=
  Metric.infDist
    (gradf0 x + JacobianTransposeProduct gradf (fun i => beta * max 0 (f i x)) x +
      JacobianTransposeProduct gradc (fun j => beta * c j x) x)
    {z | -z ∈ Subdifferential g x}

noncomputable def FOf {d m n : ℕ}
    (f : Fin m → ((Fin d → ℝ) → ℝ))
    (c : Fin n → ((Fin d → ℝ) → ℝ))
    (x : Fin d → ℝ) : ℝ :=
  Real.sqrt ((∑ j, (c j x) ^ 2) + (∑ i, (max 0 (f i x)) ^ 2))

def WeakEpsilonStationary {d m n : ℕ}
    (f0 : (Fin d → ℝ) → ℝ)
    (f : Fin m → ((Fin d → ℝ) → ℝ))
    (c : Fin n → ((Fin d → ℝ) → ℝ))
    (g : (Fin d → ℝ) → ℝ)
    (gradf0 : (Fin d → ℝ) → (Fin d → ℝ))
    (gradf : (Fin d → ℝ) → Fin m → (Fin d → ℝ))
    (gradc : (Fin d → ℝ) → Fin n → (Fin d → ℝ))
    (x : Fin d → ℝ) (epsilon : ℝ) : Prop :=
  ∃ xi : Fin d → ℝ, xi ∈ Subdifferential g x ∧
    ∃ lambda : Fin m → ℝ,
      (∀ i, 0 ≤ lambda i) ∧
      ∃ y : Fin n → ℝ,
        ‖gradf0 x + JacobianTransposeProduct gradf lambda x +
          JacobianTransposeProduct gradc y x + xi‖ ≤ epsilon ∧
        Real.sqrt ((∑ j, (c j x) ^ 2) + (∑ i, (max 0 (f i x)) ^ 2)) ≤ epsilon

def SoftBigO (steps : ℝ → ℕ) (target : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ,
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 →
      (steps epsilon : ℝ) ≤ C * target epsilon * (1 + |Real.log epsilon|) ^ p

def StochasticAssumption {d m n : ℕ}
    (X : Set (Fin d → ℝ))
    (f0 : (Fin d → ℝ) → ℝ)
    (f : Fin m → ((Fin d → ℝ) → ℝ))
    (c : Fin n → ((Fin d → ℝ) → ℝ))
    (g : (Fin d → ℝ) → ℝ)
    (gradf0 : (Fin d → ℝ) → (Fin d → ℝ))
    (gradf : (Fin d → ℝ) → Fin m → (Fin d → ℝ))
    (gradc : (Fin d → ℝ) → Fin n → (Fin d → ℝ))
    (Lf0 : ℝ)
    (Lf : Fin m → ℝ)
    (Lc : Fin n → ℝ)
    (D G M : ℝ)
    (Bf0 : ℝ) (Bf : Fin m → ℝ) (Bc : Fin n → ℝ) : Prop :=
  LSmooth f0 gradf0 Lf0 ∧
  (∀ i, LSmooth (f i) (fun x => gradf x i) (Lf i)) ∧
  (∀ j, LSmooth (c j) (fun x => gradc x j) (Lc j)) ∧
  IsCompact X ∧
  (∀ x y, x ∈ X → y ∈ X → ‖x - y‖ ≤ D) ∧
  (∀ x, x ∈ X → -G ≤ g x ∧ g x ≤ G) ∧
  (∀ x, x ∈ X → Subdifferential g x ≠ ∅) ∧
  (∀ x, x ∈ X → ∀ z ∈ Subdifferential g x,
      ∃ u ∈ NormalCone X x, ∃ w ∈ Ball M, z = u + w) ∧
  (∀ x, ∃ y, ∀ z, g y + (1 / 2) * ‖y - x‖ ^ 2 ≤ g z + (1 / 2) * ‖z - x‖ ^ 2) ∧
  (∀ x, x ∈ X → max |f0 x| ‖gradf0 x‖ ≤ Bf0) ∧
  (∀ i, ∀ x, x ∈ X → max |f i x| ‖gradf x i‖ ≤ Bf i) ∧
  (∀ j, ∀ x, x ∈ X → max |c j x| ‖gradc x j‖ ≤ Bc j)

def claim_1 : Prop :=
  ∀ {d m n : ℕ} (epsilon : ℝ), 0 < epsilon →
    ∀ (X : Set (Fin d → ℝ))
      (f0 : (Fin d → ℝ) → ℝ)
      (f : Fin m → ((Fin d → ℝ) → ℝ))
      (c : Fin n → ((Fin d → ℝ) → ℝ))
      (g : (Fin d → ℝ) → ℝ)
      (gradf0 : (Fin d → ℝ) → (Fin d → ℝ))
      (gradf : (Fin d → ℝ) → Fin m → (Fin d → ℝ))
      (gradc : (Fin d → ℝ) → Fin n → (Fin d → ℝ))
      (Lf0 : ℝ) (Lf : Fin m → ℝ) (Lc : Fin n → ℝ)
      (D G M Bf0 : ℝ) (Bf : Fin m → ℝ) (Bc : Fin n → ℝ)
      (xbar : ℕ → (Fin d → ℝ)) (R : ℕ → ℕ)
      (rho0 : ℝ) (rho : Fin m → ℝ) (sigma : Fin n → ℝ)
      (beta C3 : ℝ) (K : ℕ) (steps : ℝ → ℕ),
    StochasticAssumption X f0 f c g gradf0 gradf gradc Lf0 Lf Lc D G M Bf0 Bf Bc →
    WeaklyConvex f0 rho0 →
    (∀ i, WeaklyConvex (f i) (rho i)) →
    (∀ j, WeaklyConvex (c j) (sigma j)) →
    xbar 0 ∈ X →
    (∀ i, f i (xbar 0) ≤ 0) →
    (∀ j, c j (xbar 0) = 0) →
    0 < beta →
    beta = (36 * (Bf0 + G) + 3 * Real.pi ^ 2 * D) / epsilon ^ 2 →
    C3 = (2 * rho0 + 2 * beta * ((∑ i, rho i * Bf i) + ∑ j, sigma j * Bc j)) *
      (4 * (Bf0 + G) + Real.pi ^ 2 * D / 3) →
    K = Nat.ceil (max (9 * C3 / epsilon ^ 2) (Real.pi ^ 2 / (2 * epsilon))) →
    (∀ t, 1 ≤ t → t ≤ K → xbar t ∈ X) →
    (∀ KK, 1 ≤ KK → ∀ l, 1 ≤ l → l ≤ KK →
      max (SOf gradf0 gradf gradc g beta f c (xbar (R KK))) (FOf f c (xbar (R KK))) ≤
        max (SOf gradf0 gradf gradc g beta f c (xbar l)) (FOf f c (xbar l))) →
    (∀ KK, 1 ≤ KK →
      max (SOf gradf0 gradf gradc g beta f c (xbar (R KK))) (FOf f c (xbar (R KK))) ≤
        Real.pi ^ 2 / (6 * (KK : ℝ)) + Real.sqrt C3 / Real.sqrt (KK : ℝ) +
          Real.sqrt ((4 * (Bf0 + G) + Real.pi ^ 2 * D / 3) / beta)) →
    WeakEpsilonStationary f0 f c g gradf0 gradf gradc (xbar (R K)) epsilon ∧
    SoftBigO steps (fun e => 1 / e ^ 4)

end Audit.A3558s11
