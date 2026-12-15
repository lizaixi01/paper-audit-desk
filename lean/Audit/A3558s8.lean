import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3558s8

noncomputable def ESpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

noncomputable instance instNS (d : ℕ) : NormedAddCommGroup (ESpace d) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin d)))

noncomputable instance instIP (d : ℕ) : InnerProductSpace ℝ (ESpace d) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin d)))

noncomputable def egrad {d : ℕ} (h : ESpace d → ℝ) (x : ESpace d) : ESpace d :=
  ∑ i : Fin d, (fderiv ℝ h x (EuclideanSpace.single i 1)) • EuclideanSpace.single i 1

noncomputable def LSmooth {d : ℕ} (L : ℝ) (h : ESpace d → ℝ) : Prop :=
  Differentiable ℝ h ∧
  ∀ x y : ESpace d,
    h x ≤ h y + inner ℝ (egrad h y) (x - y) + L / 2 * ‖x - y‖ ^ 2

noncomputable def WeakConvexSet {d : ℕ} (ρ : ℝ) (X : Set (ESpace d)) (h : ESpace d → ℝ) : Prop :=
  Convex ℝ X ∧
  ∀ x ∈ X, ∀ y ∈ X, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    h (t • x + (1 - t) • y) + ρ / 2 * ‖t • x + (1 - t) • y‖ ^ 2
      ≤ t * (h x + ρ / 2 * ‖x‖ ^ 2) + (1 - t) * (h y + ρ / 2 * ‖y‖ ^ 2)

noncomputable def subdiffSet {d : ℕ} (X : Set (ESpace d)) (g : ESpace d → ℝ) (x : ESpace d) :
    Set (ESpace d) :=
  {ζ | ∀ y ∈ X, g y ≥ g x + inner ℝ ζ (y - x)}

noncomputable def normalConeSet {d : ℕ} (X : Set (ESpace d)) (x : ESpace d) : Set (ESpace d) :=
  {v | ∀ y ∈ X, inner ℝ v (y - x) ≤ 0}

noncomputable def posPart {k : ℕ} (v : Fin k → ℝ) : Fin k → ℝ := fun i => max 0 (v i)

noncomputable def eNorm {k : ℕ} (v : Fin k → ℝ) : ℝ := Real.sqrt (∑ i : Fin k, (v i) ^ 2)

noncomputable def distToSet {d : ℕ} (v : ESpace d) (S : Set (ESpace d)) : ℝ :=
  sInf ((fun w => ‖v - w‖) '' S)

noncomputable def phiK {d m n : ℕ} (f0 : ESpace d → ℝ) (f : Fin m → ESpace d → ℝ)
    (c : Fin n → ESpace d → ℝ) (γ β : ℝ) (xbar : ESpace d) (x : ESpace d) : ℝ :=
  f0 x + γ / 2 * ‖x - xbar‖ ^ 2
    + β / 2 * ((eNorm (fun j => c j x)) ^ 2
        + (eNorm (posPart (fun i => f i x))) ^ 2)

noncomputable def iPPPSeq {d m n : ℕ} (X : Set (ESpace d)) (g : ESpace d → ℝ)
    (f0 : ESpace d → ℝ) (f : Fin m → ESpace d → ℝ) (c : Fin n → ESpace d → ℝ)
    (γ β : ℝ) (εhat : ℕ → ℝ) (x0 : ESpace d) (xbar : ℕ → ESpace d) : Prop :=
  xbar 0 = x0 ∧
  ∀ k : ℕ, xbar (k + 1) ∈ X ∧
    (∃ ζ ∈ subdiffSet X g (xbar (k + 1)),
      ‖egrad (phiK f0 f c γ β (xbar k)) (xbar (k + 1)) + ζ‖ ≤ εhat k)

noncomputable def SVal {d m n : ℕ} (X : Set (ESpace d)) (g : ESpace d → ℝ)
    (f0 : ESpace d → ℝ) (f : Fin m → ESpace d → ℝ) (c : Fin n → ESpace d → ℝ)
    (β : ℝ) (xbar : ℕ → ESpace d) (l : ℕ) : ℝ :=
  distToSet
    (egrad f0 (xbar l)
      + ∑ i : Fin m, (β * posPart (fun i => f i (xbar l)) i) • egrad (f i) (xbar l)
      + ∑ j : Fin n, (β * c j (xbar l)) • egrad (c j) (xbar l))
    ((fun v => -v) '' subdiffSet X g (xbar l))

noncomputable def FVal {d m n : ℕ} (f : Fin m → ESpace d → ℝ) (c : Fin n → ESpace d → ℝ)
    (xbar : ℕ → ESpace d) (l : ℕ) : ℝ :=
  Real.sqrt ((eNorm (fun j => c j (xbar l))) ^ 2
    + (eNorm (posPart (fun i => f i (xbar l)))) ^ 2)

noncomputable def CVal {d m n : ℕ} (f : Fin m → ESpace d → ℝ) (β : ℝ)
    (xbar : ℕ → ESpace d) (l : ℕ) : ℝ :=
  ∑ i : Fin m, |(β * posPart (fun i => f i (xbar l)) i) * f i (xbar l)|

noncomputable def OptionII {d m n : ℕ} (X : Set (ESpace d)) (g : ESpace d → ℝ)
    (f0 : ESpace d → ℝ) (f : Fin m → ESpace d → ℝ) (c : Fin n → ESpace d → ℝ)
    (β : ℝ) (xbar : ℕ → ESpace d) (R : ℕ → ℕ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → 1 ≤ R K ∧ R K ≤ K ∧
    ∀ l : ℕ, 1 ≤ l → l ≤ K →
      max (SVal X g f0 f c β xbar (R K)) (FVal f c xbar (R K))
        ≤ max (SVal X g f0 f c β xbar l) (FVal f c xbar l)

noncomputable def claim_1 : Prop :=
  ∀ (d m n : ℕ)
    (X : Set (ESpace d)) (g : ESpace d → ℝ)
    (f0 : ESpace d → ℝ) (f : Fin m → ESpace d → ℝ) (c : Fin n → ESpace d → ℝ)
    (Lf : Fin (m + 1) → ℝ) (Lc : Fin n → ℝ)
    (Bf : Fin (m + 1) → ℝ) (Bc : Fin n → ℝ)
    (ρ : Fin (m + 1) → ℝ) (σ : Fin n → ℝ)
    (G M D β : ℝ) (x0 : ESpace d),
    X.Nonempty → IsCompact X →
    ConvexOn ℝ X g → LowerSemicontinuousOn g X →
    (∀ i : Fin (m + 1), 0 ≤ Lf i) →
    (LSmooth (Lf 0) f0 ∧ ∀ i : Fin m, LSmooth (Lf (Fin.succ i)) (f i)) →
    (∀ j : Fin n, 0 ≤ Lc j ∧ LSmooth (Lc j) (c j)) →
    D = sSup ((fun p : ESpace d × ESpace d => ‖p.1 - p.2‖) '' (X ×ˢ X)) →
    (∀ x ∈ X, |g x| ≤ G) →
    (∀ x ∈ X, (subdiffSet X g x).Nonempty) →
    (∀ x ∈ X, subdiffSet X g x ⊆
      {v | ∃ a ∈ normalConeSet X x, ∃ b : ESpace d, ‖b‖ ≤ M ∧ v = a + b}) →
    (∀ x ∈ X, max |f0 x| ‖egrad f0 x‖ ≤ Bf 0) →
    (∀ i : Fin m, ∀ x ∈ X, max |f i x| ‖egrad (f i) x‖ ≤ Bf (Fin.succ i)) →
    (∀ j : Fin n, ∀ x ∈ X, max |c j x| ‖egrad (c j) x‖ ≤ Bc j) →
    (0 ≤ ρ 0 ∧ WeakConvexSet (ρ 0) X f0) →
    (∀ i : Fin m, 0 ≤ ρ (Fin.succ i) ∧ WeakConvexSet (ρ (Fin.succ i)) X (f i)) →
    (∀ j : Fin n, 0 ≤ σ j ∧ WeakConvexSet (σ j) X (c j)) →
    x0 ∈ X → (∀ i : Fin m, f i x0 ≤ 0) → (∀ j : Fin n, c j x0 = 0) →
    0 < β →
    let ρc : ℝ := ∑ i : Fin m, ρ (Fin.succ i) * Bf (Fin.succ i)
      + ∑ j : Fin n, σ j * Bc j
    let γ : ℝ := 2 * (ρ 0 + β * ρc)
    let εhat : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) ^ 2
    let C3 : ℝ := (2 * ρ 0 + 2 * β * ρc) * (4 * (Bf 0 + G) + Real.pi ^ 2 * D / 3)
    ∀ (xbar : ℕ → ESpace d),
      iPPPSeq X g f0 f c γ β εhat x0 xbar →
      ∀ (R : ℕ → ℕ), OptionII X g f0 f c β xbar R →
      ∀ K : ℕ, 1 ≤ K →
        max (SVal X g f0 f c β xbar (R K)) (FVal f c xbar (R K))
          ≤ Real.pi ^ 2 / (6 * (K : ℝ)) + Real.sqrt C3 / Real.sqrt (K : ℝ)
            + Real.sqrt ((4 * (Bf 0 + G) + Real.pi ^ 2 * D / 3) / β)

end Audit.A3558s8
