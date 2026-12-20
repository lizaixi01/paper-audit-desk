import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509s34

abbrev TN := ℝ → ℝ → ℝ
abbrev I := Set.Icc (0:ℝ) 1

noncomputable def resid (T : TN) (x y : ℝ) : ℝ :=
  sSup {z ∈ I | T x z ≤ y}

def normS (T : TN) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ => T z.1 z.2) (I ×ˢ I) ∧
  (∀ x ∈ I, T x 1 = x) ∧
  (∀ x ∈ I, ∀ y ∈ I, T x y ∈ I ∧ T x y = T y x ∧
    (∀ z ∈ I, T x (T y z) = T (T x y) z) ∧
    (∀ z ∈ I, ∀ w ∈ I, x ≤ z → y ≤ w → T x y ≤ T z w)) ∧
  ∀ p ∈ Set.Ioc (0 : ℝ) 1, ContinuousOn (resid T p) (Set.Ico 0 p)

-- Closed positive cuts give upper semicontinuity. Support is closed and bounded.
def boundedNumber (M : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, f x ∈ I) ∧ (∃ x, f x = 1) ∧
  (∀ x y : ℝ, ∀ t ∈ I, min (f x) (f y) ≤ f (t*x + (1-t)*y)) ∧
  (∀ t ∈ Set.Ioc (0:ℝ) 1, IsClosed {x | t ≤ f x}) ∧
  closure {x | 0 < f x} ⊆ Set.Icc (-M) M

abbrev E (M : ℝ) := {f // boundedNumber M f}
variable {M : ℝ}

noncomputable def peak (u : E M) : ℝ := sInf {x | u.val x = 1}
noncomputable def lb (u : E M) (x : ℝ) := if peak u < x then 1 else u.val x
noncomputable def rb (u : E M) (x : ℝ) := if x < peak u then 1 else u.val x

noncomputable def ordF (T : TN) (u v : E M) : ℝ :=
  ⨅ x : ℝ, min (resid T (lb v x) (lb u x)) (resid T (rb u x) (rb v x))

-- The right step starts at r₂ in the interior case, as in the proof of 5.20.
def baseStep (u w : E M) : Prop :=
  ∃ r p a q : ℝ, r ∈ Set.Icc (-M) M ∧ 0 < p ∧ p < rb u r ∧
    (∀ x, rb w x = if x ≤ a then 1 else if x ≤ r then p else 0) ∧
    (∀ x, lb w x = if x < -M then 0 else if x < a then q else 1) ∧
    ((peak u = -M ∧ a = -M ∧ q = 1) ∨
      (-M < peak u ∧ -M ≤ a ∧ a < r ∧ lb u a < q ∧ q < 1 ∧
       ContinuousAt (lb u) a ∧ ContinuousAt (rb u) r))

def finJoin (T : TN) (u w : E M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ b : Fin n → E M, (∀ i, baseStep u (b i)) ∧
    (∀ i, ordF T (b i) w = 1) ∧
    ∀ y, (∀ i, ordF T (b i) y = 1) → ordF T w y = 1

noncomputable def phiF (T : TN) (u v : E M) : ℝ := by
  classical
  exact if ∀ e, ordF T u e = 1 then ordF T v u
    else sSup {t | ∃ w, finJoin T u w ∧ t = ordF T v w}

def fcIdeal (T : TN) (f : E M → ℝ) : Prop :=
  (∀ x, f x ∈ I) ∧ (∀ x y, T (f y) (ordF T x y) ≤ f x) ∧
  ∃ (D : Type) (_ : Nonempty D) (_ : Preorder D), (∀ i j : D, ∃ k, i ≤ k ∧ j ≤ k) ∧
    ∃ x : D → E M,
      (⨆ i : D, sInf {t | ∃ j k : D, i ≤ j ∧ j ≤ k ∧ t = ordF T (x j) (x k)}) = 1 ∧
      ∀ v, f v = ⨆ i : D, sInf {t | ∃ j : D, i ≤ j ∧ t = ordF T v (x j)}

def isCol (T : TN) (f : E M → ℝ) (b : E M) : Prop :=
  ∀ y, ordF T b y = ⨅ x, resid T (f x) (ordF T x y)

-- Use the ideal criterion for enriched domains. Range over all colimit pairs.
def claim_1 : Prop :=
  ∀ (M : ℝ), 0 < M → ∀ T : TN, normS T →
    (∀ f : E M → ℝ, fcIdeal T f → ∃ b, isCol T f b) ∧
    ∀ u : E M, fcIdeal T (phiF T u) ∧ isCol T (phiF T u) u ∧
      ∀ v, sInf {t | ∃ (f : E M → ℝ) (b : E M), fcIdeal T f ∧ isCol T f b ∧
        t = resid T (ordF T u b) (f v)} = phiF T u v

end Audit.A5509s34
