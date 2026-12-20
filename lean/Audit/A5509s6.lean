import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Data.Set.Countable

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5509s6

open Set Filter
open scoped Topology

def grade (x : ℝ) : Prop := x ∈ Icc (0 : ℝ) 1

-- Right adjoints characterize left-continuous t-norms on the unit interval.
def residuated (T R : ℝ → ℝ → ℝ) : Prop :=
  (∀ a, grade a → T a 1 = a) ∧
  ∀ a b, grade a → grade b →
    grade (T a b) ∧ grade (R a b) ∧ T a b = T b a ∧
    ∀ c, grade c → T a (T b c) = T (T a b) c ∧ (T a c ≤ b ↔ c ≤ R a b)

-- The branch characterization in Section 3, with membership min l r.
structure PairNum (M : ℝ) where
  l : ℝ → ℝ
  r : ℝ → ℝ
  values : ∀ x, grade (l x) ∧ grade (r x) ∧ max (l x) (r x) = 1
  left : Monotone l
  right : Antitone r
  uscL : UpperSemicontinuous l
  uscR : UpperSemicontinuous r
  bounds : ∀ x, (x < -M → l x = 0) ∧ (M ≤ x → l x = 1) ∧
    (x ≤ -M → r x = 1) ∧ (M < x → r x = 0)

variable {M : ℝ}

def membership (u : PairNum M) (x : ℝ) : ℝ := min (u.l x) (u.r x)

noncomputable def ordP (R : ℝ → ℝ → ℝ) (u v : PairNum M) : ℝ :=
  ⨅ x : ℝ, min (R (v.l x) (u.l x)) (R (u.r x) (v.r x))

-- Include the interval endpoints so the empty family has infimum 1 and supremum 0.
noncomputable def lub01 {D : Type} (f : D → ℝ) : ℝ := sSup (insert 0 (range f))
noncomputable def glb01 {D : Type} (f : D → ℝ) : ℝ := sInf (insert 1 (range f))

def claim_1 : Prop :=
  ∀ M : ℝ, 0 < M → ∀ T R : ℝ → ℝ → ℝ, residuated T R →
  ∀ (D : Type) (u : D → PairNum M) (s m : PairNum M),
    (∀ w, ordP R s w = glb01 (fun i => ordP R (u i) w)) →
    (∀ w, ordP R w m = glb01 (fun i => ordP R w (u i))) →
    {x | ¬ ContinuousAt (membership s) x}.Countable ∧
    {x | ¬ ContinuousAt (membership m) x}.Countable ∧
    ∀ x : ℝ, s.l x = glb01 (fun i => (u i).l x) ∧
      m.r x = glb01 (fun i => (u i).r x) ∧
      ((x ∈ Icc (-M) M ∧ ContinuousAt (membership s) x) →
        s.r x = lub01 (fun i => (u i).r x)) ∧
      (¬ (x ∈ Icc (-M) M ∧ ContinuousAt (membership s) x) →
        Tendsto (fun y => lub01 (fun i => (u i).r y)) (𝓝[<] x) (𝓝 (s.r x))) ∧
      ((x ∈ Icc (-M) M ∧ ContinuousAt (membership m) x) →
        m.l x = lub01 (fun i => (u i).l x)) ∧
      (¬ (x ∈ Icc (-M) M ∧ ContinuousAt (membership m) x) →
        Tendsto (fun y => lub01 (fun i => (u i).l y)) (𝓝[>] x) (𝓝 (m.l x)))

end Audit.A5509s6
