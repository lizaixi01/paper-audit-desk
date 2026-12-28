import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s42

open scoped BigOperators

def euclideanInner {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, x i * y i

def canonicalVector {m : ℕ} (i : Fin m) : Fin m → ℝ :=
  fun k => if k = i then (1 : ℝ) else 0

def component {m r : ℕ} (u : Fin r → Fin m → ℝ) (j : Fin r) (i : Fin m) : ℝ :=
  euclideanInner (canonicalVector i) (u j)

def OrthonormalFamily {m r : ℕ} (u : Fin r → Fin m → ℝ) : Prop :=
  ∀ j k : Fin r, euclideanInner (u j) (u k) = if j = k then (1 : ℝ) else 0

noncomputable def projectionNormSq {m r : ℕ} (u : Fin r → Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin r, (component u j i) ^ 2

noncomputable def maxEntrySq {m r : ℕ} (u : Fin r → Fin m → ℝ) : ℝ :=
  iSup (fun j : Fin r => iSup (fun i : Fin m => |component u j i| ^ 2))

noncomputable def coherence {m r : ℕ} (u : Fin r → Fin m → ℝ) : ℝ :=
  ((m : ℝ) / (r : ℝ)) * iSup (fun i : Fin m => projectionNormSq u i)

def claim_1 : Prop :=
  ∀ (n1 n2 r : ℕ) (μ_B : ℝ)
    (u : Fin r → Fin n1 → ℝ) (v : Fin r → Fin n2 → ℝ),
    0 < n1 →
    0 < n2 →
    0 < r →
    0 < μ_B →
    OrthonormalFamily u →
    OrthonormalFamily v →
    maxEntrySq u ≤ μ_B / (max n1 n2 : ℝ) →
    maxEntrySq v ≤ μ_B / (max n1 n2 : ℝ) →
    coherence u ≤ μ_B ∧ coherence v ≤ μ_B

end Audit.A10219s42
