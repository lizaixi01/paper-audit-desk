import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s8

def dot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ j, u j * v j

noncomputable def support {d : ℕ} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sSup ((fun w => dot c w) '' S)

noncomputable def spoPlus {d : ℕ} (S : Set (Fin d → ℝ)) (oracle : (Fin d → ℝ) → Fin d → ℝ)
    (z : (Fin d → ℝ) → ℝ) (prediction cost : Fin d → ℝ) : ℝ :=
  support S (cost - 2 • prediction) + 2 * dot prediction (oracle cost) - z cost

def outer {d p : ℕ} (w : Fin d → ℝ) (x : Fin p → ℝ) : Matrix (Fin d) (Fin p) ℝ :=
  fun j k => w j * x k

def traceInner {d p : ℕ} (U V : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  ∑ j, ∑ k, U j k * V j k

def claim_1 : Prop :=
  ∀ (d p m n : ℕ) (S : Set (Fin d → ℝ))
    (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (oracle : (Fin d → ℝ) → Fin d → ℝ)
    (z : (Fin d → ℝ) → ℝ)
    (x : Fin n → Fin p → ℝ) (c : Fin n → Fin d → ℝ)
    (Omega : Matrix (Fin d) (Fin p) ℝ → ℝ) (lambda : ℝ),
    S.Nonempty → IsCompact S → Convex ℝ S →
    S = {w | ∀ j, b j ≤ dot (fun k => A j k) w} →
    (∀ v, oracle v ∈ S ∧ dot v (oracle v) = z v) →
    ∀ B : Matrix (Fin d) (Fin p) ℝ,
      ((1 / (n : ℝ)) * ∑ i, spoPlus S oracle z (B.mulVec (x i)) (c i)) + lambda * Omega B =
      sInf {r : ℝ | ∃ q : Fin n → Fin m → ℝ,
        (∀ i, 0 ≤ q i) ∧
        (∀ i j, dot (fun k => A k j) (q i) =
          2 * (B.mulVec (x i)) j - c i j) ∧
        r = (1 / (n : ℝ)) * ∑ i,
          (-dot b (q i) + 2 * traceInner (outer (oracle (c i)) (x i)) B - z (c i)) +
          lambda * Omega B}

end Audit.A3540s8
