import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2710s1

open scoped BigOperators

noncomputable def linf {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun i : Fin n => |x i|))

noncomputable def matNorm {n : ℕ} (C : Fin n → Fin n → ℝ) : ℝ :=
  sSup (Set.range (fun p : Fin n × Fin n => |C p.1 p.2|))

noncomputable def Bentry {n : ℕ} (C : Fin n → Fin n → ℝ) (η : ℝ)
    (u v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.exp ((u i + v j - C i j) / η)

noncomputable def rowSum {n : ℕ} (C : Fin n → Fin n → ℝ) (η : ℝ)
    (u v : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, Bentry C η u v i j

noncomputable def colSum {n : ℕ} (C : Fin n → Fin n → ℝ) (η : ℝ)
    (u v : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, Bentry C η u v i j

noncomputable def uUpdate (n : ℕ) (a : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun i : Fin n =>
    (u i / η + Real.log (a i) - Real.log (rowSum C η u v i))
      * ((η * τ) / (η + τ))

noncomputable def vUpdate (n : ℕ) (b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (u v : Fin n → ℝ) : Fin n → ℝ :=
  fun j : Fin n =>
    (v j / η + Real.log (b j) - Real.log (colSum C η u v j))
      * ((η * τ) / (η + τ))

noncomputable def sinkhornPair (n : ℕ) (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) : ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => ((fun _ : Fin n => (0 : ℝ)), (fun _ : Fin n => (0 : ℝ)))
  | k + 1 =>
      let p := sinkhornPair n a b C τ η k
      if k % 2 = 0 then
        (uUpdate n a C τ η p.1 p.2, p.2)
      else
        (p.1, vUpdate n b C τ η p.1 p.2)

noncomputable def uSeq (n : ℕ) (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (k : ℕ) : Fin n → ℝ :=
  (sinkhornPair n a b C τ η k).1

noncomputable def vSeq (n : ℕ) (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (k : ℕ) : Fin n → ℝ :=
  (sinkhornPair n a b C τ η k).2

noncomputable def dualObj {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (u v : Fin n → ℝ) : ℝ :=
  η * (∑ i : Fin n, rowSum C η u v i)
    + τ * (∑ i : Fin n, Real.exp (-(u i) / τ) * a i)
    + τ * (∑ j : Fin n, Real.exp (-(v j) / τ) * b j)

def IsDualOptimal {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (τ η : ℝ) (uStar vStar : Fin n → ℝ) : Prop :=
  ∀ u v : Fin n → ℝ,
    dualObj a b C τ η uStar vStar ≤ dualObj a b C τ η u v

noncomputable def delta {n : ℕ} (u v uStar vStar : Fin n → ℝ) : ℝ :=
  max (linf (fun i : Fin n => u i - uStar i))
    (linf (fun j : Fin n => v j - vStar j))

noncomputable def Rval {n : ℕ} (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (η : ℝ) : ℝ :=
  max (linf (fun i : Fin n => Real.log (a i)))
      (linf (fun j : Fin n => Real.log (b j)))
  + max (Real.log (n : ℝ))
      ((1 / η) * matNorm C - Real.log (n : ℝ))

noncomputable def lambdaVal (τ η R : ℝ) (k : ℕ) : ℝ :=
  τ * ((τ / (τ + η)) ^ k) * R

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ (a b : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (τ η : ℝ),
    0 < τ → 0 < η →
    (∀ i : Fin n, 0 < a i) →
    (∀ j : Fin n, 0 < b j) →
    0 < (∑ i : Fin n, a i) →
    0 < (∑ j : Fin n, b j) →
    (∀ i j : Fin n, 0 ≤ C i j) →
    ∀ (k : ℕ) (uStar vStar : Fin n → ℝ),
      IsDualOptimal a b C τ η uStar vStar →
      delta (uSeq n a b C τ η (k + 1))
        (vSeq n a b C τ η (k + 1)) uStar vStar
        ≤ lambdaVal τ η (Rval a b C η) k

end Audit.A2710s1
