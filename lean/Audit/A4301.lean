import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4301

open scoped BigOperators

noncomputable def mPolyEdgeDegrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : Sym2 V) : ℕ × ℕ := by
  classical
  let p := Quot.out e
  exact (min (G.degree p.1) (G.degree p.2), max (G.degree p.1) (G.degree p.2))

noncomputable def mPolyFun {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : ℝ) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    x ^ (mPolyEdgeDegrees G e).1 * y ^ (mPolyEdgeDegrees G e).2

noncomputable def degreeIndexFun {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℝ → ℝ → ℝ) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, f (mPolyEdgeDegrees G e).1 (mPolyEdgeDegrees G e).2

noncomputable def mPolyDx (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => x * deriv (fun x => f x y) x

noncomputable def mPolyDy (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => y * deriv (fun y => f x y) y

noncomputable def mPolySx (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => ∫ t in (0 : ℝ)..x, f t y / t

noncomputable def mPolySy (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => ∫ t in (0 : ℝ)..y, f x t / t

noncomputable def mPolyJ (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x _ => f x x

noncomputable def mPolyQ (a : ℤ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => x ^ (a : ℤ) * f x y

noncomputable def mPolyDxInt (n : ℤ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  if 0 ≤ n then mPolyDx^[n.toNat] f else mPolySx^[(-n).toNat] f

noncomputable def mPolyDyInt (n : ℤ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  if 0 ≤ n then mPolyDy^[n.toNat] f else mPolySy^[(-n).toNat] f

noncomputable def evalNatFinsupp (a : Finsupp (ℕ × ℕ) ℝ) (x y : ℝ) : ℝ :=
  ∑ p ∈ a.support, a p * x ^ p.1 * y ^ p.2

noncomputable def applyNatOps (a : Finsupp (ℕ × ℕ) ℝ)
    (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => ∑ p ∈ a.support, a p * (mPolyDx^[p.1] (mPolyDy^[p.2] f)) x y

noncomputable def evalIntFinsupp (a : Finsupp (ℤ × ℤ) ℝ) (x y : ℝ) : ℝ :=
  ∑ p ∈ a.support, a p * x ^ (p.1 : ℤ) * y ^ (p.2 : ℤ)

noncomputable def applyIntOps (a : Finsupp (ℤ × ℤ) ℝ)
    (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x y => ∑ p ∈ a.support, a p * (mPolyDxInt p.1 (mPolyDyInt p.2 f)) x y

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a : Finsupp (ℕ × ℕ) ℝ),
    degreeIndexFun G (fun x y => evalNatFinsupp a x y) =
      applyNatOps a (mPolyFun G) 1 1

def claim_2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (a : Finsupp (ℤ × ℤ) ℝ),
    degreeIndexFun G (fun x y => evalIntFinsupp a x y) =
      applyIntOps a (mPolyFun G) 1 1

def claim_3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r s k : ℕ) (a : ℤ), 1 ≤ k →
    degreeIndexFun G (fun x y => x ^ r * y ^ s / (x + y + (a : ℝ)) ^ k) =
      (mPolySx^[k] (mPolyQ a (mPolyJ (mPolyDx^[r] (mPolyDy^[s] (mPolyFun G)))))) 1 1

end Audit.A4301
