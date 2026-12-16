import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3222s25

noncomputable def signedPathAdj (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if j.val = i.val + 1 ∨ i.val = j.val + 1 then
      if min i.val j.val < r then (-1 : ℝ) else 1
    else 0

def Jmat {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => if a = i ∧ b = j then (1 : ℝ) else 0

def Jfirst {n : ℕ} (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Jmat ⟨0, hn⟩ ⟨0, hn⟩

def Jlast {n : ℕ} (hn : 0 < n) : Matrix (Fin n) (Fin n) ℝ :=
  Jmat ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩

noncomputable def embedMat {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

noncomputable def misprintMat (m n r2 : ℕ) (hm : 0 < m) : Matrix (Fin m) (Fin m) ℝ :=
  embedMat (signedPathAdj n r2) + Jfirst hm + Jlast hm

def kronMat {α β γ δ : Type*} (A : Matrix α β ℝ) (B : Matrix γ δ ℝ) :
    Matrix (α × γ) (β × δ) ℝ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

noncomputable def adjGrid (m n r1 r2 : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun u v =>
    (if u.1 = v.1 then signedPathAdj n r2 u.2 v.2 else 0) +
    (if u.2 = v.2 then signedPathAdj m r1 u.1 v.1 else 0)

noncomputable def degGrid (m n r1 r2 : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.diagonal fun u =>
    ∑ v : Fin m × Fin n, if adjGrid m n r1 r2 u v ≠ 0 then (1 : ℝ) else 0

noncomputable def lapGrid (m n r1 r2 : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  degGrid m n r1 r2 - adjGrid m n r1 r2

noncomputable def avgDegGrid (m n r1 r2 : ℕ) : ℝ :=
  (∑ u : Fin m × Fin n, ∑ v : Fin m × Fin n,
    if adjGrid m n r1 r2 u v ≠ 0 then (1 : ℝ) else 0) / ((m : ℝ) * (n : ℝ))

noncomputable def spectrumOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Multiset ℝ := by
  classical
  exact if h : A.IsHermitian then Finset.univ.val.map (fun i => h.eigenvalues i) else 0

noncomputable def energyOf {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : ℝ :=
  ((spectrumOf A).map fun x => |x|).sum

noncomputable def lapEnergyOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (dbar : ℝ) : ℝ :=
  ((spectrumOf A).map fun x => |x - dbar|).sum

def nextFin {k : ℕ} (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ (by have h := t.2; omega)⟩

noncomputable def cycleProd {ι : Type*} [Fintype ι] {k : ℕ}
    (S : Matrix ι ι ℝ) (v : Fin k → ι) : ℝ :=
  ∏ t : Fin k, S (v t) (v (nextFin t))

def balancedMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) : Prop :=
  ∀ (k : ℕ) (v : Fin k → ι), Function.Injective v →
    (∀ t : Fin k, S (v t) (v (nextFin t)) ≠ 0) →
    cycleProd S v = 1

def claim_1 : Prop :=
  ∀ (m n r1 r2 : ℕ) (hm : 0 < m) (hn : 0 < n), r1 ≤ m - 1 → r2 ≤ n - 1 →
    balancedMat (adjGrid m n r1 r2) ∧
    adjGrid m n r1 r2 =
      kronMat (signedPathAdj m r1) (1 : Matrix (Fin n) (Fin n) ℝ) +
      kronMat (1 : Matrix (Fin m) (Fin m) ℝ) (signedPathAdj n r2) ∧
    lapGrid m n r1 r2 =
      (4 : ℝ) • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) -
      kronMat (misprintMat m n r2 hm)
        (1 : Matrix (Fin n) (Fin n) ℝ) -
      kronMat (1 : Matrix (Fin m) (Fin m) ℝ)
        (signedPathAdj n r2 + Jfirst hn + Jlast hn) ∧
    spectrumOf (adjGrid m n r1 r2) =
      (Finset.univ.product Finset.univ).val.map (fun p : Fin m × Fin n =>
        2 * (Real.cos (Real.pi * ((p.1.val + 1 : ℝ) / ((m : ℝ) + 1))) +
               Real.cos (Real.pi * ((p.2.val + 1 : ℝ) / ((n : ℝ) + 1))))) ∧
    energyOf (adjGrid m n r1 r2) =
      2 * ∑ i : Fin m, ∑ j : Fin n,
        |Real.cos (Real.pi * ((i.val + 1 : ℝ) / ((m : ℝ) + 1))) +
         Real.cos (Real.pi * ((j.val + 1 : ℝ) / ((n : ℝ) + 1)))| ∧
    spectrumOf (lapGrid m n r1 r2) =
      (Finset.univ.product Finset.univ).val.map (fun p : Fin m × Fin n =>
        2 * (2 + Real.cos (Real.pi * ((p.1.val + 1 : ℝ) / (m : ℝ))) +
               Real.cos (Real.pi * ((p.2.val + 1 : ℝ) / (n : ℝ))))) ∧
    (spectrumOf (lapGrid m n r1 r2)).count 0 = 1 ∧
    (∀ x ∈ spectrumOf (lapGrid m n r1 r2), x ≠ 0 → 0 < x) ∧
    lapEnergyOf (lapGrid m n r1 r2) (avgDegGrid m n r1 r2) =
      2 * ∑ i : Fin m, ∑ j : Fin n,
        |Real.cos (Real.pi * ((i.val + 1 : ℝ) / (m : ℝ))) +
         Real.cos (Real.pi * ((j.val + 1 : ℝ) / (n : ℝ))) -
         (1 : ℝ) / (m : ℝ) - (1 : ℝ) / (n : ℝ)|

end Audit.A3222s25
