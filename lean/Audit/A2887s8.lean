import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s8

noncomputable def rowIdx (d : ℕ) (lam : Fin d → ℕ) (p : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin d =>
    (∑ j : Fin d, if j.val ≤ i.val then lam j else 0) ≤ p)).card

noncomputable def colIdx (d : ℕ) (lam : Fin d → ℕ) (p : ℕ) : ℕ :=
  p - ∑ j : Fin d, if j.val < rowIdx d lam p then lam j else 0

noncomputable def f0vec (d n : ℕ) (lam : Fin d → ℕ) : (Fin n → Fin d) → ℂ :=
  fun a => if (∀ p : Fin n, (a p).val = rowIdx d lam p.val) then 1 else 0

noncomputable def permAct (d n : ℕ) (τ : Equiv.Perm (Fin n)) (ψ : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ := fun a => ψ (fun i => a (τ i))

noncomputable def rowGroup (d n : ℕ) (lam : Fin d → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun τ => ∀ p : Fin n, rowIdx d lam (τ p).val = rowIdx d lam p.val)

noncomputable def colGroup (d n : ℕ) (lam : Fin d → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun τ => ∀ p : Fin n, colIdx d lam (τ p).val = colIdx d lam p.val)

noncomputable def pOp (d n : ℕ) (lam : Fin d → ℕ) (ψ : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  ∑ σ ∈ rowGroup d n lam, permAct d n σ ψ

noncomputable def qOp (d n : ℕ) (lam : Fin d → ℕ) (ψ : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  ∑ τ ∈ colGroup d n lam, ((Equiv.Perm.sign τ : ℤ) : ℂ) • permAct d n τ ψ

noncomputable def yOp (d n : ℕ) (lam : Fin d → ℕ) (ψ : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  qOp d n lam (pOp d n lam ψ)

noncomputable def tensorNorm (d n : ℕ) (ψ : (Fin n → Fin d) → ℂ) : ℝ :=
  Real.sqrt (∑ a : Fin n → Fin d, Complex.normSq (ψ a))

noncomputable def vacuumVec (d n : ℕ) (lam : Fin d → ℕ) : (Fin n → Fin d) → ℂ :=
  ((tensorNorm d n (yOp d n lam (f0vec d n lam)))⁻¹ : ℝ) • yOp d n lam (f0vec d n lam)

noncomputable def lamNext (d : ℕ) (lam : Fin d → ℕ) (i : Fin d) : ℕ :=
  if h : i.val + 1 < d then lam ⟨i.val + 1, h⟩ else 0

noncomputable def normConst (d : ℕ) (lam : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ((lam i).factorial : ℝ) *
    Real.sqrt (((i.val + 1 : ℕ) : ℝ) ^ (lam i - lamNext d lam i))

def claim_1 : Prop :=
  ∀ (d n : ℕ) (lam : Fin d → ℕ),
    (∀ i j : Fin d, i.val ≤ j.val → lam j ≤ lam i) →
    (∑ i : Fin d, lam i) = n →
    vacuumVec d n lam = ((normConst d lam)⁻¹ : ℝ) • yOp d n lam (f0vec d n lam)

end Audit.A2887s8
