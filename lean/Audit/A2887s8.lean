import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s8

noncomputable def cumRow (d : ℕ) (lam : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin d => j < i), lam j

noncomputable def rowIdx (d : ℕ) (lam : Fin d → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin d => cumRow d lam i ≤ k)).card - 1

noncomputable def colIdx (d : ℕ) (lam : Fin d → ℕ) (k : ℕ) : ℕ :=
  k - (Finset.univ.filter (fun i : Fin d => cumRow d lam i ≤ k)).sup (cumRow d lam)

noncomputable def rowGroup (d n : ℕ) (lam : Fin d → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun t => ∀ k : Fin n, rowIdx d lam (t k).val = rowIdx d lam k.val)

noncomputable def colGroup (d n : ℕ) (lam : Fin d → ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun t => ∀ k : Fin n, colIdx d lam (t k).val = colIdx d lam k.val)

noncomputable def permAct (d n : ℕ) (t : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ := fun b => v (fun i => b (t i))

noncomputable def pAct (d n : ℕ) (lam : Fin d → ℕ) (v : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  ∑ t ∈ rowGroup d n lam, permAct d n t v

noncomputable def qAct (d n : ℕ) (lam : Fin d → ℕ) (v : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ :=
  ∑ t ∈ colGroup d n lam, (Equiv.Perm.sign t : ℤ) • permAct d n t v

noncomputable def yAct (d n : ℕ) (lam : Fin d → ℕ) (v : (Fin n → Fin d) → ℂ) :
    (Fin n → Fin d) → ℂ := qAct d n lam (pAct d n lam v)

noncomputable def fZero (d n : ℕ) (hd : 0 < d) (lam : Fin d → ℕ) :
    (Fin n → Fin d) → ℂ :=
  fun b =>
    if b = (fun k => if h : rowIdx d lam k.val < d then ⟨rowIdx d lam k.val, h⟩
      else ⟨0, hd⟩) then 1 else 0

noncomputable def l2norm (d n : ℕ) (v : (Fin n → Fin d) → ℂ) : ℝ :=
  Real.sqrt (∑ a : Fin n → Fin d, Complex.normSq (v a))

noncomputable def vacLambda (d n : ℕ) (hd : 0 < d) (lam : Fin d → ℕ) :
    (Fin n → Fin d) → ℂ :=
  (1 / (l2norm d n (yAct d n lam (fZero d n hd lam)) : ℝ) : ℂ) •
    yAct d n lam (fZero d n hd lam)

noncomputable def rowFactProd (d : ℕ) (lam : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ((lam i).factorial : ℝ)

noncomputable def colPowProd (d : ℕ) (lam : Fin d → ℕ) : ℝ :=
  ∏ i : Fin d, ((i.val + 1 : ℝ) ^
    (lam i - if h : i.val + 1 < d then lam ⟨i.val + 1, h⟩ else 0))

noncomputable def claim_1 : Prop :=
  ∀ (d n : ℕ) (hd : 0 < d) (lam : Fin d → ℕ),
    (∀ i : Fin d, ∀ h : i.val + 1 < d, lam ⟨i.val + 1, h⟩ ≤ lam i) →
    (∑ i : Fin d, lam i) = n →
    vacLambda d n hd lam =
      ((1 / (rowFactProd d lam * Real.sqrt (colPowProd d lam)) : ℝ) : ℂ) •
        yAct d n lam (fZero d n hd lam)

end Audit.A2887s8
