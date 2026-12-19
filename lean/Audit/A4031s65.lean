import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s65

open scoped BigOperators

noncomputable def deg {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card

noncomputable def indPoly {n : ℕ} (G : SimpleGraph (Fin n)) (lam : ℝ) : ℝ := by
  classical
  exact Finset.sum ((Finset.univ : Finset (Fin n)).powerset.filter
    (fun I : Finset (Fin n) => G.IsIndepSet (I : Set (Fin n)))) (fun I => lam ^ I.card)

noncomputable def HasDegreeDist {n : ℕ} (G : SimpleGraph (Fin n)) (ρ : ℕ → ℚ) : Prop := by
  classical
  exact ∀ i : ℕ,
    (((Finset.univ : Finset (Fin n)).filter (fun v : Fin n => deg G v = i)).card : ℚ) =
      ρ i * (n : ℚ)

noncomputable def fmax (lam : ℝ) (ρ : ℕ →₀ ℚ) : ℝ :=
  sSup { x : ℝ |
    ∃ n : ℕ, 0 < n ∧ ∃ G : SimpleGraph (Fin n),
      HasDegreeDist G (fun i : ℕ => ρ i) ∧
      x = Real.rpow (indPoly G lam) (1 / (n : ℝ)) }

noncomputable def posSupport (ρ : ℕ →₀ ℚ) : Finset ℕ :=
  ρ.support.filter (fun i : ℕ => 0 < i)

noncomputable def delta (ρ : ℕ →₀ ℚ) : ℤ :=
  if h : (posSupport ρ).Nonempty then ((posSupport ρ).min' h : ℤ) else -1

noncomputable def Delta (ρ : ℕ →₀ ℚ) : ℤ :=
  if h : (posSupport ρ).Nonempty then ((posSupport ρ).max' h : ℤ) else -1

noncomputable def nonneg (ρ : ℕ →₀ ℚ) : Prop := ∀ i : ℕ, 0 ≤ ρ i

noncomputable def upd2 (ρ : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  ρ - Finsupp.single ((delta ρ).toNat) (ρ ((delta ρ).toNat)) -
    Finsupp.single ((Delta ρ).toNat)
      (((delta ρ : ℚ) / (Delta ρ : ℚ)) * ρ ((delta ρ).toNat))

noncomputable def upd3 (ρ : ℕ →₀ ℚ) : ℕ →₀ ℚ :=
  ρ - Finsupp.single ((delta ρ).toNat)
      (((Delta ρ : ℚ) / (delta ρ : ℚ)) * ρ ((Delta ρ).toNat)) -
    Finsupp.single ((Delta ρ).toNat) (ρ ((Delta ρ).toNat))

noncomputable def PK (a b : ℕ) (lam : ℝ) : ℝ :=
  Real.rpow (1 + lam) (a : ℝ) + Real.rpow (1 + lam) (b : ℝ) - 1

def claim_1 : Prop :=
  ∀ (lam : ℝ) (ρ : ℕ →₀ ℚ),
    0 < lam → nonneg ρ →
    let d := delta ρ
    let D := Delta ρ
    (d = -1 → fmax lam ρ = Real.rpow 2 ((ρ 0 : ℚ) : ℝ)) ∧
    (d ≠ -1 →
      (d : ℚ) * ρ (d.toNat) ≤ (D : ℚ) * ρ (D.toNat) →
      nonneg (upd2 ρ) →
      fmax lam ρ =
        Real.rpow (PK d.toNat D.toNat lam)
          (((ρ (d.toNat) : ℚ) : ℝ) / ((D : ℚ) : ℝ)) * fmax lam (upd2 ρ)) ∧
    (d ≠ -1 →
      (D : ℚ) * ρ (D.toNat) ≤ (d : ℚ) * ρ (d.toNat) →
      nonneg (upd3 ρ) →
      fmax lam ρ =
        Real.rpow (PK d.toNat D.toNat lam)
          (((ρ (D.toNat) : ℚ) : ℝ) / ((d : ℚ) : ℝ)) * fmax lam (upd3 ρ))

end Audit.A4031s65
