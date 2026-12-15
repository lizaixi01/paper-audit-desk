import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3041s3

def wordEval {k : ℕ} (w : List (Fin k ⊕ Fin k)) : FreeGroup (Fin k) :=
  (w.map (fun s => Sum.elim FreeGroup.of (fun i => (FreeGroup.of i)⁻¹) s)).prod

def primitiveIn {k : ℕ} (J : Subgroup (FreeGroup (Fin k))) (w : FreeGroup (Fin k)) : Prop :=
  w ∈ J ∧ ∃ (ι : Type) (i0 : ι) (e : FreeGroup ι ≃* J),
    ((e (FreeGroup.of i0) : FreeGroup (Fin k)) = w)

noncomputable def rankSubgroup {k : ℕ} (J : Subgroup (FreeGroup (Fin k))) : WithTop ℕ :=
  ⨅ (n : ℕ) (_ : Nonempty (FreeGroup (Fin n) ≃* J)), (n : WithTop ℕ)

noncomputable def primRank (k : ℕ) (w : FreeGroup (Fin k)) : WithTop ℕ :=
  ⨅ (J : Subgroup (FreeGroup (Fin k))) (_ : w ∈ J) (_ : ¬ primitiveIn J w),
    rankSubgroup J

noncomputable def bkm (k : ℕ) (m : WithTop ℕ) (t : ℕ) : ℕ :=
  Nat.card { w : List (Fin k ⊕ Fin k) // w.length = t ∧ primRank k (wordEval w) = m }

def claim_1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (Filter.Tendsto
      (fun t : ℕ => ((bkm k 0 t : ℝ) ^ ((t : ℝ)⁻¹)))
      (Filter.atTop ⊓ Filter.principal {t : ℕ | Even t})
      (nhds (2 * Real.sqrt (2 * (k : ℝ) - 1)))) ∧
    (∀ m : ℕ, 1 ≤ m → m ≤ k →
      Filter.Tendsto
        (fun t : ℕ => ((bkm k (m : WithTop ℕ) t : ℝ) ^ ((t : ℝ)⁻¹)))
        Filter.atTop
        (nhds
          (if 2 * (m : ℝ) - 1 ≤ Real.sqrt (2 * (k : ℝ) - 1) then
            2 * Real.sqrt (2 * (k : ℝ) - 1)
          else
            2 * (m : ℝ) - 1 + (2 * (k : ℝ) - 1) / (2 * (m : ℝ) - 1)))) ∧
    (Filter.Tendsto
      (fun t : ℕ => ((bkm k ⊤ t : ℝ) ^ ((t : ℝ)⁻¹)))
      Filter.atTop
      (nhds (2 * (k : ℝ) - 2 + 2 / (2 * (k : ℝ) - 3))))

end Audit.A3041s3
