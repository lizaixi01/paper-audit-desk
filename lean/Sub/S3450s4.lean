import Mathlib
import Audit.A3450
import Audit.A3450s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s4

open Audit.A3450 Audit.A3450s4 Finset

private theorem maxEqual {X : Type} {r : ℕ} (hr : 0 < r) (φ : Fin r → X → ℝ) (x : X) :
    max_family r φ x = maxFun r hr φ x := by
  unfold max_family maxFun
  apply IsGreatest.csSup_eq
  have hn : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩, mem_univ _⟩
  constructor
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' hn (fun i => φ i x)
    exact ⟨i, hi⟩
  · rintro _ ⟨i, rfl⟩
    exact le_sup' (fun i => φ i x) (mem_univ i)

private theorem normData {X : Type} (p : Seminorm ℝ (X → ℝ)) (h : ∀ f, p f = 0 → f = 0) :
    is_norm p := by
  refine ⟨apply_nonneg p, fun f => ⟨h f, ?_⟩, ?_, map_add_le_add p⟩
  · rintro rfl
    exact map_zero p
  · intro a f
    change p (a • f) = |a| * p f
    rw [map_smul_eq_mul, Real.norm_eq_abs]

theorem solution : Audit.A3450.claim_4 ↔ Audit.A3450s4.claim_1 := by
  constructor
  · intro h X _ ε η r he ht hr μ ν n hμ hν hn hb
    let p : Seminorm ℝ (X → ℝ) := Seminorm.of n hn.2.2.2
      (fun a f => by rw [Real.norm_eq_abs]; exact hn.2.2.1 a f)
    refine h X ε η r hr he ht μ ν hμ hν p (fun f => (hn.2.1 f).mp) ?_
    intro φ hφ
    have ha := hb φ hφ
    simp only [maxEqual hr] at ha
    exact ha
  · intro h X _ ε η r hr he ht μ ν hμ hν p hp hb
    refine h X ε η r he ht hr μ ν p hμ hν (normData p hp) ?_
    intro φ hφ
    simp only [maxEqual hr]
    exact hb φ hφ

end Sub.S3450s4
