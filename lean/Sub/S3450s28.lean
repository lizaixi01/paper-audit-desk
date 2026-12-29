import Mathlib
import Audit.A3450
import Audit.A3450s28

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s28

open Finset Audit.A3450 Audit.A3450s28

private theorem mem {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (U : Finset X) :
    U ∈ (univ : Finset X).powersetCard t ↔ U.card = t := by
  simp [mem_powersetCard]

private theorem mean {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (F : Finset X → ℝ) :
    avg ((univ : Finset X).powersetCard t) F = tSubsetMean X t (fun U => F U.1) := by
  have count : ((univ : Finset X).powersetCard t).card =
      Fintype.card {U : Finset X // U.card = t} := by
    simpa using (sum_subtype _ (mem (X := X) t) (fun _ => (1 : ℕ)))
  unfold avg tSubsetMean
  rw [count, sum_subtype _ (mem t), div_eq_mul_inv, mul_comm]

private theorem tail {X : Type} [Fintype X] [DecidableEq X] (t : ℕ) (F : Finset X → ℝ)
    (l : ℝ) :
    avg ((univ : Finset X).powersetCard t)
      (fun U => if l ≤ |F U - avg ((univ : Finset X).powersetCard t) F| then (1 : ℝ) else 0) =
      tSubsetTail X t (fun U => F U.1) l := by
  rw [mean, mean]
  unfold tSubsetMean tSubsetTail
  simp only [sum_boole, tSubsetMean]

theorem solution : Audit.A3450.claim_28 ↔ Audit.A3450s28.claim_1 := by
  constructor
  · intro h X _ _ t c l hc hl ht hX F hf
    let w := fun U : Finset X => if hU : U.card = t then F ⟨U,hU⟩ else 0
    have hw : (fun U : {U : Finset X // U.card = t} => w U.1) = F := by
      funext U
      simp [w,U.property]
    rw [← hw, ← tail]
    apply h X t ht hX c l hc hl w
    intro U hu V hv hint
    have u := (mem t U).mp hu
    have v := (mem t V).mp hv
    simpa only [w, dif_pos u, dif_pos v] using hf ⟨U,u⟩ ⟨V,v⟩ hint
  · intro h X _ _ t ht hX c l hc hl F hf
    rw [tail]
    refine h X t c l hc hl ht hX (fun U => F U.1) ?_
    exact fun U V => hf U.1 ((mem t U.1).mpr U.2) V.1 ((mem t V.1).mpr V.2)

end Sub.S3450s28
