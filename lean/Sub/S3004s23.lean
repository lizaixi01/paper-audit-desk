import Mathlib
import Audit.A3004
import Audit.A3004s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s23

open Audit.A3004 Audit.A3004s23

noncomputable def entry {K : Type} [Field K] (x : K) (i : Fin 3) (b : Bool) : K :=
  let v := ![x⁻¹, x, (1-x)⁻¹] i
  if b then v else 1-v

theorem flip {K : Type} [Field K] (x : K) (i : Fin 3) (b : Bool) :
    1 - entry x i b = entry x i (!b) := by
  cases b <;> simp [entry]

-- At 3 the three reciprocal pairs among the six entries are distinct.
-- Each reciprocal relation there is an identity for all admissible x.
theorem liftFactor {K : Type} [Field K] (x : K) (hx : x ≠ 0) (hb : 1-x ≠ 0)
    (i j : Fin 3) (a b : Bool)
    (h : 1 - entry (3:ℚ) i a * entry (3:ℚ) j b = 0) :
    1 - entry x i a * entry x j b = 0 := by
  fin_cases i <;> fin_cases j <;> cases a <;> cases b <;>
    norm_num [entry] at h <;> norm_num [entry] <;> field_simp <;> ring

noncomputable def prodAt {K : Type} [Field K] (x : K) (s : Equiv.Perm (Fin 3))
    (sign : Fin 3 → Bool) : K :=
  let y := fun i => entry x (s i) (sign (s i))
  (1 - y 0 * (1 - y 1)) * (1 - (1 - y 0) * (1 - y 1)) *
  (1 - y 0 * (1 - y 2)) * (1 - (1 - y 0) * (1 - y 2)) *
  (1 - y 1 * (1 - y 2)) * (1 - (1 - y 1) * (1 - y 2))

theorem liftProduct {K : Type} [Field K] (x : K) (hx : x ≠ 0) (hb : 1-x ≠ 0)
    (s : Equiv.Perm (Fin 3)) (sign : Fin 3 → Bool)
    (h : prodAt (3:ℚ) s sign = 0) : prodAt x s sign = 0 := by
  simp only [prodAt, flip, mul_eq_zero] at h ⊢
  exact h.imp (Or.imp (Or.imp (Or.imp (Or.imp
    (liftFactor x hx hb _ _ _ _) (liftFactor x hx hb _ _ _ _)) (liftFactor x hx hb _ _ _ _))
    (liftFactor x hx hb _ _ _ _)) (liftFactor x hx hb _ _ _ _)) (liftFactor x hx hb _ _ _ _)

theorem fromSign (x : ℚ) (s : Equiv.Perm (Fin 3)) (sign : Fin 3 → Bool)
    (h : Audit.A3004s23.claim_1) (hx : x ≠ 0) (hb : 1-x ≠ 0) : prodAt x s sign = 0 := by
  let e : Fin 3 → ℤ := fun i => if sign i then 1 else -1
  have he (i : Fin 3) : e i = 1 ∨ e i = -1 := by unfold e; split <;> simp
  have hs (i : Fin 3) : epsAct (e i) (![x⁻¹,x,(barT x)⁻¹] i) = entry x i (sign i) := by
    unfold e
    cases sign i <;> norm_num [epsAct,entry,barT]
  have v := h s e he x hx hb
  simp only [signedAct3,hs] at v
  exact v

theorem applyPerm {K : Type} [Field K] (x : K) (s : Equiv.Perm (Fin 3))
    (sign : Fin 3 → Bool) (h : Audit.A3004.claim_23)
    (hx : x ≠ 0) (hb : 1-x ≠ 0) : prodAt x s sign = 0 := by
  let e : Fin 3 → ℤˣ := fun i => if sign i then 1 else -1
  have hs (i : Fin 3) : (if e i = 1 then ![x⁻¹,x,(1-x)⁻¹] i else
      1 - ![x⁻¹,x,(1-x)⁻¹] i) = entry x i (sign i) := by
    unfold e
    cases sign i <;> simp [entry, show (-1:ℤˣ) ≠ 1 by decide]
  have v := h K x (s,e) hx hb
  dsimp only at v
  simp only [hs] at v
  exact v

theorem solution : Audit.A3004.claim_23 ↔ Audit.A3004s23.claim_1 := by
  constructor
  · intro h s e _ x hx hb
    let sign : Fin 3 → Bool := fun i => decide (e i ≠ -1)
    have hs (i : Fin 3) : epsAct (e i) (![x⁻¹,x,(barT x)⁻¹] i) = entry x i (sign i) := by
      by_cases he : e i = -1 <;> simp [sign,epsAct,he,entry,barT]
    simp only [signedAct3,hs]
    exact applyPerm x s sign h hx hb
  · intro h K _ x g hx hb
    let sign : Fin 3 → Bool := fun i => decide (g.2 i = 1)
    have hs (i : Fin 3) : (if g.2 i = 1 then ![x⁻¹,x,(1-x)⁻¹] i else
        1 - ![x⁻¹,x,(1-x)⁻¹] i) = entry x i (sign i) := by
      simp [sign,entry]
    dsimp only
    simp only [hs]
    exact liftProduct x hx hb g.1 sign (fromSign 3 g.1 sign h (by norm_num) (by norm_num))

end Sub.S3004s23
