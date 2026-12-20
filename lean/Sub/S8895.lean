import Mathlib
import Audit.A4765
import Audit.A4765s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8895

open Audit.A4765

theorem d3_inf_bridge (x y : D3) :
    x ⊓ y = (⟨heThree.m x.id y.id⟩ : D3) := rfl

theorem d3_le_bridge (x y : D3) :
    (x ≤ y) ↔ heThree.le x.id y.id := Iff.rfl

theorem d3_top_bridge : (⊤ : D3) = ⟨9⟩ := rfl

theorem d3_bot_bridge : (⊥ : D3) = ⟨0⟩ := rfl

def finiteInside (a b x y : Fin 10) : Prop :=
  ((heThree.le a x ∧ ¬heThree.le x a) ∧ heThree.le x b) ∧
  ((heThree.le a y ∧ ¬heThree.le y a) ∧ heThree.le y b)

theorem low_inf_image (x y : D3) :
    lowMap x ⊓ lowMap y ∈ lowMap '' Set.Icc (⊥ : D3) ⟨2⟩ := by
  have h : ∀ i j : Fin 10, ∃ k : Fin 10,
      heThree.le 0 k ∧ heThree.le k 2 ∧
      (![0,0,1,0,0,0,0,0,0,0] k : Fin 10) =
        heThree.m (![0,0,1,0,0,0,0,0,0,0] i)
          (![0,0,1,0,0,0,0,0,0,0] j) := by decide +kernel
  obtain ⟨k, h0, h2, hk⟩ := h x.id y.id
  exact ⟨⟨k⟩, ⟨h0, h2⟩, dot_inj hk⟩

theorem low_local (x y : D3) :
    localInd (⊥ : D3) ⟨2⟩ lowMap x y = lowMap x ⊓ lowMap y := by
  apply le_antisymm
  · exact sSup_le fun _ h => h.2
  · apply le_sSup
    refine ⟨low_inf_image x y, ?_⟩
    change lowMap x ⊓ lowMap y ≤ lowMap x ⊓ lowMap y
    exact le_refl _

theorem construction_bridge (T : Fin 10 → Fin 10 → Fin 10) :
    exA.rules (op heThree T) ↔
      ∀ x y, T x y = Audit.A4765s38.constructed x y := by
  letI : DecidableRel (fun x y : D3 => x ≤ y) :=
    fun x y => inferInstanceAs (Decidable (heThree.le x.id y.id))
  have bridge : ∀ x y z : Fin 10,
      ((inside (⟨6⟩ : D3) ⊤ ⟨x⟩ ⟨y⟩ →
          (⟨z⟩ : D3) = (⟨x⟩ : D3) ⊓ ⟨y⟩) ∧
       (inside (⟨2⟩ : D3) ⟨6⟩ ⟨x⟩ ⟨y⟩ → (⟨z⟩ : D3) = ⟨2⟩) ∧
       (inside (⊥ : D3) ⟨2⟩ ⟨x⟩ ⟨y⟩ →
          (⟨z⟩ : D3) = lowMap ⟨x⟩ ⊓ lowMap ⟨y⟩) ∧
       (¬inside (⟨6⟩ : D3) ⊤ ⟨x⟩ ⟨y⟩ →
        ¬inside (⟨2⟩ : D3) ⟨6⟩ ⟨x⟩ ⟨y⟩ →
        ¬inside (⊥ : D3) ⟨2⟩ ⟨x⟩ ⟨y⟩ →
          (⟨z⟩ : D3) = (⟨x⟩ : D3) ⊓ ⟨y⟩)) ↔
      z = Audit.A4765s38.constructed x y := by
        simp only [inside, Set.mem_Ioc, lt_iff_le_not_ge, lowMap, act,
          d3_top_bridge, d3_bot_bridge, d3_le_bridge, d3_inf_bridge, Dot.mk.injEq]
        change ∀ x y z : Fin 10,
          ((finiteInside 6 9 x y → z = heThree.m x y) ∧
           (finiteInside 2 6 x y → z = 2) ∧
           (finiteInside 0 2 x y →
             z = heThree.m (![0,0,1,0,0,0,0,0,0,0] x)
               (![0,0,1,0,0,0,0,0,0,0] y)) ∧
           (¬finiteInside 6 9 x y → ¬finiteInside 2 6 x y →
            ¬finiteInside 0 2 x y → z = heThree.m x y)) ↔
          z = Audit.A4765s38.constructed x y
        intro x y z
        fin_cases x <;> fin_cases y <;>
          norm_num [finiteInside, heThree, Nat.testBit, Audit.A4765s38.constructed,
            Audit.A4765s38.meetPoint, Audit.A4765s38.level,
            Audit.A4765s38.lowerMap]
  unfold Bands.rules
  constructor
  · intro h x y
    have hxy := h (⟨x⟩ : D3) ⟨y⟩
    simp only [exA, Bands.lo, Nat.le_zero, forall_eq, ite_true, low_local] at hxy
    exact (bridge x y (T x y)).mp hxy
  · intro h ⟨x⟩ ⟨y⟩
    have hxy := h x y
    simp only [exA, Bands.lo, Nat.le_zero, forall_eq, ite_true, low_local]
    exact (bridge x y (T x y)).mpr hxy

theorem solution : Audit.A4765.claim_38 ↔ Audit.A4765s38.claim_1 := by
  change exA.rules (op heThree op7) ↔ _
  rw [construction_bridge]
  exact forall_congr' fun x => forall_congr' fun y => eq_comm

end Sub.S8895
