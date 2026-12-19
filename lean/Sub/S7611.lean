import Mathlib
import Audit.A4985
import Audit.A4985s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7611

open Audit.A4985 Audit.A4985s29

theorem order_table : ∀ x y : Fin 10, Audit.A4985s29.below x y ↔ (⟨x⟩ : D21) ≤ (⟨y⟩ : D21) := by
  unfold Audit.A4985s29.below
  decide +kernel

theorem transport_uni : Uni e21 full21 ↔ Audit.A4985s29.claim_1 := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x y
      exact congrArg Dot.id (h.comm ⟨x⟩ trivial ⟨y⟩ trivial)
    · intro x y z
      exact congrArg Dot.id (h.assoc ⟨x⟩ trivial ⟨y⟩ trivial ⟨z⟩ trivial)
    · intro x y z le
      exact (order_table _ _).mpr (h.toRegular.incL (x:=⟨x⟩) (y:=⟨y⟩) (z:=⟨z⟩)
        trivial trivial trivial ((order_table _ _).mp le))
    · intro x y z le
      exact (order_table _ _).mpr (h.inc ⟨z⟩ trivial ⟨x⟩ trivial ⟨y⟩ trivial
        ((order_table _ _).mp le))
    intro x
    have e := h.unit ⟨x⟩ trivial
    exact ⟨congrArg Dot.id e,congrArg Dot.id ((h.comm ⟨x⟩ trivial e21 trivial).trans e)⟩
  rintro ⟨comm,assoc,_,mon,unit⟩
  exact ⟨⟨⟨fun _ _ _ _ => trivial,
    fun x _ y _ => dot_inj (comm x.id y.id),
    fun x _ y _ z _ => dot_inj (assoc x.id y.id z.id)⟩,
    fun x _ y _ z _ hyz => (order_table _ _).mp (mon y.id z.id x.id ((order_table _ _).mpr hyz))⟩,
    trivial, fun x _ => dot_inj (unit x.id).1⟩

-- The restriction of the operation to the lower interval is a local uninorm:
-- monotonicity gives closure since rho is idempotent. Neutrality supplies the
-- e-row of the small table, and all remaining printed entries agree directly.
theorem recover_base (h : Uni e21 full21) : pairMatch e21 r21 q21 base21 full21 labels21 := by
  refine ⟨full21,?_,?_,?_⟩
  · apply certifyLocal
    · intro x y hx hy
      have a := h.toRegular.incL (x:=x) (y:=r21) (z:=y) trivial trivial trivial hx
      have b := h.inc r21 trivial y trivial r21 trivial hy
      have c : full21 r21 r21 = r21 := by decide +kernel
      exact ⟨a.trans (b.trans_eq c),h.comm x trivial y trivial⟩
    · exact fun x y z _ _ _ => h.assoc x trivial y trivial z trivial
    · exact fun x y z _ _ _ => h.inc x trivial y trivial z trivial
    · decide +kernel
    exact fun x _ => h.unit x trivial
  · have row : ∀ y : D21, labels21 y.id = true → base21 e21 y = y := by decide +kernel
    have rest : ∀ x y : Fin 10, x.val < 5 → y.val < 5 →
        x ≠ 2 → small21 x y = big21 x y := by
      intro x
      fin_cases x <;> decide +kernel
    intro x y hx hy
    by_cases e : x = e21
    · subst x; exact (row _ hy).trans (h.unit _ trivial).symm
    exact dot_inj (rest x.id y.id (of_decide_eq_true hx) (of_decide_eq_true hy)
      (fun eq => e (dot_inj eq)))
  have cross : ∀ x y : D21, x ≤ r21 → ¬y ≤ r21 →
      (x ≤ e21 → full21 x y = y) ∧ (¬x ≤ e21 → full21 x y = ⊤) := by
    rintro ⟨x⟩
    fin_cases x <;> decide +kernel
  have other : ∀ x y : D21, ¬x ≤ r21 → ¬y ≤ r21 →
      full21 x y = ⊤ ∧ (farPair e21 r21 x ∧ farPair e21 r21 y → x ⊔ y ⊔ q21 = ⊤) := by
    have far : ∀ x : D21, farPair e21 r21 x → x = ⟨6⟩ := by
      unfold farPair sideways
      decide +kernel
    have ent : ∀ x y : D21, ¬x ≤ r21 → ¬y ≤ r21 → full21 x y = ⊤ := by
      rintro ⟨x⟩
      fin_cases x <;> decide +kernel
    intro x y hx hy
    refine ⟨ent x y hx hy,?_⟩
    rintro ⟨a,b⟩
    rw [far _ a,far _ b]
    decide +kernel
  have eq (x y : D21) (hx : x ≤ r21) (hy : ¬y ≤ r21) : full21 x y = crossUnit e21 x y := by
    unfold crossUnit
    split
    · exact (cross x y hx hy).1 (by assumption)
    exact (cross x y hx hy).2 (by assumption)
  funext x y
  unfold formula expand
  split_ifs with hx hy hy
  · rfl
  · exact eq _ _ hx hy
  · exact (h.comm _ trivial _ trivial).trans (eq _ _ hy hx)
  obtain ⟨a,b⟩ := other x y hx hy
  unfold outside
  split
  · exact a.trans (b (by assumption)).symm
  exact a

theorem solution : Audit.A4985.claim_29 ↔ Audit.A4985s29.claim_1 :=
  ⟨fun h => transport_uni.mp h.2,fun h =>
    let u := transport_uni.mpr h
    ⟨recover_base u,u⟩⟩

end Sub.S7611
