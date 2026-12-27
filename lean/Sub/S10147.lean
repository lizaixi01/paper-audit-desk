import Audit.A9807
import Audit.A9807s1
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10147

open Equiv Equiv.Perm
open scoped Classical

theorem fixCount50 (m : ℕ) [NeZero m] (h : Even m) :
    Fintype.card (Function.fixedPoints (Equiv.neg (ZMod m))) = 2 := by
  have hm : m ≠ 0 := NeZero.ne m
  have hel : 2 * (m/2) = m := by obtain ⟨v,hv⟩ := h; omega
  let x : ZMod m := ((m / 2 : ℕ) : ZMod m)
  have hx : x.val = m/2 := ZMod.val_cast_of_lt (by omega)
  have hx0 : x ≠ 0 := by
    intro he
    rw [he,ZMod.val_zero] at hx
    omega
  have heq : Function.fixedPoints (Equiv.neg (ZMod m)) = ({0,x} : Set (ZMod m)) := by
    ext a
    change -a = a ↔ a ∈ ({0,x} : Set (ZMod m))
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    by_cases ha : a = 0
    · simp [ha]
    rw [or_iff_right ha]
    have hi : ∀ a b : ZMod m, a = b ↔ a.val = b.val :=
      fun a b => (ZMod.val_injective m).eq_iff.symm
    rw [hi (-a) a,ZMod.neg_val,ite_eq_right ha,hi a x,hx]
    omega
  rw [Set.fintypeCard_eq_ncard,heq]
  exact Set.ncard_pair hx0.symm

theorem negEven50 (q : ℕ) [NeZero (q - 1)] (ho : Odd q) :
    sign (Equiv.neg (ZMod (q-1))) = (-1 : ℤˣ)^((q+1)/2) := by
  have hn : q-1 ≠ 0 := NeZero.ne _
  have hl : Even (q-1) := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨k,by omega⟩
  have hs : (Equiv.neg (ZMod (q-1))) ^ 2 = 1 := by
    ext i
    change -(-i) = i
    exact neg_neg i
  obtain ⟨k,hk⟩ := ho
  rw [sign_of_pow_two_eq_one hs,fixCount50 _ hl,ZMod.card,
    show (q+1)/2 = (q-1-2)/2+2 by omega,pow_add]
  simp

theorem moveSign50 (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (q : ℕ) [NeZero (q-1)] (hc : Fintype.card K = q) :
    sign (Equiv.inv Kˣ) = sign (Equiv.neg (ZMod (q - 1))) := by
  have hcard : Nat.card Kˣ = Nat.card (Multiplicative (ZMod (q-1))) := by
    change Nat.card Kˣ = Nat.card (ZMod (q-1))
    rw [Nat.card_units,Nat.card_eq_fintype_card,hc,Nat.card_zmod]
  let u : Kˣ ≃* Multiplicative (ZMod (q-1)) := mulEquivOfCyclicCardEq hcard
  let e : Kˣ ≃ ZMod (q-1) := u.toEquiv.trans Multiplicative.toAdd
  have h : e.permCongr (Equiv.inv Kˣ) = Equiv.neg (ZMod (q-1)) := by
    apply Perm.ext
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [Equiv.permCongr_apply,e.symm_apply_apply]
    change (u a⁻¹).toAdd = -(u a).toAdd
    rw [map_inv]
    rfl
  rw [← h,sign_permCongr]

theorem transport50 (K L : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field L] [Fintype L] [DecidableEq L] (hc : Fintype.card K = Fintype.card L) :
    sign (Equiv.inv Kˣ) = sign (Equiv.inv Lˣ) := by
  have hcard : Nat.card Kˣ = Nat.card Lˣ := by
    rw [Nat.card_units,Nat.card_units,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,hc]
  let u : Kˣ ≃* Lˣ := mulEquivOfCyclicCardEq hcard
  have h : u.toEquiv.permCongr (Equiv.inv Kˣ) = Equiv.inv Lˣ := by
    apply Perm.ext
    intro x
    obtain ⟨a,rfl⟩ := u.toEquiv.surjective x
    rw [Equiv.permCongr_apply,u.toEquiv.symm_apply_apply]
    exact map_inv u a
  rw [← h,sign_permCongr]

universe u
theorem solution : Audit.A9807.claim_1.{u} ↔ Audit.A9807s1.claim_1 := by
  constructor
  · intro h K k ft de q nq hq ho _
    let : Field (ULift.{u} K) := (Equiv.ulift : ULift.{u} K ≃ K).field
    have hcard : Fintype.card (ULift.{u} K) = Fintype.card K :=
      Fintype.card_congr Equiv.ulift
    have a := h (ULift.{u} K) q (hcard.trans hq)
    exact ⟨(transport50 K (ULift.{u} K) hcard.symm).trans a.1,a.2 ho⟩
  · intro h K k ft de q nq hq
    by_cases hp : Odd q ∧ q % 3 = 2
    · let e := (Fintype.equivFin K).symm
      let := e.field
      have hc : Fintype.card (Fin (Fintype.card K)) = Fintype.card K := Fintype.card_fin _
      obtain ⟨a,b⟩ := h (Fin (Fintype.card K)) q (hc.trans hq) hp.1 hp.2
      exact ⟨(transport50 K _ hc.symm).trans a,fun _ => b⟩
    · exact ⟨moveSign50 K q hq,negEven50 q⟩

end Sub.S10147
