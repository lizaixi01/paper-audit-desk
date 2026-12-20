import Audit.A5570
import Audit.A5570s1
import Mathlib.Order.GaloisConnection.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8762

open Audit.A5570 Audit.A5570.DQ

theorem hasAdjoint {T : Type} [CompleteLattice T] (f : T → T)
    (hf : ∀ S : Set T, f (sSup S) = sSup (f '' S)) :
    ∃ g : T → T, GaloisConnection f g := by
  have mono : Monotone f := by
    intro x y h
    have hs : sSup (Set.Iic y) = y := le_antisymm
      (sSup_le fun _ hz => hz) (le_sSup (Set.mem_Iic.mpr le_rfl))
    have he := hf (Set.Iic y)
    rw [hs] at he
    exact (le_sSup (Set.mem_image_of_mem f (Set.mem_Iic.mpr h))).trans_eq he.symm
  refine ⟨fun y => sSup {z | f z ≤ y}, ?_⟩
  intro x y
  constructor
  · exact fun h => le_sSup (s := {z | f z ≤ y}) h
  · intro h
    apply (mono h).trans
    rw [hf]
    exact sSup_le fun _ ⟨_, hz, e⟩ => e ▸ hz

theorem solution : Audit.A5570.claim_1 ↔ Audit.A5570s1.claim_1 := by
  constructor
  · intro original T lattice monoid left right p q r
    choose L hL using fun b : T => hasAdjoint (fun a => a * b) (right b)
    choose R hR using fun a : T => hasAdjoint (fun b => a * b) (left a)
    let instDQ : DQ T := {
      toCompleteLattice := lattice
      toMonoid := monoid
      ql := fun c b => L b c
      qr := R
      la := fun a b c => hL b a c
      ra := fun a b c => hR a b c }
    obtain ⟨_, _, el, er, hl, hr⟩ := original T p q r Unit (fun _ => p)
    rw [← el, ← er]
    exact ⟨hl, hr⟩
  · intro second T inst a b c I f
    have left (x : T) : GaloisConnection (fun y => x * y) (qr x) :=
      fun y z => ra x y z
    have right (y : T) : GaloisConnection (fun x => x * y) (fun z => ql z y) :=
      fun x z => la x y z
    have adj := second T (fun x _ => (left x).l_sSup_eq_sSup_image)
      (fun y _ => (right y).l_sSup_eq_sSup_image)
    have el : ql c b = sSup {x : T | x * b ≤ c} :=
      eq_of_forall_le_iff fun x => (la x b c).symm.trans (adj x b c).1
    have er : qr a c = sSup {x : T | a * x ≤ c} :=
      eq_of_forall_le_iff fun x => (ra a x c).symm.trans (adj a x c).2
    refine ⟨(left a).l_iSup, (right b).l_iSup, el, er, ?_⟩
    rw [el, er]
    exact adj a b c

end Sub.S8762
