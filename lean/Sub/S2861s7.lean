import Mathlib
import Audit.A2861
import Audit.A2861s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2861s7

open Audit.A2861 Audit.A2861s7 Set

private theorem mappedInj {X Y : Type} (g : X → Y) (hg : Function.Injective g) :
    Function.Injective (Ultrafilter.map g) := by
  intro u v h
  apply Ultrafilter.ext
  intro s
  have a : g '' s ∈ u.map g ↔ g '' s ∈ v.map g := by rw [h]
  rwa [Ultrafilter.mem_map,Ultrafilter.mem_map,preimage_image_eq s hg] at a

private def addU {X : Type} [Add X] (U V : Ultrafilter X) : Ultrafilter X :=
  U.bind fun x => V.map (fun y => y + x)

private theorem moved {X Y : Type} [Add X] [Add Y] (f g k : X → Y)
    (a : ∀ x y, g y + f x = k (y + x)) (U V : Ultrafilter X) :
    addU (U.map f) (V.map g) = (addU U V).map k := by
  apply Ultrafilter.ext
  intro s
  change {x | {y | g y + f x ∈ s} ∈ V} ∈ U ↔ {x | {y | k (y + x) ∈ s} ∈ V} ∈ U
  simp only [a]

private def liftN (r n : ℕ) : ℕ+ := Nat.succPNat (n+r)

private theorem liftInj (r : ℕ) : Function.Injective (liftN r) := by
  intro a b eq
  have t := congrArg PNat.val eq
  simp only [liftN,Nat.succPNat_coe] at t
  omega

private theorem up (r s : ℕ) (U V : Ultrafilter ℕ) :
    pseudo (U.map (liftN r)) (V.map (liftN s)) =
    (pseudoSum U V).map (liftN (r+s+1)) := by
  apply moved (liftN r) (liftN s) (liftN (r+s+1)) _ U V
  intro x y
  apply PNat.coe_injective
  change (y+s).succ + (x+r).succ = (y+x+(r+s+1)).succ
  omega

private theorem down (U V : Ultrafilter ℕ+) :
    pseudoSum (U.map PNat.val) (V.map PNat.val) = (pseudo U V).map PNat.val :=
  moved PNat.val PNat.val PNat.val (fun _ _ => rfl) U V

theorem solution : Audit.A2861.claim_7 ↔ Audit.A2861s7.claim_1 := by
  constructor
  · rintro ⟨assoc,U,V,ne⟩
    constructor
    · intro P Q R
      have e := assoc (P.map (liftN 0)) (Q.map (liftN 0)) (R.map (liftN 0))
      rw [up,up,up,up] at e
      exact mappedInj _ (liftInj 2) e
    · refine ⟨U.map PNat.val,V.map PNat.val,?_⟩
      rw [down,down]
      exact fun e => ne (mappedInj _ PNat.coe_injective e)
  · rintro ⟨assoc,U,V,ne⟩
    constructor
    · intro P Q R
      have e := assoc (P.map PNat.val) (Q.map PNat.val) (R.map PNat.val)
      rw [down,down,down,down] at e
      exact mappedInj _ PNat.coe_injective e
    · refine ⟨U.map (liftN 0),V.map (liftN 0),?_⟩
      rw [up,up]
      exact fun e => ne (mappedInj _ (liftInj 1) e)

end Sub.S2861s7
