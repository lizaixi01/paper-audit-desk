import Mathlib
import Audit.A3451
import Audit.A3451s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3451s20

open CategoryTheory Audit.A3451 Audit.A3451s20

private def packageTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightSkewData M R) :
    RightMonoidalStruct M R :=
  ⟨S.tensor, S.assoc, @S.assoc_nat, S.leftUnit, @S.left_nat, S.rightUnit,
    @S.right_nat, S.pentagon, S.left_assoc, S.right_assoc, S.middle_unit, S.unit_unit⟩

private def exposeTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    RightSkewData M R :=
  ⟨S.tensor, S.γ, S.η, S.ε, @S.γ_nat', @S.η_nat', @S.ε_nat', S.smc1',
   S.smc2', S.smc3', S.smc4', S.smc5⟩

private theorem sameMonad {C : Type 1} [Category.{0} C] (T U : CategoryTheory.Monad C)
    (h : T.toFunctor = U.toFunctor) (he : ∀ X : C, HEq (T.η.app X) (U.η.app X))
    (hm : ∀ X : C, HEq (T.μ.app X) (U.μ.app X)) : T = U := by
  rcases T with ⟨F,a,b,_,_,_⟩
  rcases U with ⟨G,c,d,_,_,_⟩
  change F = G at h
  subst G
  have ea : a = c := NatTrans.ext (funext fun x => eq_of_heq (he x))
  have eb : b = d := NatTrans.ext (funext fun x => eq_of_heq (hm x))
  subst c
  subst d
  rfl

theorem solution : Audit.A3451.claim_20 ↔ Audit.A3451s20.claim_1 := by
  constructor
  · intro h C i R P S ha hu w hw
    let W : ValidW (packageTensor P) (packageTensor S) :=
      ⟨w,fun {_ _ _ _} f g => hw.1 f g,hw.2.1,hw.2.2⟩
    obtain ⟨B,h₂,h₀⟩ := h C R (packageTensor P) (packageTensor S)
      ⟨ha,fun X => (hu X).1,fun X => (hu X).2⟩ W
    let T := canonicalMonad (packageTensor S)
    let D : RightOpmonoidalMap P P T.toFunctor :=
      ⟨B.O0,B.O2,@B.O2_nat,fun X Y Z => (B.opmon1 X Y Z).symm,B.opmon2,B.opmon3⟩
    refine ⟨T,D,rfl,fun _ => HEq.rfl,fun _ => HEq.rfl,
      fun X Y => heq_of_eq (h₂ X Y),heq_of_eq h₀,B.opmon7,B.opmon5,?_⟩
    exact fun X Y => ⟨B.opmon6 X Y,(B.opmon4 X Y).symm⟩
  · intro h C i R P S hP W
    obtain ⟨T,D,hF,hη,hμ,h₂,h₀,hb⟩ := h C R (exposeTensor P) (exposeTensor S) hP.1
      (fun X => ⟨hP.2.1 X,hP.2.2 X⟩) W.w ⟨@W.w_nat,W.heptagon,W.tetragon⟩
    have heq := sameMonad T (canonicalMonad S) hF hη hμ
    subst T
    let B : OpmonoidalMonadStruct P (canonicalMonad S) :=
      ⟨D.tensor,@D.naturality,D.unit,fun X Y Z => (D.assoc X Y Z).symm,D.leftUnit,D.rightUnit,
        fun X Y => ((hb.2.2 X Y).2).symm,hb.2.1,fun X Y => (hb.2.2 X Y).1,hb.1⟩
    exact ⟨B,fun X Y => eq_of_heq (h₂ X Y),eq_of_heq h₀⟩

end Sub.S3451s20
