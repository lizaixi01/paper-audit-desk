import Mathlib
import Audit.A3451
import Audit.A3451s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3451s4

open CategoryTheory Audit.A3451 Audit.A3451s4

private def packageTensor {M : Type 1} [Category.{0} M] (S : RightSkewData M) :
    RightMonoidalStruct M S.unitObj :=
  ⟨S.tensor, S.assoc, @S.assoc_nat, S.leftUnit, @S.left_nat, S.rightUnit,
    @S.right_nat, S.pentagon, S.left_assoc, S.right_assoc, S.middle_unit, S.unit_unit⟩

private def exposeTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    RightSkewData M :=
  ⟨S.tensor, R, S.γ, S.η, S.ε, @S.γ_nat', @S.η_nat', @S.ε_nat', S.smc1',
   S.smc2', S.smc3', S.smc4', S.smc5⟩

private def packageAct {M : Type 1} [Category.{0} M] {R X : M}
    (a : (R ⟶ R) → (X ⟶ X)) (ha : actionLaws a) : End R →* End X where
  toFun r := End.of (a r.asHom)
  map_one' := congrArg End.of ha.1
  map_mul' r s := congrArg End.of (ha.2 s.asHom r.asHom)

private def exposeAct {M : Type 1} [Category.{0} M] {R X : M}
    (a : End R →* End X) (r : R ⟶ R) : X ⟶ X := (a (End.of r)).asHom

private theorem exposeAct_laws {M : Type 1} [Category.{0} M] {R X : M}
    (a : End R →* End X) : actionLaws (exposeAct a) :=
  ⟨congrArg End.asHom a.map_one,
    fun r s => congrArg End.asHom (a.map_mul (End.of s) (End.of r))⟩

theorem solution : Audit.A3451.claim_4 ↔ Audit.A3451s4.claim_1 := by
  constructor
  · intro h C i S L M N
    have p := h C S.unitObj (packageTensor S)
    constructor
    · intro a b c ha hb hc r
      exact p.1 ⟨L,packageAct a ha⟩ ⟨M,packageAct b hb⟩ ⟨N,packageAct c hc⟩ (End.of r)
    · intro r
      exact p.2 L M N (End.of r)
  · intro h C i R S
    constructor
    · intro L M N r
      have p := h C (exposeTensor S) L.obj M.obj N.obj
      exact p.1 (exposeAct L.act) (exposeAct M.act) (exposeAct N.act)
        (exposeAct_laws L.act) (exposeAct_laws M.act) (exposeAct_laws N.act) r.asHom
    · intro L M N r
      exact (h C (exposeTensor S) L M N).2 r.asHom

end Sub.S3451s4
