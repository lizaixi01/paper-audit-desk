import Mathlib
import Audit.A3451
import Audit.A3451s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3451s2

open CategoryTheory Audit.A3451 Audit.A3451s2

private def packageTensor {M : Type 1} [Category.{0} M] (S : RightSkewData M) :
    RightMonoidalStruct M S.unitObj :=
  ⟨S.tensor, S.assoc, @S.assoc_nat, S.leftUnit, @S.left_nat, S.rightUnit,
    @S.right_nat, S.pentagon, S.left_assoc, S.right_assoc, S.middle_unit, S.unit_unit⟩

private def exposeTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    RightSkewData M :=
  ⟨S.tensor, R, S.γ, S.η, S.ε, @S.γ_nat', @S.η_nat', @S.ε_nat', S.smc1',
   S.smc2', S.smc3', S.smc4', S.smc5⟩

theorem solution : Audit.A3451.claim_2 ↔ Audit.A3451s2.claim_1 := by
  constructor
  · rintro ⟨hm,hc⟩ M N i j S D F
    constructor
    · intro d
      let G : RightMonoidalFunctor (packageTensor S) (packageTensor D) :=
        ⟨F,d.tensor,@d.naturality,d.unit,fun X Y Z => (d.assoc X Y Z).symm,d.leftUnit,d.rightUnit⟩
      have h := hm M N (packageTensor S) (packageTensor D) G
      exact ⟨fun {_ _} f => h.1 f, fun X => ⟨h.2.2 X,h.2.1 X⟩⟩
    · intro d
      let G : RightOpmonoidalFunctor (packageTensor S) (packageTensor D) :=
        ⟨F,d.tensor,@d.naturality,d.unit,d.assoc,d.leftUnit,d.rightUnit⟩
      have h := hc M N (packageTensor S) (packageTensor D) G
      exact ⟨fun {_ _} f => h.1 f, fun X => ⟨h.2.2 X,h.2.1 X⟩⟩
  · intro h
    constructor
    · intro M N i j R T S D G
      let d : RightMonoidalMap (exposeTensor S) (exposeTensor D) G.F :=
        ⟨G.F0,G.F2,@G.F2_nat,fun X Y Z => (G.smf1 X Y Z).symm,G.smf2,G.smf3⟩
      have a := (h M N (exposeTensor S) (exposeTensor D) G.F).1 d
      exact ⟨fun {_ _} f => a.1 f, fun X => (a.2 X).2, fun X => (a.2 X).1⟩
    · intro M N i j R T S D G
      let d : RightOpmonoidalMap (exposeTensor S) (exposeTensor D) G.F :=
        ⟨G.F0,G.F2,@G.F2_nat,G.opsmf1,G.opsmf2,G.opsmf3⟩
      have a := (h M N (exposeTensor S) (exposeTensor D) G.F).2 d
      exact ⟨fun {_ _} f => a.1 f, fun X => (a.2 X).2, fun X => (a.2 X).1⟩

end Sub.S3451s2
