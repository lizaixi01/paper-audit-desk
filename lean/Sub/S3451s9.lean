import Mathlib
import Audit.A3451
import Audit.A3451s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3451s9

open CategoryTheory CategoryTheory.Limits Audit.A3451 Audit.A3451s9

private def packageTensor {M : Type 1} [Category.{0} M] (S : RightSkewData M) :
    RightMonoidalStruct M S.unitObj :=
  ⟨S.tensor, S.assoc, @S.assoc_nat, S.leftUnit, @S.left_nat, S.rightUnit,
    @S.right_nat, S.pentagon, S.left_assoc, S.right_assoc, S.middle_unit, S.unit_unit⟩

private def exposeTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    RightSkewData M :=
  ⟨S.tensor, R, S.γ, S.η, S.ε, @S.γ_nat', @S.η_nat', @S.ε_nat', S.smc1',
   S.smc2', S.smc3', S.smc4', S.smc5⟩

private def exposeAct {M : Type 1} [Category.{0} M] {R X : M}
    (a : End R →* End X) (r : R ⟶ R) : X ⟶ X := (a (End.of r)).asHom

private theorem exposeAct_laws {M : Type 1} [Category.{0} M] {R X : M}
    (a : End R →* End X) : actionLaws (exposeAct a) :=
  ⟨congrArg End.asHom a.map_one,
    fun r s => congrArg End.asHom (a.map_mul (End.of s) (End.of r))⟩

private theorem rightActs {C : Type 1} [Category.{0} C] {R : C}
    (S : RightMonoidalStruct C R) (X : C) :
    actionLaws (fun r : R ⟶ R => S.tMap (𝟙 X) r) := by
  constructor
  · exact S.tMap_id _ _
  · intro r s
    rw [S.tMap_comp, Category.id_comp]

private theorem leftActs {C : Type 1} [Category.{0} C] {R : C}
    (S : RightMonoidalStruct C R) (X : C) :
    actionLaws (fun r : R ⟶ R => S.tMap r (𝟙 X)) := by
  constructor
  · exact S.tMap_id _ _
  · intro r s
    rw [S.tMap_comp, Category.id_comp]

theorem solution : Audit.A3451.claim_9 ↔ Audit.A3451s9.claim_1 := by
  constructor
  · intro h M i S
    let P := packageTensor S
    constructor
    · intro lim X d he hd
      let L : Comonad.Coalgebra (canonicalComonad P) := ⟨X,d,he,hd⟩
      let Y := (functorFz P).obj L
      let C := CenterChoice.canonical P Y (unitEObj P)
      obtain ⟨ha,f,hf,_⟩ := h.1 M S.unitObj P L C
      refine ⟨exposeAct_laws Y.act, rightActs P X, fun r => ha (End.of r), C.obj.obj,
        C.z, exposeAct C.obj.act, exposeAct_laws C.obj.act, fun r => C.act_spec (End.of r),
        fun r => C.eq_action (End.of r), ?_, ?_⟩
      · exact fun _ g hg => C.lift_exists_unique g (fun r => hg r.asHom)
      · refine ⟨f.hom, ⟨fun r => f.comm (End.of r), hf⟩, ?_⟩
        exact fun g hg => C.hom_ext (hg.2.trans hf.symm)
    · intro col X d he hd
      let N : CategoryTheory.Monad.Algebra (canonicalMonad P) := ⟨X,d,he,hd⟩
      let Y := (functorFq P).obj N
      let C := QuotientChoice.canonical P (unitEObj P) Y
      obtain ⟨ha,f,hf,_⟩ := h.2 M S.unitObj P N C
      refine ⟨leftActs P X, exposeAct_laws Y.act, fun r => ha (End.of r), C.obj.obj,
        C.q, exposeAct C.obj.act, exposeAct_laws C.obj.act, fun r => (C.act_spec (End.of r)).symm,
        fun r => C.eq_action (End.of r), ?_, ?_⟩
      · exact fun _ g hg => C.desc_exists_unique g (fun r => hg r.asHom)
      · refine ⟨f.hom, ⟨fun r => f.comm (End.of r), hf⟩, ?_⟩
        exact fun g hg => C.hom_ext (hg.2.trans hf.symm)
  · intro h
    constructor
    · intro M i R P lim L C
      let Y := (functorFz P).obj L
      obtain ⟨_,_,hact,Z,z,e,_,_,hz,_,k,hk,_⟩ :=
        (h M (exposeTensor P)).1 L.A L.a L.counit L.coassoc
      have ha (r : End R) : (Y.act r).asHom ≫ L.a = L.a ≫ P.tMap (𝟙 L.A) r.asHom :=
        hact r.asHom
      refine ⟨ha, ?_⟩
      have hd : k ≫ z = L.a := hk.2
      obtain ⟨f,hf,_⟩ := C.lift_exists_unique L.a (by
        intro r
        erw [← hd,Category.assoc,hz r.asHom,Category.assoc]
        rfl)
      have hf' : ∀ r : End R, (Y.act r).asHom ≫ f = f ≫ (C.obj.act r).asHom := by
        intro r
        apply C.hom_ext
        erw [Category.assoc _ f C.z,hf,Category.assoc f _ C.z,C.act_spec r,
          ← Category.assoc f C.z,hf]
        exact ha r
      refine ⟨⟨f,hf'⟩,hf,?_⟩
      exact fun g hg => EObjHom.ext (C.hom_ext (hg.trans hf.symm))
    · intro M i R P col N C
      let Y := (functorFq P).obj N
      obtain ⟨_,_,hact,Z,q,e,_,_,hq,_,k,hk,_⟩ :=
        (h M (exposeTensor P)).2 N.A N.a N.unit N.assoc
      have ha (r : End R) : P.tMap r.asHom (𝟙 N.A) ≫ N.a = N.a ≫ (Y.act r).asHom :=
        hact r.asHom
      refine ⟨ha, ?_⟩
      have hd : q ≫ k = N.a := hk.2
      obtain ⟨f,hf,_⟩ := C.desc_exists_unique N.a (by
        intro r
        erw [← hd,← Category.assoc,hq r.asHom,← Category.assoc]
        rfl)
      have hf' : ∀ r : End R, (C.obj.act r).asHom ≫ f = f ≫ (Y.act r).asHom := by
        intro r
        apply C.hom_ext
        erw [← Category.assoc,C.act_spec,Category.assoc,hf,← Category.assoc,hf]
        exact ha r
      refine ⟨⟨f,hf'⟩,hf,?_⟩
      exact fun g hg => EObjHom.ext (C.hom_ext (hg.trans hf.symm))

end Sub.S3451s9
