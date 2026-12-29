import Mathlib
import Audit.A3451
import Audit.A3451s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3451s22

open CategoryTheory Audit.A3451 Audit.A3451s22

private def packageTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightSkewData M R) :
    RightMonoidalStruct M R :=
  ⟨S.tensor, S.assoc, @S.assoc_nat, S.leftUnit, @S.left_nat, S.rightUnit,
    @S.right_nat, S.pentagon, S.left_assoc, S.right_assoc, S.middle_unit, S.unit_unit⟩

private def exposeTensor {M : Type 1} [Category.{0} M] {R : M} (S : RightMonoidalStruct M R) :
    RightSkewData M R :=
  ⟨S.tensor, S.γ, S.η, S.ε, @S.γ_nat', @S.η_nat', @S.ε_nat', S.smc1',
   S.smc2', S.smc3', S.smc4', S.smc5⟩

private def ordinary {C : Type 1} [Category.{0} C] {R : C} (P : MonoidalData C R) :
    (packageTensor P.skew).IsOrdinaryMonoidal :=
  ⟨P.assocIso, P.leftIso, P.rightIso⟩

private theorem switchAssoc {C : Type 1} [Category.{0} C] {A B D E X Y : C}
    (F : C ⥤ C) (a : A ⟶ B) [IsIso a] (b : D ⟶ E) [IsIso b]
    (p : A ⟶ X) (q : X ⟶ F.obj D) (r : B ⟶ Y) (s : Y ⟶ F.obj E) :
    (inv a ≫ p ≫ q = r ≫ s ≫ F.map (inv b)) ↔
    (p ≫ q ≫ F.map b = a ≫ r ≫ s) := by
  rw [Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc a,
    ← Category.assoc, IsIso.eq_comp_inv]
  simp only [Category.assoc]

private theorem switchLeft {C : Type 1} [Category.{0} C] {B D E X : C}
    (F : C ⥤ C) (a : F.obj D ⟶ B) [IsIso a] (b : D ⟶ E) [IsIso b]
    (p : B ⟶ X) (q : X ⟶ F.obj E) :
    (p ≫ q ≫ F.map (inv b) = inv a) ↔ (a ≫ p ≫ q = F.map b) := by
  rw [Functor.map_inv, ← Category.assoc, IsIso.comp_inv_eq, IsIso.eq_inv_comp]

private theorem switchRight {C : Type 1} [Category.{0} C] {A D E X : C}
    (F : C ⥤ C) (a : A ⟶ F.obj E) [IsIso a] (b : D ⟶ E) [IsIso b]
    (p : A ⟶ X) (q : X ⟶ F.obj D) :
    (inv a ≫ p ≫ q = F.map (inv b)) ↔ (p ≫ q ≫ F.map b = a) := by
  rw [Functor.map_inv, IsIso.inv_comp_eq, IsIso.eq_comp_inv, Category.assoc]

private def exposeMap {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) {Q : Comonad C}
    (D : MonoidalComonadStruct (packageTensor P.skew) (ordinary P) Q) :
    MonoidalMap P.skew Q.toFunctor := by
  letI := P.assocIso
  letI := P.leftIso
  letI := P.rightIso
  let T := packageTensor P.skew
  refine ⟨D.C0,D.C2,@D.C2_nat,?_,?_,?_⟩
  · intro X Y Z
    exact (switchAssoc Q.toFunctor (P.skew.assoc (Q.obj X) (Q.obj Y) (Q.obj Z))
      (P.skew.assoc X Y Z) (T.tMap (𝟙 (Q.obj X)) (D.C2 Y Z)) (D.C2 X (T.tObj Y Z))
        (T.tMap (D.C2 X Y) (𝟙 (Q.obj Z))) (D.C2 (T.tObj X Y) Z)).mp (D.mon1 X Y Z)
  · intro X
    exact (switchLeft Q.toFunctor (P.skew.leftUnit (Q.obj X)) (P.skew.leftUnit X)
      (T.tMap D.C0 (𝟙 (Q.obj X))) (D.C2 R X)).mp (D.mon2 X)
  · intro X
    exact (switchRight Q.toFunctor (P.skew.rightUnit (Q.obj X)) (P.skew.rightUnit X)
      (T.tMap (𝟙 (Q.obj X)) D.C0) (D.C2 X R)).mp (D.mon3 X)

private def packageMap {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) {Q : Comonad C}
    (D : MonoidalMap P.skew Q.toFunctor) (hd : IsMonoidalComonad P.skew Q D) :
    MonoidalComonadStruct (packageTensor P.skew) (ordinary P) Q := by
  letI := P.assocIso
  letI := P.leftIso
  letI := P.rightIso
  let T := packageTensor P.skew
  refine ⟨D.tensor,@D.naturality,D.unit,?_,?_,?_,fun X Y => (hd.2.2 X Y).2,
    hd.2.1,fun X Y => (hd.2.2 X Y).1,hd.1⟩
  · intro X Y Z
    exact (switchAssoc Q.toFunctor (P.skew.assoc (Q.obj X) (Q.obj Y) (Q.obj Z))
      (P.skew.assoc X Y Z) (T.tMap (𝟙 (Q.obj X)) (D.tensor Y Z)) (D.tensor X (T.tObj Y Z))
        (T.tMap (D.tensor X Y) (𝟙 (Q.obj Z))) (D.tensor (T.tObj X Y) Z)).mpr (D.assoc X Y Z)
  · intro X
    exact (switchLeft Q.toFunctor (P.skew.leftUnit (Q.obj X)) (P.skew.leftUnit X)
      (T.tMap D.unit (𝟙 (Q.obj X))) (D.tensor R X)).mpr (D.leftUnit X)
  · intro X
    exact (switchRight Q.toFunctor (P.skew.rightUnit (Q.obj X)) (P.skew.rightUnit X)
      (T.tMap (𝟙 (Q.obj X)) D.unit) (D.tensor X R)).mpr (D.rightUnit X)

private theorem twistAssoc {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (U : RightMonoidalStruct C R)
    (Q : Comonad C) (B : MonoidalComonadStruct (packageTensor P.skew) (ordinary P) Q)
    (w : ∀ X Y : C, U.tObj X Y ≅ (packageTensor P.skew).tObj Y (Q.obj X))
    (hw : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      U.tMap f g ≫ (w X' Y').hom =
        (w X Y).hom ≫ (packageTensor P.skew).tMap g (Q.map f))
    (X Y Z : C) :
    let T := packageTensor P.skew
    let V := corepInduced T (ordinary P) Q B
    (U.γ X Y Z ≫ U.tMap (w X Y).hom (𝟙 Z) ≫ (w (V.tObj X Y) Z).hom =
      U.tMap (𝟙 X) (w Y Z).hom ≫ (w X (V.tObj Y Z)).hom ≫ V.γ X Y Z) ↔
    (U.γ X Y Z ≫ (w (U.tObj X Y) Z).hom ≫ T.tMap (𝟙 Z) (Q.map (w X Y).hom) =
      (w X (U.tObj Y Z)).hom ≫ T.tMap (w Y Z).hom (𝟙 (Q.obj X)) ≫
        assocInv P Z (Q.obj Y) (Q.obj X) ≫
        T.tMap (𝟙 Z) (T.tMap (𝟙 (Q.obj Y)) (Q.δ.app X)) ≫
        T.tMap (𝟙 Z) (B.C2 Y (Q.obj X))) := by
  intro T V
  have hv : V.γ X Y Z = assocInv P Z (Q.obj Y) (Q.obj X) ≫
      T.tMap (𝟙 Z) (T.tMap (𝟙 (Q.obj Y)) (Q.δ.app X)) ≫
        T.tMap (𝟙 Z) (B.C2 Y (Q.obj X)) := by
    exact congrArg (fun u => assocInv P Z (Q.obj Y) (Q.obj X) ≫ u)
      (T.tMap_comp_right (A := Z) (T.tMap (𝟙 (Q.obj Y)) (Q.δ.app X)) (B.C2 Y (Q.obj X)))
  have hx := hw (𝟙 X) (w Y Z).hom
  rw [Q.map_id] at hx
  refine iff_of_eq (congrArg₂ Eq ?_ ?_)
  · exact congrArg (fun u => U.γ X Y Z ≫ u) (hw (w X Y).hom (𝟙 Z))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg₂ (fun f g => f ≫ g) hx hv).trans (Category.assoc _ _ _))

private theorem corepRight {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (Q : Comonad C)
    (B : MonoidalComonadStruct (packageTensor P.skew) (ordinary P) Q) (X : C) :
    (corepInduced (packageTensor P.skew) (ordinary P) Q B).ε X =
      pairMap P.skew.tensor (𝟙 R) (Q.ε.app X) ≫ leftInv P X := by
  letI := P.leftIso
  change inv (P.skew.leftUnit (Q.obj X)) ≫ Q.ε.app X =
    pairMap P.skew.tensor (𝟙 R) (Q.ε.app X) ≫ inv (P.skew.leftUnit X)
  rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
  exact P.skew.left_nat _

private theorem corepEquiv {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (S : RightSkewData C R) :
    IsCorepresentable (packageTensor P.skew) (packageTensor S) (ordinary P) ↔
      corepresentable P S := by
  constructor
  · rintro ⟨Q,B,⟨v⟩⟩
    refine ⟨Q,exposeMap P B,⟨B.mon7,B.mon5,fun X Y => ⟨B.mon6 X Y,B.mon4 X Y⟩⟩,
      v.v,fun {_ _ _ _} f g => v.v_nat f g,?_,v.twist2,?_⟩
    exact fun X Y Z => (twistAssoc P (packageTensor S) Q B v.v
      (fun {_ _ _ _} f g => v.v_nat f g) X Y Z).mp (v.twist1 X Y Z)
    intro X
    rw [← corepRight P Q B X]
    exact v.twist3 X
  · rintro ⟨Q,D,hd,w,hw,ha,hl,hr⟩
    let B := packageMap P D hd
    refine ⟨Q,B,⟨⟨w,fun {_ _ _ _} f g => hw f g,?_,hl,?_⟩⟩⟩
    exact fun X Y Z => (twistAssoc P (packageTensor S) Q B w
      (fun {_ _ _ _} f g => hw f g) X Y Z).mpr (ha X Y Z)
    intro X
    rw [corepRight P Q B X]
    exact hr X

private theorem heptagonEquiv {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (S : RightSkewData C R) :
    Nonempty (CoValidW (packageTensor P.skew) (packageTensor S) (ordinary P)) ↔
      heptagonAndTetragon P S := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.w,fun {_ _ _ _} f g => w.w_nat f g,w.coheptagon,w.cotetragon⟩
  · rintro ⟨w,h,a,b⟩
    exact ⟨⟨w,fun {_ _ _ _} f g => h f g,a,b⟩⟩

private theorem tetraEquiv {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (S : RightSkewData C R) :
    Nonempty (CoTetrahedralIso (packageTensor P.skew) (packageTensor S) (ordinary P)) ↔
      tetrahedralIso P S := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.t,fun {_ _ _ _ _ _} f g h => t.t_nat f g h,t.p1,t.p2,t.tri1,t.tri2,t.w_isIso⟩
  · rintro ⟨t,h,a,b,l,r,w⟩
    exact ⟨⟨t,fun {_ _ _ _ _ _} u v x => h u v x,a,b,l,r,w⟩⟩

theorem solution : Audit.A3451.claim_22 ↔ Audit.A3451s22.claim_1 := by
  constructor
  · intro h C i R P S
    obtain ⟨a,b⟩ := h C R (packageTensor P.skew) (packageTensor S) (ordinary P)
    exact ⟨(corepEquiv P S).symm.trans (a.trans (heptagonEquiv P S)),
      (heptagonEquiv P S).symm.trans (b.trans (tetraEquiv P S))⟩
  · intro h C i R T U ht
    let P : MonoidalData C R := ⟨exposeTensor T,ht.1,ht.2.1,ht.2.2⟩
    let S := exposeTensor U
    obtain ⟨a,b⟩ := h C R P S
    exact ⟨(corepEquiv P S).trans (a.trans (heptagonEquiv P S).symm),
      (heptagonEquiv P S).trans (b.trans (tetraEquiv P S).symm)⟩

end Sub.S3451s22
