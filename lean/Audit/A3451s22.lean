import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3451s22

open CategoryTheory

universe u v

def pairMap {M : Type u} [Category.{v} M] (P : M × M ⥤ M)
    {A B X Y : M} (f : A ⟶ B) (g : X ⟶ Y) :
    P.obj (A, X) ⟶ P.obj (B, Y) :=
  P.map (X := (A, X)) (Y := (B, Y)) (f, g)

structure RightSkewData (M : Type u) [Category.{v} M] (R : M) where
  tensor : M × M ⥤ M
  assoc : ∀ A B C : M, tensor.obj (A, tensor.obj (B,C)) ⟶ tensor.obj (tensor.obj (A,B),C)
  leftUnit : ∀ A : M, A ⟶ tensor.obj (R,A)
  rightUnit : ∀ A : M, tensor.obj (A,R) ⟶ A
  assoc_nat : ∀ {A A' B B' C C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    pairMap tensor f (pairMap tensor g h) ≫ assoc A' B' C' =
      assoc A B C ≫ pairMap tensor (pairMap tensor f g) h
  left_nat : ∀ {A B : M} (f : A ⟶ B),
    f ≫ leftUnit B = leftUnit A ≫ pairMap tensor (𝟙 R) f
  right_nat : ∀ {A B : M} (f : A ⟶ B),
    pairMap tensor f (𝟙 R) ≫ rightUnit B = rightUnit A ≫ f
  pentagon : ∀ A B C D : M,
    pairMap tensor (𝟙 A) (assoc B C D) ≫
      assoc A (tensor.obj (B,C)) D ≫ pairMap tensor (assoc A B C) (𝟙 D) =
        assoc A B (tensor.obj (C,D)) ≫ assoc (tensor.obj (A,B)) C D
  left_assoc : ∀ A B : M, leftUnit (tensor.obj (A,B)) ≫ assoc R A B =
    pairMap tensor (leftUnit A) (𝟙 B)
  right_assoc : ∀ A B : M, assoc A B R ≫ rightUnit (tensor.obj (A,B)) =
    pairMap tensor (𝟙 A) (rightUnit B)
  middle_unit : ∀ A B : M,
    pairMap tensor (𝟙 A) (leftUnit B) ≫ assoc A R B ≫
      pairMap tensor (rightUnit A) (𝟙 B) = 𝟙 (tensor.obj (A,B))
  unit_unit : leftUnit R ≫ rightUnit R = 𝟙 R

structure MonoidalData (C : Type 1) [Category.{0} C] (R : C) where
  skew : RightSkewData C R
  assocIso : ∀ X Y Z : C, IsIso (skew.assoc X Y Z)
  leftIso : ∀ X : C, IsIso (skew.leftUnit X)
  rightIso : ∀ X : C, IsIso (skew.rightUnit X)

noncomputable def assocInv {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (X Y Z : C) :
    P.skew.tensor.obj (P.skew.tensor.obj (X,Y),Z) ⟶ P.skew.tensor.obj (X,P.skew.tensor.obj (Y,Z)) := by
  letI := P.assocIso X Y Z
  exact inv (P.skew.assoc X Y Z)

noncomputable def leftInv {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (X : C) : P.skew.tensor.obj (R,X) ⟶ X := by
  letI := P.leftIso X
  exact inv (P.skew.leftUnit X)

noncomputable def rightInv {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (X : C) : X ⟶ P.skew.tensor.obj (X,R) := by
  letI := P.rightIso X
  exact inv (P.skew.rightUnit X)

set_option maxHeartbeats 100000 in
structure MonoidalMap {C : Type 1} [Category.{0} C] {R : C}
    (P : RightSkewData C R) (Q : C ⥤ C) where
  unit : R ⟶ Q.obj R
  tensor : ∀ X Y : C, P.tensor.obj (Q.obj X,Q.obj Y) ⟶ Q.obj (P.tensor.obj (X,Y))
  naturality : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    pairMap P.tensor (Q.map f) (Q.map g) ≫ tensor X' Y' =
      tensor X Y ≫ Q.map (pairMap P.tensor f g)
  assoc : ∀ X Y Z : C,
    pairMap P.tensor (𝟙 (Q.obj X)) (tensor Y Z) ≫ tensor X (P.tensor.obj (Y,Z)) ≫
      Q.map (P.assoc X Y Z) =
    P.assoc (Q.obj X) (Q.obj Y) (Q.obj Z) ≫
      pairMap P.tensor (tensor X Y) (𝟙 (Q.obj Z)) ≫ tensor (P.tensor.obj (X,Y)) Z
  leftUnit : ∀ X : C,
    P.leftUnit (Q.obj X) ≫ pairMap P.tensor unit (𝟙 (Q.obj X)) ≫ tensor R X =
      Q.map (P.leftUnit X)
  rightUnit : ∀ X : C,
    pairMap P.tensor (𝟙 (Q.obj X)) unit ≫ tensor X R ≫ Q.map (P.rightUnit X) =
      P.rightUnit (Q.obj X)

set_option maxHeartbeats 100000 in
def IsMonoidalComonad {C : Type 1} [Category.{0} C] {R : C}
    (P : RightSkewData C R) (Q : Comonad C) (D : MonoidalMap P Q.toFunctor) : Prop :=
  (D.unit ≫ Q.ε.app R = 𝟙 R) ∧
  (D.unit ≫ Q.δ.app R = D.unit ≫ Q.map D.unit) ∧
  ∀ X Y : C,
    (D.tensor X Y ≫ Q.ε.app (P.tensor.obj (X,Y)) =
      pairMap P.tensor (Q.ε.app X) (Q.ε.app Y)) ∧
    (D.tensor X Y ≫ Q.δ.app (P.tensor.obj (X,Y)) =
      pairMap P.tensor (Q.δ.app X) (Q.δ.app Y) ≫
        D.tensor (Q.obj X) (Q.obj Y) ≫ Q.map (D.tensor X Y))

set_option maxHeartbeats 100000 in
def corepresentable {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (S : RightSkewData C R) : Prop :=
  let T := P.skew.tensor
  let U := S.tensor
  ∃ (Q : Comonad C) (D : MonoidalMap P.skew Q.toFunctor),
    IsMonoidalComonad P.skew Q D ∧
    ∃ w : ∀ X Y : C, U.obj (X,Y) ≅ T.obj (Y,Q.obj X),
      (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
        pairMap U f g ≫ (w X' Y').hom = (w X Y).hom ≫ pairMap T g (Q.map f)) ∧
      (∀ X Y Z : C,
        S.assoc X Y Z ≫ (w (U.obj (X,Y)) Z).hom ≫
          pairMap T (𝟙 Z) (Q.map (w X Y).hom) =
        (w X (U.obj (Y,Z))).hom ≫ pairMap T (w Y Z).hom (𝟙 (Q.obj X)) ≫
          assocInv P Z (Q.obj Y) (Q.obj X) ≫
          pairMap T (𝟙 Z) (pairMap T (𝟙 (Q.obj Y)) (Q.δ.app X)) ≫
          pairMap T (𝟙 Z) (D.tensor Y (Q.obj X))) ∧
      (∀ X : C, S.leftUnit X ≫ (w R X).hom =
        rightInv P X ≫ pairMap T (𝟙 X) D.unit) ∧
      (∀ X : C, (w X R).hom ≫ pairMap T (𝟙 R) (Q.ε.app X) ≫ leftInv P X =
        S.rightUnit X)

def canonicalQ {C : Type 1} [Category.{0} C] {R : C} (S : RightSkewData C R) : C ⥤ C :=
  (𝟭 C).prod' ((Functor.const C).obj R) ⋙ S.tensor

set_option maxHeartbeats 100000 in
def heptagonAndTetragon {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (S : RightSkewData C R) : Prop :=
  let T := P.skew.tensor
  let U := S.tensor
  let Q := canonicalQ S
  ∃ w : ∀ M N : C, U.obj (N,M) ≅ T.obj (M,Q.obj N),
    (∀ {M M' N N' : C} (f : M ⟶ M') (g : N ⟶ N'),
      pairMap U g f ≫ (w M' N').hom = (w M N).hom ≫ pairMap T f (Q.map g)) ∧
    (∀ L M N : C,
      S.assoc N M L ≫ (w L (U.obj (N,M))).hom =
      pairMap U (𝟙 N) (w L M).hom ≫ (w (T.obj (L,Q.obj M)) N).hom ≫
        assocInv P L (Q.obj M) (Q.obj N) ≫ pairMap T (𝟙 L) (w (Q.obj M) N).inv ≫
        pairMap T (𝟙 L) (S.assoc N M R)) ∧
    (∀ M : C, S.leftUnit M ≫ (w M R).hom = rightInv P M ≫ pairMap T (𝟙 M) (S.leftUnit R))

set_option maxHeartbeats 100000 in
def tetrahedralIso {C : Type 1} [Category.{0} C] {R : C}
    (P : MonoidalData C R) (S : RightSkewData C R) : Prop :=
  let T := P.skew.tensor
  let U := S.tensor
  ∃ t : ∀ L M N : C, U.obj (N,T.obj (L,M)) ⟶ T.obj (L,U.obj (N,M)),
    (∀ {L L' M M' N N' : C} (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N'),
      pairMap U h (pairMap T f g) ≫ t L' M' N' =
        t L M N ≫ pairMap T f (pairMap U h g)) ∧
    (∀ K L M N : C,
      pairMap U (𝟙 N) (assocInv P K L M) ≫ t K (T.obj (L,M)) N ≫
        pairMap T (𝟙 K) (t L M N) =
      t (T.obj (K,L)) M N ≫ assocInv P K L (U.obj (N,M))) ∧
    (∀ K L M N : C,
      pairMap U (𝟙 N) (t K L M) ≫ t K (U.obj (M,L)) N ≫
        pairMap T (𝟙 K) (S.assoc N M L) =
      S.assoc N M (T.obj (K,L)) ≫ t K L (U.obj (N,M))) ∧
    (∀ M N : C, t R M N ≫ leftInv P (U.obj (N,M)) = pairMap U (𝟙 N) (leftInv P M)) ∧
    (∀ M N : C, S.leftUnit (T.obj (M,N)) ≫ t M N R = pairMap T (𝟙 M) (S.leftUnit N)) ∧
    (∀ M N : C, IsIso (pairMap U (𝟙 N) (rightInv P M) ≫ t M R N))

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (C : Type 1) [Category.{0} C] (R : C) (P : MonoidalData C R) (S : RightSkewData C R),
    (corepresentable P S ↔ heptagonAndTetragon P S) ∧
    (heptagonAndTetragon P S ↔ tetrahedralIso P S)

end Audit.A3451s22
