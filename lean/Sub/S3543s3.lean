import Mathlib
import Audit.A3543
import Audit.A3543s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3543s3

open CategoryTheory CategoryTheory.Functor Audit.A3543 Audit.A3543s3

private theorem rightEq {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) : rightPerpendicular Y = rightPerp Y := by
  funext X
  apply propext
  constructor
  · intro h Z hz
    refine ⟨h.1 Z hz, ?_⟩
    intro S hs h₁ h₃
    exact h.2 S hs h₁ (h₃.symm ▸ hz)
  · intro h
    exact ⟨fun Z hz => (h Z hz).1, fun S hs h₁ hz => (h S.X₃ hz).2 S hs h₁ rfl⟩

private theorem leftEq {A : Type 1} [Category.{0} A] [Abelian A]
    (Y : ObjectProperty A) : leftPerpendicular Y = leftPerp Y := by
  funext X
  apply propext
  constructor
  · intro h Z hz
    refine ⟨h.1 Z hz, ?_⟩
    intro S hs h₁ h₃
    exact h.2 S hs h₃ (h₁.symm ▸ hz)
  · intro h
    exact ⟨fun Z hz => (h Z hz).1, fun S hs h₃ hz => (h S.X₁ hz).2 S hs rfl h₃⟩

private noncomputable def sameInverse {B D : Type*} [Category* B] [Category* D]
    (X : B ⥤ D) [X.IsEquivalence] (Y : D ⥤ B) (y : Y ⋙ X ≅ 𝟭 D) :
    Y ≅ X.asEquivalence.inverse :=
  (Functor.rightUnitor Y).symm ≪≫
  isoWhiskerLeft Y X.asEquivalence.unitIso ≪≫
  (Functor.associator Y X X.asEquivalence.inverse).symm ≪≫
  isoWhiskerRight y X.asEquivalence.inverse ≪≫
  Functor.leftUnitor _

theorem solution : Audit.A3543.claim_3 ↔ Audit.A3543s3.claim_1 := by
  constructor
  · intro h A _ _ Y _
    dsimp only
    rw [rightEq Y,leftEq Y]
    rcases h A Y with ⟨f,g,u,v,r,p,l,t⟩
    refine ⟨f,g,u,v,⟨fun e => ⟨r.mp e⟩,fun e => r.mpr e.exists_rightAdjoint⟩,
      ⟨fun e => ⟨l.mp e⟩,fun e => l.mpr e.exists_leftAdjoint⟩,?_,?_⟩
    · intro e
      letI := e
      obtain ⟨R,⟨adj⟩⟩ := r.mp e
      obtain ⟨d,⟨iso⟩,⟨yd⟩,_⟩ := p R ⟨adj⟩
      exact ⟨adj.ofNatIsoRight (iso.symm ≪≫ isoWhiskerRight
        (sameInverse ((rightPerp Y).ι ⋙ Y.isoModSerre.Q) d yd) (rightPerp Y).ι)⟩
    · intro e
      letI := e
      obtain ⟨L,⟨adj⟩⟩ := l.mp e
      obtain ⟨d,⟨iso⟩,⟨yd⟩,_⟩ := t L ⟨adj⟩
      exact ⟨adj.ofNatIsoLeft (iso.symm ≪≫ isoWhiskerRight
        (sameInverse ((leftPerp Y).ι ⋙ Y.isoModSerre.Q) d yd) (leftPerp Y).ι)⟩
  · intro h A _ _ Y _
    have k := h A Y
    dsimp only at k
    rw [rightEq Y,leftEq Y] at k
    rcases k with ⟨f,g,u,v,r,l,p,t⟩
    refine ⟨f,g,u,v,⟨fun e => (r.mp e).exists_rightAdjoint,fun e => r.mpr ⟨e⟩⟩,?_,
      ⟨fun e => (l.mp e).exists_leftAdjoint,fun e => l.mpr ⟨e⟩⟩,?_⟩
    · rintro R ⟨adj⟩
      haveI e := r.mpr adj.isLeftAdjoint
      obtain ⟨a⟩ := p e
      let X := (rightPerp Y).ι ⋙ Y.isoModSerre.Q
      exact ⟨X.asEquivalence.inverse,⟨a.rightAdjointUniq adj⟩,
        ⟨X.asEquivalence.counitIso⟩,⟨X.asEquivalence.unitIso.symm⟩⟩
    · rintro L ⟨adj⟩
      haveI e := l.mpr adj.isRightAdjoint
      obtain ⟨a⟩ := t e
      let X := (leftPerp Y).ι ⋙ Y.isoModSerre.Q
      exact ⟨X.asEquivalence.inverse,⟨a.leftAdjointUniq adj⟩,
        ⟨X.asEquivalence.counitIso⟩,⟨X.asEquivalence.unitIso.symm⟩⟩

end Sub.S3543s3
