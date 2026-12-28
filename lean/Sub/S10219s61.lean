import Mathlib
import Audit.A10219
import Audit.A10219s61

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s61

open Audit.A10219 Audit.A10219s61 Matrix

variable {m n r : ℕ} {U : RMat m r} {V : RMat n r}

private theorem inTan (U : RMat m r) (V : RMat n r) (X : RMat m n) :
    tangent U V (tangentProj U V X) := by
  refine ⟨Uᵀ * X, (X - proj U * X) * V, ?_⟩
  unfold tangentProj proj
  rw [← Matrix.mul_assoc U, Matrix.mul_assoc (X - _), Matrix.sub_mul, ← add_sub_assoc]

private theorem fixTan (hu : frame U) (hv : frame V) (X : RMat m n) :
    tangent U V X ↔ mcProjT U V X = X := by
  change tangent U V X ↔ tangentProj U V X = X
  constructor
  · rintro ⟨B,A,rfl⟩
    have p : proj U * (U * B) = U * B := by
      unfold frame at hu
      rw [proj, ← Matrix.mul_assoc, Matrix.mul_assoc U Uᵀ U, hu, Matrix.mul_one]
    have q : (A * Vᵀ) * proj V = A * Vᵀ := by
      unfold frame at hv
      rw [proj, ← Matrix.mul_assoc, Matrix.mul_assoc A Vᵀ V, hv, Matrix.mul_one]
    unfold tangentProj
    rw [Matrix.mul_add, p, Matrix.add_mul, q, Matrix.add_mul, Matrix.mul_assoc (proj U) (A * Vᵀ), q]
    abel
  · intro h
    exact h ▸ inTan U V X

private def project (U : RMat m r) (V : RMat n r) : RMat m n →ₗ[ℝ] RMat m n where
  toFun := tangentProj U V
  map_add' X Y := by
    simp only [tangentProj, Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' c X := by
    simp only [tangentProj, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

private def masking (S : Edges m n) : RMat m n →ₗ[ℝ] RMat m n where
  toFun := mask S
  map_add' X Y := by
    ext i j
    by_cases h : (i,j) ∈ S <;> simp [mask,h]
  map_smul' c X := by
    ext i j
    by_cases h : (i,j) ∈ S <;> simp [mask,h]

private def invOnTan (S : Edges m n) (U : RMat m r) (V : RMat n r) : Prop :=
  ∀ B, tangent U V B → ∃! A, tangent U V A ∧ mcAstarAOT S U V A = B

private theorem invert (S : Edges m n) (hu : frame U) (hv : frame V) :
    invOnTan S U V ↔ mcFullRankOnT S U V := by
  let P := project U V
  let T := LinearMap.range P
  have mem (X : RMat m n) : X ∈ T ↔ tangent U V X := by
    constructor
    · rintro ⟨Y,rfl⟩
      exact inTan U V Y
    · intro h
      exact ⟨X,(fixTan hu hv X).mp h⟩
  let L : T →ₗ[ℝ] T := P.rangeRestrict.comp ((masking S).comp (P.comp T.subtype))
  constructor
  · intro h X hp hz
    have h0 : tangent U V 0 := (mem _).mp T.zero_mem
    obtain ⟨Y,_,uniq⟩ := h 0 h0
    have z : mcAstarAOT S U V 0 = 0 := congrArg Subtype.val (map_zero L)
    exact (uniq X ⟨(fixTan hu hv X).mpr hp,hz⟩).trans (uniq 0 ⟨h0,z⟩).symm
  · intro h B hb
    have inj : Function.Injective L := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro X hx
      apply Subtype.ext
      exact h X ((fixTan hu hv X).mp ((mem X).mp X.property)) (congrArg Subtype.val hx)
    obtain ⟨A,hA⟩ := LinearMap.surjective_of_injective inj ⟨B,(mem B).mpr hb⟩
    refine ⟨A,(show tangent U V A ∧ _ from ⟨(mem _).mp A.property,congrArg Subtype.val hA⟩),?_⟩
    rintro X ⟨hx,he⟩
    let Y : T := ⟨X,(mem X).mpr hx⟩
    have key : L Y = L A := (show L Y = ⟨B,(mem B).mpr hb⟩ from Subtype.ext he).trans hA.symm
    exact congrArg Subtype.val (inj key)

private theorem normEnergy (X Y : RMat m n) :
    mcFrobNorm X ≤ mcFrobNorm Y ↔ energy X ≤ energy Y := by
  have h : 0 ≤ energy Y := by
    simp only [energy,pairing,← sq]
    positivity
  have e (Z : RMat m n) : mcFrobNorm Z = Real.sqrt (energy Z) := by
    simp only [mcFrobNorm, energy,pairing,sq]
  rw [e,e,Real.sqrt_le_sqrt_iff h]

private theorem minimizer (S : Edges m n) (U : RMat m r) (V : RMat n r) (Y : RMat m n) :
    (certificateConstraint S U V Y ∧ ∀ Z, certificateConstraint S U V Z →
      energy Y ≤ energy Z ∧ (energy Z ≤ energy Y → Z = Y)) ↔
      mcIsTheMinimizer S U V Y := by
  constructor
  · rintro ⟨hf,h⟩
    refine ⟨⟨hf,fun X hx => (normEnergy Y X).mpr (h X hx).1⟩,?_⟩
    intro Z hz
    exact (h Z hz.1).2 ((normEnergy Z Y).mp (hz.2 Y hf))
  · rintro ⟨⟨hf,h⟩,hu⟩
    refine ⟨hf,?_⟩
    intro Z hz
    refine ⟨(normEnergy Y Z).mp (h Z hz),?_⟩
    intro he
    exact hu Z ⟨hz,fun X hx => ((normEnergy Z Y).mpr he).trans (h X hx)⟩

private theorem degenerate (S : Edges m n) (U : RMat m r) (V : RMat n r)
    (h : invOnTan S U V) (hz : m = 0 ∨ n = 0) :
    ∃ F, tangent U V F ∧ mcAstarAOT S U V F = U * Vᵀ ∧
      mcIsTheMinimizer S U V (mcAOT S U V F) := by
  have he : tangent U V (U * Vᵀ) := ⟨Vᵀ,0,by simp⟩
  obtain ⟨F,⟨hf,ha⟩,_⟩ := h _ he
  have one (X Y : RMat m n) : X = Y := by
    ext i j
    rcases hz with h0|h0
    · subst m
      exact Fin.elim0 i
    · subst n
      exact Fin.elim0 j
  refine ⟨F,hf,ha,⟨⟨one _ _,fun Z _ => le_of_eq (congrArg mcFrobNorm (one _ _))⟩,fun Z _ => one _ _⟩⟩

theorem solution : Audit.A10219.claim_61 ↔ Audit.A10219s61.claim_1 := by
  constructor
  · intro h m n r hm hn S U V hu hv hfull
    have hi := (invert S hu hv).mpr hfull
    obtain ⟨F,ht,he,hmin⟩ := h m n r S U V hu hv hi
    refine ⟨F,(fixTan hu hv F).mp ht,he,?_,(minimizer S U V _).mp hmin⟩
    intro G hg hg'
    have hE : tangent U V (U * Vᵀ) := ⟨Vᵀ,0,by simp⟩
    obtain ⟨W,_,uniq⟩ := hi _ hE
    exact (uniq G ⟨(fixTan hu hv G).mpr hg,hg'⟩).trans (uniq F ⟨ht,he⟩).symm
  · intro h m n r S U V hu hv hi
    suffices goal : ∃ F, tangent U V F ∧ mcAstarAOT S U V F = U * Vᵀ ∧
        mcIsTheMinimizer S U V (mcAOT S U V F) by
      obtain ⟨F,ht,he,hmin⟩ := goal
      exact ⟨F,ht,he,(minimizer S U V _).mpr hmin⟩
    by_cases hz : m = 0 ∨ n = 0
    · exact degenerate S U V hi hz
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => hz (.inl h0))
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => hz (.inr h0))
    obtain ⟨F,ht,he,_,hmin⟩ := h m n r hm hn S U V hu hv ((invert S hu hv).mp hi)
    exact ⟨F,(fixTan hu hv F).mpr ht,he,hmin⟩

end Sub.S10219s61
