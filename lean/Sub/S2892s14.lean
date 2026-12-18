import Audit.A2892
import Audit.A2892s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s14

def matrixEquiv : Audit.A2892.MxM ≃ Audit.A2892s14.IntegralMatrix where
  toFun A := ⟨A.a,A.b,A.c,A.d⟩
  invFun A := ⟨A.a,A.b,A.c,A.d⟩
  left_inv := by intro A; cases A; rfl
  right_inv := by intro A; cases A; rfl

def formEquiv : Audit.A2892.MxT ≃ Audit.A2892s14.MarkedForm where
  toFun Q := ⟨Q.f,Q.g,Q.l,Q.x,Q.y⟩
  invFun Q := ⟨Q.alpha,Q.beta,Q.gamma,Q.r,Q.s⟩
  left_inv := by intro Q; cases Q; rfl
  right_inv := by intro Q; cases Q; rfl

theorem orbit_image (G : Audit.A2892.MxM → Prop) (G' : Audit.A2892s14.IntegralMatrix → Prop)
    (hG : ∀ A, G A ↔ G' (matrixEquiv A)) (Q : Audit.A2892.MxT) :
    formEquiv '' {P | ∃ A, G A ∧ Audit.A2892.mxAct Q A = P} =
      {P | ∃ A, G' A ∧ Audit.A2892s14.act (formEquiv Q) A = P} := by
  ext P
  constructor
  · rintro ⟨V,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨matrixEquiv A,(hG A).mp hA,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    refine ⟨Audit.A2892.mxAct Q (matrixEquiv.symm A),
      ⟨matrixEquiv.symm A, (hG _).mpr ?_, rfl⟩, ?_⟩
    · rw [matrixEquiv.apply_symm_apply]
      exact hA
    · change Audit.A2892s14.act (formEquiv Q) (matrixEquiv (matrixEquiv.symm A)) = _
      rw [matrixEquiv.apply_symm_apply]

theorem orbits_membership (G : Audit.A2892.MxM → Prop) (G' : Audit.A2892s14.IntegralMatrix → Prop)
    (hG : ∀ A, G A ↔ G' (matrixEquiv A)) (U : Set Audit.A2892.MxT)
    (U' : Set Audit.A2892s14.MarkedForm) (hU : ∀ Q, Q ∈ U ↔ formEquiv Q ∈ U')
    (S : Set Audit.A2892.MxT) :
    S ∈ Audit.A2892.mxOrbits G U ↔ formEquiv.setCongr S ∈ Audit.A2892s14.orbits G' U' := by
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact ⟨formEquiv Q,(hU Q).mp hQ,orbit_image G G' hG Q⟩
  · rintro ⟨Q,hQ,hS⟩
    let Q' := formEquiv.symm Q
    have hQ' : Q' ∈ U := (hU Q').mpr (by
      change formEquiv (formEquiv.symm Q) ∈ U'
      rw [formEquiv.apply_symm_apply]
      exact hQ)
    refine ⟨Q',hQ',formEquiv.setCongr.injective ?_⟩
    calc
      formEquiv.setCongr S = {P | ∃ A, G' A ∧ Audit.A2892s14.act Q A = P} := hS
      _ = formEquiv.setCongr {P | ∃ A, G A ∧ Audit.A2892.mxAct Q' A = P} := by
        change _ = formEquiv '' {P | ∃ A, G A ∧ Audit.A2892.mxAct Q' A = P}
        rw [orbit_image G G' hG Q']
        change {P | ∃ A, G' A ∧ Audit.A2892s14.act Q A = P} =
          {P | ∃ A, G' A ∧ Audit.A2892s14.act (formEquiv (formEquiv.symm Q)) A = P}
        rw [formEquiv.apply_symm_apply]

def orbitEquiv (G : Audit.A2892.MxM → Prop) (G' : Audit.A2892s14.IntegralMatrix → Prop)
    (hG : ∀ A, G A ↔ G' (matrixEquiv A)) (U : Set Audit.A2892.MxT)
    (U' : Set Audit.A2892s14.MarkedForm) (hU : ∀ Q, Q ∈ U ↔ formEquiv Q ∈ U') :
    ↥(Audit.A2892.mxOrbits G U) ≃ ↥(Audit.A2892s14.orbits G' U') :=
  formEquiv.setCongr.subtypeEquiv (orbits_membership G G' hG U U' hU)

def rootEquiv (N D : ℤ) : ↥(Audit.A2892.mxRoots N D) ≃ ↥(Audit.A2892s14.roots N D) :=
  (Equiv.refl ℤ).subtypeEquiv (fun m => by
    change (0 ≤ m ∧ m < 2*N ∧ 4*N ∣ m^2-D) ↔
      (0 ≤ m ∧ m < 2*N ∧ (m^2 ≡ D [ZMOD 4*N]))
    rw [Int.modEq_iff_dvd, ← neg_sub D (m^2), dvd_neg])

theorem equivalence_congr {A A' B B' : Type} (e : A ≃ A') (f : B ≃ B') :
    Nonempty (A ≃ B) ↔ Nonempty (A' ≃ B') := by
  constructor
  · rintro ⟨g⟩
    exact ⟨e.symm.trans (g.trans f)⟩
  · rintro ⟨g⟩
    exact ⟨e.trans (g.trans f.symm)⟩

def ordinaryEquiv (n C D : ℤ) :
    ↥(Audit.A2892.mxOrbits (Audit.A2892.mxGamma n) (Audit.A2892.mxOrd n C D)) ≃
    ↥(Audit.A2892s14.orbits (Audit.A2892s14.gammaZero n) (Audit.A2892s14.ordinaryForms n C D)) :=
  orbitEquiv (Audit.A2892.mxGamma n) (Audit.A2892s14.gammaZero n) (fun _ => Iff.rfl)
    (Audit.A2892.mxOrd n C D) (Audit.A2892s14.ordinaryForms n C D) (fun _ => Iff.rfl)

def markedEquiv (n h C D : ℤ) :
    ↥(Audit.A2892.mxOrbits (Audit.A2892.mxTwist n h) (Audit.A2892.mxMarked n h C D)) ≃
    ↥(Audit.A2892s14.orbits (Audit.A2892s14.semicolonGroup n h) (Audit.A2892s14.markedForms n h C D)) :=
  orbitEquiv (Audit.A2892.mxTwist n h) (Audit.A2892s14.semicolonGroup n h) (fun _ => Iff.rfl)
    (Audit.A2892.mxMarked n h C D) (Audit.A2892s14.markedForms n h C D) (fun _ => Iff.rfl)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_14 ↔ Audit.A2892s14.claim_1 := by
  unfold Audit.A2892.claim_14 Audit.A2892s14.claim_1 Audit.A2892.mxQhyp
  constructor
  · rintro ⟨H,K⟩
    constructor
    · intro n C D hn hc hd
      exact (equivalence_congr (rootEquiv (n*C) D) (ordinaryEquiv n C D)).mp (H n C D hn hc hd)
    · intro n h C D hn hh hdiv h24 hp hc hd
      exact (equivalence_congr (rootEquiv (n*C) (D+4*C^2*(n/h))) (markedEquiv n h C D)).mp
        (K n h C D ⟨hn,hh,hdiv,h24,hp⟩ hc hd)
  · rintro ⟨H,K⟩
    constructor
    · intro n C D hn hc hd
      exact (equivalence_congr (rootEquiv (n*C) D) (ordinaryEquiv n C D)).mpr (H n C D hn hc hd)
    · intro n h C D ⟨hn,hh,hdiv,h24,hp⟩ hc hd
      exact (equivalence_congr (rootEquiv (n*C) (D+4*C^2*(n/h))) (markedEquiv n h C D)).mpr
        (K n h C D hn hh hdiv h24 hp hc hd)

end Sub.S2892s14
