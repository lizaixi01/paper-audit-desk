import Mathlib
import Audit.A3549
import Audit.A3549s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s16

def joinHomA (R : Type) [CommRing R] (I : Ideal R) :
    Audit.A3549.RJoinI R I →+* Audit.A3549s16.rJoinI R I where
  toFun x := ⟨x.1, by
    obtain ⟨r, i, hi, ha, hb⟩ := x.2
    exact ⟨r, i, hi, Prod.ext_iff.mpr ⟨ha, hb⟩⟩⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' := by intro x y; apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' := by intro x y; apply Subtype.ext; rfl

def joinHomB (R : Type) [CommRing R] (I : Ideal R) :
    Audit.A3549s16.rJoinI R I →+* Audit.A3549.RJoinI R I where
  toFun x := ⟨x.1, by
    obtain ⟨r, i, hi, hp⟩ := x.2
    refine ⟨r, i, hi, ?_, ?_⟩
    · have h1 := congrArg Prod.fst hp
      simpa using h1
    · have h2 := congrArg Prod.snd hp
      simpa using h2⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' := by intro x y; apply Subtype.ext; rfl
  map_zero' := by apply Subtype.ext; rfl
  map_add' := by intro x y; apply Subtype.ext; rfl

theorem solution : Audit.A3549.claim_16 ↔ Audit.A3549s16.claim_1 := by
  constructor
  · intro hA
    intro R inst I hTop hBot
    have hV : Audit.A3549s16.tildeV R I = Audit.A3549.vTildeI R I :=
      RingHom.ext fun ⟨a, b⟩ => rfl
    have hU : Audit.A3549s16.tildeU R I = Audit.A3549.uTildeI R I := rfl
    have hUP_A : Audit.A3549s16.tildeUPrime R I =
        (Audit.A3549.uPrimeI R I).comp (joinHomB R I) :=
      RingHom.ext fun x => rfl
    have hVP_B : Audit.A3549s16.tildeVPrime R I =
        (Audit.A3549.vTildePrimeI R I).comp (joinHomB R I) :=
      RingHom.ext fun x => rfl
    have hUP_B : Audit.A3549.uPrimeI R I =
        (Audit.A3549s16.tildeUPrime R I).comp (joinHomA R I) :=
      RingHom.ext fun x => rfl
    have hVP_A : Audit.A3549.vTildePrimeI R I =
        (Audit.A3549s16.tildeVPrime R I).comp (joinHomA R I) :=
      RingHom.ext fun x => rfl
    obtain ⟨hsq, huniv⟩ := hA R I hBot hTop
    refine ⟨?_, ?_⟩
    · rw [hV, hUP_A, ← RingHom.comp_assoc, ← hsq, RingHom.comp_assoc, ← hVP_B, ← hU]
    · intro S instS a b hab
      rw [hV, hU] at hab
      obtain ⟨h, hh, huniq⟩ := huniv S b a hab.symm
      refine ⟨(joinHomA R I).comp h, ⟨?_, ?_⟩, ?_⟩
      · rw [← RingHom.comp_assoc, ← hUP_B]
        exact hh.2
      · rw [← RingHom.comp_assoc, ← hVP_A]
        exact hh.1
      · intro φ' hφ'
        have ha1 : ∀ s : S, (φ' s).1 = a s := by
          intro s
          have hs := RingHom.congr_fun hφ'.1 s
          simpa [Audit.A3549s16.tildeUPrime] using hs
        have ha2 : ∀ s : S, (h s).1 = a s := by
          intro s
          have hs := RingHom.congr_fun hh.2 s
          simpa [Audit.A3549.uPrimeI] using hs
        apply RingHom.ext
        intro s
        apply Subtype.ext
        change (φ' s).1 = (h s).1
        rw [ha1 s, ha2 s]
  · intro hB
    intro R inst I hBot hTop
    have hV : Audit.A3549s16.tildeV R I = Audit.A3549.vTildeI R I :=
      RingHom.ext fun ⟨a, b⟩ => rfl
    have hU : Audit.A3549s16.tildeU R I = Audit.A3549.uTildeI R I := rfl
    have hUP_A : Audit.A3549s16.tildeUPrime R I =
        (Audit.A3549.uPrimeI R I).comp (joinHomB R I) :=
      RingHom.ext fun x => rfl
    have hVP_B : Audit.A3549s16.tildeVPrime R I =
        (Audit.A3549.vTildePrimeI R I).comp (joinHomB R I) :=
      RingHom.ext fun x => rfl
    have hUP_B : Audit.A3549.uPrimeI R I =
        (Audit.A3549s16.tildeUPrime R I).comp (joinHomA R I) :=
      RingHom.ext fun x => rfl
    have hVP_A : Audit.A3549.vTildePrimeI R I =
        (Audit.A3549s16.tildeVPrime R I).comp (joinHomA R I) :=
      RingHom.ext fun x => rfl
    obtain ⟨hsq, huniv⟩ := hB R I hTop hBot
    refine ⟨?_, ?_⟩
    · rw [← hU, hVP_A, ← RingHom.comp_assoc, ← hsq, RingHom.comp_assoc, ← hUP_B, hV]
    · intro A instA f g hfg
      rw [← hU, ← hV] at hfg
      obtain ⟨k, hk, huniq⟩ := huniv A g f hfg.symm
      refine ⟨(joinHomB R I).comp k, ⟨?_, ?_⟩, ?_⟩
      · rw [← RingHom.comp_assoc, ← hVP_B]
        exact hk.2
      · rw [← RingHom.comp_assoc, ← hUP_A]
        exact hk.1
      · intro ψ' hψ'
        have ha1 : ∀ s : A, (ψ' s).1 = g s := by
          intro s
          have hs := RingHom.congr_fun hψ'.2 s
          simpa [Audit.A3549.uPrimeI] using hs
        have ha2 : ∀ s : A, (k s).1 = g s := by
          intro s
          have hs := RingHom.congr_fun hk.1 s
          simpa [Audit.A3549s16.tildeUPrime] using hs
        apply RingHom.ext
        intro s
        apply Subtype.ext
        change (ψ' s).1 = (k s).1
        rw [ha1 s, ha2 s]

end Sub.S3549s16
