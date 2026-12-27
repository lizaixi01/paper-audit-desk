import Audit.A3307
import Audit.A3307s34
import Mathlib.Data.PNat.Equiv
import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9984

open Audit.A3307 Audit.A3307s34 MeasureTheory Set

def posPart (S : Set ℕ) := {n : ℕ+ | n.val ∈ S}
def withZero (A : Set ℕ+) := insert (0 : ℕ) (Subtype.val '' A)

theorem posZero (A : Set ℕ+) : posPart (withZero A) = A := by
  ext n
  simp [posPart,withZero]
  exact ⟨fun ⟨m,hm,he⟩ => (show m = n from Subtype.ext he) ▸ hm, fun h => ⟨n,h,rfl⟩⟩

def powers {K : Type} [CommGroup K] (g : K) : Multiplicative ℕ →* K where
  toFun t := g ^ t.toAdd
  map_one' := pow_zero _
  map_mul' x y := pow_add g x.toAdd y.toAdd

theorem extendPowers {K : Type} [CommGroup K] (a : ℕ+ → K)
    (h : ∀ m n, a (m+n) = a m * a n) (m : ℕ+) :
    powers (a 1) (Multiplicative.ofAdd m.val) = a m := by
  change a 1 ^ m.val = a m
  obtain ⟨n,rfl⟩ := Equiv.pnatEquivNat.symm.surjective m
  change a 1 ^ (n+1) = a (Nat.succPNat n)
  induction n with
  | zero => rw [pow_one]; rfl
  | succ n ih =>
    have he : Nat.succPNat (n+1) = Nat.succPNat n + 1 := rfl
    rw [he,h,pow_succ,ih]

theorem restrictBohr (S : Set ℕ) (hs : bohrZero S) : 0 ∈ S ∧ bohr (posPart S) true := by
  obtain ⟨P,hP⟩ := hs
  let := P.phaseGroup
  let := P.phaseMetric
  let := P.phaseCompact
  let := P.phaseContinuity
  let : MeasurableSpace P.carrier := borel P.carrier
  let : BorelSpace P.carrier := ⟨rfl⟩
  obtain ⟨a,U,hU,ho,hb,rfl⟩ := hP
  constructor
  · change a 1 ∈ U
    rwa [map_one]
  · refine ⟨P.carrier,P.phaseGroup,P.phaseMetric,P.phaseCompact,P.phaseContinuity,
      fun m => a (Multiplicative.ofAdd m.val),U,?_,?_,rfl⟩
    · intro m n
      exact map_mul a (Multiplicative.ofAdd m.val) (Multiplicative.ofAdd n.val)
    · exact ⟨hU,⟨1,ho⟩,fun _ => ho,Measure.haar,inferInstance,hb⟩

theorem extendBohr (S : Set ℕ) (h0 : 0 ∈ S) (hp : bohr (posPart S) true) :
    bohrZero S := by
  obtain ⟨K,g,d,hc,ht,a,U,hm,hU,hs⟩ := hp
  let : CommGroup K := g
  let : MetricSpace K := d
  let : CompactSpace K := hc
  let : IsTopologicalGroup K := ht
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨hu,_,h1,μ,hμ,hb⟩ := hU
  let : μ.IsHaarMeasure := hμ
  have hzero := h1 rfl
  have hhaar : (Measure.haar : Measure K) (frontier U) = 0 :=
    Measure.absolutelyContinuous_isHaarMeasure Measure.haar μ hb
  refine Exists.intro (@BohrPhase.mk K g d hc ht) ?_
  refine ⟨powers (a 1),U,hu,hzero,hhaar,?_⟩
  ext n
  change n ∈ S ↔ (powers (a 1)) (Multiplicative.ofAdd n) ∈ U
  by_cases hz : n = 0
  · subst n
    change 0 ∈ S ↔ powers (a 1) 1 ∈ U
    rw [map_one]
    exact iff_of_true h0 hzero
  · let m : ℕ+ := ⟨n,Nat.pos_of_ne_zero hz⟩
    change m ∈ posPart S ↔ powers (a 1) (Multiplicative.ofAdd m.val) ∈ U
    rw [hs,extendPowers a hm m]
    rfl

theorem solution : Audit.A3307.claim_34 ↔ Audit.A3307s34.claim_1 := by
  constructor
  · intro hp A B ha hb
    obtain ⟨a0,pa⟩ := restrictBohr A ha
    obtain ⟨b0,pb⟩ := restrictBohr B hb
    exact extendBohr (A ∩ B) ⟨a0,b0⟩ (hp (posPart A) (posPart B) pa pb)
  · intro hn A B ha hb
    have hA := extendBohr (withZero A) (mem_insert _ _) (by rwa [posZero])
    have hB := extendBohr (withZero B) (mem_insert _ _) (by rwa [posZero])
    have h := (restrictBohr _ (hn _ _ hA hB)).2
    change bohr (posPart (withZero A) ∩ posPart (withZero B)) true at h
    rwa [posZero,posZero] at h

end Sub.S9984
