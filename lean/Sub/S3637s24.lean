import Audit.A3637
import Audit.A3637s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3637s24

theorem level_iff {X : Type} [MetricSpace X] (a : Ordinal.{0}) (A : Set (Set X)) :
    Audit.A3637.RrLevel false a A ↔ Audit.A3637s24.Level a A := by
  constructor
  · intro h
    induction h with
    | bounded hb => exact Audit.A3637s24.Level.bounded hb
    | split ha n hn β C hC hs ih =>
      have hdim : n = 1 := hn.resolve_left Bool.false_ne_true
      subst n
      exact Audit.A3637s24.Level.split ha β C hC ih
  · intro h
    induction h with
    | bounded hb => exact Audit.A3637.RrLevel.bounded hb
    | split ha β C hC hs ih =>
      exact Audit.A3637.RrLevel.split ha 1 (Or.inr rfl) β C hC ih

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3637.claim_24 ↔ Audit.A3637s24.claim_1 := by
  unfold Audit.A3637.claim_24 Audit.A3637s24.claim_1 Audit.A3637.rrFDC
  constructor
  · intro h X _
    constructor
    · intro hA
      obtain ⟨a,ha⟩ := (h X).2 hA
      exact ⟨a,(level_iff a _).mp ha⟩
    · constructor
      · intro hA
        obtain ⟨n,hn⟩ := (h X).1.mp hA
        exact ⟨n,(level_iff n _).mp hn⟩
      · rintro ⟨n,hn⟩
        exact (h X).1.mpr ⟨n,(level_iff n _).mpr hn⟩
  · intro h X _
    constructor
    · constructor
      · intro hA
        obtain ⟨n,hn⟩ := (h X).2.mp hA
        exact ⟨n,(level_iff n _).mpr hn⟩
      · rintro ⟨n,hn⟩
        exact (h X).2.mpr ⟨n,(level_iff n _).mp hn⟩
    · intro hA
      obtain ⟨a,ha⟩ := (h X).1 hA
      exact ⟨a,(level_iff a _).mpr ha⟩

end Sub.S3637s24
