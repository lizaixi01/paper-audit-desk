import Audit.A3759
import Audit.A3759s50

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3759s50

open Finset

theorem span_rank {K I : Type} [Field K] [Fintype I] [DecidableEq I] {k : ℕ}
    (C : I → Fin k → K) (S : Finset I) :
    Audit.A3759.space C S = ⊤ ↔ Audit.A3759.rk C S = k := by
  unfold Audit.A3759.rk
  rw [Submodule.eq_top_iff_finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem exact_distance {K I : Type} [Field K] [Fintype I] [DecidableEq I] {k : ℕ}
    (C : I → Fin k → K) (d : ℕ) :
    Audit.A3759.exactDist C d ↔ Audit.A3759s50.distance C d := by
  rfl

theorem code_iff {K I : Type} [Field K] [Fintype I] [DecidableEq I] {k : ℕ}
    (C : I → Fin k → K) (d : ℕ) :
    (Audit.A3759.isCode C d ∧ Audit.A3759.exactDist C d) ↔ Audit.A3759s50.code C d := by
  unfold Audit.A3759.isCode Audit.A3759s50.code
  constructor
  · rintro ⟨⟨hk,hd,hr,_⟩,he⟩
    exact ⟨hk,hd,(span_rank C univ).mpr hr,(exact_distance C d).mp he⟩
  · rintro ⟨hk,hd,hs,he⟩
    have H := (exact_distance C d).mpr he
    exact ⟨⟨hk,hd,(span_rank C univ).mp hs,H.1⟩,H⟩

theorem recovery_iff {K I : Type} [Field K] [Fintype I] [DecidableEq I] {k : ℕ}
    (C : I → Fin k → K) (i : I) (r : ℕ) :
    Audit.A3759.recover C i r ↔ Audit.A3759s50.localRecover C i r := by
  unfold Audit.A3759.recover Audit.A3759s50.localRecover Audit.A3759.space
  constructor
  · rintro ⟨S,hi,hs,hm⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp hm
    exact ⟨S,hi,hs,c,hc.symm⟩
  · rintro ⟨S,hi,hs,c,hc⟩
    exact ⟨S,hi,hs,(Submodule.mem_span_image_finset_iff_exists_fun' K).mpr ⟨c,hc.symm⟩⟩

theorem locality_iff {K I : Type} [Field K] [Fintype I] [DecidableEq I] {k : ℕ}
    (C : I → Fin k → K) (r : ℕ) :
    Audit.A3759.info C r ↔ Audit.A3759s50.locality C r := by
  classical
  unfold Audit.A3759.info Audit.A3759s50.locality
  constructor
  · intro h
    refine ⟨Audit.A3759.shortSet C r,(span_rank C _).mpr h,?_⟩
    intro i hi
    exact (recovery_iff C i r).mp (Finset.mem_filter.mp hi).2
  · rintro ⟨S,hS,hR⟩
    change Audit.A3759.space C S = ⊤ at hS
    have hsub : S ⊆ Audit.A3759.shortSet C r :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(recovery_iff C i r).mpr (hR i hi)⟩
    have hle : Audit.A3759.space C S ≤ Audit.A3759.space C (Audit.A3759.shortSet C r) :=
      Submodule.span_mono (Set.image_mono (fun i hi => hsub hi))
    rw [hS] at hle
    exact (span_rank C _).mp (top_unique hle)

theorem redundancy_iff (n k m l : ℕ) :
    m + k = n + l ↔ (m : ℤ) - (l : ℤ) = (n : ℤ) - (k : ℤ) := by
  rw [sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3759.claim_50 ↔ Audit.A3759s50.claim_1 := by
  unfold Audit.A3759.claim_50 Audit.A3759s50.claim_1
  constructor
  · intro H K _ _ I _ _ k C d r hc hr hloc hnd
    obtain ⟨hc₀,hc₁⟩ := (code_iff C d).mpr hc
    obtain ⟨m,J,hJ,hDec,D,hm,hred,hc',hd',hloc'⟩ :=
      H K I k C d r hc₀ hc₁ hr ((locality_iff C r).mpr hloc) hnd
    letI : Fintype J := hJ
    letI : DecidableEq J := hDec
    exact ⟨m,J,hJ,hDec,D,hm,(redundancy_iff _ _ _ _).mp hred,
      (code_iff D d).mp ⟨hc',hd'⟩,(locality_iff D r).mp hloc'⟩
  · intro H K _ _ I _ _ k C d r hc hd hr hloc hnd
    obtain ⟨m,J,hJ,hDec,D,hm,hred,hc',hloc'⟩ :=
      H K I k C d r ((code_iff C d).mp ⟨hc,hd⟩) hr ((locality_iff C r).mp hloc) hnd
    letI : Fintype J := hJ
    letI : DecidableEq J := hDec
    obtain ⟨hc₀,hc₁⟩ := (code_iff D d).mpr hc'
    exact ⟨m,J,hJ,hDec,D,hm,(redundancy_iff _ _ _ _).mpr hred,hc₀,hc₁,
      (locality_iff D r).mpr hloc'⟩

end Sub.S3759s50
