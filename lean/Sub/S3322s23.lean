import Mathlib
import Audit.A3322
import Audit.A3322s23

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3322s23

open SimpleGraph Finset Audit.A3322
open scoped Classical

private theorem cube (n : ℕ) :
    hypercubeGraph n = Audit.A3322s23.hypercubeGraph n := by
  ext x y
  change (univ.filter (fun i : Fin n => x i ≠ y i)).card = 1 ↔
    ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i,e⟩
    have ok (j) : x j ≠ y j ↔ j = i := by
      have a := congrArg (fun S : Finset (Fin n) => j ∈ S) e
      simpa using Iff.of_eq a
    exact ⟨i,(ok i).mpr rfl,fun j h => by_contra fun d => h ((ok j).mp d)⟩
  · rintro ⟨i,h,t⟩
    refine ⟨i,?_⟩
    ext j
    by_cases a : j = i
    · subst j
      simp [h]
    · simp [t j a,a]

private theorem same (n : ℕ) (S : Finset (Fin n → Bool)) :
    IsEdgeMetricGenerator (hypercubeGraph n) S ↔
      S.Nonempty ∧ Audit.A3322s23.IsEdgeMetricGenerator n S := by
  rw [cube]
  constructor
  · rintro ⟨ne,gen⟩
    refine ⟨ne,fun a b neq => ?_⟩
    exact gen a.val a.property b.val b.property (fun he => neq (Subtype.ext he))
  · rintro ⟨ne,gen⟩
    refine ⟨ne,fun a ha b hb neq => ?_⟩
    exact gen ⟨a,ha⟩ ⟨b,hb⟩ (fun he => neq (congrArg Subtype.val he))

private theorem bounds (n : ℕ) (pos : 1 ≤ n) :
    edgeMetricDim (hypercubeGraph n) ≤ n ↔ Audit.A3322s23.edgeMetricDimension n ≤ n := by
  let P := Audit.A3322s23.IsEdgeMetricGenerator n
  let L : Set ℕ := {k | ∃ S : Finset (Fin n → Bool), S.card = k ∧
    IsEdgeMetricGenerator (hypercubeGraph n) S}
  let R : Set ℕ := {k | ∃ S : Finset (Fin n → Bool), S.card = k ∧ P S}
  change sInf L ≤ n ↔ sInf R ≤ n
  have sub : L ⊆ R := by
    rintro k ⟨S,h,g⟩
    exact ⟨S,h,((same n S).mp g).2⟩
  have addOne (k : ℕ) (hk : k ∈ R) : ∃ m ∈ L, m ≤ max 1 k := by
    obtain ⟨S,rfl,gen⟩ := hk
    by_cases hs : S.Nonempty
    · exact ⟨S.card, ⟨S,rfl,(same n S).mpr ⟨hs,gen⟩⟩, le_max_right _ _⟩
    · have emp := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      let x : Fin n → Bool := fun _ => false
      refine ⟨1,⟨{x},card_singleton x,(same n _).mpr ⟨singleton_nonempty _,?_⟩⟩,
        le_max_left _ _⟩
      intro a b ne
      obtain ⟨w,hw,_⟩ := gen a b ne
      exact False.elim (notMem_empty w hw)
  constructor
  · intro low
    by_cases non : L.Nonempty
    · exact (Nat.sInf_le (sub (Nat.sInf_mem non))).trans low
    · have r : R = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        intro k hk
        obtain ⟨m,l,_⟩ := addOne k hk
        exact non ⟨m,l⟩)
      simp [r]
  · intro low
    by_cases non : R.Nonempty
    · obtain ⟨m,l,p⟩ := addOne _ (Nat.sInf_mem non)
      exact (Nat.sInf_le l).trans (p.trans (max_le pos low))
    · have l := Set.not_nonempty_iff_eq_empty.mp (fun h : L.Nonempty => non (h.mono sub))
      simp [l]

theorem solution : Audit.A3322.claim_23 ↔ Audit.A3322s23.claim_1 := by
  exact ⟨fun h n p => (bounds n p).mp (h n p),fun h n p => (bounds n p).mpr (h n p)⟩

end Sub.S3322s23
