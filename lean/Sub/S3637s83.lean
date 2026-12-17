import Mathlib
import Audit.A3637
import Audit.A3637s83

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3637s83

private theorem pseudo_agrees {X : Type} (d : X → X → ℝ) :
    Audit.A3637.grPseudo d ↔ Audit.A3637s83.metricLaws d :=
  ⟨fun ⟨hp,hz,hs,ht⟩ => ⟨hz,hs,ht,hp⟩, fun ⟨hz,hs,ht,hp⟩ => ⟨hp,hz,hs,ht⟩⟩


private theorem cover_agrees {X : Type} (U : Bool → Set (Set X)) (Z : Set X) :
    (∀ x, x ∈ Z ↔ ∃ b, ∃ A ∈ U b, x ∈ A) ↔ Audit.A3637s83.covers U Z := by
  unfold Audit.A3637s83.covers
  constructor
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩ := Set.mem_sUnion.mp hx
      rcases hA with h0 | h1
      · exact (h x).mpr ⟨false,A,h0,hxA⟩
      · exact (h x).mpr ⟨true,A,h1,hxA⟩
    · intro hx
      obtain ⟨b,A,hA,hxA⟩ := (h x).mp hx
      cases b
      · exact Set.mem_sUnion_of_mem hxA (Or.inl hA)
      · exact Set.mem_sUnion_of_mem hxA (Or.inr hA)
  · intro h x
    rw [← h]
    constructor
    · intro hx
      obtain ⟨A,hA,hxA⟩ := Set.mem_sUnion.mp hx
      rcases hA with h0 | h1
      · exact ⟨false,A,h0,hxA⟩
      · exact ⟨true,A,h1,hxA⟩
    · intro ⟨b,A,hA,hxA⟩
      cases b
      · exact Set.mem_sUnion_of_mem hxA (Or.inl hA)
      · exact Set.mem_sUnion_of_mem hxA (Or.inr hA)

private theorem steps_agree {X : Type} (d : X → X → ℝ) (r : ℝ) (F H : Set (Set X)) :
    Audit.A3637.grStep d r F H ↔ Audit.A3637s83.splitsOver d r F H := by
  constructor
  · intro first Z hZ
    obtain ⟨U,hcover,hiso,hsep⟩ := first Z hZ
    exact ⟨U,(cover_agrees U Z).mp hcover,fun i _ hA _ hB he => hsep i _ hA _ hB he,hiso⟩
  · intro second Z hZ
    obtain ⟨U,hcover,hsep,hiso⟩ := second Z hZ
    exact ⟨U,(cover_agrees U Z).mpr hcover,hiso,fun i _ hA _ hB he => hsep i hA hB he⟩

set_option maxHeartbeats 100000 in
private theorem levels_agree {X : Type} (d : X → X → ℝ) (a : Ordinal.{0}) (F : Set (Set X)) :
    Audit.A3637.GrLevel d a F ↔ Audit.A3637s83.Complexity d a F := by
  classical
  constructor
  · intro h
    induction h with
    | bounded hc hb => exact Audit.A3637s83.Complexity.bounded hc hb
    | decompose hc ha β H hs hl ih =>
      refine Audit.A3637s83.Complexity.decompose hc ha (fun r => β r.val) (fun r => H r.val) ?_ ?_
      · intro r
        exact ⟨(hs r.val r.property).1,(steps_agree d r.val _ _).mp (hs r.val r.property).2⟩
      · exact fun r => ih r.val r.property
  · intro h
    induction h with
    | bounded hc hb => exact Audit.A3637.GrLevel.bounded hc hb
    | decompose hc ha β H hs hl ih =>
      let β' (r : ℝ) := if hr : 0 < r then β ⟨r,hr⟩ else 0
      let H' (r : ℝ) := if hr : 0 < r then H ⟨r,hr⟩ else ∅
      refine Audit.A3637.GrLevel.decompose hc ha β' H' ?_ ?_
      · intro r hr
        unfold β' H'
        rw [dite_eq_left hr, dite_eq_left hr]
        exact ⟨(hs ⟨r,hr⟩).1,(steps_agree d r _ _).mpr (hs ⟨r,hr⟩).2⟩
      · intro r hr
        unfold β' H'
        rw [dite_eq_left hr, dite_eq_left hr]
        exact ih ⟨r,hr⟩

private theorem covers_one_agree (X : Audit.A3637.GrSpace) :
    Audit.A3637.grOne X ↔ ∀ r > 0, Audit.A3637s83.oneDimensionalCover X.d r := by
  constructor
  · intro h r hr
    obtain ⟨B,V,hcover,hbound,hsep⟩ := h r hr
    let U : Bool → Set (Set X.X) := fun b => V (finTwoEquiv.symm b)
    refine ⟨B,U,(cover_agrees U Set.univ).mp ?_,?_ ,?_⟩
    · intro x
      constructor
      · intro _
        obtain ⟨i,C,hC,hx⟩ := hcover x
        refine ⟨finTwoEquiv i,C,?_,hx⟩
        change C ∈ V (finTwoEquiv.symm (finTwoEquiv i))
        rw [Equiv.symm_apply_apply]
        exact hC
      · intro _
        exact Set.mem_univ _
    · exact fun b _ hA _ hB hne => hsep (finTwoEquiv.symm b) _ hA _ hB hne
    · exact fun b => hbound (finTwoEquiv.symm b)
  · intro h r hr
    obtain ⟨B,U,hcover,hsep,hbound⟩ := h r hr
    let V : Fin 2 → Set (Set X.X) := fun i => U (finTwoEquiv i)
    refine ⟨B,V,?_,?_,?_⟩
    · intro x
      obtain ⟨b,C,hC,hx⟩ := ((cover_agrees U Set.univ).mpr hcover x).mp (Set.mem_univ x)
      refine ⟨finTwoEquiv.symm b,C,?_,hx⟩
      change C ∈ U (finTwoEquiv (finTwoEquiv.symm b))
      rw [Equiv.apply_symm_apply]
      exact hC
    · exact fun i => hbound (finTwoEquiv i)
    · exact fun i _ hA _ hB hne => hsep (finTwoEquiv i) hA hB hne

private theorem product_agrees (X : Audit.A3637.GrSpace) (o x y : X.X) :
    Audit.A3637.grProd X o x y = Audit.A3637s83.productAt X.d o x y := by
  unfold Audit.A3637.grProd Audit.A3637s83.productAt
  rw [X.comm x o, X.comm y o]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3637.claim_83 ↔ Audit.A3637s83.claim_1 := by
  unfold Audit.A3637.claim_83 Audit.A3637s83.claim_1
  constructor
  · intro first X d o ⟨hz,hs,ht,hp⟩ hhyper
    let M : Audit.A3637.GrSpace := ⟨X,d,hp,hz,hs,ht⟩
    have hm : Audit.A3637.grHyper M o := by
      intro x y z
      rw [product_agrees,product_agrees,product_agrees]
      exact hhyper x y z
    obtain ⟨hone,⟨a,hlevel⟩⟩ := first M o hm
    exact ⟨(covers_one_agree M).mp hone,a,(levels_agree d a _).mp hlevel⟩
  · intro second M o hm
    have hhyper : ∀ x y z : M.X, min (Audit.A3637s83.productAt M.d o x y) (Audit.A3637s83.productAt M.d o y z) ≤
        Audit.A3637s83.productAt M.d o x z := by
      intro x y z
      rw [← product_agrees,← product_agrees,← product_agrees]
      exact hm x y z
    obtain ⟨hone,a,hlevel⟩ := second M.X M.d o ⟨M.self,M.comm,M.tri,M.pos⟩ hhyper
    exact ⟨(covers_one_agree M).mpr hone,a,(levels_agree M.d a _).mpr hlevel⟩

end Sub.S3637s83
