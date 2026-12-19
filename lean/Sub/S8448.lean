import Mathlib
import Audit.A4257

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8448

open Audit.A4257

open MeasureTheory Cardinal TopologicalSpace

abbrev CantorPoints := ℕ → Bool
abbrev CantorCopy := {f : CantorPoints → ℝ // Continuous f ∧ Function.Injective f}
abbrev Request := CantorCopy × Bool

lemma cantormk : Cardinal.mk CantorPoints = continuum := by
  rw [show CantorPoints = (ℕ → Bool) from rfl,mk_arrow,lift_id,lift_id,
    mk_bool,mk_nat,two_power_aleph0]

lemma request_le : Cardinal.mk Request ≤ continuum := by
  let enc (f : CantorCopy) := f.val ∘ denseSeq CantorPoints
  have he : Function.Injective enc := by
    intro f g h
    exact Subtype.ext ((denseRange_denseSeq CantorPoints).equalizer f.property.1 g.property.1 h)
  rw [show Request = (CantorCopy × Bool) from rfl,mk_prod,lift_id,lift_id]
  apply Cardinal.mul_le_of_le aleph0_le_continuum
  · apply le_trans (mk_le_of_injective he)
    rw [mk_arrow,lift_id,lift_id,mk_nat,mk_real,continuum_power_aleph0]
  exact (mk_le_aleph0_iff.mpr (inferInstance : Countable Bool)).trans aleph0_le_continuum

-- Meet every copy of Cantor space twice, always choosing a fresh point.
lemma distinct_points {ι : Type} (U : ι → CantorCopy) (hι : Cardinal.mk ι ≤ continuum) :
    ∃ f : ι → ℝ, Function.Injective f ∧ ∀ q, f q ∈ Set.range (U q).val := by
  classical
  obtain ⟨r,hw,hr⟩ := Cardinal.exists_ord_eq ι
  let _ := linearOrderOfSTO r
  have : WellFoundedLT ι := hw.wf
  have hchoose (i : ι) (prev : ∀ j : ι, j < i → ℝ) :
      ∃ x ∈ Set.range (U i).val, ∀ j h, x ≠ prev j h := by
    let u (j : ↥(Set.Iio i)) := prev j.val j.property
    have h1 : Cardinal.mk (Set.range u) < continuum :=
      ((mk_range_le (f:=u)).trans_lt (mk_Iio_lt i hr)).trans_le hι
    have h2 : Cardinal.mk (Set.range (U i).val) = continuum :=
      (mk_range_eq _ (U i).property.2).trans cantormk
    have hn : ¬Set.range (U i).val ⊆ Set.range u :=
      fun h => h1.not_ge (h2.ge.trans (mk_le_mk_of_subset h))
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
    exact ⟨x,hx,fun j h he => hx' ⟨⟨j,h⟩,he.symm⟩⟩
  let select i p := (hchoose i p).choose
  let f := wellFounded_lt.fix (C:=fun _ : ι => ℝ) select
  have hf (i) : f i ∈ Set.range (U i).val ∧ ∀ j : ι, j < i → f i ≠ f j := by
    have hh : f i = select i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    exact ⟨hh.symm ▸ (hchoose i (fun j _ => f j)).choose_spec.1,
      fun j hj => by rw [hh]; exact (hchoose i (fun j _ => f j)).choose_spec.2 j hj⟩
  refine ⟨f,?_,fun i => (hf i).1⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => (hf i).2 j h he)
    (le_of_not_gt fun h => (hf j).2 i h he.symm)

lemma bernstein_partition :
    ∃ E : Set ℝ, ∀ K : Set ℝ, IsCompact K → (K ⊆ E ∨ K ⊆ Eᶜ) → K.Countable := by
  obtain ⟨f,hi,hf⟩ := distinct_points Prod.fst request_le
  let E := Set.range (fun a : CantorCopy => f (a,true))
  refine ⟨E,?_⟩
  intro K hK h
  by_contra hn
  obtain ⟨g,hg,hc,hin⟩ := hK.isClosed.exists_nat_bool_injection_of_not_countable hn
  let a : CantorCopy := ⟨g,hc,hin⟩
  have he (b : Bool) : f (a,b) ∈ K := hg (hf (a,b))
  rcases h with hs|hs
  · obtain ⟨c,hca⟩ := hs (he false)
    have : (c,true) = (a,false) := hi hca
    have hbool : true=false := congrArg Prod.snd this
    contradiction
  exact hs (he true) ⟨a,rfl⟩

lemma dimension_witness :
    ∃ E ⊆ Set.Icc (0:ℝ) 1, dimH E = 1 ∧ ∀ K ⊆ E, IsCompact K → dimH K = 0 := by
  obtain ⟨E,hE⟩ := bernstein_partition
  let I := Set.Icc (0:ℝ) 1
  have hd : dimH I = 1 := by
    have hh : (interior I).Nonempty := by
      unfold I
      rw [interior_Icc]
      exact Set.nonempty_Ioo.mpr zero_lt_one
    simpa using Real.dimH_of_nonempty_interior hh
  have hu := dimH_union (I ∩ E) (I ∩ Eᶜ)
  rw [← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ,hd] at hu
  rcases le_total (dimH (I ∩ E)) (dimH (I ∩ Eᶜ)) with h|h
  · rw [max_eq_right h] at hu
    exact ⟨I ∩ Eᶜ,Set.inter_subset_left,hu.symm,fun K hs hc =>
      dimH_countable (hE K hc (Or.inr (hs.trans Set.inter_subset_right)))⟩
  rw [max_eq_left h] at hu
  exact ⟨I ∩ E,Set.inter_subset_left,hu.symm,fun K hs hc =>
    dimH_countable (hE K hc (Or.inl (hs.trans Set.inter_subset_right)))⟩

-- Only part (a) is refuted. Part (b) is the separate Frostman statement.
theorem refute_claim_3 : ¬ Audit.A4257.claim_3 := by
  intro h
  obtain ⟨E,_,hE,hK⟩ := dimension_witness
  obtain ⟨K,hc,hs,hd⟩ := h.1 E 1 (by simpa using hE)
  rw [hK K hs hc,ENNReal.coe_one] at hd
  exact zero_ne_one hd

end Sub.S8448
