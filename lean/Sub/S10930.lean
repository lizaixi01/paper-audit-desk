import Audit.A3307
import Audit.A3307s59
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.PNat.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10930

open Audit.A3307 Audit.A3307s59 Finset Filter Topology
open scoped ENNReal Classical

private def plusOne : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm

private def upWindow (Φ : ℕ → Finset ℕ) : W N :=
  fun i => (Φ i).map plusOne.toEmbedding

private def reindex (f : ℕ → ℂ) : CF N := fun n => f (plusOne.symm n)

private theorem upShift (S : Finset ℕ) (m : ℕ+) :
    (shiftSet S m.val).map plusOne.toEmbedding =
    (S.map plusOne.toEmbedding).image (· + m) := by
  have hx (u : ℕ) : plusOne (u + m.val) = plusOne u + m := by
    apply Subtype.ext
    change u + m.val + 1 = u + 1 + m.val
    omega
  ext y
  simp only [shiftSet,Finset.mem_map,Finset.mem_image,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨plusOne u,⟨u,hu,rfl⟩,(hx u).symm⟩
  · rintro ⟨w,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u + m.val,⟨u,hu,rfl⟩,hx u⟩

private theorem gapAsCard {α : Type} [DecidableEq α] (S V : Finset α) :
    gapSet S V = (((S ∪ V).card - (S ∩ V).card : ℕ) : ℝ) / S.card := by
  have de : (fun a b : α => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq α) :=
    Subsingleton.elim _ _
  unfold gapSet
  rw [de]
  have hi : (S ∩ V) ⊆ S ∪ V := fun i h => mem_union.mpr (Or.inl (mem_inter.mp h).1)
  have he : (S \ V) ∪ (V \ S) = (S ∪ V) \ (S ∩ V) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  rw [he,card_sdiff_of_subset hi]

private theorem shiftCard (S : Finset ℕ) (m : ℕ+) :
    gapSet (S.map plusOne.toEmbedding)
      (@Finset.image N N (fun a b => Classical.propDecidable (a=b))
        (fun n => n+m) (S.map plusOne.toEmbedding)) =
    (symmDiffCard (shiftSet S m.val) S : ℝ) / (S.card:ℝ) := by
  have de : (fun a b : N => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq N) :=
    Subsingleton.elim _ _
  rw [de, ← upShift, gapAsCard, ← map_union, ← map_inter, card_map, card_map, card_map,
    union_comm, inter_comm]
  rfl

private theorem folnerTransport (Φ : ℕ → Finset ℕ) : fol (upWindow Φ) ↔ IsFolner Φ := by
  unfold fol natWin IsFolner stableShifts upWindow
  simp only [← card_pos,card_map,shiftCard]
  constructor
  · rintro ⟨h,q⟩
    refine ⟨h,fun m => ?_⟩
    cases m with
    | zero => simp [shiftSet,symmDiffCard]
    | succ k => exact q ⟨k+1,Nat.succ_pos _⟩
  · exact fun h => ⟨h.1,fun m => h.2 m.val⟩

private theorem posM (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (i : ℕ) :
    0 ≤ avgSq Φ f i := by
  unfold avgSq
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private theorem energyShift (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) :
    energy (upWindow Φ) (reindex f) = avgSq Φ f := by
  funext i
  simp [energy,avgR,upWindow,reindex,avgSq]

private theorem shiftIP (Φ : ℕ → Finset ℕ) (f h : ℕ → ℂ) (z : ℂ) :
    ip (upWindow Φ) (reindex f) (reindex h) z ↔ HasInnerProduct Φ f h z := by
  unfold ip HasInnerProduct
  have hA : (avr (upWindow Φ) (fun n => reindex f n * star (reindex h n))) = avgInner Φ f h := by
    funext i
    simp [avr,upWindow,reindex,avgInner]
  rw [hA]

private theorem limTransport (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) (b : BesNormFinite Φ f) :
    sn (upWindow Φ) (reindex f) = ENNReal.ofReal (besNorm Φ f) := by
  obtain ⟨c,_,hc⟩ := b
  have hu : IsBoundedUnder (· ≤ ·) atTop (avgSq Φ f) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hc)
  have hl : IsCoboundedUnder (· ≤ ·) atTop (avgSq Φ f) :=
    isCoboundedUnder_le_of_le atTop (posM Φ f)
  unfold sn besNorm
  rw [energyShift]
  exact ((ENNReal.ofReal_mono.comp Real.sqrt_monotone).map_limsup_of_continuousAt
    (avgSq Φ f) (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt hu hl).symm

private theorem finiteTransport (Φ : ℕ → Finset ℕ) (f : ℕ → ℂ) :
    inL (upWindow Φ) (reindex f) ↔ BesNormFinite Φ f := by
  constructor
  · intro H
    unfold inL sn at H
    rw [energyShift] at H
    obtain ⟨c,hc,ht⟩ := exists_between H
    have hu : IsBoundedUnder (· ≤ ·) atTop (avgSq Φ f) := by
      apply isBoundedUnder_of_eventually_le (a:=c.toReal^2)
      filter_upwards [eventually_lt_of_limsup_lt hc] with i hi
      have b := (ENNReal.ofReal_le_iff_le_toReal ht.ne).mp hi.le
      exact (Real.sqrt_le_iff.mp b).2
    obtain ⟨C,hC⟩ := hu.bddAbove_range
    exact ⟨C,(posM Φ f 0).trans (hC (Set.mem_range_self 0)),fun n => hC (Set.mem_range_self n)⟩
  · intro b
    unfold inL
    rw [limTransport Φ f b]
    exact ENNReal.ofReal_lt_top

private theorem liftOnto (F : W N) : ∃ Φ, upWindow Φ = F := by
  refine ⟨fun i => (F i).map plusOne.symm.toEmbedding,?_⟩
  funext i
  ext x
  simp [upWindow]

private theorem funcsOnto (g : CF N) : ∃ f, reindex f = g := by
  refine ⟨fun n => g (plusOne n),?_⟩
  funext i
  simp [reindex]

private theorem compareOn (Φ : ℕ → Finset ℕ) (f g : ℕ → ℂ) (z : ℂ)
    (hf : BesNormFinite Φ f) (hg : BesNormFinite Φ g) :
    ENNReal.ofReal ‖z‖ ≤ sn (upWindow Φ) (reindex f) * sn (upWindow Φ) (reindex g) ↔
      ‖z‖ ≤ besNorm Φ f * besNorm Φ g := by
  rw [limTransport Φ f hf,limTransport Φ g hg, ← ENNReal.ofReal_mul (show 0 ≤ besNorm Φ f from Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem solution : Audit.A3307.claim_59 ↔ Audit.A3307s59.claim_1 := by
  constructor
  · intro h Φ f g hΦ hf hg z hip
    exact (compareOn Φ f g z hf hg).mp
      (h (upWindow Φ) ((folnerTransport _).mpr hΦ) (reindex f) (reindex g) z
        ((finiteTransport _ _).mpr hf) ((finiteTransport _ _).mpr hg)
        ((shiftIP _ _ _ _).mpr hip))
  · intro h F hF f g z hf hg hip
    obtain ⟨Φ,rfl⟩ := liftOnto F
    obtain ⟨u,rfl⟩ := funcsOnto f
    obtain ⟨v,rfl⟩ := funcsOnto g
    have h₁ := (finiteTransport _ _).mp hf
    have h₂ := (finiteTransport _ _).mp hg
    exact (compareOn Φ u v z h₁ h₂).mpr
      (h Φ u v ((folnerTransport _).mp hF) h₁ h₂ z ((shiftIP _ _ _ _).mp hip))

end Sub.S10930
