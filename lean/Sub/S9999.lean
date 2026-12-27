import Audit.A3307
import Audit.A3307s60
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9999

open Filter Audit.A3307
open scoped Classical ENNReal Topology

def renum : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm

def moveF (F : W ℕ) : W ℕ+ := fun i => (F i).map renum.toEmbedding

def moveFn (f : ℕ → ℂ) : ℕ+ → ℂ := f ∘ renum.symm

theorem moveOnto : Function.Surjective moveF := by
  intro H
  refine ⟨fun i => (H i).map renum.symm.toEmbedding,?_⟩
  funext i
  simp [moveF, Finset.map_map]

theorem fnOnto : Function.Surjective moveFn := by
  intro h
  exact ⟨h ∘ renum,funext fun i => congrArg h (renum.apply_symm_apply i)⟩

theorem commuteMove (E : Finset ℕ) (m : ℕ+) :
    (E.map renum.toEmbedding).image (· + m) =
    (E.image (· + m.val)).map renum.toEmbedding := by
  have hm (x : ℕ) : renum x + m = renum (x+m.val) := by
    apply Subtype.ext
    change x + 1 + m.val = x + m.val + 1
    omega
  ext y
  simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨p,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,(hm x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,hm x⟩

def sigmaStable {X : Type} [DecidableEq X] (F : W X) (T : X → X) :=
  Tendsto (fun n =>
    ((((F n) \ ((F n).image T)) ∪ (((F n).image T) \ (F n))).card : ℝ) /
      ((F n).card : ℝ)) atTop (𝓝 0)

theorem stableEq {X : Type} [e : DecidableEq X] (F : W X) (T : X → X) :
    stableShifts F T ↔ sigmaStable F T := by
  have h : @sigmaStable X (Classical.typeDecidableEq X) F T ↔ @sigmaStable X e F T := by
    rw [Subsingleton.elim (Classical.typeDecidableEq X) e]
  exact h

theorem stableSame (F : W ℕ) (m : ℕ+) :
    stableShifts (moveF F) (· + m) ↔ stableShifts F (· + m.val) := by
  simp only [stableEq, sigmaStable, moveF, commuteMove, ← Finset.map_sdiff,
    ← Finset.map_union, Finset.card_map]

def normalF (F : W ℕ) : Prop :=
  (∀ i, (F i).Nonempty) ∧ ∀ t : ℕ, stableShifts F (· + t)

theorem folSame (F : W ℕ) : fol (moveF F) ↔ normalF F := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun i => Finset.map_nonempty.mp (a i),?_⟩
    intro t
    by_cases ht : t = 0
    · subst t
      rw [stableEq]
      simp [sigmaStable]
    · let m : ℕ+ := ⟨t,Nat.pos_of_ne_zero ht⟩
      exact (stableSame F m).mp (b m)
  · rintro ⟨a,b⟩
    exact ⟨fun i => Finset.map_nonempty.mpr (a i),fun m => (stableSame F m).mpr (b _)⟩

theorem squareMove (F : W ℕ) (f : ℕ → ℂ) :
    sn (moveF F) (moveFn f) ^ 2 =
      limsup (fun i => ENNReal.ofReal ((∑ n ∈ F i, ‖f n‖ ^ 2) / ((F i).card : ℝ))) atTop := by
  have hmono : Monotone (fun x : ℝ≥0∞ => x ^ 2) :=
    fun _ _ h => pow_le_pow_left₀ bot_le h 2
  have hcont : Continuous (fun x : ℝ≥0∞ => x ^ 2) := ENNReal.continuous_pow 2
  have havg (i : ℕ) : 0 ≤ energy (moveF F) (moveFn f) i := by
    unfold energy avgR
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  unfold sn
  rw [hmono.map_limsup_of_continuousAt _ hcont.continuousAt]
  simp only [Function.comp_def, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (havg _)]
  simp [energy,avgR,moveF,Finset.sum_map,moveFn]

theorem getRoot (x : ℝ≥0∞) : (x^2) ^ (1/2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

open Audit.A3307s60

theorem win60 (F : W ℕ) : fol (moveF F) ↔ folnerOnNat F := by
  rw [folSame]
  simp only [normalF,folnerOnNat,stableEq,sigmaStable,Finset.union_comm]

theorem bs60 (F : W ℕ) (f : ℕ → ℂ) :
    besicovitch f F = sn (moveF F) (moveFn f) := by
  have ht (i : ℕ) : ENNReal.ofReal ((∑ n ∈ F i, ‖f n‖ ^ 2) / ((F i).card : ℝ)) =
      (∑ x ∈ F i, (‖f x‖₊ : ℝ≥0∞) ^ 2) / ((F i).card : ℝ≥0∞) := by
    by_cases h : (F i).Nonempty
    · have hp : (0 : ℝ) < (F i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr h)
      rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  unfold besicovitch
  simp_rw [← ht]
  rw [← squareMove,getRoot]

theorem solution : Audit.A3307.claim_60 ↔ Audit.A3307s60.claim_1 := by
  constructor
  · intro h F f hw hf
    rw [bs60] at hf
    obtain ⟨B,⟨a,ha,rfl⟩,hb⟩ := h (moveF F) ((win60 F).mpr hw) (moveFn f) hf
    refine ⟨a,ha,?_⟩
    intro b hbm
    rw [bs60,bs60]
    exact hb _ ⟨b,hbm,rfl⟩
  · intro h H hH g hg
    obtain ⟨F,rfl⟩ := moveOnto H
    obtain ⟨f,rfl⟩ := fnOnto g
    obtain ⟨a,ha,hb⟩ := h F f ((win60 F).mp hH) (by rw [bs60]; exact hg)
    refine ⟨moveF (F ∘ a),⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨b,hbm,rfl⟩
    have hd := hb b hbm
    rw [bs60,bs60] at hd
    exact hd

end Sub.S9999
