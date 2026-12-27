import Audit.A3307
import Audit.A3307s58
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9997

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
      simp [sigmaStable,Finset.sdiff_self]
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

def isFol (Φ : W ℕ) : Prop :=
  (∀ i : ℕ, (Φ i).Nonempty) ∧ ∀ m : ℕ, Tendsto (fun i =>
    ((symmDiff ((Φ i).image (fun n : ℕ => n + m)) (Φ i)).card : ℝ) /
      ((Φ i).card : ℝ)) atTop (𝓝 0)

noncomputable def bs (Φ : W ℕ) (f : ℕ → ℂ) : ℝ≥0∞ :=
  (limsup (fun i => ENNReal.ofReal (((1 : ℝ) / ((Φ i).card : ℝ)) *
    ∑ n ∈ Φ i, ‖f n‖ ^ (2 : ℕ))) atTop) ^ ((1 : ℝ) / (2 : ℝ))

theorem win58 (F : W ℕ) : fol (moveF F) ↔ isFol F := by
  rw [folSame]
  simp only [normalF,isFol,stableEq,sigmaStable,Finset.symmDiff_def,Finset.union_comm]

theorem bs58 (F : W ℕ) (f : ℕ → ℂ) :
    bs F f = sn (moveF F) (moveFn f) := by
  unfold bs
  simp only [one_div,inv_mul_eq_div]
  rw [← squareMove]
  simpa only [one_div] using getRoot (sn (moveF F) (moveFn f))

theorem aftSame (F B : W ℕ) : aftW (moveF F) (moveF B) ↔ aftW F B := by
  constructor
  · rintro ⟨σ,hσ,h⟩
    exact ⟨σ,hσ,h.mono fun _ he => Finset.map_injective renum.toEmbedding he⟩
  · rintro ⟨σ,hσ,h⟩
    exact ⟨σ,hσ,h.mono fun _ he => congrArg (Finset.map renum.toEmbedding) he⟩

theorem solution : Audit.A3307.claim_58 ↔ Audit.A3307s58.claim_1 := by
  change Audit.A3307.claim_58 ↔ ∀ Φ Ψ, isFol Φ → isFol Ψ → aftW Φ Ψ → ∀ f, bs Ψ f ≤ bs Φ f
  constructor
  · intro h F B hF hB hs f
    rw [bs58,bs58]
    exact h _ _ ((win58 F).mpr hF) ((win58 B).mpr hB) ((aftSame F B).mpr hs) _
  · intro h H D hH hD hs g
    obtain ⟨F,rfl⟩ := moveOnto H
    obtain ⟨B,rfl⟩ := moveOnto D
    obtain ⟨f,rfl⟩ := fnOnto g
    rw [← bs58,← bs58]
    exact h _ _ ((win58 F).mp hH) ((win58 B).mp hD) ((aftSame F B).mp hs) f

end Sub.S9997
