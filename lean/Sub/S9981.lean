import Audit.A3307
import Audit.A3307s11
import Mathlib.Data.PNat.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9981

open Audit.A3307s11
open Audit.A3307 Filter Finset
open scoped Topology ENNReal

def upE : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm

def raised (F : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ+ :=
  (F n).map upE.toEmbedding

theorem raisedOnto : Function.Surjective raised := by
  intro G
  refine ⟨fun n => (G n).map upE.symm.toEmbedding, ?_⟩
  funext n
  simp [raised,Finset.map_eq_image, Finset.image_image]

theorem raiseShift (s : Finset ℕ) (m : ℕ+) :
    (s.map upE.toEmbedding).image (· + m) =
      (s.image (· + m.val)).map upE.toEmbedding := by
  have he : (fun x => upE x + m) = (fun x => upE (x + m.val)) := by
    funext x
    apply Subtype.ext
    change (x+1)+m.val=x+m.val+1
    omega
  simp only [Finset.map_eq_image,Equiv.coe_toEmbedding,Finset.image_image,Function.comp_def,he]

theorem gapExplicit {α : Type} [d : DecidableEq α] (s t : Finset α) :
    gapSet s t = (((s \ t) ∪ (t \ s)).card : ℝ) / (s.card : ℝ) := by
  have h : d = (fun a b : α => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d
  rfl

theorem stableExplicit {α : Type} [d : DecidableEq α] (F : Window α) (T : α → α) :
    stableShifts F T ↔ Tendsto (fun n => gapSet (F n) ((F n).image T)) atTop (𝓝 0) := by
  have h : d = (fun a b : α => Classical.propDecidable (a=b)) := Subsingleton.elim _ _
  subst d
  rfl

theorem gapShift (s : Finset ℕ) (m : ℕ+) :
    gapSet (s.map upE.toEmbedding) ((s.map upE.toEmbedding).image (· + m)) =
    (((s.image (· + m.val) \ s) ∪ (s \ s.image (· + m.val))).card : ℝ) / (s.card : ℝ) := by
  rw [gapExplicit, raiseShift, ← Finset.map_sdiff, ← Finset.map_sdiff, ← Finset.map_union,
    Finset.card_map, Finset.card_map, Finset.union_comm]

theorem folBridge (F : ℕ → Finset ℕ) : fol (raised F) ↔ isFolnerSeq F := by
  unfold fol natWin isFolnerSeq
  simp only [stableExplicit]
  simp only [raised,Finset.map_nonempty,gapShift]
  apply and_congr Iff.rfl
  constructor
  · intro hp n
    by_cases h : n = 0
    · subst n
      simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
    · exact hp ⟨n,Nat.pos_of_ne_zero h⟩
  · exact fun hn m => hn m.val

def liftValue (f : ℕ → ℂ) (p : ℕ+) : ℂ := f (upE.symm p)
def lowerValue (g : ℕ+ → ℂ) (n : ℕ) : ℂ := g (upE n)

theorem liftLower (g : ℕ+ → ℂ) : liftValue (lowerValue g) = g := by
  funext x
  simp [liftValue,lowerValue]

theorem lowerLift (f : ℕ → ℂ) : lowerValue (liftValue f) = f := by
  funext x
  simp [liftValue,lowerValue]

theorem normBridge (F : ℕ → Finset ℕ) (f : ℕ → ℂ) :
    sn (raised F) (liftValue f) = besNorm F f := by
  let z := fun n => (∑ j ∈ F n, ‖f j‖ ^ 2) / ((F n).card : ℝ)
  have he (n : ℕ) : energy (raised F) (liftValue f) n = z n := by
    simp [energy,avgR,raised,Finset.sum_map,liftValue,z]
  have hz (n : ℕ) : 0 ≤ z n := by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  let pow : ℝ≥0∞ → ℝ≥0∞ := fun t => t ^ ((1:ℝ)/2)
  have hm : Monotone pow := fun _ _ h => ENNReal.rpow_le_rpow h (by norm_num)
  have hc : Continuous pow := ENNReal.continuous_rpow_const
  change limsup (fun n => ENNReal.ofReal (Real.sqrt (energy (raised F) (liftValue f) n))) atTop =
    pow (limsup (fun n => ENNReal.ofReal (z n)) atTop)
  rw [hm.map_limsup_of_continuousAt _ hc.continuousAt]
  congr 1
  funext n
  rw [he, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (hz n) (by norm_num)]
  rfl

theorem snLower (F : ℕ → Finset ℕ) (g : ℕ+ → ℂ) :
    sn (raised F) g = besNorm F (lowerValue g) := by
  simpa only [liftLower] using normBridge F (lowerValue g)

theorem intervalBridge (f : ℕ → ℂ) (a b : ℝ) :
    withinI (liftValue f) a b ↔ ∀ n, ∃ x ∈ Set.Icc a b, f n = (x : ℂ) := by
  constructor
  · rintro ⟨hr,hi⟩ n
    have hu : liftValue f (upE n) = f n := by simp [liftValue]
    have hh := hi (upE n)
    have hj := hr (upE n)
    rw [hu] at hh hj
    exact ⟨(f n).re,hh,Complex.ext (by simp) (by simp [hj])⟩
  · intro h
    constructor
    · intro p
      obtain ⟨x,_,hx⟩ := h (upE.symm p)
      simp [liftValue,hx]
    · intro p
      obtain ⟨x,hy,hx⟩ := h (upE.symm p)
      simpa only [liftValue,hx,Complex.ofReal_re,Set.mem_Icc] using hy

theorem intLower (g : ℕ+ → ℂ) (a b : ℝ) :
    withinI g a b ↔ ∀ n, ∃ x ∈ Set.Icc a b, lowerValue g n = (x : ℂ) := by
  simpa only [liftLower] using intervalBridge (lowerValue g) a b

theorem solution : Audit.A3307.claim_11 ↔ Audit.A3307s11.claim_1 := by
  constructor
  · intro hp F hf f fi fc
    have hseq : seqC (raised F) (fun j => liftValue (f j)) := by
      constructor
      · intro j
        unfold inL
        rw [normBridge]
        exact fi j
      · intro ε hε
        obtain ⟨N,h⟩ := fc ε hε
        refine ⟨N, fun m hm n hn => ?_⟩
        change sn (raised F) (liftValue (fun i => f m i - f n i)) ≤ _
        rw [normBridge]
        exact h n m hn hm
    obtain ⟨B,g,⟨σ,hs,rfl⟩,⟨hg,ht⟩,hi⟩ := hp _ ((folBridge F).mpr hf) _ hseq
    refine ⟨σ,hs,lowerValue g,?_,?_,?_⟩
    · rw [← snLower]
      exact hg
    · have he (j : ℕ) : besNorm (F ∘ σ) (fun i => lowerValue g i - f j i) =
          sn ((raised F) ∘ σ) (g - liftValue (f j)) := by
        change _ = sn (raised (F ∘ σ)) _
        rw [snLower]
        congr 1
      simpa only [he] using ht
    · intro a b h hi'
      exact (intLower g a b).mp (hi a b h (fun j => (intervalBridge (f j) a b).mpr (hi' j)))
  · intro hn G hG g hg
    obtain ⟨F,rfl⟩ := raisedOnto G
    have fi : ∀ j, besNorm F (lowerValue (g j)) < ⊤ := by
      intro j
      rw [← snLower]
      exact hg.1 j
    have hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ j k : ℕ, N ≤ j → N ≤ k →
        besNorm F (fun n => lowerValue (g k) n - lowerValue (g j) n) ≤ ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨N,h⟩ := hg.2 ε hε
      refine ⟨N,fun j k hj hk => ?_⟩
      change besNorm F (lowerValue (g k - g j)) ≤ _
      rw [← snLower]
      exact h k hk j hj
    obtain ⟨σ,hs,f,hf,ht,hi⟩ := hn F ((folBridge F).mp hG) _ fi hc
    refine ⟨raised (F ∘ σ),liftValue f,⟨σ,hs,rfl⟩,⟨?_,?_⟩,?_⟩
    · unfold inL
      rwa [normBridge]
    · have he (i : ℕ) : sn (raised (F ∘ σ)) (liftValue f - g i) =
          besNorm (F ∘ σ) (fun n => f n - lowerValue (g i) n) := by
        rw [snLower]
        congr 1
      simpa only [he] using ht
    · intro a b hab hall
      exact (intervalBridge f a b).mpr (hi a b hab (fun j => (intLower (g j) a b).mp (hall j)))

end Sub.S9981
