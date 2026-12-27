import Audit.A3307
import Audit.A3307s15
import Mathlib.Data.PNat.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9982

open Audit.A3307s15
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

theorem folBridge (F : ℕ → Finset ℕ) : fol (raised F) ↔ FolnerSeq F := by
  unfold fol natWin FolnerSeq symmDiff
  simp only [stableExplicit,Finset.sup_eq_union]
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


noncomputable def baseWave (θ : ℝ) (n : ℕ) :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * θ)

noncomputable def phase (θ : ℝ) := Complex.exp (2 * Real.pi * Complex.I * θ)

theorem waveShift (θ : ℝ) (n : ℕ) :
    chi θ (upE n) = phase θ * baseWave θ n := by
  unfold chi phase baseWave
  rw [← Complex.exp_add]
  congr 1
  change (2:ℂ) * Real.pi * Complex.I * ((n+1 : ℕ) : ℂ) * θ = _
  push_cast
  ring

def widen {α : Type} {r : ℕ} (v : Fin r → α) (d : α) (n : ℕ) :=
  if h : n < r then v ⟨n,h⟩ else d

theorem trigBridge (f : ℕ → ℂ) :
    trig (liftValue f) ↔ IsTrigPoly f := by
  constructor
  · rintro ⟨r,c,t,ht,h⟩
    refine ⟨r,widen (fun i => c i * phase (t i)) 0,widen t 0,?_,?_⟩
    · intro j hj
      simpa only [widen,dif_pos hj] using ht ⟨j,hj⟩
    · intro n
      rw [Finset.sum_range]
      have h0 := h (upE n)
      simp only [liftValue,Equiv.symm_apply_apply,waveShift] at h0
      rw [h0]
      apply Finset.sum_congr rfl
      intro i _
      simp only [widen,dif_pos i.isLt,Fin.eta,baseWave,mul_assoc]
  · rintro ⟨r,c,t,ht,h⟩
    refine ⟨r,fun j => c j.val / phase (t j.val),fun j => t j.val,
      fun j => ht _ j.isLt,?_⟩
    intro p
    obtain ⟨n,rfl⟩ := upE.surjective p
    simp only [liftValue,Equiv.symm_apply_apply]
    rw [h,Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [waveShift,← mul_assoc,div_mul_cancel₀ _ (show phase (t i.val) ≠ 0 from Complex.exp_ne_zero _)]
    rfl

theorem innerBridge (F : ℕ → Finset ℕ) (f g : ℕ → ℂ) :
    hasIP (raised F) (liftValue f) (liftValue g) ↔ InnerExists F f g := by
  have eq : avr (raised F) (fun n => liftValue f n * star (liftValue g n)) =
      fun i => (1 / ((F i).card : ℂ)) * ∑ n ∈ F i, f n * starRingEnd ℂ (g n) := by
    funext i
    simp only [avr,raised,liftValue,Finset.sum_map,Equiv.coe_toEmbedding,Equiv.symm_apply_apply,
      Finset.card_map,Complex.star_def]
    ring
  unfold hasIP ip InnerExists
  rw [eq]

theorem waveBridge (F : ℕ → Finset ℕ) (θ : ℝ) :
    Tendsto (avr (raised F) (chi θ)) atTop (𝓝 0) ↔
    Tendsto (fun i => (1 / ((F i).card : ℂ)) * ∑ n ∈ F i, baseWave θ n) atTop (𝓝 0) := by
  let v := fun i => (1 / ((F i).card : ℂ)) * ∑ n ∈ F i, baseWave θ n
  have eq : avr (raised F) (chi θ) = fun i => phase θ * v i := by
    funext i
    simp only [avr,raised,v,Finset.sum_map,Equiv.coe_toEmbedding,Finset.card_map,waveShift,
      ← Finset.mul_sum]
    ring
  rw [eq]
  constructor
  · intro hg
    have he : phase θ ≠ 0 := Complex.exp_ne_zero _
    simpa only [inv_mul_cancel_left₀ he, mul_zero] using hg.const_mul (phase θ)⁻¹
  · intro hg
    simpa only [mul_zero] using hg.const_mul (phase θ)

theorem solution : Audit.A3307.claim_15 ↔ Audit.A3307s15.claim_1 := by
  constructor
  · intro hp θ hθ ht F hf
    have h := hp _ ((folBridge F).mpr hf)
    refine ⟨(waveBridge F θ).mp (h.1 θ hθ ht),?_⟩
    intro a b ha hb
    exact (innerBridge F a b).mp (h.2 _ _ ((trigBridge a).mpr ha) ((trigBridge b).mpr hb))
  · intro hn G hg
    obtain ⟨F,rfl⟩ := raisedOnto G
    have hf := (folBridge F).mp hg
    constructor
    · intro θ hθ ht
      exact (waveBridge F θ).mpr (hn θ hθ ht F hf).1
    · intro a b ha hb
      have ha' := (trigBridge (lowerValue a)).mp (by rwa [liftLower])
      have hb' := (trigBridge (lowerValue b)).mp (by rwa [liftLower])
      have hv := (hn (1/2) (by norm_num) (by norm_num) F hf).2 _ _ ha' hb'
      have hi := (innerBridge F _ _).mpr hv
      rwa [liftLower,liftLower] at hi

end Sub.S9982
