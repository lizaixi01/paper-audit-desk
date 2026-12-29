import Audit.A10717
import Audit.A10717s2
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10734

open Audit.A10717 Audit.A10717s2 MeasureTheory Filter Finset
open scoped BigOperators
variable {n : ℕ} {X T : Type} [MeasurableSpace X]
  {P : Measure (DataCP X n)} {t : Fin n} {p : Fin n → ℝ}
  {α a : ℝ} {A : FitCP X T n} {tag : Fin n → T}

def hit (p : Fin n → ℝ) (t : Fin n) (a : ℝ) (r : Fin n → ℝ) : Prop :=
  (∑ i, if r i < r t then p i else 0) < a

theorem quantTest {p r : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {x a : ℝ} (ha : 0 < a) (s : Finset (Fin n)) :
    leQuantCP p r s a x ↔ (∑ i ∈ s, if r i < x then p i else 0) < a := by
  constructor
  · intro h
    by_contra! bad
    let b := s.filter (fun i => r i < x)
    have ne : b.Nonempty := by
      by_contra e
      have vu : (∑ i ∈ s, if r i < x then p i else 0) = 0 := by
        rw [← Finset.sum_filter]
        change (∑ i ∈ b, p i) = 0
        rw [Finset.not_nonempty_iff_eq_empty.mp e, sum_empty]
      exact ha.not_ge (vu ▸ bad)
    obtain ⟨j,hj,mx⟩ := b.exists_max_image r ne
    apply (mem_filter.mp hj).2.not_ge
    apply h (r j)
    refine le_trans bad (sum_le_sum ?_)
    intro i hi
    split_ifs with v u
    · exact le_rfl
    · exact (u (mx i (mem_filter.mpr ⟨hi,v⟩))).elim
    · exact hp i
    exact le_rfl
  intro h q hq
  by_contra! qx
  refine h.not_ge (le_trans hq (sum_le_sum ?_))
  intro i hi
  split_ifs with v u
  · exact le_rfl
  · exact (u (v.trans_lt qx)).elim
  · exact hp i
  exact le_rfl

omit [MeasurableSpace X] in
theorem fullEvent (hp : ∀ i, 0 ≤ p i) (ha : 0 < a)
    (k : Fin n) (z : DataCP X n) :
    (z t).2 ∈ fullCP p t a A tag k z ↔ hit p t a (scoresCP A tag t k z) := by
  change leQuantCP p (scoresCP A tag t k (Function.update z t (z t))) _ _ _ ↔ _
  rw [Function.update_eq_self]
  exact quantTest hp ha _

omit [MeasurableSpace X] in
theorem splitEvent (hp : ∀ i, 0 ≤ p i) (ha : 0 < a)
    (m : X → ℝ) (z : DataCP X n) :
    (z t).2 ∈ splitCP p t a m z ↔ hit p t a (residualCP z m) := by
  change leQuantCP p (residualCP z m) (univ.erase t) a (residualCP z m t) ↔ _
  rw [quantTest hp ha, sum_erase_eq_sub (mem_univ t)]
  simp [hit]

theorem fixedForecast (m : X → ℝ) (hm : Measurable m) :
    Measurable (fun z : DataCP X n => residualCP z m) := by
  apply Measurable.of_eval
  intro i
  have a : Measurable (fun z : DataCP X n => z i) := measurable_pi_apply _
  exact continuous_abs.measurable.comp (a.snd.sub (hm.comp a.fst))

noncomputable def extendW (w : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.lastCases 1 w
theorem wAt (w : Fin n → ℝ) : normCP (extendW w) = wt w := by
  funext i
  simp [normCP,wt,Fin.sum_univ_castSucc,extendW]

abbrev Valid (w : Fin n → ℝ) (t : Fin n) :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ w t = 1
theorem validW {w : Fin n → ℝ} (h : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) :
    Valid (extendW w) (Fin.last n) := by
  constructor
  · intro i
    cases i using Fin.lastCases <;> simp [extendW]
    exact h _
  simp [extendW]

theorem normalW {w : Fin n → ℝ} (h : Valid w t) :
    (∀ i, 0 ≤ normCP w i) ∧ 0 < normCP w t ∧ (∑ i, normCP w i) = 1 := by
  have den : 0 < ∑ i, w i :=
    lt_of_lt_of_le (show 0 < w t by rw [h.2]; norm_num)
      (single_le_sum (f:=w) (fun i _ => (h.1 i).1) (mem_univ t))
  refine ⟨fun i => div_nonneg (h.1 i).1 den.le, div_pos (by rw [h.2]; norm_num) den,?_⟩
  unfold normCP
  rw [← Finset.sum_div,div_self den.ne']

theorem aloneTest (h : (∀ i, 0 ≤ p i) ∧ 0 < p t ∧ (∑ i, p i) = 1)
    (r : Fin n → ℝ) : hit p t (1-0) r := by
  let u (i : Fin n) := if r i < r t then p i else 0
  change (∑ i, u i) < _
  have hu : u t = 0 := by simp [u]
  rw [← add_sum_erase _ u (mem_univ t),hu,zero_add]
  refine lt_of_le_of_lt (sum_le_sum (g:=p) ?_) ?_
  · intro i _
    dsimp [u]
    split
    · exact le_rfl
    exact h.1 i
  rw [sum_erase_eq_sub (mem_univ t),h.2.2]
  exact sub_lt_sub_left h.2.1 _

theorem swapEq (e : Equiv.Perm (Fin n)) (k j t : Fin n) :
    e (Equiv.swap k t j) = Equiv.swap (e k) (e t) (e j) := by
  simp only [Equiv.swap_apply_def,e.apply_eq_iff_eq]
  split_ifs <;> rfl

def recode {Y : Type} [MeasurableSpace Y] (e : Equiv.Perm (Fin n)) :
    (Fin n → Y) ≃ᵐ (Fin n → Y) where
  toFun z := z ∘ e
  invFun z := z ∘ e.symm
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp
  measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun i => measurable_pi_apply _

theorem tvRelabel (e : Equiv.Perm (Fin n)) (P : Measure (DataCP X n))
    (F G f g : DataCP X n → Fin n → ℝ)
    (hf : ∀ z, f (recode e z) = recode e (F z))
    (hg : ∀ z, g (recode e z) = recode e (G z)) :
    tvCP (P.map (recode e)) f g = tvCP P F G := by
  let r : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := recode e
  have pre (M m : DataCP X n → Fin n → ℝ)
      (hm : ∀ z, m (recode e z) = recode e (M z)) (B : Set (Fin n → ℝ)) :
      (P.map (recode e)).real (m ⁻¹' B) = P.real (M ⁻¹' (r ⁻¹' B)) := by
    simp only [Measure.real, MeasurableEquiv.map_apply]
    congr 2
    ext z
    simp only [Set.mem_preimage,hm,r]
  unfold tvCP
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact ⟨r ⁻¹' B,r.measurable hB,by rw [pre F f hf,pre G g hg]⟩
  rintro ⟨B,hB,rfl⟩
  refine ⟨r.symm ⁻¹' B,r.symm.measurable hB,?_⟩
  have eq : r ⁻¹' (r.symm ⁻¹' B) = B := by ext z; simp
  rw [pre F f hf,pre G g hg,eq]

def backFit (e : Equiv.Perm (Fin n)) (A : FitCP X T n) : FitCP X T n :=
  fun d => A (d ∘ e.symm)

def allSizes (A : FitCP X T n) : Model X T :=
  fun m d => if h : m = n then A (fun i => d (Fin.cast h.symm i)) else fun _ => 0

omit [MeasurableSpace X] in
theorem restoreSize (A : FitCP X T n) : allSizes A n = A := by
  funext d
  simp [allSizes]

theorem sizeMeas (h : ∀ d, Measurable (A d)) :
    ∀ m d, Measurable (allSizes A m d) := by
  intro m d
  by_cases e : m=n
  · subst m; rw [restoreSize]; exact h _
  simpa only [allSizes,dite_eq_right e] using (measurable_const (a:=0) : Measurable (fun _ : X => (0:ℝ)))

theorem indexResidual (e : Equiv.Perm (Fin n)) (A : FitCP X T n)
    (tag : Fin n → T) (z : DataCP X n) :
    Rcp (backFit e A) (tag ∘ e) (recode e z) = recode e (Rcp A tag z) := by
  funext i
  simp [Rcp,residualCP,fittedCP,backFit,recode,Function.comp_def]

theorem indexMeas (e : Equiv.Perm (Fin n)) (h : Measurable (Rcp A tag)) :
    Measurable (Rcp (backFit e A) (tag ∘ e)) := by
  let d : DataCP X n ≃ᵐ DataCP X n := recode e
  let r : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := recode e
  have eq : Rcp (backFit e A) (tag ∘ e) = r ∘ (Rcp A tag) ∘ d.symm := by
    funext z
    obtain ⟨w,rfl⟩ := d.surjective z
    simp only [Function.comp_apply,d.symm_apply_apply]
    exact indexResidual e A tag w
  rw [eq]
  exact r.measurable.comp (h.comp d.symm.measurable)

theorem indexLaw (e : Equiv.Perm (Fin n)) (A : FitCP X T n)
    (tag : Fin n → T) (t k : Fin n) (z : DataCP X n) :
    lawCP (backFit e A) (tag ∘ e) t k (recode e z) =
      recode e (lawCP A tag (e t) (e k) z) := by
  have he : recode e z ∘ Equiv.swap k t = recode e (z ∘ Equiv.swap (e k) (e t)) := by
    funext i
    change z (e (Equiv.swap k t i)) = z (Equiv.swap (e k) (e t) (e i))
    rw [swapEq]
  unfold lawCP
  rw [he,indexResidual]

omit [MeasurableSpace X] in
theorem scoresViaLaw (A : FitCP X T n) (tag : Fin n → T) (t k : Fin n)
    (z : DataCP X n) (i : Fin n) :
    scoresCP A tag t k z i = lawCP A tag t k z (Equiv.swap k t i) := by
  simp [lawCP,Rcp,scoresCP,residualCP]

theorem indexScores (e : Equiv.Perm (Fin n)) (A : FitCP X T n)
    (tag : Fin n → T) (t k : Fin n) (z : DataCP X n) :
    scoresCP (backFit e A) (tag ∘ e) t k (recode e z) =
      recode e (scoresCP A tag (e t) (e k) z) := by
  funext i
  change _ = scoresCP A tag (e t) (e k) z (e i)
  rw [scoresViaLaw,scoresViaLaw,indexLaw]
  change lawCP A tag _ _ z (e (Equiv.swap k t i)) = _
  rw [swapEq]

theorem shiftHit (e : Equiv.Perm (Fin n)) (r : Fin n → ℝ) :
    hit (p ∘ e) t a (recode e r) ↔ hit p (e t) a r := by
  unfold hit
  change (∑ i, if r (e i) < r (e t) then p (e i) else 0) < a ↔ _
  rw [Equiv.sum_comp e (fun i => if r i < r (e t) then p i else 0)]

theorem shiftMass (e : Equiv.Perm (Fin n)) (hp : ∀ i, 0 ≤ p i) (ha : 0 < a) :
    coverageCP (P.map (recode e)) (p ∘ e) t a (backFit e A) (tag ∘ e)
      = coverageCP P p (e t) a A tag := by
  unfold coverageCP mixCP
  rw [← Equiv.sum_comp e (fun k => p k *
    P.real {z | (z (e t)).2 ∈ fullCP p (e t) a A tag k z})]
  refine sum_congr rfl ?_
  intro i _
  refine congrArg (fun c => p (e i) * c) ?_
  simp only [Measure.real, MeasurableEquiv.map_apply]
  congr 2
  ext z
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]
  rw [fullEvent (p:=p ∘ e) (fun i => hp (e i)) ha,fullEvent hp ha,indexScores,shiftHit]

theorem shiftPenalty (e : Equiv.Perm (Fin n)) :
    costCP (P.map (recode e)) (p ∘ e) t (lawCP (backFit e A) (tag ∘ e) t)
      = costCP P p (e t) (lawCP A tag (e t)) := by
  let val (k : Fin n) := p k * tvCP P (lawCP A tag (e t) (e t)) (lawCP A tag (e t) k)
  have h (k : Fin n) : (p ∘ e) k * tvCP (P.map (recode e))
      (lawCP (backFit e A) (tag ∘ e) t t) (lawCP (backFit e A) (tag ∘ e) t k) =
      val (e k) :=
    congrArg (fun c => p (e k) * c) (tvRelabel e P _ _ _ _
      (indexLaw e A tag t t) (indexLaw e A tag t k))
  unfold costCP
  simp only [sum_erase_eq_sub (mem_univ _),h]
  rw [Equiv.sum_comp e val]

theorem splitMass (hp : ∀ i, 0 ≤ p i) (hs : (∑ i,p i) = 1) (ha : 0 < a) (m : X → ℝ) :
    coverageCP P p t a (fun _ => m) (fun _ => ()) =
      P.real {z | (z t).2 ∈ splitCP p t a m z} := by
  have he (k : Fin n) : {z | (z t).2 ∈ fullCP p t a (fun _ => m) (fun _ => ()) k z}
      = {z | (z t).2 ∈ splitCP p t a m z} := by
    ext z
    exact (fullEvent hp ha k z).trans (splitEvent hp ha m z).symm
  simp only [coverageCP,mixCP,he,← sum_mul,hs,one_mul]

variable {Q : Measure (Sample n X)} {w : Fin n → ℝ}

theorem hitLast (w : Fin n → ℝ) (r : Resid n) :
    hit (wt w) (Fin.last n) (1-α) r ↔ covered w α r := by
  rw [hit,Fin.sum_univ_castSucc]
  simp [covered]

theorem massLast (hp : ∀ i, 0 ≤ wt w i) (ha : α < 1)
    (B : Model X T) (u : Fin (n+1) → T) :
    coverageCP Q (wt w) (Fin.last n) (1-α) (B (n+1)) u =
      mixProb Q w (fun k z => covered w α (atTruth B u k z)) := by
  unfold coverageCP mixCP mixProb
  refine sum_congr rfl ?_
  intro k _
  refine congrArg (fun E => wt w k * Q.real E) ?_
  ext z
  exact (fullEvent hp (sub_pos.mpr ha) k z).trans (hitLast w _)

theorem penaltyLast (w : Fin n → ℝ) (B : Model X T) (u : Fin (n+1) → T) :
    costCP Q (wt w) (Fin.last n) (lawCP (B (n+1)) u (Fin.last n)) =
      gap Q w (scores B u) := by
  have h : lawCP (B (n+1)) u (Fin.last n) (Fin.last n) = scores B u := by
    funext z
    simp only [lawCP,Equiv.swap_self,Equiv.coe_refl,Function.comp_id]
    rfl
  unfold costCP
  rw [sum_erase_eq_sub (mem_univ _),Fin.sum_univ_castSucc,add_sub_cancel_right]
  simp only [h]
  rfl

theorem regularized (ha : ∀ d, Measurable (A d))
    (hmeas : ∀ k, AEMeasurable (lawCP A tag t k) P) :
    ∃ B : FitCP X T n, (∀ d, Measurable (B d)) ∧ Measurable (Rcp B tag) ∧
      (∀ k, lawCP B tag t k =ᵐ[P] lawCP A tag t k) := by
  classical
  let ν (k : Fin n) := P.map (recode (Y:=X × ℝ) (Equiv.swap k t))
  have hm : AEMeasurable (Rcp A tag) (Measure.sum ν) := by
    refine AEMeasurable.sum_measure fun k => ?_
    exact (aemeasurable_map_equiv_iff (recode (Equiv.swap k t))).mpr (hmeas k)
  obtain ⟨N,hN,mN,zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  let B : FitCP X T n := fun d =>
    if (fun i => ((d i).1,(d i).2.1)) ∈ N then fun _ => 0 else A d
  have values (z : DataCP X n) : Rcp B tag z =
      if z ∈ N then residualCP z (fun _ => 0) else hm.mk (Rcp A tag) z := by
    have agree (hz : z ∉ N) : Rcp A tag z = hm.mk (Rcp A tag) z :=
      by_contra fun neg => hz (hN neg)
    by_cases hz : z ∈ N
    · simp [Rcp,fittedCP,B,hz]
    rw [ite_eq_right hz,← agree hz]
    simp [Rcp,fittedCP,B,hz]
  refine ⟨B,?_,?_,?_⟩
  · intro d
    unfold B
    split
    · exact measurable_const
    exact ha d
  · rw [funext values]
    exact Measurable.ite mN (fixedForecast _ measurable_const) hm.measurable_mk
  have eq : Rcp B tag =ᵐ[Measure.sum ν] Rcp A tag := by
    have h : ∀ᵐ z ∂Measure.sum ν, z ∉ N := ae_iff.mpr (by simpa using zero)
    filter_upwards [h,hm.ae_eq_mk] with z hz hEq
    rw [values z,ite_eq_right hz,hEq]
  intro k
  exact (recode (Y:=X × ℝ) (Equiv.swap k t)).measurableEmbedding.ae_map_iff.mp
    (Measure.ae_sum_iff.mp eq k)

variable {B : FitCP X T n}
theorem aeScores (h : ∀ k, lawCP B tag t k =ᵐ[P] lawCP A tag t k) (k : Fin n) :
    scoresCP B tag t k =ᵐ[P] scoresCP A tag t k := by
  filter_upwards [h k] with z hz
  funext i
  rw [scoresViaLaw,scoresViaLaw,hz]

theorem aeMass (h : ∀ k, lawCP B tag t k =ᵐ[P] lawCP A tag t k)
    (hp : ∀ i, 0 ≤ p i) (ha : 0 < a) :
    coverageCP P p t a B tag = coverageCP P p t a A tag := by
  unfold coverageCP mixCP
  refine sum_congr rfl ?_
  intro k _
  apply congrArg (fun x => p k * x)
  apply measureReal_congr
  filter_upwards [aeScores h k] with z hz
  exact (fullEvent hp ha k z).trans ((by rw [hz] : hit p t a (scoresCP B tag t k z) ↔
    hit p t a (scoresCP A tag t k z)).trans (fullEvent hp ha k z).symm)

theorem aeCost (h : ∀ k, lawCP B tag t k =ᵐ[P] lawCP A tag t k) :
    costCP P p t (lawCP B tag t) = costCP P p t (lawCP A tag t) := by
  have pre (k : Fin n) (S : Set (Fin n → ℝ)) :
      P.real (lawCP B tag t k ⁻¹' S) = P.real (lawCP A tag t k ⁻¹' S) := by
    apply measureReal_congr
    filter_upwards [h k] with z hz
    simp only [Set.mem_preimage,hz]
  simp only [costCP,tvCP,pre]

theorem costNonneg (F : Fin n → DataCP X n → Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ costCP P p t F := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (hp _)
  unfold tvCP
  apply Real.sSup_nonneg
  rintro x ⟨B,hm,rfl⟩
  exact abs_nonneg _

theorem atZero [IsProbabilityMeasure P]
    (h : (∀ i, 0 ≤ p i) ∧ 0 < p t ∧ (∑ i, p i) = 1) :
    coverageCP P p t (1-0) A tag = 1 := by
  have all (k : Fin n) :
      {z : DataCP X n | (z t).2 ∈ fullCP p t (1-0) A tag k z} = Set.univ :=
    Set.eq_univ_of_forall fun z => (fullEvent h.1 (by norm_num) k z).mpr (aloneTest h _)
  simp only [coverageCP,mixCP,all,probReal_univ,mul_one,h.2.2]

theorem regularLast {G : Model X T} {u : Fin (n+1) → T}
    (hm : Measurable (Rcp (G (n+1)) u)) :
    regular Q (scores G u) :=
  fun k => (hm.comp (recode (Y:=X × ℝ) (Equiv.swap k (Fin.last n))).measurable).aemeasurable

theorem wtNormal (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) :
    (∀ i, 0 ≤ wt w i) ∧ 0 < wt w (Fin.last n) ∧ (∑ i, wt w i) = 1 := by
  rw [← wAt]
  exact normalW (validW hw)

theorem wtIndex (e : Equiv.Perm (Fin (n+1))) {v : Fin (n+1) → ℝ}
    (hv : v (e (Fin.last n)) = 1) :
    wt (fun i : Fin n => v (e i.castSucc)) = normCP v ∘ e := by
  have ex : extendW (fun i : Fin n => v (e i.castSucc)) = v ∘ e := by
    funext i
    cases i using Fin.lastCases <;> simp [extendW,hv]
  rw [← wAt,ex]
  funext i
  simp only [normCP,Function.comp_apply,Equiv.sum_comp e v]

theorem modMeas {u : Fin (n+1) → T} {C : FitCP X T (n+1)} (hm : Measurable (Rcp C u)) :
    regular Q (scores (allSizes C) u) := by
  apply regularLast
  rw [restoreSize]
  exact hm



theorem injEvent : MeasurableSet {r : Fin n → ℝ | Function.Injective r} := by
  have eq : {r : Fin n → ℝ | Function.Injective r} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {r : Fin n → ℝ | r i = r j}ᶜ := by
    ext r
    simp only [Set.mem_iInter,Set.mem_compl_iff,Set.mem_ofPred_eq]
    constructor
    · exact fun h i j hij he => hij (h he)
    exact fun h i j he => by_contra fun hij => h i j hij he
  rw [eq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

theorem probInj [IsProbabilityMeasure P] {F : DataCP X n → Fin n → ℝ}
    (hF : AEMeasurable F P) :
    P.real {z | Function.Injective (F z)} = 1 ↔ ∀ᵐ z ∂P, Function.Injective (F z) := by
  rw [Measure.real,ENNReal.toReal_eq_one_iff]
  exact (mem_ae_iff_prob_eq_one₀ (hF.nullMeasurableSet_preimage injEvent)).symm

theorem injMass [IsProbabilityMeasure P] (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ i,p i) = 1) (hm : ∀ k, AEMeasurable (lawCP A tag t k) P) :
    mixCP P p (fun k => {z | Function.Injective (scoresCP A tag t k z)}) = 1 ↔
      distinctCP P p t A tag := by
  let M (k : Fin n) := P.real {z | Function.Injective (scoresCP A tag t k z)}
  have aux (k : Fin n) : M k = 1 ↔ ∀ᵐ z ∂P, Function.Injective (scoresCP A tag t k z) := by
    apply probInj
    have eq : scoresCP A tag t k =
        (recode (Y:=ℝ) (Equiv.swap k t)) ∘ (lawCP A tag t k) :=
      funext fun z => funext (scoresViaLaw A tag t k z)
    rw [eq]
    exact (recode _).measurable.comp_aemeasurable (hm k)
  have le (k : Fin n) (_ : k ∈ univ) : p k * M k ≤ p k :=
    mul_le_of_le_one_right (hp k) measureReal_le_one
  change (∑ k,p k * M k) = 1 ↔ _
  rw [← hs,Finset.sum_eq_sum_iff_of_le le]
  constructor
  · intro h k kp
    exact (aux k).mp ((mul_left_cancel₀ kp.ne') ((h k (mem_univ k)).trans (mul_one _).symm))
  intro h k _
  rcases (hp k).eq_or_lt with z|z
  · rw [← z,zero_mul]
  rw [(aux k).mpr (h k z),mul_one]

theorem shiftDistinct (e : Equiv.Perm (Fin n)) (h : distinctCP P p (e t) A tag) :
    distinctCP (P.map (recode e)) (p ∘ e) t (backFit e A) (tag ∘ e) := by
  intro k hk
  apply (recode e).measurableEmbedding.ae_map_iff.mpr
  filter_upwards [h (e k) hk] with z hz
  rw [indexScores]
  exact hz.comp e.injective

theorem aeDistinct (h : ∀ k, lawCP B tag t k =ᵐ[P] lawCP A tag t k)
    (hd : distinctCP P p t A tag) : distinctCP P p t B tag := by
  intro k hk
  filter_upwards [hd k hk,aeScores h k] with z hz he
  exact he.symm ▸ hz

theorem fromFirstFull [IsProbabilityMeasure Q] (orig : Audit.A10717.claim_2)
    (ha : 0 < α) (ha' : α < 1) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (u : Fin (n+1) → T) (G : Model X T) (hg : ∀ m d, Measurable (G m d))
    (hm : regular Q (scores G u))
    (hd : mixProb Q w (fun k z => Function.Injective (atTruth G u k z)) = 1) :
    mixProb Q w (fun k z => covered w α (atTruth G u k z)) <
      1 - α + wt w (Fin.last n) + gap Q w (scores G u) := by
  have pp := wtNormal hw
  have dis : distinctCP Q (wt w) (Fin.last n) (G (n+1)) u :=
    (injMass pp.1 pp.2.2 hm).mp hd
  obtain ⟨C,hc,hc',eq⟩ := regularized (A:=G (n+1)) (t:=Fin.last n) (tag:=u)
    (P:=Q) (hg (n+1)) hm
  have d := validW hw
  have r := (orig X (n+1) (Fin.last n) Q (extendW w) α d.1 d.2 ha.le ha').1 T u C hc hc'
  rw [wAt,aeCost eq,aeMass eq pp.1 (sub_pos.mpr ha'),massLast pp.1 ha' G u,
    penaltyLast w G u] at r
  exact r (aeDistinct eq dis)

theorem toSecond (orig : Audit.A10717.claim_2) : Audit.A10717s2.claim_1 := by
  intro n X inst Q prob α w ha ha' hw
  refine ⟨fun T u G hg hm hd => fromFirstFull orig ha ha' hw u G hg hm hd,?_⟩
  intro m hm hd
  let C : Model X Unit := fun _ _ => m
  let u : Fin (n+1) → Unit := fun _ => ()
  have h : Measurable (Rcp (C (n+1)) u) := fixedForecast m hm
  have pp := wtNormal hw
  have e : mixProb Q w (fun k z => Function.Injective (atTruth C u k z)) = 1 := by
    change (∑ k, wt w k * Q.real {z | Function.Injective (errorsOn z m)}) = 1
    rw [← sum_mul,pp.2.2,hd,one_mul]
  have r := fromFirstFull (Q:=Q) orig ha ha' hw u C (fun _ _ => hm) (regularLast h) e
  rw [← massLast pp.1 ha' C u] at r
  have ev : {z : Sample n X | (z (Fin.last n)).2 ∈ splitCP (wt w) (Fin.last n) (1-α) m z}
      = {z : Sample n X | covered w α (errorsOn z m)} := by
    ext z
    exact (splitEvent pp.1 (sub_pos.mpr ha') m z).trans (hitLast w _)
  rw [← ev,← splitMass pp.1 pp.2.2 (sub_pos.mpr ha') m]
  exact r

theorem fromLast [IsProbabilityMeasure Q] (second : Audit.A10717s2.claim_1)
    (ha : 0 < α) (ha' : α < 1) (hw : ∀ i, w i ∈ Set.Icc (0:ℝ) 1)
    (u : Fin (n+1) → T) (C : FitCP X T (n+1)) (hc : ∀ d, Measurable (C d))
    (hm : Measurable (Rcp C u)) (hd : distinctCP Q (wt w) (Fin.last n) C u) :
    coverageCP Q (wt w) (Fin.last n) (1 - α) C u <
      1 - α + wt w (Fin.last n) + costCP Q (wt w) (Fin.last n) (lawCP C u (Fin.last n)) := by
  have pp := wtNormal hw
  have d : distinctCP Q (wt w) (Fin.last n) (allSizes C (n+1)) u := by
    rw [restoreSize]
    exact hd
  have e : mixProb Q w (fun k z => Function.Injective (atTruth (allSizes C) u k z)) = 1 :=
    (injMass (A:=allSizes C (n+1)) (tag:=u) (t:=Fin.last n) pp.1 pp.2.2
      (modMeas hm)).mpr d
  have r := (second n X Q α w ha ha' hw).1 T u (allSizes C) (sizeMeas hc) (modMeas hm) e
  rw [← massLast pp.1 ha' (allSizes C) u, ← penaltyLast w (allSizes C) u,
    restoreSize] at r
  exact r

theorem anyIndex [IsProbabilityMeasure Q] (second : Audit.A10717s2.claim_1)
    (i : Fin (n+1)) {v : Fin (n+1) → ℝ} (hv : Valid v i)
    (ha : 0 < α) (ha' : α < 1)
    (u : Fin (n+1) → T) (C : FitCP X T (n+1)) (hc : ∀ d, Measurable (C d))
    (hm : Measurable (Rcp C u)) (hd : distinctCP Q (normCP v) i C u) :
    coverageCP Q (normCP v) i (1 - α) C u <
      1 - α + normCP v i + costCP Q (normCP v) i (lawCP C u i) := by
  let e := Equiv.swap (Fin.last n) i
  have hi : e (Fin.last n) = i := Equiv.swap_apply_left _ _
  let w' : Fin n → ℝ := fun j => v (e j.castSucc)
  have hw : ∀ j, w' j ∈ Set.Icc (0:ℝ) 1 := fun j => hv.1 _
  have hn : wt w' = normCP v ∘ e := wtIndex e (by rw [hi]; exact hv.2)
  have r := fromLast (Q:=Q.map (recode e)) second ha ha' hw
    (u ∘ e) (backFit e C) (fun _ => hc _) (indexMeas e hm)
  rw [hn,shiftMass e (normalW hv).1 (sub_pos.mpr ha'),shiftPenalty e,
    Function.comp_apply,hi] at r
  exact r (shiftDistinct e (by rw [hi]; exact hd))

theorem anyLevel [IsProbabilityMeasure P] (second : Audit.A10717s2.claim_1)
    {v : Fin n → ℝ} (hv : Valid v t) (ha : 0 ≤ α) (ha' : α < 1)
    (hg : ∀ d, Measurable (A d)) (hm : Measurable (Rcp A tag))
    (hd : distinctCP P (normCP v) t A tag) :
    coverageCP P (normCP v) t (1 - α) A tag <
      1 - α + normCP v t + costCP P (normCP v) t (lawCP A tag t) := by
  rcases ha.eq_or_lt with eq | h
  · subst α
    rw [atZero (normalW hv),sub_zero]
    exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right _ (normalW hv).2.1)
      (costNonneg _ (normalW hv).1)
  cases n with
  | zero => exact Fin.elim0 t
  | succ n => exact anyIndex second t hv h ha' tag A hg hm hd

theorem toFirst (second : Audit.A10717s2.claim_1) : Audit.A10717.claim_2 := by
  intro X inst n t P prob w α hw ht ha ha'
  have hv : Valid w t := ⟨hw,ht⟩
  refine ⟨fun T tag A hg hm hd => anyLevel second hv ha ha' hg hm hd,?_⟩
  intro m hm hd
  have h := normalW hv
  rw [← splitMass h.1 h.2.2 (sub_pos.mpr ha') m]
  exact anyLevel second hv ha ha' (fun _ => hm) (fixedForecast m hm) (fun _ _ => hd)

theorem solution : Audit.A10717.claim_2 ↔ Audit.A10717s2.claim_1 := ⟨toSecond,toFirst⟩

end Sub.S10734
