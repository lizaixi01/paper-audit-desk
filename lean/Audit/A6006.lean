import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6006

open MeasureTheory Filter

noncomputable def empQuant (T : Finset ℝ) (β : ℝ) : ℝ :=
  sInf {t : ℝ | β ≤ ((T.filter (fun u => u ≤ t)).card : ℝ) / (T.card : ℝ)}

noncomputable def calibSet {Ω : Type} (n : ℕ) (Fhat : ℝ → ℝ → ℝ)
    (X Y : Fin (n + 1) → Ω → ℝ) (ω : Ω) : Finset ℝ :=
  (Finset.univ.filter (fun i : Fin (n + 1) => i ≠ Fin.last n)).image
    (fun i => Fhat (X i ω) (Y i ω))

noncomputable def distBand {Ω : Type} (n : ℕ) (Fhat : ℝ → ℝ → ℝ)
    (X Y : Fin (n + 1) → Ω → ℝ) (α : ℝ) (ω : Ω) (x : ℝ) : Set ℝ :=
  {y : ℝ | empQuant (calibSet n Fhat X Y ω) (α / 2) ≤ Fhat x y ∧
    Fhat x y ≤ empQuant (calibSet n Fhat X Y ω) (1 - α / 2)}

def IsCondCDF (ν : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, Measurable fun x => F x y) ∧
  (∀ x y, 0 ≤ F x y ∧ F x y ≤ 1) ∧
  ∀ y, ∀ s : Set ℝ, MeasurableSet s →
    ∫⁻ x in s, ENNReal.ofReal (F x y) ∂(ν.map Prod.fst) = ν (s ×ˢ Set.Iic y)

noncomputable def quantile (F : ℝ → ℝ → ℝ) (x β : ℝ) : ℝ := sInf {y : ℝ | β ≤ F x y}

noncomputable def lossL (α a b y : ℝ) : ℝ :=
  α * (b - a) + max (a - y) 0 + max (y - b) 0

noncomputable def condLoss (α : ℝ) (F : ℝ → ℝ → ℝ) (x a b : ℝ) : ℝ :=
  α * (b - a) + ∫ s in Set.Iic a, F x s + ∫ s in Set.Ioi b, (1 - F x s)

noncomputable def Cstar (α : ℝ) (F : ℝ → ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y : ℝ | ∃ a b : ℝ, a ≤ b ∧ y ∈ Set.Icc a b ∧
    IsMinOn (fun p : ℝ × ℝ => condLoss α F x p.1 p.2) {p : ℝ × ℝ | p.1 ≤ p.2} (a, b)}

def Assumption24 (α : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (F x)) ∧
  ∃ M : ℝ, 0 < M ∧
    (∀ x y, |y - quantile F x (α / 2)| < M → 1 / M ≤ deriv (F x) y) ∧
    (∀ x y, |y - quantile F x (1 - α / 2)| < M → 1 / M ≤ deriv (F x) y)

def Assumption23 (ν : Measure (ℝ × ℝ)) (F : ℝ → ℝ → ℝ)
    (Ω' : ℕ → Type) [∀ n, MeasurableSpace (Ω' n)] (P' : ∀ n, Measure (Ω' n))
    (Fhat : ∀ n, Ω' n → ℝ → ℝ → ℝ) : Prop :=
  ∃ η ρ : ℕ → ℝ, Tendsto η atTop (nhds 0) ∧ Tendsto ρ atTop (nhds 0) ∧
    ∀ n, ((Measure.pi (fun _ : Fin (n + 1) => ν)).prod (P' n))
      {p : (Fin (n + 1) → ℝ × ℝ) × Ω' n |
        ENNReal.ofReal (η n) ≤ ∫⁻ x, ENNReal.ofReal
          (sSup (Set.range (fun y : ℝ => (Fhat n p.2 x y - F x y) ^ 2))) ∂(ν.map Prod.fst)} ≤
      ENNReal.ofReal (ρ n)

def claim_1 : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (α : ℝ), 0 < α → α < 1 →
  ∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (F : ℝ → ℝ → ℝ),
    IsCondCDF ν F → (∀ x, Continuous (F x)) →
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Fhat : Ω' → ℝ → ℝ → ℝ),
    (∀ ω' x, Continuous (Fhat ω' x)) →
    let P : Measure ((Fin (n + 1) → ℝ × ℝ) × Ω') := (Measure.pi (fun _ => ν)).prod P'
    let Fh : ((Fin (n + 1) → ℝ × ℝ) × Ω') → ℝ → ℝ → ℝ := fun p x y => Fhat p.2 x y
    let X : Fin (n + 1) → ((Fin (n + 1) → ℝ × ℝ) × Ω') → ℝ := fun i p => (p.1 i).1
    let Y : Fin (n + 1) → ((Fin (n + 1) → ℝ × ℝ) × Ω') → ℝ := fun i p => (p.1 i).2
    1 - α ≤ (P {p | Y (Fin.last n) p ∈ distBand n (Fh p) X Y α p (X (Fin.last n) p)}).toReal ∧
      (P {p | Y (Fin.last n) p ∈ distBand n (Fh p) X Y α p (X (Fin.last n) p)}).toReal ≤
        1 - α + 1 / ((n : ℝ) + 1)

noncomputable def predBand (α : ℝ) (Ω' : ℕ → Type) [∀ n, MeasurableSpace (Ω' n)]
    (Fhat : ∀ n, Ω' n → ℝ → ℝ → ℝ) (n : ℕ) (p : (Fin (n + 1) → ℝ × ℝ) × Ω' n) : Set ℝ :=
  distBand n (Fhat n p.2) (fun i p => (p.1 i).1) (fun i p => (p.1 i).2)
    α p (p.1 (Fin.last n)).1

def claim_2 : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 →
  ∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (F : ℝ → ℝ → ℝ),
    IsCondCDF ν F → Assumption24 α F →
  ∀ (Ω' : ℕ → Type) [∀ n, MeasurableSpace (Ω' n)]
    (P' : ∀ n, Measure (Ω' n)) [∀ n, IsProbabilityMeasure (P' n)]
    (Fhat : ∀ n, Ω' n → ℝ → ℝ → ℝ),
    Assumption23 ν F Ω' P' Fhat →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => (((Measure.pi (fun _ : Fin (n + 1) => ν)).prod (P' n))
        {p : (Fin (n + 1) → ℝ × ℝ) × Ω' n |
          ε < (volume ((predBand α Ω' Fhat n p \ Cstar α F (p.1 (Fin.last n)).1) ∪
            (Cstar α F (p.1 (Fin.last n)).1 \ predBand α Ω' Fhat n p))).toReal}).toReal)
        atTop (nhds 0)

def IsProb {ι : Type} (p : ι → ℝ) : Prop := (∀ y, 0 ≤ p y) ∧ (∑' y, p y) = 1

noncomputable def profile {ι : Type} (p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' y, if t ≤ p y then p y else 0

noncomputable def tstar {ι : Type} (p : ι → ℝ) (α : ℝ) : ℝ :=
  sSup {t : ℝ | 1 - α ≤ profile p t}

noncomputable def dg {ι : Type} (p q : ι → ℝ) : ℝ := ∑' y, (p y - q y) ^ 2

def claim_3 : Prop :=
  ∀ (ι : Type) (p q : ι → ℝ), IsProb p → IsProb q →
    ∀ (r : (ι → ℝ) → (ι → ℝ) → Prop), Equivalence r →
      (∀ a b, r a b → ∀ α : ℝ, 0 < α → α < 1 → tstar a α = tstar b α) →
      r p q → dg p q = 0

noncomputable def pSwap : Fin 2 → ℝ := ![1, 0]

noncomputable def qSwap : Fin 2 → ℝ := ![0, 1]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have hp : IsProb pSwap := by
    constructor
    · intro y
      fin_cases y <;> norm_num [pSwap]
    · simp [pSwap, Fin.sum_univ_two, tsum_fintype]
  have hq : IsProb qSwap := by
    constructor
    · intro y
      fin_cases y <;> norm_num [qSwap]
    · simp [qSwap, Fin.sum_univ_two, tsum_fintype]
  have hprof : profile pSwap = profile qSwap := by
    funext t
    simp only [profile, pSwap, qSwap, Fin.sum_univ_two, tsum_fintype]
    exact add_comm _ _
  have hts : ∀ a b : Fin 2 → ℝ, profile a = profile b →
      ∀ α : ℝ, 0 < α → α < 1 → tstar a α = tstar b α := by
    intro a b hab α h0 h1
    rw [tstar, tstar, hab]
  have hd := h (Fin 2) pSwap qSwap hp hq (fun a b => profile a = profile b)
    ⟨fun _ => rfl, fun hab => hab.symm, fun hab hbc => hab.trans hbc⟩ hts hprof
  have hdg : dg pSwap qSwap = 2 := by
    simp [dg, pSwap, qSwap, Fin.sum_univ_two, tsum_fintype]
    norm_num
  rw [hdg] at hd
  norm_num at hd
theorem continuous_clamp : Continuous fun y : ℝ => max 0 (min y 1) := by fun_prop

noncomputable def unitLeb : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

lemma unitLeb_singleton (x : ℝ) : unitLeb {x} = 0 := by
  rw [unitLeb, Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton x)

lemma unitLeb_prob : IsProbabilityMeasure unitLeb := ⟨by simp [unitLeb]⟩

lemma unitLeb_Ioo : unitLeb (Set.Ioo (0 : ℝ) 1) = 1 := by
  simp [unitLeb]

noncomputable def jointLeb : Measure (ℝ × ℝ) := unitLeb.prod unitLeb

lemma unitLeb_Iic (y : ℝ) : unitLeb (Set.Iic y) = ENNReal.ofReal (max 0 (min y 1)) := by
  rw [unitLeb, Measure.restrict_apply measurableSet_Iic]
  have hsub : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic y ⊆ Set.Ioo 0 (min 1 y) ∪ {min 1 y} := by
    rintro x ⟨⟨h0, h1⟩, hy⟩
    rcases lt_or_ge x (min 1 y) with hlt | hge
    · exact Or.inl ⟨h0, hlt⟩
    · exact Or.inr (le_antisymm (le_min h1.le hy) hge)
  have hlow : volume (Set.Ioo 0 (min 1 y)) ≤ volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic y) := by
    apply measure_mono
    rintro x ⟨h0, hlt⟩
    exact ⟨⟨h0, lt_of_lt_of_le hlt (min_le_left _ _)⟩,
      le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))⟩
  have hhigh : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic y) ≤ volume (Set.Ioo 0 (min 1 y)) := by
    calc volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic y)
        ≤ volume (Set.Ioo 0 (min 1 y) ∪ {min 1 y}) := measure_mono hsub
      _ ≤ volume (Set.Ioo 0 (min 1 y)) + volume ({min 1 y}) := measure_union_le _ _
      _ = volume (Set.Ioo 0 (min 1 y)) := by rw [measure_singleton, add_zero]
  rw [Set.inter_comm, le_antisymm hhigh hlow, Real.volume_Ioo, sub_zero, min_comm 1 y,
    ENNReal.ofReal_max, ENNReal.ofReal_zero]
  exact (max_eq_right (bot_le : (⊥ : ENNReal) ≤ ENNReal.ofReal (min y 1))).symm

lemma isCondCDF_jointLeb : IsCondCDF jointLeb (fun x y => max 0 (min y 1)) := by
  haveI := unitLeb_prob
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact measurable_const
  · intro x y
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_right _ _)⟩
  · intro y s hs
    have hmap : jointLeb.map Prod.fst = unitLeb := by
      rw [jointLeb, Measure.map_fst_prod]
      simp
    rw [hmap, lintegral_const, Measure.restrict_apply_univ]
    rw [jointLeb, Measure.prod_prod, unitLeb_Iic, mul_comm]

lemma empQuant_singleton (u : ℝ) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    empQuant {u} β = u := by
  rw [empQuant]
  have hcard : ∀ t : ℝ, (({u} : Finset ℝ).filter (fun v => v ≤ t)).card = if u ≤ t then 1 else 0 := by
    intro t
    split_ifs with ht
    · have hset : ({u} : Finset ℝ).filter (fun v => v ≤ t) = {u} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩
          rfl
        · intro hv
          subst hv
          exact ⟨rfl, ht⟩
      rw [hset]
      simp
    · have hset : ({u} : Finset ℝ).filter (fun v => v ≤ t) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv
        rw [Finset.mem_singleton] at hv
        subst hv
        exact ht
      rw [hset]
      simp
  have hset : {t : ℝ | β ≤ (({u} : Finset ℝ).filter (fun v => v ≤ t)).card / (({u} : Finset ℝ).card : ℝ)} =
      Set.Ici u := by
    ext t
    rw [Set.mem_setOf_eq, Set.mem_Ici, hcard t]
    simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    constructor
    · intro hb
      by_contra hlt
      rw [if_neg hlt] at hb
      norm_num at hb
      linarith
    · intro ht
      rw [if_pos ht]
      simpa using hβ1
  rw [hset, csInf_Ici]

lemma band_one (ω : Fin 2 → ℝ × ℝ) :
    (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
        (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1 ↔
      max 0 (min (ω 1).2 1) = max 0 (min (ω 0).2 1) := by
  have hfilter : (Finset.univ.filter (fun i : Fin 2 => i ≠ Fin.last 1)) = {0} := by
    ext i
    fin_cases i <;> simp [Fin.last]
  have hT : calibSet 1 (fun x y => max 0 (min y 1)) (fun i ω => (ω i).1) (fun i ω => (ω i).2) ω =
      {max 0 (min (ω 0).2 1)} := by
    rw [calibSet, hfilter]
    simp
  rw [distBand, hT, empQuant_singleton _ _ (by norm_num) (by norm_num),
    empQuant_singleton _ _ (by norm_num) (by norm_num)]
  constructor
  · rintro ⟨hle1, hle2⟩
    exact le_antisymm hle2 hle1
  · intro heq
    exact ⟨heq.ge, heq.le⟩
theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  haveI := unitLeb_prob
  haveI : IsProbabilityMeasure jointLeb := by
    constructor
    simp [jointLeb]
  have hmain := h 1 le_rfl (3 / 10) (by norm_num) (by norm_num) jointLeb
    (fun x y => max 0 (min y 1)) isCondCDF_jointLeb (fun x => continuous_clamp)
    Unit (Measure.dirac ())
    (fun _ x y => max 0 (min y 1)) (fun _ _ => continuous_clamp)
  have hmap0 : (Measure.pi (fun _ : Fin 2 => jointLeb)).map (fun ω : Fin 2 → ℝ × ℝ => (ω 0).2) =
      unitLeb := by
    rw [show (fun ω : Fin 2 → ℝ × ℝ => (ω 0).2) = Prod.snd ∘ (fun ω => ω 0) from rfl,
      ← Measure.map_map measurable_snd (by measurability : Measurable fun ω : Fin 2 → ℝ × ℝ => ω 0),
      Measure.pi_map_eval]
    simp [jointLeb]
  have hmap1 : (Measure.pi (fun _ : Fin 2 => jointLeb)).map (fun ω : Fin 2 → ℝ × ℝ => (ω 1).2) =
      unitLeb := by
    rw [show (fun ω : Fin 2 → ℝ × ℝ => (ω 1).2) = Prod.snd ∘ (fun ω => ω 1) from rfl,
      ← Measure.map_map measurable_snd (by measurability : Measurable fun ω : Fin 2 → ℝ × ℝ => ω 1),
      Measure.pi_map_eval]
    simp [jointLeb]
  have hcomp : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    rw [show {ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} =
      (fun ω => (ω 0).2) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (by measurability) measurableSet_Ioo.compl, hmap0,
      measure_compl measurableSet_Ioo (by simp [unitLeb_Ioo]), measure_univ, unitLeb_Ioo]
    simp
  have hcomp1 : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1} = 0 := by
    rw [show {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1} =
      (fun ω => (ω 1).2) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ from rfl,
      ← Measure.map_apply (by measurability) measurableSet_Ioo.compl, hmap1,
      measure_compl measurableSet_Ioo (by simp [unitLeb_Ioo]), measure_univ, unitLeb_Ioo]
    simp
  have hpairlaw : (Measure.pi (fun _ : Fin 2 => jointLeb)).map
      (fun ω : Fin 2 → ℝ × ℝ => ((ω 0).2, (ω 1).2)) = unitLeb.prod unitLeb := by
    rw [show (fun ω : Fin 2 → ℝ × ℝ => ((ω 0).2, (ω 1).2)) =
      MeasurableEquiv.finTwoArrow ∘ (fun ω i => (ω i).2) from rfl,
      ← Measure.map_map (by measurability) (by measurability),
      Measure.pi_map_pi]
    · rw [show (fun _ : Fin 2 => jointLeb.map Prod.snd) = (fun _ => unitLeb) from by
        funext i
        simp [jointLeb]]
      exact (measurePreserving_finTwoArrow (μ := unitLeb)).map_eq
    · intro i
      exact measurable_snd.aemeasurable
  have hdiag : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2} = 0 := by
    rw [show {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2} =
      (fun ω => ((ω 0).2, (ω 1).2)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} from by
        ext ω
        simp [eq_comm],
      ← Measure.map_apply (by measurability) (by measurability), hpairlaw]
    rw [Measure.prod_apply (by measurability : MeasurableSet {p : ℝ × ℝ | p.1 = p.2})]
    have hslice : ∀ a : ℝ, unitLeb {b : ℝ | (a, b) ∈ {p : ℝ × ℝ | p.1 = p.2}} = 0 := by
      intro a
      have hset : {b : ℝ | (a, b) ∈ {p : ℝ × ℝ | p.1 = p.2}} = {a} := by
        ext b
        simp
      rw [hset]
      exact unitLeb_singleton a
    simp [unitLeb_singleton]
  have hsub : {ω : Fin 2 → ℝ × ℝ |
      (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
        (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1} ⊆
      ({ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1}) ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2} := by
    intro ω hω
    rw [Set.mem_setOf_eq, band_one] at hω
    by_cases h0 : (ω 0).2 ∈ Set.Ioo (0 : ℝ) 1
    · by_cases h1 : (ω 1).2 ∈ Set.Ioo (0 : ℝ) 1
      · right
        rw [min_eq_left h1.2.le, max_eq_right h1.1.le, min_eq_left h0.2.le,
          max_eq_right h0.1.le] at hω
        exact hω
      · left; right; exact h1
    · left; left; exact h0
  have hnull : (Measure.pi (fun _ : Fin 2 => jointLeb))
      (({ω : Fin 2 → ℝ × ℝ | (ω 0).2 ∉ Set.Ioo (0 : ℝ) 1} ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 ∉ Set.Ioo (0 : ℝ) 1}) ∪
        {ω : Fin 2 → ℝ × ℝ | (ω 1).2 = (ω 0).2}) = 0 := by
    rw [measure_union_null (measure_union_null hcomp hcomp1) hdiag]
  have hzero : (Measure.pi (fun _ : Fin 2 => jointLeb))
      {ω : Fin 2 → ℝ × ℝ |
        (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
          (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1} = 0 :=
    le_antisymm (le_trans (measure_mono hsub) (le_of_eq hnull)) bot_le
  have hS : {p : (Fin 2 → ℝ × ℝ) × Unit |
        (p.1 1).2 ∈ distBand 1 ((fun _ x y => max 0 (min y 1)) p)
          (fun i p => (p.1 i).1) (fun i p => (p.1 i).2) (3 / 10) p (p.1 1).1} =
      {ω : Fin 2 → ℝ × ℝ |
        (ω 1).2 ∈ distBand 1 (fun x y => max 0 (min y 1))
          (fun i ω => (ω i).1) (fun i ω => (ω i).2) (3 / 10) ω (ω 1).1} ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    rfl
  have hzeroP : ((Measure.pi (fun _ : Fin 2 => jointLeb)).prod (Measure.dirac ()))
      {p : (Fin 2 → ℝ × ℝ) × Unit |
        (p.1 1).2 ∈ distBand 1 ((fun _ x y => max 0 (min y 1)) p)
          (fun i p => (p.1 i).1) (fun i p => (p.1 i).2) (3 / 10) p (p.1 1).1} = 0 := by
    rw [hS, Measure.prod_prod]
    simp [hzero]
  have hle : 1 - 3 / 10 ≤ (((Measure.pi (fun _ : Fin 2 => jointLeb)).prod (Measure.dirac ()))
      {p : (Fin 2 → ℝ × ℝ) × Unit |
        (p.1 1).2 ∈ distBand 1 ((fun _ x y => max 0 (min y 1)) p)
          (fun i p => (p.1 i).1) (fun i p => (p.1 i).2) (3 / 10) p (p.1 1).1}).toReal := hmain.1
  rw [hzeroP] at hle
  norm_num at hle

end Audit.A6006
