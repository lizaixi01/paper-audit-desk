import Mathlib
import Audit.A2686

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6508

open Audit.A2686
open scoped BigOperators
open Classical

-- ============================================================
-- Part 1: Finite Hoeffding Lemma and Independent Sum Tail Bound
-- ============================================================

private lemma hoeffding_1d_aux {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    Real.exp (-p * u) * (1 - p + p * Real.exp u) ≤ Real.exp (u ^ 2 / 8) := by
  have hpos : ∀ x : ℝ, 0 < 1 - p + p * Real.exp x := by
    intro x
    have he : 0 < Real.exp x := Real.exp_pos x
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · linarith
    · nlinarith
  -- Let g(x) = x^2 / 8 + p * x - log(1 - p + p * exp x). Show g(x) >= 0.
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 + p * x - Real.log (1 - p + p * Real.exp x)
  let g' : ℝ → ℝ := fun x => x / 4 + p - (p * Real.exp x) / (1 - p + p * Real.exp x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h := (hasDerivAt_pow 2 x).div_const (8 : ℝ)
      convert h using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have h3 : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    have h4 : HasDerivAt (fun t : ℝ => Real.log (1 - p + p * Real.exp t))
        ((p * Real.exp x) / (1 - p + p * Real.exp x)) x :=
      h3.log (hpos x).ne'
    exact (h1.add h2).sub h4
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g'
      (1 / 4 - (p * Real.exp x * (1 - p)) / (1 - p + p * Real.exp x) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t / 4 + p) (1 / 4) x := by
      simpa using ((hasDerivAt_id x).div_const (4 : ℝ)).add_const p
    have hnum : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt (fun t : ℝ => 1 - p + p * Real.exp t) (p * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul p).const_add (1 - p)
    have hq := hnum.div hden (hpos x).ne'
    have hsimp : (p * Real.exp x * (1 - p + p * Real.exp x) - p * Real.exp x * (p * Real.exp x)) /
        (1 - p + p * Real.exp x) ^ 2 =
        (p * Real.exp x * (1 - p)) / (1 - p + p * Real.exp x) ^ 2 := by ring
    rw [hsimp] at hq
    exact h1.sub hq
  have hg'_mono : Monotone g' := by
    apply monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt)
    intro x
    rw [(hg'_deriv x).deriv]
    have hd : 0 < (1 - p + p * Real.exp x) ^ 2 := sq_pos_of_pos (hpos x)
    rw [sub_nonneg, div_le_iff₀ hd]
    have hsq : 0 ≤ (1 - p - p * Real.exp x) ^ 2 := sq_nonneg _
    linarith
  have hg'0 : g' 0 = 0 := by
    simp only [g', Real.exp_zero, mul_one, zero_div, zero_add]
    have : 1 - p + p = 1 := by ring
    rw [this, div_one, sub_self]
  have hg0 : g 0 = 0 := by
    simp only [g, Real.exp_zero, mul_one, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero]
    have : 1 - p + p = 1 := by ring
    rw [this, Real.log_one, sub_zero]
  have hg_nonneg : 0 ≤ g u := by
    rcases le_or_gt 0 u with hu | hu
    · have hmono : MonotoneOn g (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        · exact (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
        · intro x hx
          rw [(hg_deriv x).deriv]
          have h0x : (0 : ℝ) ≤ x := le_of_lt (by simpa using hx)
          rw [← hg'0]
          exact hg'_mono h0x
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr le_rfl) hu hu
    · have hanti : AntitoneOn g (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        · exact (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
        · intro x hx
          rw [(hg_deriv x).deriv]
          have hx0 : x ≤ (0 : ℝ) := le_of_lt (by simpa using hx)
          rw [← hg'0]
          exact hg'_mono hx0
      rw [← hg0]
      exact hanti (le_of_lt hu) (Set.mem_Iic.mpr le_rfl) (le_of_lt hu)
  have hlog : Real.log (1 - p + p * Real.exp u) ≤ u ^ 2 / 8 + p * u := by
    dsimp [g] at hg_nonneg
    linarith
  calc Real.exp (-p * u) * (1 - p + p * Real.exp u)
      = Real.exp (-p * u) * Real.exp (Real.log (1 - p + p * Real.exp u)) := by
        rw [Real.exp_log (hpos u)]
    _ = Real.exp (-p * u + Real.log (1 - p + p * Real.exp u)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (u ^ 2 / 8) := Real.exp_le_exp.mpr (by linarith)

private lemma finite_hoeffding_mgf {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {R : ℝ} (hR : 0 ≤ R) (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ R) (t : ℝ) :
    let μ := (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)
    (∑ ω : Ω, Real.exp (t * (μ - f ω))) / (Fintype.card Ω : ℝ) ≤
      Real.exp (t ^ 2 * R ^ 2 / 8) := by
  intro μ
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hf0 : ∀ ω, f ω = 0 := fun ω => le_antisymm (hf ω).2 (hf ω).1
    have hμ0 : μ = 0 := by simp [μ, hf0]
    simp [hf0, hμ0, div_self hcard_pos.ne']
  · have hμ_lo : 0 ≤ μ := div_nonneg (Finset.sum_nonneg (fun ω _ => (hf ω).1)) hcard_pos.le
    have hμ_hi : μ ≤ R := by
      rw [div_le_iff₀ hcard_pos]
      calc ∑ ω : Ω, f ω ≤ ∑ _ω : Ω, R := Finset.sum_le_sum (fun ω _ => (hf ω).2)
        _ = R * (Fintype.card Ω : ℝ) := by simp [mul_comm]
    have hconv : ∀ ω : Ω, Real.exp ((-t) * f ω) ≤
        (1 - f ω / R) * Real.exp 0 + (f ω / R) * Real.exp ((-t) * R) := by
      intro ω
      have ha : 0 ≤ 1 - f ω / R := sub_nonneg.mpr ((div_le_one hR_pos).mpr (hf ω).2)
      have hb : 0 ≤ f ω / R := div_nonneg (hf ω).1 hR_pos.le
      have hab : (1 - f ω / R) + f ω / R = 1 := by ring
      have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((-t) * R)) ha hb hab
      have harg : (1 - f ω / R) * 0 + (f ω / R) * ((-t) * R) = (-t) * f ω := by
        field_simp [hR_pos.ne']; ring
      simpa only [smul_eq_mul, harg] using hc
    have hsum : (∑ ω : Ω, Real.exp ((-t) * f ω)) / (Fintype.card Ω : ℝ) ≤
        1 - (μ / R) + (μ / R) * Real.exp ((-t) * R) := by
      rw [div_le_iff₀ hcard_pos]
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun ω _ => hconv ω)
      have h2 : ∑ ω : Ω, ((1 - f ω / R) * Real.exp 0 + (f ω / R) * Real.exp ((-t) * R)) =
          (1 - μ / R + (μ / R) * Real.exp ((-t) * R)) * (Fintype.card Ω : ℝ) := by
        simp only [Real.exp_zero, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [μ]
        field_simp [hcard_pos.ne', hR_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (t * μ)).le
    have hlhs : Real.exp (t * μ) * ((∑ ω : Ω, Real.exp ((-t) * f ω)) / (Fintype.card Ω : ℝ)) =
        (∑ ω : Ω, Real.exp (t * (μ - f ω))) / (Fintype.card Ω : ℝ) := by
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro ω _
      rw [← Real.exp_add]
      congr 1; ring
    rw [hlhs] at hmul
    have hp0 : 0 ≤ μ / R := div_nonneg hμ_lo hR_pos.le
    have hp1 : μ / R ≤ 1 := (div_le_one hR_pos).mpr hμ_hi
    have h1d := hoeffding_1d_aux hp0 hp1 ((-t) * R)
    have harg1 : -(μ / R) * ((-t) * R) = t * μ := by field_simp [hR_pos.ne']
    have harg2 : ((-t) * R) ^ 2 / 8 = t ^ 2 * R ^ 2 / 8 := by ring
    rw [harg1, harg2] at h1d
    exact hmul.trans h1d

private lemma finite_prod_hoeffding {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : ι → Type*) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (f : ∀ i, Ω i → ℝ) (R : ι → ℝ)
    (hR : ∀ i, 0 ≤ R i) (hf : ∀ i ω, 0 ≤ f i ω ∧ f i ω ≤ R i)
    {lam : ℝ} (hlam : 0 ≤ lam) {S2 : ℝ} (hS2_pos : 0 < S2)
    (hS2 : ∑ i : ι, (R i) ^ 2 ≤ S2)
    {cut : ℝ} (hcut : cut ≤ (∑ i : ι, (∑ ω : Ω i, f i ω) / (Fintype.card (Ω i) : ℝ)) - lam) :
    ((Finset.univ.filter (fun χ : ∀ i, Ω i => (∑ i, f i (χ i)) ≤ cut)).card : ℝ) ≤
      (Fintype.card (∀ i, Ω i) : ℝ) * Real.exp (-2 * lam ^ 2 / S2) := by
  let μ := fun i => (∑ ω : Ω i, f i ω) / (Fintype.card (Ω i) : ℝ)
  let E := ∑ i : ι, μ i
  let t : ℝ := 4 * lam / S2
  have ht : 0 ≤ t := div_nonneg (by linarith) hS2_pos.le
  have hcard_eq : (Fintype.card (∀ i, Ω i) : ℝ) = ∏ i : ι, (Fintype.card (Ω i) : ℝ) := by
    rw [Fintype.card_pi, Nat.cast_prod]
  have hcard_pos : (0 : ℝ) < (Fintype.card (∀ i, Ω i) : ℝ) := by
    rw [hcard_eq]
    exact Finset.prod_pos (fun i _ => Nat.cast_pos.mpr Fintype.card_pos)
  have hmgf : (∑ χ : ∀ i, Ω i, Real.exp (t * (E - ∑ i, f i (χ i)))) /
      (Fintype.card (∀ i, Ω i) : ℝ) ≤ Real.exp (t ^ 2 * S2 / 8) := by
    have hfac : ∑ χ : ∀ i, Ω i, Real.exp (t * (E - ∑ i, f i (χ i))) =
        ∏ i : ι, ∑ ω : Ω i, Real.exp (t * (μ i - f i ω)) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [← Real.exp_sum]
      congr 1
      dsimp [E]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hfac, hcard_eq, ← Finset.prod_div_distrib]
    calc ∏ i : ι, (∑ ω : Ω i, Real.exp (t * (μ i - f i ω))) / (Fintype.card (Ω i) : ℝ)
        ≤ ∏ i : ι, Real.exp (t ^ 2 * (R i) ^ 2 / 8) := by
          apply prod_mono_aux
          · intro i _
            exact div_nonneg (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
              (Nat.cast_nonneg _)
          · intro i _
            exact finite_hoeffding_mgf (f i) (hR i) (hf i) t
      _ = Real.exp (∑ i : ι, t ^ 2 * (R i) ^ 2 / 8) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (t ^ 2 * S2 / 8) := by
          apply Real.exp_le_exp.mpr
          rw [← Finset.sum_div, ← Finset.mul_sum]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 (sq_nonneg t)) (by norm_num)
  have hmarkov : ((Finset.univ.filter (fun χ : ∀ i, Ω i => (∑ i, f i (χ i)) ≤ cut)).card : ℝ) *
      Real.exp (t * lam) ≤ ∑ χ : ∀ i, Ω i, Real.exp (t * (E - ∑ i, f i (χ i))) := by
    calc ((Finset.univ.filter (fun χ : ∀ i, Ω i => (∑ i, f i (χ i)) ≤ cut)).card : ℝ) *
          Real.exp (t * lam)
        = ∑ _χ ∈ Finset.univ.filter (fun χ : ∀ i, Ω i => (∑ i, f i (χ i)) ≤ cut),
            Real.exp (t * lam) := by simp
      _ ≤ ∑ χ ∈ Finset.univ.filter (fun χ : ∀ i, Ω i => (∑ i, f i (χ i)) ≤ cut),
            Real.exp (t * (E - ∑ i, f i (χ i))) := by
          apply Finset.sum_le_sum
          intro χ hχ
          have hle : ∑ i, f i (χ i) ≤ E - lam := (Finset.mem_filter.mp hχ).2.trans hcut
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
      _ ≤ ∑ χ : ∀ i, Ω i, Real.exp (t * (E - ∑ i, f i (χ i))) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)
  have hmgf' := (div_le_iff₀ hcard_pos).mp hmgf
  have hcomb : ((Finset.univ.filter (fun χ : ∀ i, Ω i => (∑ i, f i (χ i)) ≤ cut)).card : ℝ) *
      Real.exp (t * lam) ≤ (Fintype.card (∀ i, Ω i) : ℝ) * Real.exp (t ^ 2 * S2 / 8) := by
    linarith
  have hfinal := (le_div_iff₀ (Real.exp_pos (t * lam))).mpr hcomb
  refine hfinal.trans ?_
  rw [mul_div_assoc, ← Real.exp_sub]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hcard_pos.le
  dsimp [t]
  have hcalc : (4 * lam / S2) ^ 2 * S2 / 8 - 4 * lam / S2 * lam = -2 * lam ^ 2 / S2 := by
    field_simp [hS2_pos.ne']
    ring
  linarith

-- ============================================================
-- Part 2: Kleitman-Winston Container Lemma (Proof of claim_6)
-- ============================================================

private lemma ecount_eq_card_ordered_pairs {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    2 * ecount G s = ∑ v ∈ s, (s.filter (fun u => G.Adj v u)).card := by
  unfold ecount
  have hcard : Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ G.Adj p.1 p.2} =
      ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p _
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨p.2.2.1, p.2.2.2.1⟩, p.2.1, p.2.2.2.2⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨p, hp.2.1, hp.1.1, hp.1.2, hp.2.2⟩, Finset.mem_univ _, rfl⟩
  rw [hcard]
  have hsum : ∑ v ∈ s, (s.filter (fun u => G.Adj v u)).card =
      ((s ×ˢ s).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [hsum]
  let S1 := (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let S2 := (s ×ˢ s).filter (fun p => p.2 < p.1 ∧ G.Adj p.1 p.2)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.1
    have a2 := (Finset.mem_filter.mp h2).2.1
    exact lt_asymm a1 a2
  have hunion : (s ×ˢ s).filter (fun p => G.Adj p.1 p.2) = S1 ∪ S2 := by
    ext p
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨hp, hadj⟩
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · exact Or.inl ⟨hp, hlt, hadj⟩
      · exact (G.loopless.irrefl p.1 (heq ▸ hadj)).elim
      · exact Or.inr ⟨hp, hgt, hadj⟩
    · rintro (⟨hp, _, hadj⟩ | ⟨hp, _, hadj⟩) <;> exact ⟨hp, hadj⟩
  have hswap : S1.card = S2.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [S1, S2, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩, rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, ← hswap, two_mul]

private noncomputable def kwPick {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hA : A.Nonempty) : Fin n :=
  Classical.choose (Finset.exists_max_image A (fun v => (A.filter (fun u => G.Adj v u)).card) hA)

private lemma kwPick_mem {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hA : A.Nonempty) : kwPick G A hA ∈ A :=
  (Classical.choose_spec (Finset.exists_max_image A (fun v => (A.filter (fun u => G.Adj v u)).card) hA)).1

private lemma kwPick_max {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hA : A.Nonempty) (u : Fin n) (hu : u ∈ A) :
    (A.filter (fun w => G.Adj u w)).card ≤ (A.filter (fun w => G.Adj (kwPick G A hA) w)).card :=
  (Classical.choose_spec (Finset.exists_max_image A (fun v => (A.filter (fun u => G.Adj v u)).card) hA)).2 u hu

private noncomputable def kwRun {n : ℕ} (G : SimpleGraph (Fin n)) (R : ℕ)
    (I : Finset (Fin n)) : ℕ → Finset (Fin n) → Finset (Fin n) → ℕ → Finset (Fin n) × Finset (Fin n)
  | 0, A, F, _ => (A, F)
  | fuel + 1, A, F, rem =>
    if rem = 0 then (A, F)
    else if hR : A.card ≤ R then (A, F)
    else
      have hA : A.Nonempty := Finset.card_pos.mp (by omega)
      let v := kwPick G A hA
      if v ∈ I then
        kwRun G R I fuel (A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)) (insert v F) (rem - 1)
      else
        kwRun G R I fuel (A.erase v) F rem

private lemma kwRun_spec {n : ℕ} (G : SimpleGraph (Fin n)) (R : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdense : ∀ s : Finset (Fin n), R ≤ s.card → α * (s.card : ℝ) ^ 2 ≤ 2 * (ecount G s : ℝ))
    (I : Finset (Fin n)) (hI : G.IsIndepSet (I : Set (Fin n))) :
    ∀ (fuel : ℕ) (A F : Finset (Fin n)) (rem : ℕ),
      A.card ≤ fuel → Disjoint F A → F ⊆ I → I \ F ⊆ A →
      let res := kwRun G R I fuel A F rem
      F ⊆ res.2 ∧ res.2 ⊆ I ∧ res.2.card ≤ F.card + rem ∧ I \ res.2 ⊆ res.1 ∧
      (res.1.card ≤ R ∨ (res.2.card = F.card + rem ∧ (res.1.card : ℝ) ≤ (1 - α) ^ rem * (A.card : ℝ))) ∧
      (∀ F' : Finset (Fin n), res.2 ⊆ F' → F' ⊆ I → kwRun G R F' fuel A F rem = res) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A F rem hfuel _ hFI hIA
    have hA0 : A.card = 0 := Nat.eq_zero_of_le_zero hfuel
    dsimp only [kwRun]
    refine ⟨Finset.Subset.refl _, hFI, by omega, hIA, Or.inl (by omega), fun _ _ _ => rfl⟩
  | succ fuel ih =>
    intro A F rem hfuel hdisj hFI hIA
    dsimp only [kwRun]
    by_cases hrem : rem = 0
    · simp only [hrem, ↓reduceIte]
      refine ⟨Finset.Subset.refl _, hFI, by omega, hIA, Or.inr ⟨by omega, by simp⟩, fun _ _ _ => by simp⟩
    · simp only [hrem, ↓reduceIte]
      by_cases hR : A.card ≤ R
      · rw [dif_pos hR]; dsimp only
        refine ⟨Finset.Subset.refl _, hFI, by omega, hIA, Or.inl hR, fun _ _ _ => by unfold kwRun; simp only [hrem, ↓reduceIte]; rw [dif_pos hR]⟩
      · rw [dif_neg hR]
        have hA : A.Nonempty := Finset.card_pos.mp (by omega)
        set v := kwPick G A hA
        have hvA : v ∈ A := kwPick_mem G A hA
        have hvnotF : v ∉ F := Finset.disjoint_right.mp hdisj hvA
        by_cases hvI : v ∈ I
        · simp only [hvI, ↓reduceIte]
          set A' := A.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
          set F' := insert v F
          have hA'_sub : A' ⊆ A.erase v := by
            intro u hu
            simp only [A', Finset.mem_filter] at hu
            exact Finset.mem_erase.mpr ⟨hu.2.1, hu.1⟩
          have hA'_card_lt : A'.card ≤ fuel := by
            have h1 := Finset.card_le_card hA'_sub
            rw [Finset.card_erase_of_mem hvA] at h1
            omega
          have hdisj' : Disjoint F' A' := by
            rw [Finset.disjoint_left]
            intro u huF huA
            simp only [A', Finset.mem_filter] at huA
            rcases Finset.mem_insert.mp huF with rfl | huF0
            · exact huA.2.1 rfl
            · exact Finset.disjoint_left.mp hdisj huF0 huA.1
          have hFI' : F' ⊆ I := Finset.insert_subset hvI hFI
          have hIA' : I \ F' ⊆ A' := by
            intro u hu
            rw [Finset.mem_sdiff] at hu
            have hu_ne : u ≠ v := fun h => hu.2 (h ▸ Finset.mem_insert_self v F)
            have hu_notF : u ∉ F := fun h => hu.2 (Finset.mem_insert_of_mem h)
            have huA : u ∈ A := hIA (Finset.mem_sdiff.mpr ⟨hu.1, hu_notF⟩)
            have hna : ¬ G.Adj v u := hI hvI hu.1 hu_ne.symm
            exact Finset.mem_filter.mpr ⟨huA, hu_ne, hna⟩
          have hdeg_v : α * (A.card : ℝ) ≤ ((A.filter (fun u => G.Adj v u)).card : ℝ) := by
            have h2e : α * (A.card : ℝ) ^ 2 ≤ 2 * (ecount G A : ℝ) := hdense A (by omega)
            have hsum_eq : (2 * ecount G A : ℝ) = ∑ u ∈ A, ((A.filter (fun w => G.Adj u w)).card : ℝ) := by
              exact_mod_cast ecount_eq_card_ordered_pairs G A
            have hsum_le : ∑ u ∈ A, ((A.filter (fun w => G.Adj u w)).card : ℝ) ≤
                (A.card : ℝ) * ((A.filter (fun w => G.Adj v w)).card : ℝ) := by
              calc ∑ u ∈ A, ((A.filter (fun w => G.Adj u w)).card : ℝ)
                  ≤ ∑ _u ∈ A, ((A.filter (fun w => G.Adj v w)).card : ℝ) :=
                    Finset.sum_le_sum (fun u hu => by exact_mod_cast kwPick_max G A hA u hu)
                _ = (A.card : ℝ) * ((A.filter (fun w => G.Adj v w)).card : ℝ) := by simp
            have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
            nlinarith
          have hA'_shrink : (A'.card : ℝ) ≤ (1 - α) * (A.card : ℝ) := by
            have hdisj_nb : Disjoint A' (A.filter (fun u => G.Adj v u)) := by
              rw [Finset.disjoint_left]
              intro u h1 h2
              exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
            have hsub_u : A' ∪ A.filter (fun u => G.Adj v u) ⊆ A :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hcard_sum : A'.card + (A.filter (fun u => G.Adj v u)).card ≤ A.card := by
              rw [← Finset.card_union_of_disjoint hdisj_nb]
              exact Finset.card_le_card hsub_u
            have hcard_sum_r : (A'.card : ℝ) + ((A.filter (fun u => G.Adj v u)).card : ℝ) ≤ (A.card : ℝ) := by
              exact_mod_cast hcard_sum
            linarith
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih A' F' (rem - 1) hA'_card_lt hdisj' hFI' hIA'
          have hF'_card : F'.card = F.card + 1 := Finset.card_insert_of_notMem hvnotF
          refine ⟨(Finset.subset_insert v F).trans h1, h2, by omega, h4, ?_, ?_⟩
          · rcases h5 with hR' | ⟨hcard', hpow'⟩
            · exact Or.inl hR'
            · refine Or.inr ⟨by omega, ?_⟩
              have hrem_eq : rem = (rem - 1) + 1 := by omega
              rw [hrem_eq, pow_succ]
              have hnn : 0 ≤ (1 - α) ^ (rem - 1) := pow_nonneg (by linarith) _
              calc ((kwRun G R I fuel A' F' (rem - 1)).1.card : ℝ)
                  ≤ (1 - α) ^ (rem - 1) * (A'.card : ℝ) := hpow'
                _ ≤ (1 - α) ^ (rem - 1) * ((1 - α) * (A.card : ℝ)) :=
                    mul_le_mul_of_nonneg_left hA'_shrink hnn
                _ = (1 - α) ^ (rem - 1) * (1 - α) * (A.card : ℝ) := by ring
          · intro F_full hsub1 hsub2
            have hvF_full : v ∈ F_full := hsub1 (h1 (Finset.mem_insert_self v F))
            rw [dif_neg hR, if_pos hvF_full]
            exact h6 F_full hsub1 hsub2
        · simp only [hvI, ↓reduceIte]
          set A' := A.erase v
          have hA'_card_lt : A'.card ≤ fuel := by
            rw [Finset.card_erase_of_mem hvA]; omega
          have hdisj' : Disjoint F A' := Finset.disjoint_of_subset_right (Finset.erase_subset v A) hdisj
          have hIA' : I \ F ⊆ A' := by
            intro u hu
            have huA := hIA hu
            have hu_ne : u ≠ v := fun h => hvI (h ▸ (Finset.mem_sdiff.mp hu).1)
            exact Finset.mem_erase.mpr ⟨hu_ne, huA⟩
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih A' F rem hA'_card_lt hdisj' hFI hIA'
          refine ⟨h1, h2, h3, h4, ?_, ?_⟩
          · rcases h5 with hR' | ⟨hcard', hpow'⟩
            · exact Or.inl hR'
            · refine Or.inr ⟨hcard', hpow'.trans ?_⟩
              have hle : (A'.card : ℝ) ≤ (A.card : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.erase_subset v A)
              exact mul_le_mul_of_nonneg_left hle (pow_nonneg (by linarith) _)
          · intro F_full hsub1 hsub2
            have hvnotF_full : v ∉ F_full := fun h => hvI (hsub2 h)
            rw [dif_neg hR, if_neg hvnotF_full]
            exact h6 F_full hsub1 hsub2

private lemma prove_claim_6_local : claim_6 := by
  intro n G r R t α hα0 hα1 hexp hdense hrt
  let S_indep : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard t).filter (fun I => G.IsIndepSet (I : Set (Fin n)))
  have hcard_eq : Nat.card {s : Finset (Fin n) // s.card = t ∧ G.IsIndepSet (s : Set (Fin n))} =
      S_indep.card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p _
      simp only [S_indep, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, p.2.1⟩, p.2.2⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro I hI
      simp only [S_indep, Finset.mem_filter, Finset.mem_powersetCard] at hI
      exact ⟨⟨I, hI.1.2, hI.2⟩, Finset.mem_univ _, rfl⟩
  rw [hcard_eq]
  -- Define container C(F) = (kwRun G R F n Finset.univ ∅ r).1
  let C : Finset (Fin n) → Finset (Fin n) := fun F => (kwRun G R F n Finset.univ ∅ r).1
  -- For each I ∈ S_indep, choose F_full of size r with F_end ⊆ F_full ⊆ I
  have hex_pair : ∀ I ∈ S_indep, ∃ F : Finset (Fin n),
      F.card = r ∧ F ⊆ I ∧ I \ F ⊆ C F ∧ (C F).card ≤ R := by
    intro I hI
    simp only [S_indep, Finset.mem_filter, Finset.mem_powersetCard] at hI
    obtain ⟨_, hIt⟩ := hI.1
    have hspec := kwRun_spec G R hα0 hα1 hdense I hI.2 n Finset.univ ∅ r
      (by simp) (Finset.disjoint_empty_left _) (Finset.empty_subset _) (Finset.subset_univ _)
    obtain ⟨_, hFsubI, hFcard, hImF, hbound, hrec⟩ := hspec
    set res := kwRun G R I n Finset.univ ∅ r
    have hdiff_card : r - res.2.card ≤ (I \ res.2).card := by
      rw [Finset.card_sdiff_of_subset hFsubI]; omega
    obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff_card
    let F_full := res.2 ∪ E
    have hdisj_FE : Disjoint res.2 E :=
      Finset.disjoint_of_subset_right hEsub disjoint_sdiff_self_right
    have hF_full_card : F_full.card = r := by
      simp only [Finset.card_empty, zero_add] at hFcard
      rw [Finset.card_union_of_disjoint hdisj_FE, hEcard]; omega
    have hF_full_sub : F_full ⊆ I :=
      Finset.union_subset hFsubI (hEsub.trans Finset.sdiff_subset)
    have hC_eq : C F_full = res.1 :=
      congrArg Prod.fst (hrec F_full Finset.subset_union_left hF_full_sub)
    have hA_le_R : res.1.card ≤ R := by
      rcases hbound with hR' | ⟨_, hpow⟩
      · exact hR'
      · have h1m : 1 - α ≤ Real.exp (-α) := by
          have := Real.add_one_le_exp (-α); linarith
        have h1mpow : (1 - α) ^ r ≤ Real.exp (-α * (r : ℝ)) := by
          calc (1 - α) ^ r ≤ (Real.exp (-α)) ^ r := pow_le_pow_left₀ (by linarith) h1m r
            _ = Real.exp ((r : ℝ) * (-α)) := (Real.exp_nat_mul (-α) r).symm
            _ = Real.exp (-α * (r : ℝ)) := by ring_nf
        have hreal : (res.1.card : ℝ) ≤ (R : ℝ) := by
          calc (res.1.card : ℝ)
              ≤ (1 - α) ^ r * ((Finset.univ : Finset (Fin n)).card : ℝ) := hpow
            _ = (1 - α) ^ r * (n : ℝ) := by simp
            _ ≤ Real.exp (-α * (r : ℝ)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right h1mpow (Nat.cast_nonneg n)
            _ ≤ (R : ℝ) := hexp
        exact_mod_cast hreal
    refine ⟨F_full, hF_full_card, hF_full_sub, ?_, ?_⟩
    · rw [hC_eq]
      exact (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left).trans hImF
    · rw [hC_eq]; exact hA_le_R
  -- Count by mapping I ↦ (F, I \ F) into Σ F ∈ powersetCard r univ, powersetCard (t - r) (C F)
  let Targets : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.powersetCard r).biUnion (fun F =>
      if (C F).card ≤ R then ((C F).powersetCard (t - r)).image (fun J => (F, J)) else ∅)
  have hS_le : S_indep.card ≤ Targets.card := by
    let φ : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun I =>
      if h : I ∈ S_indep then
        let F := Classical.choose (hex_pair I h)
        (F, I \ F)
      else (∅, ∅)
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro I hI
      have hI' : I ∈ S_indep := hI
      simp only [φ, dif_pos hI', Targets, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_powersetCard]
      let F := Classical.choose (hex_pair I hI')
      obtain ⟨hFc, hFsub, hImF, hCR⟩ := Classical.choose_spec (hex_pair I hI')
      refine ⟨F, ⟨Finset.subset_univ _, hFc⟩, ?_⟩
      rw [if_pos hCR]
      simp only [Finset.mem_image, Finset.mem_powersetCard]
      have hIt : I.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI').1).2
      refine ⟨I \ F, ⟨hImF, ?_⟩, rfl⟩
      rw [Finset.card_sdiff_of_subset hFsub, hIt, hFc]
    · intro I₁ hI₁ I₂ hI₂ hEq
      have h1 : I₁ ∈ S_indep := hI₁
      have h2 : I₂ ∈ S_indep := hI₂
      simp only [φ, dif_pos h1, dif_pos h2, Prod.mk.injEq] at hEq
      obtain ⟨hF12, hJ12⟩ := hEq
      have hF1sub := (Classical.choose_spec (hex_pair I₁ h1)).2.1
      have hF2sub := (Classical.choose_spec (hex_pair I₂ h2)).2.1
      calc I₁ = Classical.choose (hex_pair I₁ h1) ∪ (I₁ \ Classical.choose (hex_pair I₁ h1)) :=
            (Finset.union_sdiff_of_subset hF1sub).symm
        _ = Classical.choose (hex_pair I₂ h2) ∪ (I₂ \ Classical.choose (hex_pair I₂ h2)) := by
            rw [hJ12, hF12]
        _ = I₂ := Finset.union_sdiff_of_subset hF2sub
  have hT_le : Targets.card ≤ Nat.choose n r * Nat.choose R (t - r) := by
    calc Targets.card
        ≤ ∑ F ∈ Finset.univ.powersetCard r,
            (if (C F).card ≤ R then ((C F).powersetCard (t - r)).image (fun J => (F, J)) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ Finset.univ.powersetCard r, Nat.choose R (t - r) := by
          apply Finset.sum_le_sum
          intro F _
          split_ifs with hCR
          · calc (((C F).powersetCard (t - r)).image (fun J => (F, J))).card
                ≤ ((C F).powersetCard (t - r)).card := Finset.card_image_le
              _ = (C F).card.choose (t - r) := Finset.card_powersetCard _ _
              _ ≤ R.choose (t - r) := Nat.choose_le_choose (t - r) hCR
          · simp
      _ = Nat.choose n r * Nat.choose R (t - r) := by
          simp [Finset.card_powersetCard]
  exact hS_le.trans hT_le

-- ============================================================
-- Part 3: Hermitian Unital H_q over GaloisField q 2 (for odd prime q)
-- ============================================================

private lemma gf2_pow_q2 (q : ℕ) [Fact q.Prime] (x : GaloisField q 2) : x ^ (q ^ 2) = x := by
  letI : Fintype (GaloisField q 2) := Fintype.ofFinite (GaloisField q 2)
  have hcard : Fintype.card (GaloisField q 2) = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by norm_num)
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma gf2_norm_fixed (q : ℕ) [Fact q.Prime] (x : GaloisField q 2) :
    (x ^ (q + 1)) ^ q = x ^ (q + 1) := by
  calc (x ^ (q + 1)) ^ q = x ^ (q ^ 2 + q) := by rw [← pow_mul]; congr 1; ring
    _ = x ^ (q ^ 2) * x ^ q := pow_add x (q ^ 2) q
    _ = x * x ^ q := by rw [gf2_pow_q2]
    _ = x ^ (q + 1) := by rw [pow_succ']

private lemma gf2_norm_card_eq (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)]
    (c : GaloisField q 2) (hc0 : c ≠ 0) (hcfix : c ^ q = c) :
    (Finset.univ.filter (fun x : GaloisField q 2 => x ^ (q + 1) = c)).card = q + 1 := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by norm_num)
  have hcardU : Fintype.card Kˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, hcardK]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hqm1_pos : 0 < q - 1 := by omega
  have hqp1_pos : 0 < q + 1 := by omega
  have hfac : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  let cu : Kˣ := Units.mk0 c hc0
  have hcu_pow : cu ^ (q - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, cu, Units.val_mk0]
    have hmul : c ^ (q - 1) * c = 1 * c := by
      rw [← pow_succ, show q - 1 + 1 = q by omega, hcfix, one_mul]
    exact mul_right_cancel₀ hc0 hmul
  have hex_m : ∃ m : ℕ, m < q ^ 2 - 1 ∧ g ^ m = cu := by
    have hmem : cu ∈ Subgroup.zpowers g := hg cu
    rw [Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hpos : 0 < q ^ 2 - 1 := by nlinarith
    let m : ℕ := (k % ((q ^ 2 - 1 : ℕ) : ℤ)).toNat
    have hm_lt : m < q ^ 2 - 1 := by
      have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < (q ^ 2 - 1 : ℕ) by exact_mod_cast hpos)
      have h2 := Int.emod_nonneg k (show ((q ^ 2 - 1 : ℕ) : ℤ) ≠ 0 by exact_mod_cast hpos.ne')
      omega
    have hgm : g ^ m = cu := by
      have hm_z : (m : ℤ) = k % ((q ^ 2 - 1 : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hpos.ne'))
      rw [← zpow_natCast, hm_z, ← hord, zpow_mod_orderOf, hk]
    exact ⟨m, hm_lt, hgm⟩
  obtain ⟨m, hm_lt, hgm⟩ := hex_m
  have hdiv : (q + 1) ∣ m := by
    have hpow1 : g ^ (m * (q - 1)) = 1 := by rw [pow_mul, hgm, hcu_pow]
    have hdvd := orderOf_dvd_of_pow_eq_one hpow1
    rw [hord, ← hfac] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t, ?_⟩
    have : (q - 1) * m = (q - 1) * ((q + 1) * t) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hqm1_pos this
  obtain ⟨a, rfl⟩ := hdiv
  let r : ℕ := a % (q - 1)
  have hr_lt : r < q - 1 := Nat.mod_lt a hqm1_pos
  have hgr : (g ^ r) ^ (q + 1) = cu := by
    have ha_eq : a = r + (q - 1) * (a / (q - 1)) := by
      have := Nat.div_add_mod a (q - 1); omega
    rw [← hgm, ha_eq]
    calc (g ^ r) ^ (q + 1)
        = g ^ (r * (q + 1)) := (pow_mul _ _ _).symm
      _ = g ^ (r * (q + 1)) * (g ^ (q ^ 2 - 1)) ^ (a / (q - 1)) := by
          rw [← hord, pow_orderOf_eq_one, one_pow, mul_one]
      _ = g ^ ((q + 1) * (r + (q - 1) * (a / (q - 1)))) := by
          rw [← pow_mul, ← pow_add, ← hfac]; congr 1; ring
  -- Explicit bijection Fin (q + 1) ≃ filter
  trans (Finset.univ : Finset (Fin (q + 1))).card
  swap
  · simp
  symm
  refine Finset.card_bij (fun (j : Fin (q + 1)) _ => ((g ^ (r + j.val * (q - 1)) : Kˣ) : K)) ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Units.val_pow_eq_pow_val]
    have heq : (g ^ (r + j.val * (q - 1))) ^ (q + 1) = cu := by
      rw [pow_add g r, mul_pow, hgr, ← pow_mul, show j.val * (q - 1) * (q + 1) = (q ^ 2 - 1) * j.val by
        rw [← hfac]; ring, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, mul_one]
    rw [heq]; rfl
  · intro j₁ _ j₂ _ hEq
    have hU : g ^ (r + j₁.val * (q - 1)) = g ^ (r + j₂.val * (q - 1)) := Units.ext hEq
    have hlt1 : r + j₁.val * (q - 1) < orderOf g := by
      rw [hord, ← hfac]
      have : j₁.val + 1 ≤ q + 1 := j₁.isLt
      nlinarith
    have hlt2 : r + j₂.val * (q - 1) < orderOf g := by
      rw [hord, ← hfac]
      have : j₂.val + 1 ≤ q + 1 := j₂.isLt
      nlinarith
    have heq_idx : r + j₁.val * (q - 1) = r + j₂.val * (q - 1) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hd := orderOf_dvd_of_pow_eq_one (show g ^ ((r + j₂.val * (q - 1)) - (r + j₁.val * (q - 1))) = 1 by
          apply mul_left_cancel (a := g ^ (r + j₁.val * (q - 1)))
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hU])
        have hpos : 0 < (r + j₂.val * (q - 1)) - (r + j₁.val * (q - 1)) := by omega
        have hle := Nat.le_of_dvd hpos hd
        omega
      · have hd := orderOf_dvd_of_pow_eq_one (show g ^ ((r + j₁.val * (q - 1)) - (r + j₂.val * (q - 1))) = 1 by
          apply mul_left_cancel (a := g ^ (r + j₂.val * (q - 1)))
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, hU])
        have hpos : 0 < (r + j₁.val * (q - 1)) - (r + j₂.val * (q - 1)) := by omega
        have hle := Nat.le_of_dvd hpos hd
        omega
    have hj : j₁.val * (q - 1) = j₂.val * (q - 1) := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hqm1_pos hj)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx0 : x ≠ 0 := by intro h0; rw [h0, zero_pow hqp1_pos.ne'] at hx; exact hc0 hx.symm
    let xu : Kˣ := Units.mk0 x hx0
    have hex_k : ∃ k : ℕ, k < q ^ 2 - 1 ∧ g ^ k = xu := by
      have hmem : xu ∈ Subgroup.zpowers g := hg xu
      rw [Subgroup.mem_zpowers_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      have hpos : 0 < q ^ 2 - 1 := by nlinarith
      let m' : ℕ := (k % ((q ^ 2 - 1 : ℕ) : ℤ)).toNat
      have hm'_lt : m' < q ^ 2 - 1 := by
        have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < (q ^ 2 - 1 : ℕ) by exact_mod_cast hpos)
        have h2 := Int.emod_nonneg k (show ((q ^ 2 - 1 : ℕ) : ℤ) ≠ 0 by exact_mod_cast hpos.ne')
        omega
      have hgm' : g ^ m' = xu := by
        have hm'_z : (m' : ℤ) = k % ((q ^ 2 - 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hpos.ne'))
        rw [← zpow_natCast, hm'_z, ← hord, zpow_mod_orderOf, hk]
      exact ⟨m', hm'_lt, hgm'⟩
    obtain ⟨k, hk_lt, hgk⟩ := hex_k
    have hpow_eq : g ^ (k * (q + 1)) = g ^ (r * (q + 1)) := by
      rw [pow_mul, hgk, pow_mul, hgr]
      apply Units.ext
      simpa [xu, cu] using hx
    have hmod_eq : k % (q - 1) = r := by
      have hdiv_diff : ((q - 1 : ℕ) : ℤ) ∣ ((k : ℤ) - (r : ℤ)) := by
        have h1 : (g : Kˣ) ^ (((k : ℤ) - (r : ℤ)) * ((q + 1 : ℕ) : ℤ)) = 1 := by
          rw [sub_mul, zpow_sub, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
            zpow_natCast, ← pow_mul, ← pow_mul, hpow_eq, mul_inv_cancel]
        have hd : ((orderOf g : ℕ) : ℤ) ∣ (((k : ℤ) - (r : ℤ)) * ((q + 1 : ℕ) : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr h1
        rw [hord, ← hfac, Nat.cast_mul] at hd
        obtain ⟨t, ht⟩ := hd
        refine ⟨t, ?_⟩
        have hqp1_z : ((q + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have : ((k : ℤ) - (r : ℤ)) * ((q + 1 : ℕ) : ℤ) = ((q - 1 : ℕ) * t) * ((q + 1 : ℕ) : ℤ) := by
          linarith
        exact mul_right_cancel₀ hqp1_z this
      have h2 : (k : ℤ) % ((q - 1 : ℕ) : ℤ) = (r : ℤ) % ((q - 1 : ℕ) : ℤ) :=
        Int.ModEq.symm (Int.modEq_iff_dvd.mpr hdiv_diff)
      have h3 : (r : ℤ) % ((q - 1 : ℕ) : ℤ) = (r : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg r) (by exact_mod_cast hr_lt)
      rw [h3] at h2
      exact_mod_cast h2
    let j : ℕ := k / (q - 1)
    have hj_lt : j < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul hqm1_pos]
      rw [mul_comm, hfac]
      exact hk_lt
    refine ⟨⟨j, hj_lt⟩, Finset.mem_univ _, ?_⟩
    have hk_eq : r + j * (q - 1) = k := by
      have := Nat.div_add_mod k (q - 1)
      rw [hmod_eq, mul_comm] at this
      dsimp [j]
      omega
    rw [hk_eq, hgk]; rfl

private def isCanon {K : Type*} [Field K] (v : Fin 3 → K) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

private lemma isCanon_ne_zero {K : Type*} [Field K] {v : Fin 3 → K} (hv : isCanon v) : v ≠ 0 := by
  intro h0
  rcases hv with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [h0, Pi.zero_apply] at h; exact zero_ne_one h)

private noncomputable def canonize {K : Type*} [Field K] (v : Fin 3 → K) : Fin 3 → K :=
  if v 0 ≠ 0 then (v 0)⁻¹ • v
  else if v 1 ≠ 0 then (v 1)⁻¹ • v
  else (v 2)⁻¹ • v

private lemma canonize_isCanon {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0) :
    isCanon (canonize v) := by
  unfold canonize
  by_cases h0 : v 0 ≠ 0
  · rw [if_pos h0]; left; simp [h0]
  · rw [if_neg h0]
    push_neg at h0
    by_cases h1 : v 1 ≠ 0
    · rw [if_pos h1]; right; left; simp [h0, h1]
    · rw [if_neg h1]
      push_neg at h1
      have h2 : v 2 ≠ 0 := by
        intro h2; apply hv; funext i; fin_cases i <;> assumption
      right; right; simp [h0, h1, h2]

private lemma canonize_smul_eq {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ canonize v = c • v := by
  unfold canonize
  by_cases h0 : v 0 ≠ 0
  · rw [if_pos h0]; exact ⟨(v 0)⁻¹, inv_ne_zero h0, rfl⟩
  · rw [if_neg h0]
    push_neg at h0
    by_cases h1 : v 1 ≠ 0
    · rw [if_pos h1]; exact ⟨(v 1)⁻¹, inv_ne_zero h1, rfl⟩
    · rw [if_neg h1]
      push_neg at h1
      have h2 : v 2 ≠ 0 := by intro h2; apply hv; funext i; fin_cases i <;> assumption
      exact ⟨(v 2)⁻¹, inv_ne_zero h2, rfl⟩

private lemma isCanon_eq_of_smul {K : Type*} [Field K] {u v : Fin 3 → K} {c : K}
    (hu : isCanon u) (hv : isCanon v) (heq : u = c • v) : u = v := by
  have hc : c = 1 := by
    rcases hu with h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · have hu0 := congrFun heq 0; simp only [Pi.smul_apply, smul_eq_mul, h0] at hu0
      rcases hv with v0 | ⟨v0, _⟩ | ⟨v0, _, _⟩
      · rw [v0, mul_one] at hu0; exact hu0.symm
      · rw [v0, mul_zero] at hu0; exact (one_ne_zero hu0).elim
      · rw [v0, mul_zero] at hu0; exact (one_ne_zero hu0).elim
    · have hu0 := congrFun heq 0; have hu1 := congrFun heq 1
      simp only [Pi.smul_apply, smul_eq_mul, h0, h1] at hu0 hu1
      rcases hv with v0 | ⟨_, v1⟩ | ⟨_, v1, _⟩
      · rw [v0, mul_one] at hu0; rw [← hu0, zero_mul] at hu1; exact (one_ne_zero hu1).elim
      · rw [v1, mul_one] at hu1; exact hu1.symm
      · rw [v1, mul_zero] at hu1; exact (one_ne_zero hu1).elim
    · have hu0 := congrFun heq 0; have hu1 := congrFun heq 1; have hu2 := congrFun heq 2
      simp only [Pi.smul_apply, smul_eq_mul, h0, h1, h2] at hu0 hu1 hu2
      rcases hv with v0 | ⟨_, v1⟩ | ⟨_, _, v2⟩
      · rw [v0, mul_one] at hu0; rw [← hu0, zero_mul] at hu2; exact (one_ne_zero hu2).elim
      · rw [v1, mul_one] at hu1; rw [← hu1, zero_mul] at hu2; exact (one_ne_zero hu2).elim
      · rw [v2, mul_one] at hu2; exact hu2.symm
  rw [heq, hc, one_smul]

private lemma hermSigma_symm {q : ℕ} [Fact q.Prime] (u v : Fin 3 → GaloisField q 2) :
    (hermSigma q u v) ^ q = hermSigma q v u := by
  let K := GaloisField q 2
  have hfro := iterateFrobenius_def (R := K) q 1
  have h1 : ∀ x : K, (iterateFrobenius K q 1) x = x ^ q := fun x => by simpa using hfro x
  unfold hermSigma
  rw [← h1, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, h1, h1, ← pow_mul, ← sq, gf2_pow_q2, mul_comm]

private lemma hermSigma_zero_iff_symm {q : ℕ} [Fact q.Prime] (u v : Fin 3 → GaloisField q 2) :
    hermSigma q u v = 0 ↔ hermSigma q v u = 0 := by
  constructor
  · intro h; rw [← hermSigma_symm, h, zero_pow (Fact.out : q.Prime).ne_zero]
  · intro h; rw [← hermSigma_symm, h, zero_pow (Fact.out : q.Prime).ne_zero]

private lemma hermSigma_smul_left {q : ℕ} [Fact q.Prime] (c : GaloisField q 2)
    (u v : Fin 3 → GaloisField q 2) : hermSigma q (c • u) v = c * hermSigma q u v := by
  simp [hermSigma, Finset.mul_sum, mul_assoc]

private lemma hermSigma_smul_right {q : ℕ} [Fact q.Prime] (c : GaloisField q 2)
    (u v : Fin 3 → GaloisField q 2) : hermSigma q u (c • v) = c ^ q * hermSigma q u v := by
  simp [hermSigma, Finset.mul_sum, mul_pow, mul_left_comm]

private lemma hermSigma_add_left {q : ℕ} [Fact q.Prime] (u₁ u₂ v : Fin 3 → GaloisField q 2) :
    hermSigma q (u₁ + u₂) v = hermSigma q u₁ v + hermSigma q u₂ v := by
  simp [hermSigma, Finset.sum_add_distrib, add_mul]

private lemma hermSigma_add_right {q : ℕ} [Fact q.Prime] (u v₁ v₂ : Fin 3 → GaloisField q 2) :
    hermSigma q u (v₁ + v₂) = hermSigma q u v₁ + hermSigma q u v₂ := by
  have hadd : ∀ a b : GaloisField q 2, (a + b) ^ q = a ^ q + b ^ q := by
    intro a b; exact add_pow_char a b q
  simp [hermSigma, Finset.sum_add_distrib, hadd, mul_add]

private lemma hermSigma_nondeg_det {q : ℕ} [Fact q.Prime] (a b c : Fin 3 → GaloisField q 2)
    (hli : LinearIndependent (GaloisField q 2) ![a, b, c]) :
    (Matrix.of (fun i j : Fin 3 => hermSigma q (![a, b, c] i) (![a, b, c] j))).det ≠ 0 := by
  let K := GaloisField q 2
  set φe : K ≃+* K := RingEquiv.ofBijective (iterateFrobenius K q 1)
    ⟨RingHom.injective _, Finite.surjective_of_injective (RingHom.injective _)⟩
  have hφe : ∀ x : K, φe x = x ^ q := fun x => by
    change (iterateFrobenius K q 1) x = x ^ q
    simpa [pow_one] using iterateFrobenius_def (R := K) q 1 x
  have hli_pow : LinearIndependent K (fun i => fun j => (![a, b, c] i j) ^ q) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg j
    have hg2 : ∑ i, (φe.symm (g i)) • ![a, b, c] i = 0 := by
      funext t
      have ht0 : ∑ i, g i * ((![a, b, c] i t) ^ q) = 0 := by
        have ht := congrFun hg t; simpa [Finset.sum_apply] using ht
      have hψ := congrArg φe.symm ht0
      rw [map_sum] at hψ
      simp only [map_mul, map_zero] at hψ
      have hrow : ∀ i, φe.symm ((![a, b, c] i t) ^ q) = ![a, b, c] i t := by
        intro i; rw [← hφe, RingEquiv.symm_apply_apply]
      simp only [hrow] at hψ
      simpa [Finset.sum_apply] using hψ
    have := congrArg φe (hli (fun i => φe.symm (g i)) hg2 j)
    simpa using this
  have det_ne : ∀ M : Matrix (Fin 3) (Fin 3) K, LinearIndependent K (fun i => M i) → M.det ≠ 0 := by
    intro M hM hd
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.transpose)).mpr
      (by rw [Matrix.det_transpose]; exact hd)
    apply hv0; funext i
    apply (Fintype.linearIndependent_iff.mp hM) v _ i
    funext t
    have ht := congrFun hv t
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using ht
  let A : Matrix (Fin 3) (Fin 3) K := Matrix.of ![a, b, c]
  let B : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => (![a, b, c] j i) ^ q)
  have hAB : A * B = Matrix.of (fun i j : Fin 3 => hermSigma q (![a, b, c] i) (![a, b, c] j)) := by
    ext i j; rfl
  rw [← hAB, Matrix.det_mul]
  exact mul_ne_zero (det_ne A hli) (by rw [← Matrix.det_transpose]; exact det_ne B.transpose hli_pow)

private lemma pg2_card (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)] :
    (Finset.univ.filter (fun v : Fin 3 → GaloisField q 2 => isCanon v)).card =
      q ^ 4 + q ^ 2 + 1 := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by norm_num)
  let S0 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 1)
  let S1 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 1)
  let S2 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)
  have hunion : Finset.univ.filter (fun v : Fin 3 → K => isCanon v) = S0 ∪ S1 ∪ S2 := by
    ext v
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [isCanon]
    tauto
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro v h0 h1
    have a0 := (Finset.mem_filter.mp h0).2; have a1 := (Finset.mem_filter.mp h1).2.1
    exact one_ne_zero (a0.symm.trans a1)
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro v h01 h2
    have ⟨b0, b1, _⟩ := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact one_ne_zero ((Finset.mem_filter.mp h0).2.symm.trans b0)
    · exact one_ne_zero ((Finset.mem_filter.mp h1).2.2.symm.trans b1)
  have hc0 : S0.card = q ^ 4 := by
    have hbij : S0.card = (Finset.univ : Finset (K × K)).card := by
      refine Finset.card_bij (fun v _ => (v 1, v 2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ h1 v₂ h2 hEq
        have e01 := (Finset.mem_filter.mp h1).2; have e02 := (Finset.mem_filter.mp h2).2
        funext i; fin_cases i
        · exact e01.trans e02.symm
        · exact congrArg Prod.fst hEq
        · exact congrArg Prod.snd hEq
      · intro p _
        refine ⟨![1, p.1, p.2], ?_, by simp⟩
        simp [S0]
    rw [hbij, Finset.card_univ, Fintype.card_prod, hcardK]; ring
  have hc1 : S1.card = q ^ 2 := by
    have hbij : S1.card = (Finset.univ : Finset K).card := by
      refine Finset.card_bij (fun v _ => v 2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ h1 v₂ h2 hEq
        obtain ⟨a0, a1⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨b0, b1⟩ := (Finset.mem_filter.mp h2).2
        funext i; fin_cases i
        · exact a0.trans b0.symm
        · exact a1.trans b1.symm
        · exact hEq
      · intro z _
        refine ⟨![0, 1, z], ?_, rfl⟩
        simp [S1]
    rw [hbij, Finset.card_univ, hcardK]
  have hc2 : S2.card = 1 := by
    have heq : S2 = {![0, 0, 1]} := by
      ext v; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
      · rintro rfl; simp
    rw [heq, Finset.card_singleton]
  rw [hunion, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]

private lemma unital_points_card (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)]
    (hq_odd : Odd q) :
    (Finset.univ.filter (fun v : Fin 3 → GaloisField q 2 =>
      isCanon v ∧ hermSigma q v v = 0)).card = q ^ 3 + 1 := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by norm_num)
  have hm1_ne : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_fix : (-1 : K) ^ q = -1 := hq_odd.neg_one_pow
  let P0 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 1 ∧ hermSigma q v v = 0)
  let P1 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 1 ∧ hermSigma q v v = 0)
  have hunion : Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v v = 0) = P0 ∪ P1 := by
    ext v
    simp only [P0, P1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [isCanon]
    constructor
    · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hH⟩
      · exact Or.inl ⟨h0, hH⟩
      · exact Or.inr ⟨h0, h1, hH⟩
      · simp [hermSigma, Fin.sum_univ_three, h0, h1, h2] at hH
    · rintro (⟨h0, hH⟩ | ⟨h0, h1, hH⟩)
      · exact ⟨Or.inl h0, hH⟩
      · exact ⟨Or.inr (Or.inl ⟨h0, h1⟩), hH⟩
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; intro v h0 h1
    exact one_ne_zero ((Finset.mem_filter.mp h0).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
  have hP1 : P1.card = q + 1 := by
    have hbij : P1.card = (Finset.univ.filter (fun z : K => z ^ (q + 1) = -1)).card := by
      refine Finset.card_bij (fun v _ => v 2) ?_ ?_ ?_
      · intro v hv
        obtain ⟨h0, h1, hH⟩ := (Finset.mem_filter.mp hv).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [hermSigma, Fin.sum_univ_three, h0, h1, zero_pow (Fact.out : q.Prime).ne_zero,
          mul_zero, zero_add, one_pow, mul_one, ← pow_succ'] at hH
        linear_combination hH
      · intro v₁ h1 v₂ h2 hEq
        obtain ⟨a0, a1, _⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨b0, b1, _⟩ := (Finset.mem_filter.mp h2).2
        funext i; fin_cases i
        · exact a0.trans b0.symm
        · exact a1.trans b1.symm
        · exact hEq
      · intro z hz
        have hz' : z ^ (q + 1) = -1 := (Finset.mem_filter.mp hz).2
        refine ⟨![0, 1, z], ?_, rfl⟩
        simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨rfl, rfl, ?_⟩
        rw [hermSigma, Fin.sum_univ_three]
        simp [← pow_succ', hz']
    rw [hbij]
    exact gf2_norm_card_eq q (-1) hm1_ne hm1_fix
  have hP0 : P0.card = (q + 1) + (q ^ 2 - (q + 1)) * (q + 1) := by
    let fib : K → Finset (Fin 3 → K) := fun y => P0.filter (fun v => v 1 = y)
    have hP0_sum : P0.card = ∑ y : K, (fib y).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext v; simp [fib]
      · intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hP0_sum]
    let Y0 := Finset.univ.filter (fun y : K => y ^ (q + 1) = -1)
    have hY0 : Y0.card = q + 1 := gf2_norm_card_eq q (-1) hm1_ne hm1_fix
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : K => y ^ (q + 1) = -1)]
    have hpart1 : ∑ y ∈ Y0, (fib y).card = q + 1 := by
      have h1 : ∀ y ∈ Y0, (fib y).card = 1 := by
        intro y hy
        have hy' : y ^ (q + 1) = -1 := (Finset.mem_filter.mp hy).2
        have heq : fib y = {![1, y, 0]} := by
          ext v
          simp only [fib, P0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h0, hH⟩, h1⟩
            simp only [hermSigma, Fin.sum_univ_three, h0, h1, one_pow, mul_one, ← pow_succ',
              hy', add_neg_cancel, zero_add] at hH
            have h2 : v 2 = 0 := eq_zero_of_pow_eq_zero hH
            funext i; fin_cases i <;> assumption
          · rintro rfl
            refine ⟨⟨rfl, ?_⟩, rfl⟩
            rw [hermSigma, Fin.sum_univ_three]
            simp [← pow_succ', hy']
        rw [heq, Finset.card_singleton]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, hY0]
    have hpart2 : ∑ y ∈ Finset.univ.filter (fun y : K => ¬ y ^ (q + 1) = -1), (fib y).card =
        (q ^ 2 - (q + 1)) * (q + 1) := by
      have h2 : ∀ y ∈ Finset.univ.filter (fun y : K => ¬ y ^ (q + 1) = -1),
          (fib y).card = q + 1 := by
        intro y hy
        have hyne : y ^ (q + 1) ≠ -1 := (Finset.mem_filter.mp hy).2
        let c : K := -(1 + y ^ (q + 1))
        have hc0 : c ≠ 0 := by
          intro h0; apply hyne
          have : 1 + y ^ (q + 1) = 0 := neg_eq_zero.mp h0
          exact eq_neg_of_add_eq_zero_right this
        have hcfix : c ^ q = c := by
          dsimp [c]
          rw [hq_odd.neg_pow, add_pow_char _ _ q, one_pow, gf2_norm_fixed]
        have hbij : (fib y).card = (Finset.univ.filter (fun z : K => z ^ (q + 1) = c)).card := by
          refine Finset.card_bij (fun v _ => v 2) ?_ ?_ ?_
          · intro v hv
            have h1 : v 1 = y := (Finset.mem_filter.mp hv).2
            obtain ⟨h0, hH⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [hermSigma, Fin.sum_univ_three, h0, h1, one_pow, mul_one, ← pow_succ'] at hH
            linear_combination hH
          · intro v₁ h1 v₂ h2 hEq
            have a1 : v₁ 1 = y := (Finset.mem_filter.mp h1).2
            have a0 : v₁ 0 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
            have b1 : v₂ 1 = y := (Finset.mem_filter.mp h2).2
            have b0 : v₂ 0 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
            funext i; fin_cases i
            · exact a0.trans b0.symm
            · exact a1.trans b1.symm
            · exact hEq
          · intro z hz
            have hz' : z ^ (q + 1) = c := (Finset.mem_filter.mp hz).2
            refine ⟨![1, y, z], ?_, rfl⟩
            simp only [fib, P0, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨rfl, ?_⟩, rfl⟩
            rw [hermSigma, Fin.sum_univ_three]
            simp [← pow_succ', hz', c]
        rw [hbij]
        exact gf2_norm_card_eq q c hc0 hcfix
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
      have hcompl : (Finset.univ.filter (fun y : K => ¬ y ^ (q + 1) = -1)).card = q ^ 2 - (q + 1) := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
          (fun y : K => y ^ (q + 1) = -1)
        rw [Finset.card_univ, hcardK] at htot
        have : (Finset.univ.filter (fun y : K => y ^ (q + 1) = -1)).card = q + 1 := hY0
        omega
      rw [hcompl]
    rw [hpart1, hpart2]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hP0, hP1]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  zify [show q + 1 ≤ q ^ 2 by nlinarith]
  ring

private lemma secant_lines_card (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)]
    (hq_odd : Odd q) :
    (Finset.univ.filter (fun v : Fin 3 → GaloisField q 2 =>
      isCanon v ∧ hermSigma q v v ≠ 0)).card = q ^ 2 * (q ^ 2 - q + 1) := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  have htot := pg2_card q
  have hiso := unital_points_card q hq_odd
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v : Fin 3 → K => isCanon v))
    (fun v : Fin 3 → K => hermSigma q v v = 0)
  simp only [Finset.filter_filter] at hsplit
  rw [hiso, htot] at hsplit
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hsub : (Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v v ≠ 0)).card =
      (q ^ 4 + q ^ 2 + 1) - (q ^ 3 + 1) := by
    exact Nat.eq_sub_of_add_eq' hsplit
  rw [hsub]
  zify [show q ≤ q ^ 2 by nlinarith, show q ^ 3 + 1 ≤ q ^ 4 + q ^ 2 + 1 by nlinarith]
  ring

-- Helper: a 2-dim subspace of K^3 contains exactly q^2 + 1 canonical points
private lemma canon_in_perp_card (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)]
    (w : Fin 3 → GaloisField q 2) (hw : w ≠ 0) :
    (Finset.univ.filter (fun v : Fin 3 → GaloisField q 2 =>
      isCanon v ∧ hermSigma q v w = 0)).card = q ^ 2 + 1 := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by norm_num)
  let c0 : K := (w 0) ^ q
  let c1 : K := (w 1) ^ q
  let c2 : K := (w 2) ^ q
  have hperp : ∀ v : Fin 3 → K, hermSigma q v w = 0 ↔ v 0 * c0 + v 1 * c1 + v 2 * c2 = 0 := by
    intro v; simp [hermSigma, Fin.sum_univ_three, c0, c1, c2]
  have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hw; funext i; fin_cases i
    · exact eq_zero_of_pow_eq_zero hall.1
    · exact eq_zero_of_pow_eq_zero hall.2.1
    · exact eq_zero_of_pow_eq_zero hall.2.2
  -- Case split on whether c2 ≠ 0, or c2 = 0 ∧ c1 ≠ 0, or c2 = 0 ∧ c1 = 0 ∧ c0 ≠ 0
  by_cases hc2 : c2 ≠ 0
  · -- For every (v0, v1) with v0 = 1 or (v0 = 0 ∧ v1 = 1), unique v2 = -(v0*c0 + v1*c1)/c2!
    let S := Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v w = 0)
    let T0 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 1 ∧ hermSigma q v w = 0)
    let T1 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 1 ∧ hermSigma q v w = 0)
    have hU : S = T0 ∪ T1 := by
      ext v; simp only [S, T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [isCanon]
      constructor
      · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hH⟩
        · exact Or.inl ⟨h0, hH⟩
        · exact Or.inr ⟨h0, h1, hH⟩
        · rw [hperp, h0, h1, h2] at hH; simp [hc2] at hH
      · rintro (⟨h0, hH⟩ | ⟨h0, h1, hH⟩)
        · exact ⟨Or.inl h0, hH⟩
        · exact ⟨Or.inr (Or.inl ⟨h0, h1⟩), hH⟩
    have hd : Disjoint T0 T1 := by
      rw [Finset.disjoint_left]; intro v h0 h1
      exact one_ne_zero ((Finset.mem_filter.mp h0).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
    have hT0 : T0.card = q ^ 2 := by
      have hbij : T0.card = (Finset.univ : Finset K).card := by
        refine Finset.card_bij (fun v _ => v 1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ h1 v₂ h2 hEq
          obtain ⟨a0, aH⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨b0, bH⟩ := (Finset.mem_filter.mp h2).2
          rw [hperp, a0] at aH; rw [hperp, b0] at bH
          have hv2 : v₁ 2 = v₂ 2 := by
            apply mul_right_cancel₀ hc2
            linear_combination aH - bH - congrArg (· * c1) hEq
          funext i; fin_cases i
          · exact a0.trans b0.symm
          · exact hEq
          · exact hv2
        · intro y _
          refine ⟨![1, y, -(c0 + y * c1) / c2], ?_, rfl⟩
          simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, hperp]
          refine ⟨rfl, ?_⟩
          change 1 * c0 + y * c1 + (-(c0 + y * c1) / c2) * c2 = 0
          rw [div_mul_cancel₀ _ hc2]; ring
      rw [hbij, Finset.card_univ, hcardK]
    have hT1 : T1.card = 1 := by
      have heq : T1 = {![0, 1, -c1 / c2]} := by
        ext v; simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hperp]
        constructor
        · rintro ⟨h0, h1, hH⟩
          have hv2 : v 2 = -c1 / c2 := by
            rw [eq_div_iff hc2]; rw [h0, h1] at hH; linear_combination hH
          funext i; fin_cases i <;> assumption
        · rintro rfl
          refine ⟨rfl, rfl, ?_⟩
          change 0 * c0 + 1 * c1 + (-c1 / c2) * c2 = 0
          rw [div_mul_cancel₀ _ hc2]; ring
      rw [heq, Finset.card_singleton]
    rw [show Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v w = 0) = S from rfl,
      hU, Finset.card_union_of_disjoint hd, hT0, hT1]
  · push_neg at hc2
    by_cases hc1 : c1 ≠ 0
    · let S := Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v w = 0)
      let T0 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 1 ∧ hermSigma q v w = 0)
      let T2 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1 ∧ hermSigma q v w = 0)
      have hU : S = T0 ∪ T2 := by
        ext v; simp only [S, T0, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [isCanon]
        constructor
        · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hH⟩
          · exact Or.inl ⟨h0, hH⟩
          · rw [hperp, h0, h1, hc2] at hH; simp [hc1] at hH
          · exact Or.inr ⟨h0, h1, h2, hH⟩
        · rintro (⟨h0, hH⟩ | ⟨h0, h1, h2, hH⟩)
          · exact ⟨Or.inl h0, hH⟩
          · exact ⟨Or.inr (Or.inr ⟨h0, h1, h2⟩), hH⟩
      have hd : Disjoint T0 T2 := by
        rw [Finset.disjoint_left]; intro v h0 h2
        exact one_ne_zero ((Finset.mem_filter.mp h0).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hT0 : T0.card = q ^ 2 := by
        have hbij : T0.card = (Finset.univ : Finset K).card := by
          refine Finset.card_bij (fun v _ => v 2) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ h1 v₂ h2 hEq
            obtain ⟨a0, aH⟩ := (Finset.mem_filter.mp h1).2
            obtain ⟨b0, bH⟩ := (Finset.mem_filter.mp h2).2
            rw [hperp, a0, hc2] at aH; rw [hperp, b0, hc2] at bH
            have hv1 : v₁ 1 = v₂ 1 := by
              apply mul_right_cancel₀ hc1; linear_combination aH - bH
            funext i; fin_cases i
            · exact a0.trans b0.symm
            · exact hv1
            · exact hEq
          · intro z _
            refine ⟨![1, -c0 / c1, z], ?_, rfl⟩
            simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, hperp, hc2]
            refine ⟨rfl, ?_⟩
            change 1 * c0 + (-c0 / c1) * c1 + z * 0 = 0
            rw [div_mul_cancel₀ _ hc1]; ring
        rw [hbij, Finset.card_univ, hcardK]
      have hT2 : T2.card = 1 := by
        have heq : T2 = {![0, 0, 1]} := by
          ext v; simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hperp, hc2]
          constructor
          · rintro ⟨h0, h1, h2, _⟩; funext i; fin_cases i <;> assumption
          · rintro rfl; simp
        rw [heq, Finset.card_singleton]
      rw [show Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v w = 0) = S from rfl,
        hU, Finset.card_union_of_disjoint hd, hT0, hT2]
    · push_neg at hc1
      have hc0 : c0 ≠ 0 := by rcases hc_ne with h | h | h; exact h; exact (h hc1).elim; exact (h hc2).elim
      let S := Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v w = 0)
      let T1 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 1)
      let T2 := Finset.univ.filter (fun v : Fin 3 → K => v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)
      have hU : S = T1 ∪ T2 := by
        ext v; simp only [S, T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [isCanon, hperp, hc1, hc2]
        constructor
        · rintro ⟨h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩, hH⟩
          · rw [h0] at hH; simp [hc0] at hH
          · exact Or.inl ⟨h0, h1⟩
          · exact Or.inr ⟨h0, h1, h2⟩
        · rintro (⟨h0, h1⟩ | ⟨h0, h1, h2⟩)
          · exact ⟨Or.inr (Or.inl ⟨h0, h1⟩), by simp [h0]⟩
          · exact ⟨Or.inr (Or.inr ⟨h0, h1, h2⟩), by simp [h0]⟩
      have hd : Disjoint T1 T2 := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact one_ne_zero ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2.1)
      have hT1 : T1.card = q ^ 2 := by
        have hbij : T1.card = (Finset.univ : Finset K).card := by
          refine Finset.card_bij (fun v _ => v 2) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro v₁ h1 v₂ h2 hEq
            obtain ⟨a0, a1⟩ := (Finset.mem_filter.mp h1).2
            obtain ⟨b0, b1⟩ := (Finset.mem_filter.mp h2).2
            funext i; fin_cases i
            · exact a0.trans b0.symm
            · exact a1.trans b1.symm
            · exact hEq
          · intro z _; refine ⟨![0, 1, z], ?_, rfl⟩; simp [T1]
        rw [hbij, Finset.card_univ, hcardK]
      have hT2 : T2.card = 1 := by
        have heq : T2 = {![0, 0, 1]} := by
          ext v; simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption
          · rintro rfl; simp
        rw [heq, Finset.card_singleton]
      rw [show Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v w = 0) = S from rfl,
        hU, Finset.card_union_of_disjoint hd, hT1, hT2]

-- Tangent line contains only its own isotropic point
private lemma no_distinct_iso_perp (q : ℕ) [Fact q.Prime]
    {x y : Fin 3 → GaloisField q 2} (hx : isCanon x) (hy : isCanon y)
    (hx0 : hermSigma q x x = 0) (hy0 : hermSigma q y y = 0) (hxy : hermSigma q y x = 0) :
    y = x := by
  by_contra hne
  let K := GaloisField q 2
  have hli2 : LinearIndependent K ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at h0
      have hg0 : g 0 = 0 := by
        by_contra h; exact isCanon_ne_zero hx ((smul_eq_zero.mp h0).resolve_left h)
      intro i; fin_cases i <;> assumption
    · have hy_eq : y = (-(g 0 / g 1)) • x := by
        have : g 1 • y = (-g 0) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
        calc y = (g 1)⁻¹ • (g 1 • y) := (inv_smul_smul₀ hg1 y).symm
          _ = (g 1)⁻¹ • ((-g 0) • x) := by rw [this]
          _ = (-(g 0 / g 1)) • x := by rw [smul_smul]; congr 1; ring
      exact (hne (isCanon_eq_of_smul hy hx hy_eq)).elim
  -- Extend ![x, y] to a basis of K^3
  have hex_z : ∃ z : Fin 3 → K, LinearIndependent K ![x, y, z] := by
    have hsp_ne : Submodule.span K ({x, y} : Set (Fin 3 → K)) ≠ ⊤ := by
      intro htop
      have hle : Module.finrank K (Submodule.span K ({x, y} : Set (Fin 3 → K))) ≤ 2 := by
        have h1 := finrank_span_le_card (R := K) ({x, y} : Set (Fin 3 → K))
        have h2 : ({x, y} : Set (Fin 3 → K)).toFinset.card ≤ 2 := by
          rw [Set.toFinset_insert, Set.toFinset_singleton]
          exact Finset.card_le_two
        exact h1.trans h2
      rw [htop, finrank_top, Module.finrank_fin_fun] at hle
      omega
    obtain ⟨z, hz⟩ : ∃ z : Fin 3 → K, z ∉ Submodule.span K ({x, y} : Set (Fin 3 → K)) := by
      by_contra h; push_neg at h; exact hsp_ne (eq_top_iff.mpr (fun z _ => h z))
    refine ⟨z, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • x + g 1 • y + g 2 • z = 0 := by simpa [Fin.sum_univ_three] using hg
    have hg2 : g 2 = 0 := by
      by_contra h2
      apply hz
      have hz_eq : z = (-(g 0 / g 2)) • x + (-(g 1 / g 2)) • y := by
        have h1 : g 2 • z = -(g 0 • x + g 1 • y) := eq_neg_of_add_eq_zero_right hsum
        calc z = (g 2)⁻¹ • (g 2 • z) := (inv_smul_smul₀ h2 z).symm
          _ = (g 2)⁻¹ • (-(g 0 • x + g 1 • y)) := by rw [h1]
          _ = (-(g 0 / g 2)) • x + (-(g 1 / g 2)) • y := by
              rw [smul_neg, smul_add, smul_smul, smul_smul, neg_add]; congr 1 <;>
                (rw [← neg_smul]; congr 1; ring)
      rw [hz_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    rw [hg2, zero_smul, add_zero] at hsum
    have h01 := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hsum)
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hg2
  obtain ⟨z, hli3⟩ := hex_z
  have hdet_ne := hermSigma_nondeg_det x y z hli3
  have hyx : hermSigma q x y = 0 := (hermSigma_zero_iff_symm x y).mpr hxy
  have hdet0 : (Matrix.of (fun i j : Fin 3 => hermSigma q (![x, y, z] i) (![x, y, z] j))).det = 0 := by
    rw [Matrix.det_fin_three]
    simp [hx0, hy0, hxy, hyx]
  exact hdet_ne hdet0

-- Every point x ∈ P lies on exactly q^2 secant lines
private lemma secant_through_point_card (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)]
    {x : Fin 3 → GaloisField q 2} (hx : isCanon x) (hx0 : hermSigma q x x = 0) :
    (Finset.univ.filter (fun u : Fin 3 → GaloisField q 2 =>
      isCanon u ∧ hermSigma q u u ≠ 0 ∧ hermSigma q u x = 0)).card = q ^ 2 := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  let All := Finset.univ.filter (fun u : Fin 3 → K => isCanon u ∧ hermSigma q u x = 0)
  let Sec := Finset.univ.filter (fun u : Fin 3 → K => isCanon u ∧ hermSigma q u u ≠ 0 ∧ hermSigma q u x = 0)
  have hAll : All.card = q ^ 2 + 1 := canon_in_perp_card q x (isCanon_ne_zero hx)
  have hxAll : x ∈ All := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx0⟩
  have hSec_eq : Sec = All.erase x := by
    ext u
    simp only [Sec, All, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hu0, hux⟩
      exact ⟨fun h => hu0 (h ▸ hx0), hu, hux⟩
    · rintro ⟨hne, hu, hux⟩
      refine ⟨hu, ?_, hux⟩
      intro hu0
      exact hne (no_distinct_iso_perp q hx hu hx0 hu0 hux)
  rw [show Finset.univ.filter (fun u : Fin 3 → K =>
    isCanon u ∧ hermSigma q u u ≠ 0 ∧ hermSigma q u x = 0) = Sec from rfl,
    hSec_eq, Finset.card_erase_of_mem hxAll, hAll]
  omega

-- Every secant line u ∈ V contains exactly q + 1 isotropic points
private lemma points_on_secant_card (q : ℕ) [Fact q.Prime] [Fintype (GaloisField q 2)]
    (hq_odd : Odd q)
    {u : Fin 3 → GaloisField q 2} (hu : isCanon u) (hu0 : hermSigma q u u ≠ 0) :
    (Finset.univ.filter (fun x : Fin 3 → GaloisField q 2 =>
      isCanon x ∧ hermSigma q x x = 0 ∧ hermSigma q x u = 0)).card = q + 1 := by
  let K := GaloisField q 2
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  -- First pick any nonzero w ∈ u^⊥ with hermSigma q w w ≠ 0
  have hperp_card := canon_in_perp_card q u (isCanon_ne_zero hu)
  -- Pick two distinct canonical points a, b ∈ u^⊥
  have h2le : 2 ≤ (Finset.univ.filter (fun v : Fin 3 → K => isCanon v ∧ hermSigma q v u = 0)).card := by
    rw [hperp_card]; have := (Fact.out : q.Prime).two_le; nlinarith
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by norm_num) h2le)
  obtain ⟨ha_c, ha_p⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨hb_c, hb_p⟩ := (Finset.mem_filter.mp hb).2
  -- Not all linear combinations of a, b are isotropic (else u, a, b gives zero det)
  have hex_w : ∃ w : Fin 3 → K, hermSigma q w u = 0 ∧ hermSigma q w w ≠ 0 := by
    by_contra hall; push_neg at hall
    have ha0 : hermSigma q a a = 0 := hall a ha_p
    have hb0 : hermSigma q b b = 0 := hall b hb_p
    have hab0 : hermSigma q (a + b) (a + b) = 0 :=
      hall (a + b) (by rw [hermSigma_add_left, ha_p, hb_p, add_zero])
    -- Also a + c • b isotropic for all c, so hermSigma q a b = 0
    have hlin : ∀ t : K, t ^ q * hermSigma q a b + t * hermSigma q b a = 0 := by
      intro t
      have ht := hall (a + t • b) (by rw [hermSigma_add_left, hermSigma_smul_left, ha_p, hb_p]; ring)
      rw [hermSigma_add_left, hermSigma_add_right, hermSigma_add_right, hermSigma_smul_left,
        hermSigma_smul_right, hermSigma_smul_left, hermSigma_smul_right, ha0, hb0] at ht
      linear_combination ht
    have h1 := hlin 1
    have hq_ne_card : ∃ t : K, t ^ q ≠ t := by
      by_contra h; push_neg at h
      have hcard_le : Fintype.card K ≤ q := by
        let P : Polynomial K := Polynomial.X ^ q - Polynomial.X
        have hP0 : P ≠ 0 := by
          intro h0
          have h1 := congrArg (fun p : Polynomial K => p.coeff 1) h0
          have hq2 : 1 < q := (Fact.out : q.Prime).one_lt
          simp [P, Polynomial.coeff_X_pow, show 1 ≠ q by omega] at h1
        have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
          intro t _
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
          simp [P, h t]
        calc Fintype.card K = (Finset.univ : Finset K).card := rfl
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ q := by
              have : (Polynomial.X ^ q : Polynomial K).natDegree = q := Polynomial.natDegree_X_pow q
              have hlt : (Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
                rw [this, Polynomial.natDegree_X]; exact (Fact.out : q.Prime).one_lt
              dsimp only [P]
              rw [sub_eq_add_neg]
              have hlt' : (-Polynomial.X : Polynomial K).natDegree < (Polynomial.X ^ q : Polynomial K).natDegree := by
                rwa [Polynomial.natDegree_neg]
              rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt', this]
      have hcardK : Fintype.card K = q ^ 2 := by
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card q 2 (by norm_num)
      have := (Fact.out : q.Prime).two_le
      nlinarith
    obtain ⟨t, ht⟩ := hq_ne_card
    have ht_eq := hlin t
    have hab_zero : hermSigma q a b = 0 := by
      have hdiff : (t ^ q - t) * hermSigma q a b = 0 := by
        have h1' : hermSigma q b a = -hermSigma q a b := by
          simp only [one_pow, one_mul] at h1; linear_combination h1
        rw [h1'] at ht_eq; linear_combination ht_eq
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht)
    have hba_zero : hermSigma q b a = 0 := (hermSigma_zero_iff_symm b a).mpr hab_zero
    exact hab (no_distinct_iso_perp q hb_c ha_c hb0 ha0 hab_zero)
  obtain ⟨w, hwu, hww⟩ := hex_w
  -- Now find nonzero z ∈ u^⊥ ∩ w^⊥ via kernel of linear map K^3 → K^2
  let f : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v => ![hermSigma q v u, hermSigma q v w]
      map_add' := fun v₁ v₂ => by
        funext i; fin_cases i
        · exact hermSigma_add_left v₁ v₂ u
        · exact hermSigma_add_left v₁ v₂ w
      map_smul' := fun r v => by
        funext i; fin_cases i
        · exact hermSigma_smul_left r v u
        · exact hermSigma_smul_left r v w }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker f) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [Module.finrank_fin_fun] at hrn
    have hrg : Module.finrank K (LinearMap.range f) ≤ 2 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    omega
  have hnt : Nontrivial (LinearMap.ker f) := Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨z, hz⟩, hz0⟩ := exists_ne (0 : LinearMap.ker f)
  have hz_ne : z ≠ 0 := fun h => hz0 (Subtype.ext h)
  have hzu : hermSigma q z u = 0 := by
    have := congrFun (LinearMap.mem_ker.mp hz) 0; simpa [f] using this
  have hzw : hermSigma q z w = 0 := by
    have := congrFun (LinearMap.mem_ker.mp hz) 1; simpa [f] using this
  have huw : hermSigma q u w = 0 := (hermSigma_zero_iff_symm u w).mpr hwu
  have huz : hermSigma q u z = 0 := (hermSigma_zero_iff_symm u z).mpr hzu
  have hwz : hermSigma q w z = 0 := (hermSigma_zero_iff_symm w z).mpr hzw
  have hli_uwz : LinearIndependent K ![u, w, z] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • u + g 1 • w + g 2 • z = 0 := by simpa [Fin.sum_univ_three] using hg
    have hg0 : g 0 = 0 := by
      have h := congrArg (fun v => hermSigma q v u) hsum
      rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
        hermSigma_smul_left, hwu, hzu, mul_zero, mul_zero, add_zero, add_zero] at h
      have h0 : hermSigma q 0 u = 0 := by simp [hermSigma]
      rw [h0] at h
      exact (mul_eq_zero.mp h).resolve_right hu0
    have hg1 : g 1 = 0 := by
      have h := congrArg (fun v => hermSigma q v w) hsum
      rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
        hermSigma_smul_left, huw, hzw, mul_zero, mul_zero, zero_add, add_zero] at h
      have h0 : hermSigma q 0 w = 0 := by simp [hermSigma]
      rw [h0] at h
      exact (mul_eq_zero.mp h).resolve_right hww
    have hg2 : g 2 = 0 := by
      rw [hg0, hg1, zero_smul, zero_smul, add_zero, zero_add] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hz_ne
    intro i; fin_cases i <;> assumption
  have hzz : hermSigma q z z ≠ 0 := by
    intro h0
    have hdet_ne := hermSigma_nondeg_det u w z hli_uwz
    have hdet0 : (Matrix.of (fun i j : Fin 3 => hermSigma q (![u, w, z] i) (![u, w, z] j))).det = 0 := by
      rw [Matrix.det_fin_three]; simp [h0, hzw, hwz, hzu, huz]
    exact hdet_ne hdet0
  -- Every v ∈ u^⊥ is a linear combination of w and z
  have hspan_wz : ∀ v : Fin 3 → K, hermSigma q v u = 0 → ∃ r s : K, v = r • w + s • z := by
    intro v hvu
    have htop : Submodule.span K (Set.range ![u, w, z]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli_uwz, Fintype.card_fin, Module.finrank_fin_fun]
    have hmem : v ∈ Submodule.span K (Set.range ![u, w, z]) := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hv_eq : g 0 • u + g 1 • w + g 2 • z = v := by simpa [Fin.sum_univ_three] using hg
    have hg0 : g 0 = 0 := by
      have h := congrArg (fun x => hermSigma q x u) hv_eq
      rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
        hermSigma_smul_left, hwu, hzu, mul_zero, mul_zero, add_zero, add_zero, hvu] at h
      exact (mul_eq_zero.mp h).resolve_right hu0
    rw [hg0, zero_smul, zero_add] at hv_eq
    exact ⟨g 1, g 2, hv_eq.symm⟩
  -- Bijection between {t : K | t^(q+1) = -H(w,w)/H(z,z)} and isotropic canonical points in u^⊥
  let c : K := -hermSigma q w w / hermSigma q z z
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hww) hzz
  have hcfix : c ^ q = c := by
    dsimp [c]
    rw [div_pow, hq_odd.neg_pow, hermSigma_symm, hermSigma_symm]
  have hcard_c := gf2_norm_card_eq q c hc0 hcfix
  rw [← hcard_c]
  symm
  refine Finset.card_bij (fun (t : K) _ => canonize (w + t • z)) ?_ ?_ ?_
  · intro t ht
    have ht' : t ^ (q + 1) = c := (Finset.mem_filter.mp ht).2
    have hwz_ne : w + t • z ≠ 0 := by
      intro h0
      have := Fintype.linearIndependent_iff.mp hli_uwz ![0, 1, t]
        (by simpa [Fin.sum_univ_three] using h0) 1
      exact one_ne_zero this
    obtain ⟨s, hs0, hs_eq⟩ := canonize_smul_eq hwz_ne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨canonize_isCanon hwz_ne, ?_, ?_⟩
    · rw [hs_eq, hermSigma_smul_left, hermSigma_smul_right, hermSigma_add_left,
        hermSigma_add_right, hermSigma_add_right, hermSigma_smul_left, hermSigma_smul_right,
        hermSigma_smul_left, hermSigma_smul_right, hwz, hzw]
      have h0 : hermSigma q w w + t * t ^ q * hermSigma q z z = 0 := by
        rw [← pow_succ', ht']; dsimp [c]; rw [div_mul_cancel₀ _ hzz, add_neg_cancel]
      linear_combination (s * s ^ q) * h0
    · rw [hs_eq, hermSigma_smul_left, hermSigma_add_left, hermSigma_smul_left, hwu, hzu]; ring
  · intro t₁ _ t₂ _ hEq
    have hne1 : w + t₁ • z ≠ 0 := by
      intro h0
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hli_uwz ![0, 1, t₁]
        (by simpa [Fin.sum_univ_three] using h0) 1)
    have hne2 : w + t₂ • z ≠ 0 := by
      intro h0
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hli_uwz ![0, 1, t₂]
        (by simpa [Fin.sum_univ_three] using h0) 1)
    obtain ⟨s₁, hs1, he1⟩ := canonize_smul_eq hne1
    obtain ⟨s₂, hs2, he2⟩ := canonize_smul_eq hne2
    have hlin : s₁ • (w + t₁ • z) - s₂ • (w + t₂ • z) = 0 := by rw [← he1, ← he2, hEq, sub_self]
    have hcomb : (0 : K) • u + (s₁ - s₂) • w + (s₁ * t₁ - s₂ * t₂) • z = 0 := by
      rw [zero_smul, zero_add, sub_smul, sub_smul, mul_smul, mul_smul]
      rw [smul_add, smul_add] at hlin
      abel_nf at hlin ⊢
      exact hlin
    have h1 : s₁ - s₂ = 0 := by
      simpa using Fintype.linearIndependent_iff.mp hli_uwz ![0, s₁ - s₂, s₁ * t₁ - s₂ * t₂]
        (by simpa [Fin.sum_univ_three] using hcomb) 1
    have h2 : s₁ * t₁ - s₂ * t₂ = 0 := by
      simpa using Fintype.linearIndependent_iff.mp hli_uwz ![0, s₁ - s₂, s₁ * t₁ - s₂ * t₂]
        (by simpa [Fin.sum_univ_three] using hcomb) 2
    have hs12 : s₁ = s₂ := sub_eq_zero.mp h1
    rw [hs12] at h2
    have : s₂ * (t₁ - t₂) = 0 := by linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs2)
  · intro x hx
    obtain ⟨hx_c, hx0, hxu⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨r, s, hrs⟩ := hspan_wz x hxu
    have hr0 : r ≠ 0 := by
      intro hr
      rw [hr, zero_smul, zero_add] at hrs
      rw [hrs, hermSigma_smul_left, hermSigma_smul_right] at hx0
      have hs0 : s = 0 := by
        rcases mul_eq_zero.mp hx0 with h1 | h2
        · exact h1
        · rcases mul_eq_zero.mp h2 with h3 | h4
          · exact eq_zero_of_pow_eq_zero h3
          · exact (hzz h4).elim
      rw [hs0, zero_smul] at hrs
      exact isCanon_ne_zero hx_c hrs
    let t : K := s / r
    have hx_smul : x = r • (w + t • z) := by
      rw [hrs, smul_add, smul_smul]; congr 2; dsimp [t]; rw [mul_div_cancel₀ _ hr0]
    have hwt_ne : w + t • z ≠ 0 := by
      intro h0; rw [h0, smul_zero] at hx_smul; exact isCanon_ne_zero hx_c hx_smul
    have ht_norm : t ^ (q + 1) = c := by
      rw [hx_smul, hermSigma_smul_left, hermSigma_smul_right] at hx0
      have hrr : r * r ^ q ≠ 0 := mul_ne_zero hr0 (pow_ne_zero q hr0)
      have h0 : hermSigma q (w + t • z) (w + t • z) = 0 := by
        rw [← mul_assoc] at hx0
        exact (mul_eq_zero.mp hx0).resolve_left hrr
      rw [hermSigma_add_left, hermSigma_add_right, hermSigma_add_right, hermSigma_smul_left,
        hermSigma_smul_right, hermSigma_smul_left, hermSigma_smul_right, hwz, hzw] at h0
      have h1 : hermSigma q w w + t ^ (q + 1) * hermSigma q z z = 0 := by
        rw [pow_succ']; linear_combination h0
      dsimp [c]; rw [eq_div_iff hzz]; linear_combination h1
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_norm⟩, ?_⟩
    obtain ⟨k, hk0, hk_eq⟩ := canonize_smul_eq hwt_ne
    have hrel : canonize (w + t • z) = (k / r) • x := by
      rw [hk_eq, hx_smul, smul_smul, div_mul_cancel₀ _ hr0]
    exact isCanon_eq_of_smul (canonize_isCanon hwt_ne) hx_c hrel

-- Two distinct secant lines meet in at most one point
private lemma common_point_unique (q : ℕ) [Fact q.Prime]
    {u w x y : Fin 3 → GaloisField q 2}
    (hu : isCanon u) (hw : isCanon w) (huw : u ≠ w)
    (hx : isCanon x) (hy : isCanon y)
    (hxu : hermSigma q x u = 0) (hxw : hermSigma q x w = 0)
    (hyu : hermSigma q y u = 0) (hyw : hermSigma q y w = 0) :
    x = y := by
  let K := GaloisField q 2
  by_contra hxy
  -- Both x, y lie in ker(v ↦ (H(v,u), H(v,w))), which has dim ≤ 1 since u, w are linearly independent
  let f : (Fin 3 → K) →ₗ[K] (Fin 2 → K) :=
    { toFun := fun v => ![hermSigma q v u, hermSigma q v w]
      map_add' := fun v₁ v₂ => by
        funext i; fin_cases i
        · exact hermSigma_add_left v₁ v₂ u
        · exact hermSigma_add_left v₁ v₂ w
      map_smul' := fun r v => by
        funext i; fin_cases i
        · exact hermSigma_smul_left r v u
        · exact hermSigma_smul_left r v w }
  have hli_xy : LinearIndependent K ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    by_cases hg1 : g 1 = 0
    · rw [hg1, zero_smul, add_zero] at h0
      have hg0 : g 0 = 0 := (smul_eq_zero.mp h0).resolve_right (isCanon_ne_zero hx)
      intro i; fin_cases i <;> assumption
    · have : y = (-(g 0 / g 1)) • x := by
        have h1 : g 1 • y = (-g 0) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
        calc y = (g 1)⁻¹ • (g 1 • y) := (inv_smul_smul₀ hg1 y).symm
          _ = (g 1)⁻¹ • ((-g 0) • x) := by rw [h1]
          _ = (-(g 0 / g 1)) • x := by rw [smul_smul]; congr 1; ring
      exact (hxy (isCanon_eq_of_smul hy hx this).symm).elim
  have hker_ge2 : 2 ≤ Module.finrank K (LinearMap.ker f) := by
    have hsub : Submodule.span K (Set.range ![x, y]) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext j; fin_cases i <;> fin_cases j <;> simp [f, hxu, hxw, hyu, hyw]
    calc 2 = Fintype.card (Fin 2) := (Fintype.card_fin 2).symm
      _ = Module.finrank K (Submodule.span K (Set.range ![x, y])) := (finrank_span_eq_card hli_xy).symm
      _ ≤ Module.finrank K (LinearMap.ker f) := Submodule.finrank_mono hsub
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [Module.finrank_fin_fun] at hrn
  have hrg_le1 : Module.finrank K (LinearMap.range f) ≤ 1 := by omega
  -- So range f has dim ≤ 1, meaning the two rows (u_i^q) and (w_i^q) are linearly dependent
  let e0 : Fin 3 → K := ![1, 0, 0]
  let e1 : Fin 3 → K := ![0, 1, 0]
  let e2 : Fin 3 → K := ![0, 0, 1]
  have hrow_dep : ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i : Fin 3, a * (u i) ^ q + b * (w i) ^ q = 0 := by
    -- range f has finrank <= 1 inside K^2, so either range f = ⊥ or range f = span {z}
    by_cases hbot : LinearMap.range f = ⊥
    · refine ⟨1, 0, Or.inl one_ne_zero, fun i => ?_⟩
      have h0 : f (Pi.single i 1) = 0 := by
        have hmem : f (Pi.single i 1) ∈ LinearMap.range f := ⟨Pi.single i 1, rfl⟩
        rw [hbot] at hmem; exact (Submodule.mem_bot K).mp hmem
      have h00 := congrFun h0 0
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Pi.zero_apply,
        hermSigma, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h00
      simp [h00]
    · obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ LinearMap.range f, z ≠ 0 := by
        by_contra h; push_neg at h
        apply hbot; rw [eq_bot_iff]; intro z hz; exact (Submodule.mem_bot K).mpr (h z hz)
      have hspan_eq : Submodule.span K ({z} : Set (Fin 2 → K)) = LinearMap.range f := by
        have hle : Submodule.span K ({z} : Set (Fin 2 → K)) ≤ LinearMap.range f :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz_mem)
        have hdim1 : Module.finrank K (Submodule.span K ({z} : Set (Fin 2 → K))) = 1 :=
          finrank_span_singleton hz_ne
        have hdim_eq : Module.finrank K (Submodule.span K ({z} : Set (Fin 2 → K))) =
            Module.finrank K (LinearMap.range f) := by
          have := Submodule.finrank_mono hle
          omega
        exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq
      refine ⟨z 1, -(z 0), ?_, fun i => ?_⟩
      · by_contra h; push_neg at h
        apply hz_ne; funext j; fin_cases j
        · exact neg_eq_zero.mp h.2
        · exact h.1
      · have hmem : f (Pi.single i 1) ∈ Submodule.span K ({z} : Set (Fin 2 → K)) := by
          rw [hspan_eq]; exact ⟨Pi.single i 1, rfl⟩
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        have h0 := congrFun hc 0
        have h1 := congrFun hc 1
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.smul_apply, smul_eq_mul, hermSigma, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0 h1
        rw [← h0, ← h1]; ring
  obtain ⟨a, b, hab, hdep⟩ := hrow_dep
  -- Apply Frobenius (·)^q to a * u_i^q + b * w_i^q = 0 to get a^q * u_i + b^q * w_i = 0!
  have hdep_lin : ∀ i : Fin 3, a ^ q * u i + b ^ q * w i = 0 := by
    intro i
    have h := congrArg (fun z : K => z ^ q) (hdep i)
    rw [add_pow_char _ _ q, mul_pow, mul_pow, ← pow_mul, ← sq, gf2_pow_q2, ← pow_mul, ← sq, gf2_pow_q2,
      zero_pow (Fact.out : q.Prime).ne_zero] at h
    exact h
  rcases hab with ha | hb
  · have hu_eq : u = (-(b ^ q / a ^ q)) • w := by
      funext i
      have hi := hdep_lin i
      have haq : a ^ q ≠ 0 := pow_ne_zero q ha
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ haq
      calc a ^ q * u i = -(b ^ q * w i) := eq_neg_of_add_eq_zero_left hi
        _ = a ^ q * (-(b ^ q / a ^ q) * w i) := by field_simp [haq]
    exact huw (isCanon_eq_of_smul hu hw hu_eq)
  · have hw_eq : w = (-(a ^ q / b ^ q)) • u := by
      funext i
      have hi := hdep_lin i
      have hbq : b ^ q ≠ 0 := pow_ne_zero q hb
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ hbq
      calc b ^ q * w i = -(a ^ q * u i) := eq_neg_of_add_eq_zero_right hi
        _ = b ^ q * (-(a ^ q / b ^ q) * u i) := by field_simp [hbq]
    exact huw (isCanon_eq_of_smul hw hu hw_eq).symm

-- No O'Nan configuration: 4 distinct secant lines with pairwise common isotropic points
-- must have 3 of them sharing a common isotropic point!
private lemma no_onan_config (q : ℕ) [Fact q.Prime]
    (u : Fin 4 → Fin 3 → GaloisField q 2)
    (hu_c : ∀ i, isCanon (u i)) (hu_inj : Function.Injective u)
    (p : Fin 4 → Fin 4 → Fin 3 → GaloisField q 2)
    (hp_c : ∀ i j, i ≠ j → isCanon (p i j))
    (hp_iso : ∀ i j, i ≠ j → hermSigma q (p i j) (p i j) = 0)
    (hp_inc1 : ∀ i j, i ≠ j → hermSigma q (p i j) (u i) = 0)
    (hp_inc2 : ∀ i j, i ≠ j → hermSigma q (p i j) (u j) = 0) :
    ∃ (i j k : Fin 4), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∃ x : Fin 3 → GaloisField q 2, isCanon x ∧ hermSigma q x x = 0 ∧
        hermSigma q x (u i) = 0 ∧ hermSigma q x (u j) = 0 ∧ hermSigma q x (u k) = 0 := by
  by_contra hno3
  push_neg at hno3
  let K := GaloisField q 2
  letI : Fintype K := Fintype.ofFinite (GaloisField q 2)
  -- Extract the 6 intersection points
  let p01 := p 0 1; let p02 := p 0 2; let p12 := p 1 2
  let p03 := p 0 3; let p13 := p 1 3; let p23 := p 2 3
  -- Helper: p i j cannot lie on u k for distinct i, j, k
  have hnot_on : ∀ (i j k : Fin 4), i ≠ j → i ≠ k → j ≠ k →
      hermSigma q (p i j) (u k) ≠ 0 := fun i j k hij hik hjk hk =>
    hno3 i j k hij hik hjk (p i j) (hp_c i j hij) (hp_iso i j hij)
      (hp_inc1 i j hij) (hp_inc2 i j hij) hk
  -- First show p01, p02, p12 are linearly independent
  have hli : LinearIndependent K ![p01, p02, p12] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • p01 + g 1 • p02 + g 2 • p12 = 0 := by simpa [Fin.sum_univ_three] using hg
    have hg2 : g 2 = 0 := by
      have h := congrArg (fun v => hermSigma q v (u 0)) hsum
      dsimp only [p01, p02, p12] at h
      rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
        hermSigma_smul_left, hp_inc1 0 1 (by decide), hp_inc1 0 2 (by decide), mul_zero, mul_zero,
        add_zero, zero_add] at h
      have h0 : hermSigma q 0 (u 0) = 0 := by simp [hermSigma]
      rw [h0] at h
      exact (mul_eq_zero.mp h).resolve_right (hnot_on 1 2 0 (by decide) (by decide) (by decide))
    have hg1 : g 1 = 0 := by
      have h := congrArg (fun v => hermSigma q v (u 1)) hsum
      dsimp only [p01, p02, p12] at h
      rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
        hermSigma_smul_left, hp_inc2 0 1 (by decide), hp_inc1 1 2 (by decide), mul_zero, mul_zero,
        zero_add, add_zero] at h
      have h0 : hermSigma q 0 (u 1) = 0 := by simp [hermSigma]
      rw [h0] at h
      exact (mul_eq_zero.mp h).resolve_right (hnot_on 0 2 1 (by decide) (by decide) (by decide))
    have hg0 : g 0 = 0 := by
      rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (isCanon_ne_zero (hp_c 0 1 (by decide)))
    intro i; fin_cases i <;> assumption
  -- Express any vector in K^3 in basis ![p01, p02, p12]
  have hbasis : ∀ v : Fin 3 → K, ∃ α β γ : K, v = α • p01 + β • p02 + γ • p12 := by
    intro v
    have htop : Submodule.span K (Set.range ![p01, p02, p12]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
    have hmem : v ∈ Submodule.span K (Set.range ![p01, p02, p12]) := htop.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨g, hg⟩ := hmem
    exact ⟨g 0, g 1, g 2, by simpa [Fin.sum_univ_three] using hg.symm⟩
  -- p03 lies in u0^⊥ = span(p01, p02)
  obtain ⟨α1, β1, γ1, hp03⟩ := hbasis p03
  have hγ1 : γ1 = 0 := by
    have h := congrArg (fun v => hermSigma q v (u 0)) hp03
    dsimp only [p01, p02, p12, p03] at h
    rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
      hermSigma_smul_left, hp_inc1 0 3 (by decide), hp_inc1 0 1 (by decide),
      hp_inc1 0 2 (by decide), mul_zero, mul_zero, add_zero, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hnot_on 1 2 0 (by decide) (by decide) (by decide))
  rw [hγ1, zero_smul, add_zero] at hp03
  -- p13 lies in u1^⊥ = span(p01, p12)
  obtain ⟨α2, β2, γ2, hp13⟩ := hbasis p13
  have hβ2 : β2 = 0 := by
    have h := congrArg (fun v => hermSigma q v (u 1)) hp13
    dsimp only [p01, p02, p12, p13] at h
    rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
      hermSigma_smul_left, hp_inc1 1 3 (by decide), hp_inc2 0 1 (by decide),
      hp_inc1 1 2 (by decide), mul_zero, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hnot_on 0 2 1 (by decide) (by decide) (by decide))
  rw [hβ2, zero_smul, add_zero] at hp13
  -- p23 lies in u2^⊥ = span(p02, p12)
  obtain ⟨α3, β3, γ3, hp23⟩ := hbasis p23
  have hα3 : α3 = 0 := by
    have h := congrArg (fun v => hermSigma q v (u 2)) hp23
    dsimp only [p01, p02, p12, p23] at h
    rw [hermSigma_add_left, hermSigma_add_left, hermSigma_smul_left, hermSigma_smul_left,
      hermSigma_smul_left, hp_inc1 2 3 (by decide), hp_inc2 0 2 (by decide),
      hp_inc2 1 2 (by decide), mul_zero, mul_zero, add_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hnot_on 0 1 2 (by decide) (by decide) (by decide))
  rw [hα3, zero_smul, zero_add] at hp23
  -- All 6 coefficients α1, β1, α2, γ2, β3, γ3 are nonzero (else a point lies on a 3rd line!)
  have hα1 : α1 ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hp03
    have h := congrArg (fun v => hermSigma q v (u 2)) hp03
    rw [hermSigma_smul_left, hp_inc2 0 2 (by decide), mul_zero] at h
    exact hnot_on 0 3 2 (by decide) (by decide) (by decide) h
  have hβ1 : β1 ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hp03
    have h := congrArg (fun v => hermSigma q v (u 1)) hp03
    rw [hermSigma_smul_left, hp_inc2 0 1 (by decide), mul_zero] at h
    exact hnot_on 0 3 1 (by decide) (by decide) (by decide) h
  have hα2 : α2 ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hp13
    have h := congrArg (fun v => hermSigma q v (u 2)) hp13
    rw [hermSigma_smul_left, hp_inc2 1 2 (by decide), mul_zero] at h
    exact hnot_on 1 3 2 (by decide) (by decide) (by decide) h
  have hγ2 : γ2 ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hp13
    have h := congrArg (fun v => hermSigma q v (u 0)) hp13
    rw [hermSigma_smul_left, hp_inc1 0 1 (by decide), mul_zero] at h
    exact hnot_on 1 3 0 (by decide) (by decide) (by decide) h
  have hβ3 : β3 ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hp23
    have h := congrArg (fun v => hermSigma q v (u 1)) hp23
    rw [hermSigma_smul_left, hp_inc1 1 2 (by decide), mul_zero] at h
    exact hnot_on 2 3 1 (by decide) (by decide) (by decide) h
  have hγ3 : γ3 ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hp23
    have h := congrArg (fun v => hermSigma q v (u 0)) hp23
    rw [hermSigma_smul_left, hp_inc1 0 2 (by decide), mul_zero] at h
    exact hnot_on 2 3 0 (by decide) (by decide) (by decide) h
  -- p03, p13, p23 all lie in the 2-dim subspace u3^⊥, so they are linearly dependent!
  have hdep3 : ¬ LinearIndependent K ![p03, p13, p23] := by
    intro hli'
    let f3 : (Fin 3 → K) →ₗ[K] K :=
      { toFun := fun v => hermSigma q v (u 3)
        map_add' := fun v₁ v₂ => hermSigma_add_left v₁ v₂ (u 3)
        map_smul' := fun r v => hermSigma_smul_left r v (u 3) }
    have hker3 : LinearMap.ker f3 = ⊤ := by
      have htop : Submodule.span K (Set.range ![p03, p13, p23]) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli', Fintype.card_fin, Module.finrank_fin_fun]
      rw [eq_top_iff, ← htop]; intro v hv
      have hle : Submodule.span K (Set.range ![p03, p13, p23]) ≤ LinearMap.ker f3 := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        fin_cases i
        · exact hp_inc2 0 3 (by decide)
        · exact hp_inc2 1 3 (by decide)
        · exact hp_inc2 2 3 (by decide)
      exact hle hv
    have hu3_0 : u 3 = 0 := by
      funext i
      have h : f3 (Pi.single i 1) = 0 := by rw [← LinearMap.mem_ker, hker3]; trivial
      simp only [f3, LinearMap.coe_mk, AddHom.coe_mk, hermSigma, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact eq_zero_of_pow_eq_zero h
    exact isCanon_ne_zero (hu_c 3) hu3_0
  rw [Fintype.linearIndependent_iff] at hdep3
  push_neg at hdep3
  obtain ⟨c, hc_sum, idx, hidx⟩ := hdep3
  have hc012 : c 0 • p03 + c 1 • p13 + c 2 • p23 = 0 := by simpa [Fin.sum_univ_three] using hc_sum
  -- Substitute hp03, hp13, hp23 and compare coefficients of p01, p02, p12
  have hcomb : (c 0 * α1 + c 1 * α2) • p01 + (c 0 * β1 + c 2 * β3) • p02 +
      (c 1 * γ2 + c 2 * γ3) • p12 = 0 := by
    rw [hp03, hp13, hp23] at hc012
    simp only [smul_add, smul_smul] at hc012
    rw [add_smul, add_smul, add_smul]
    abel_nf at hc012 ⊢
    exact hc012
  have heq0 : c 0 * α1 + c 1 * α2 = 0 :=
    Fintype.linearIndependent_iff.mp hli ![c 0 * α1 + c 1 * α2, c 0 * β1 + c 2 * β3, c 1 * γ2 + c 2 * γ3]
      (by simpa [Fin.sum_univ_three] using hcomb) 0
  have heq1 : c 0 * β1 + c 2 * β3 = 0 :=
    Fintype.linearIndependent_iff.mp hli ![c 0 * α1 + c 1 * α2, c 0 * β1 + c 2 * β3, c 1 * γ2 + c 2 * γ3]
      (by simpa [Fin.sum_univ_three] using hcomb) 1
  have heq2 : c 1 * γ2 + c 2 * γ3 = 0 :=
    Fintype.linearIndependent_iff.mp hli ![c 0 * α1 + c 1 * α2, c 0 * β1 + c 2 * β3, c 1 * γ2 + c 2 * γ3]
      (by simpa [Fin.sum_univ_three] using hcomb) 2
  have hc0_ne : c 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at heq0 heq1
    have h1 : c 1 = 0 := (mul_eq_zero.mp heq0).resolve_right hα2
    have h2 : c 2 = 0 := (mul_eq_zero.mp heq1).resolve_right hβ3
    fin_cases idx <;> exact hidx (by assumption)
  have hc1_ne : c 1 ≠ 0 := by
    intro h1; rw [h1, zero_mul, add_zero] at heq0
    exact hc0_ne ((mul_eq_zero.mp heq0).resolve_right hα1)
  have hc2_ne : c 2 ≠ 0 := by
    intro h2; rw [h2, zero_mul, add_zero] at heq1
    exact hc0_ne ((mul_eq_zero.mp heq1).resolve_right hβ1)
  -- Rescale to apply prove_claim_3!
  let a' := (c 0 * α1) • p01
  let b' := (c 0 * β1) • p02
  let c' := (c 1 * γ2) • p12
  let A := -a'
  let B := a' + b'
  let C := c'
  have ha'_ne : c 0 * α1 ≠ 0 := mul_ne_zero hc0_ne hα1
  have hb'_ne : c 0 * β1 ≠ 0 := mul_ne_zero hc0_ne hβ1
  have hc'_ne : c 1 * γ2 ≠ 0 := mul_ne_zero hc1_ne hγ2
  have hli_ABC : LinearIndependent K ![A, B, C] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • A + g 1 • B + g 2 • C = 0 := by simpa [Fin.sum_univ_three] using hg
    have hrew : ((g 1 - g 0) * (c 0 * α1)) • p01 + (g 1 * (c 0 * β1)) • p02 +
        (g 2 * (c 1 * γ2)) • p12 = 0 := by
      dsimp [A, B, C, a', b', c'] at hsum
      simp only [smul_neg, smul_add, smul_smul, sub_mul, sub_smul] at hsum ⊢
      abel_nf at hsum ⊢
      exact hsum
    have h0 := Fintype.linearIndependent_iff.mp hli
      ![(g 1 - g 0) * (c 0 * α1), g 1 * (c 0 * β1), g 2 * (c 1 * γ2)]
      (by simpa [Fin.sum_univ_three] using hrew) 0
    have h1 := Fintype.linearIndependent_iff.mp hli
      ![(g 1 - g 0) * (c 0 * α1), g 1 * (c 0 * β1), g 2 * (c 1 * γ2)]
      (by simpa [Fin.sum_univ_three] using hrew) 1
    have h2 := Fintype.linearIndependent_iff.mp hli
      ![(g 1 - g 0) * (c 0 * α1), g 1 * (c 0 * β1), g 2 * (c 1 * γ2)]
      (by simpa [Fin.sum_univ_three] using hrew) 2
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right hb'_ne
    have hg2 : g 2 = 0 := (mul_eq_zero.mp h2).resolve_right hc'_ne
    have hg0 : g 0 = 0 := by
      have := (mul_eq_zero.mp h0).resolve_right ha'_ne
      rw [hg1, zero_sub, neg_eq_zero] at this; exact this
    intro i; fin_cases i <;> assumption
  have hAA : hermSigma q A A = 0 := by
    have : A = (-(c 0 * α1)) • p 0 1 := by simp [A, a', p01, neg_smul]
    rw [this, hermSigma_smul_left, hermSigma_smul_right, hp_iso 0 1 (by decide), mul_zero, mul_zero]
  have hBB : hermSigma q B B = 0 := by
    have : B = c 0 • p 0 3 := by dsimp [B, a', b']; rw [show p 0 3 = p03 from rfl, hp03, smul_add, smul_smul, smul_smul]
    rw [this, hermSigma_smul_left, hermSigma_smul_right, hp_iso 0 3 (by decide), mul_zero, mul_zero]
  have hCC : hermSigma q C C = 0 := by
    rw [show C = (c 1 * γ2) • p 1 2 from rfl, hermSigma_smul_left, hermSigma_smul_right,
      hp_iso 1 2 (by decide), mul_zero, mul_zero]
  have hAB : hermSigma q (A + B) (A + B) = 0 := by
    have : A + B = (c 0 * β1) • p 0 2 := by simp [A, B, a', b', p02]
    rw [this, hermSigma_smul_left, hermSigma_smul_right, hp_iso 0 2 (by decide), mul_zero, mul_zero]
  have hAC : hermSigma q (A + C) (A + C) = 0 := by
    have : A + C = c 1 • p 1 3 := by
      rw [show p 1 3 = p13 from rfl, hp13, smul_add, smul_smul, smul_smul]
      have hcoef : -(c 0 * α1) = c 1 * α2 := by linear_combination -heq0
      simp only [A, C, a', c', ← neg_smul, hcoef]
    rw [this, hermSigma_smul_left, hermSigma_smul_right, hp_iso 1 3 (by decide), mul_zero, mul_zero]
  have hABC : hermSigma q (A + B + C) (A + B + C) = 0 := by
    have : A + B + C = (-c 2) • p 2 3 := by
      rw [show p 2 3 = p23 from rfl, hp23, smul_add, smul_smul, smul_smul]
      have hcoef1 : c 0 * β1 = (-c 2) * β3 := by linear_combination heq1
      have hcoef2 : c 1 * γ2 = (-c 2) * γ3 := by linear_combination heq2
      simp only [A, B, C, a', b', c', neg_add_cancel_left, hcoef1, hcoef2]
    rw [this, hermSigma_smul_left, hermSigma_smul_right, hp_iso 2 3 (by decide), mul_zero, mul_zero]
  have hnorm_eq : ∀ v : Fin 3 → K, hermSigma q v v = 0 → hermSigma (q ^ 1) v v = 0 := fun v hv => by
    simpa [hermSigma, pow_one] using hv
  exact prove_claim_3 q K 1 A B C hli_ABC (hnorm_eq A hAA) (hnorm_eq B hBB) (hnorm_eq C hCC)
    (hnorm_eq (A + B) hAB) (hnorm_eq (A + C) hAC) (hnorm_eq (A + B + C) hABC)

-- ============================================================
-- Part 4: Random Bipartite Subgraph of H_q (Proof of claim_4 for odd prime q >= 2^40)
-- ============================================================

-- Expected number of bichromatic pairs in a clique of size d is C(d, 2) / 2
private lemma bichromatic_pairs_avg {α : Type*} [Fintype α] [DecidableEq α] :
    (∑ χ : α → Bool,
      (((Finset.univ.powersetCard 2).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, χ u ≠ χ v)).card : ℝ)) /
      (Fintype.card (α → Bool) : ℝ) =
      ((Nat.choose (Fintype.card α) 2 : ℕ) : ℝ) / 2 := by
  have hcard : Fintype.card (α → Bool) = 2 ^ Fintype.card α := by simp
  have hcard_pos : (0 : ℝ) < (Fintype.card (α → Bool) : ℝ) := by
    rw [hcard]; positivity
  rw [div_eq_iff hcard_pos.ne']
  -- Swap sum over χ and sum over 2-element subsets e
  have hswap : ∑ χ : α → Bool,
      (((Finset.univ.powersetCard 2).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, χ u ≠ χ v)).card : ℝ) =
      ∑ e ∈ Finset.univ.powersetCard 2,
        ((Finset.univ.filter (fun χ : α → Bool => ∃ u ∈ e, ∃ v ∈ e, χ u ≠ χ v)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [hswap]
  have hpair : ∀ e ∈ (Finset.univ : Finset α).powersetCard 2,
      ((Finset.univ.filter (fun χ : α → Bool => ∃ u ∈ e, ∃ v ∈ e, χ u ≠ χ v)).card : ℝ) =
        (Fintype.card (α → Bool) : ℝ) / 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    have hpred : ∀ χ : α → Bool, (∃ a ∈ ({u, v} : Finset α), ∃ b ∈ ({u, v} : Finset α), χ a ≠ χ b) ↔
        χ u ≠ χ v := by
      intro χ; constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hab rfl).elim
      · intro h; exact ⟨u, Finset.mem_insert_self _ _, v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩
    simp_rw [hpred]
    -- Involution flipping χ u swaps {χ | χ u ≠ χ v} and {χ | χ u = χ v}
    let flip : (α → Bool) → (α → Bool) := fun χ a => if a = u then !χ u else χ a
    have hbij : (Finset.univ.filter (fun χ : α → Bool => χ u ≠ χ v)).card =
        (Finset.univ.filter (fun χ : α → Bool => ¬ χ u ≠ χ v)).card := by
      refine Finset.card_bij (fun χ _ => flip χ) ?_ ?_ ?_
      · intro χ hχ
        have hne := (Finset.mem_filter.mp hχ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, flip, ↓reduceIte,
          if_neg huv.symm]
        cases h1 : χ u <;> cases h2 : χ v <;> simp_all
      · intro χ₁ _ χ₂ _ hEq
        funext a
        by_cases ha : a = u
        · rw [ha]; have := congrFun hEq u; simp [flip] at this; exact this
        · have := congrFun hEq a; simp [flip, ha] at this; exact this
      · intro χ hχ
        have heq := not_not.mp (Finset.mem_filter.mp hχ).2
        refine ⟨flip χ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, flip, ↓reduceIte, if_neg huv.symm]
          cases h1 : χ u <;> cases h2 : χ v <;> simp_all
        · funext a; by_cases ha : a = u <;> simp [flip, ha]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (α → Bool)))
      (fun χ => χ u ≠ χ v)
    rw [← hbij, Finset.card_univ] at htot
    have hnat : (Finset.univ.filter (fun χ : α → Bool => χ u ≠ χ v)).card * 2 =
        Fintype.card (α → Bool) := by omega
    have hreal : ((Finset.univ.filter (fun χ : α → Bool => χ u ≠ χ v)).card : ℝ) * 2 =
        (Fintype.card (α → Bool) : ℝ) := by exact_mod_cast hnat
    linarith
  rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul]
  ring

-- Helper: log q bound for q >= 2^40
private lemma log_q_lt_q_div (q : ℕ) (hq : 2 ^ 40 ≤ q) :
    (2 : ℝ) ^ 25 * (q : ℝ) ^ 2 * Real.log (q : ℝ) < (q : ℝ) ^ 3 / 16 := by
  have hq_r : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  -- Use log q = 8 * log (q^(1/8)) <= 8 * q^(1/8)
  have hlog : Real.log (q : ℝ) ≤ 8 * (q : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : Real.log ((q : ℝ) ^ (1 / 8 : ℝ)) ≤ (q : ℝ) ^ (1 / 8 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq_pos _)
    rw [Real.log_rpow hq_pos] at h1
    linarith
  -- Show 2^32 < q^(7/8) since q >= 2^40 => q^(7/8) >= 2^35 > 2^32
  have hpow78 : (2 : ℝ) ^ 35 ≤ (q : ℝ) ^ (7 / 8 : ℝ) := by
    calc (2 : ℝ) ^ 35 = ((2 : ℝ) ^ (40 : ℝ)) ^ (7 / 8 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
      _ = ((2 : ℝ) ^ 40) ^ (7 / 8 : ℝ) := by norm_cast
      _ ≤ (q : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hq_r (by norm_num)
  have hsplit : (q : ℝ) ^ (1 / 8 : ℝ) * (q : ℝ) ^ (7 / 8 : ℝ) = (q : ℝ) := by
    rw [← Real.rpow_add hq_pos]; norm_num
  have hq18_pos : (0 : ℝ) < (q : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hq_pos _
  have hmul : (2 : ℝ) ^ 32 * (q : ℝ) ^ (1 / 8 : ℝ) < (q : ℝ) := by
    have hlt : (2 : ℝ) ^ 32 < (q : ℝ) ^ (7 / 8 : ℝ) := lt_of_lt_of_le (by norm_num) hpow78
    calc (2 : ℝ) ^ 32 * (q : ℝ) ^ (1 / 8 : ℝ)
        < (q : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 8 : ℝ) := mul_lt_mul_of_pos_right hlt hq18_pos
      _ = (q : ℝ) := by rw [mul_comm, hsplit]
  have h1 : (2 : ℝ) ^ 25 * Real.log (q : ℝ) < (q : ℝ) / 16 := by nlinarith
  nlinarith [sq_pos_of_pos hq_pos]

private def GofInc {n P : ℕ} (Inc : Fin n → Fin P → Prop) (χ : Fin P → Fin n → Bool) :
    SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ x : Fin P, Inc u x ∧ Inc v x ∧ χ x u ≠ χ x v
  symm := ⟨fun _ _ ⟨hne, x, h1, h2, hc⟩ => ⟨hne.symm, x, h2, h1, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma ecount_ge_of_powersetCard_ge {n m : ℕ} (G : SimpleGraph (Fin n))
    (den : ℝ) (hden_pos : 0 < den) (hm2 : 2 ≤ m)
    (hgood : ∀ t ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      (m : ℝ) ^ 2 / den ≤ (ecount G t : ℝ)) :
    ∀ s : Finset (Fin n), m ≤ s.card → (s.card : ℝ) ^ 2 / den ≤ (ecount G s : ℝ) := by
  intro s hs_ge
  have havg : ((s.card - 2).choose (m - 2) : ℝ) * (ecount (G) s : ℝ) =
      ∑ t ∈ s.powersetCard m, (ecount (G) t : ℝ) := by
    have hnat : (s.card - 2).choose (m - 2) * ecount (G) s =
        ∑ t ∈ s.powersetCard m, ecount (G) t := by
      have he_eq : ∀ u : Finset (Fin n), ecount (G) u =
          ((u ×ˢ u).filter (fun p => p.1 < p.2 ∧ (G).Adj p.1 p.2)).card := by
        intro u; unfold ecount
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p _; simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨p.2.2.1, p.2.2.2.1⟩, p.2.1, p.2.2.2.2⟩
        · intro p₁ _ p₂ _ h; exact Subtype.ext h
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨⟨p, hp.2.1, hp.1.1, hp.1.2, hp.2.2⟩, Finset.mem_univ _, rfl⟩
      simp_rw [he_eq]
      let Es := (s ×ˢ s).filter (fun p => p.1 < p.2 ∧ (G).Adj p.1 p.2)
      have hswap : ∑ t ∈ s.powersetCard m,
          ((t ×ˢ t).filter (fun p => p.1 < p.2 ∧ (G).Adj p.1 p.2)).card =
          ∑ p ∈ Es, ((s.powersetCard m).filter (fun t => p.1 ∈ t ∧ p.2 ∈ t)).card := by
        have h1 : ∀ t ∈ s.powersetCard m,
            ((t ×ˢ t).filter (fun p => p.1 < p.2 ∧ (G).Adj p.1 p.2)).card =
            (Es.filter (fun p => p.1 ∈ t ∧ p.2 ∈ t)).card := by
          intro t ht
          have hts : t ⊆ s := (Finset.mem_powersetCard.mp ht).1
          congr 1; ext p
          simp only [Es, Finset.mem_filter, Finset.mem_product]
          tauto
        rw [Finset.sum_congr rfl h1]
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hcnt : ∀ p ∈ Es, ((s.powersetCard m).filter (fun t => p.1 ∈ t ∧ p.2 ∈ t)).card =
          (s.card - 2).choose (m - 2) := by
        intro p hp
        have hp1 : p.1 ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        have hp2 : p.2 ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1.ne
        let s' := (s.erase p.1).erase p.2
        have hs'_card : s'.card = s.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hp2⟩),
            Finset.card_erase_of_mem hp1]; omega
        rw [← hs'_card, ← Finset.card_powersetCard (m - 2) s']
        refine Finset.card_bij (fun t _ => (t.erase p.1).erase p.2) ?_ ?_ ?_
        · intro t ht
          obtain ⟨htp, h1, h2⟩ := Finset.mem_filter.mp ht
          obtain ⟨hts, htm⟩ := Finset.mem_powersetCard.mp htp
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro u hu
            simp only [s', Finset.mem_erase] at hu ⊢
            exact ⟨hu.1, hu.2.1, hts hu.2.2⟩
          · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, h2⟩),
              Finset.card_erase_of_mem h1, htm]; omega
        · intro t₁ h1 t₂ h2 hEq
          obtain ⟨_, h11, h12⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, h21, h22⟩ := Finset.mem_filter.mp h2
          ext u
          by_cases hu1 : u = p.1
          · subst hu1; simp [h11, h21]
          · by_cases hu2 : u = p.2
            · subst hu2; simp [h12, h22]
            · have := congrArg (fun S => u ∈ S) hEq
              simpa [Finset.mem_erase, hu1, hu2] using this
        · intro u hu
          obtain ⟨hus', huc⟩ := Finset.mem_powersetCard.mp hu
          have hu1 : p.1 ∉ u := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hus' h)).2).1 rfl
          have hu2 : p.2 ∉ u := fun h => (Finset.mem_erase.mp (hus' h)).1 rfl
          refine ⟨insert p.1 (insert p.2 u), ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            · intro v hv
              simp only [Finset.mem_insert] at hv
              rcases hv with rfl | rfl | hv
              · exact hp1
              · exact hp2
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hus' hv)).2).2
            · rw [Finset.card_insert_of_notMem (by simp [hne, hu1]),
                Finset.card_insert_of_notMem hu2, huc]
              
              omega
          · ext v
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨h2, h1, rfl | rfl | hv⟩
              · exact (h1 rfl).elim
              · exact (h2 rfl).elim
              · exact hv
            · intro hv
              exact ⟨fun h => hu2 (h ▸ hv), fun h => hu1 (h ▸ hv), Or.inr (Or.inr hv)⟩
      rw [Finset.sum_congr rfl hcnt, Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hsum_ge : ((s.card.choose m : ℕ) : ℝ) * ((m : ℝ) ^ 2 / den) ≤
      ∑ t ∈ s.powersetCard m, (ecount (G) t : ℝ) := by
    calc ((s.card.choose m : ℕ) : ℝ) * ((m : ℝ) ^ 2 / den)
        = ∑ _t ∈ s.powersetCard m, ((m : ℝ) ^ 2 / den) := by
          simp [Finset.card_powersetCard]
      _ ≤ ∑ t ∈ s.powersetCard m, (ecount (G) t : ℝ) :=
          Finset.sum_le_sum (fun t ht => hgood t (Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp ht).2⟩))
  
  have hratio : ((s.card - 2).choose (m - 2) : ℝ) * ((s.card : ℝ) ^ 2 / den) ≤
      ((s.card.choose m : ℕ) : ℝ) * ((m : ℝ) ^ 2 / den) := by
    have hch_id : s.card * (s.card - 1) * (s.card - 2).choose (m - 2) =
        m * (m - 1) * s.card.choose m := by
      -- Wait: s * C(s-1, m-1) = m * C(s, m) and (s-1) * C(s-2, m-2) = (m-1) * C(s-1, m-1)
      have ha : s.card * (s.card - 1).choose (m - 1) = m * s.card.choose m := by
        have := Nat.add_one_mul_choose_eq (s.card - 1) (m - 1)
        rw [show s.card - 1 + 1 = s.card by omega, show m - 1 + 1 = m by omega] at this
        linarith
      have hb : (s.card - 1) * (s.card - 2).choose (m - 2) = (m - 1) * (s.card - 1).choose (m - 1) := by
        have := Nat.add_one_mul_choose_eq (s.card - 2) (m - 2)
        rw [show s.card - 2 + 1 = s.card - 1 by omega, show m - 2 + 1 = m - 1 by omega] at this
        linarith
      calc s.card * (s.card - 1) * (s.card - 2).choose (m - 2)
          = s.card * ((s.card - 1) * (s.card - 2).choose (m - 2)) := by ring
        _ = s.card * ((m - 1) * (s.card - 1).choose (m - 1)) := by rw [hb]
        _ = (m - 1) * (s.card * (s.card - 1).choose (m - 1)) := by ring
        _ = (m - 1) * (m * s.card.choose m) := by rw [ha]
        _ = m * (m - 1) * s.card.choose m := by ring
    have hch_r : (s.card : ℝ) * ((s.card : ℝ) - 1) * ((s.card - 2).choose (m - 2) : ℝ) =
        (m : ℝ) * ((m : ℝ) - 1) * ((s.card.choose m : ℕ) : ℝ) := by
      have h1 : ((s.card * (s.card - 1) * (s.card - 2).choose (m - 2) : ℕ) : ℝ) =
          ((m * (m - 1) * s.card.choose m : ℕ) : ℝ) := by exact_mod_cast hch_id
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ s.card), Nat.cast_sub (by omega : 1 ≤ m)] at h1
      simpa using h1
    have hcmp : ((s.card - 2).choose (m - 2) : ℝ) * (s.card : ℝ) ^ 2 ≤
        ((s.card.choose m : ℕ) : ℝ) * (m : ℝ) ^ 2 := by
      have hs_ge_r : (m : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs_ge
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hs_pos : (0 : ℝ) < (s.card : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hsub_le : (m : ℝ) * ((s.card : ℝ) - 1) ≥ (s.card : ℝ) * ((m : ℝ) - 1) := by nlinarith
      have hnn : (0 : ℝ) ≤ ((s.card - 2).choose (m - 2) : ℝ) := Nat.cast_nonneg _
      have hmul1 : ((s.card - 2).choose (m - 2) : ℝ) * (s.card : ℝ) ^ 2 * ((m : ℝ) - 1) ≤
          ((s.card - 2).choose (m - 2) : ℝ) * (s.card : ℝ) * (m : ℝ) * ((s.card : ℝ) - 1) := by
        nlinarith [mul_nonneg hnn hs_pos.le]
      have heq1 : ((s.card - 2).choose (m - 2) : ℝ) * (s.card : ℝ) * (m : ℝ) * ((s.card : ℝ) - 1) =
          (m : ℝ) * ((s.card : ℝ) * ((s.card : ℝ) - 1) * ((s.card - 2).choose (m - 2) : ℝ)) := by ring
      rw [heq1, hch_r] at hmul1
      nlinarith
    
    rw [mul_div_assoc', mul_div_assoc']
    exact div_le_div_of_nonneg_right hcmp hden_pos.le
  have hpos_ch : (0 : ℝ) < ((s.card - 2).choose (m - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  exact le_of_mul_le_mul_left (hratio.trans (hsum_ge.trans_eq havg.symm)) hpos_ch


private lemma block_partition_hoeffding {q n : ℕ} (hq40 : 2 ^ 40 ≤ q)
    (Inc : Fin n → Fin (q ^ 3 + 1) → Prop)
    (hdeg_v : ∀ v : Fin n, (Finset.univ.filter (fun x : Fin (q ^ 3 + 1) => Inc v x)).card = q + 1)
    (hcommon_uniq : ∀ u v : Fin n, u ≠ v → ∀ x y : Fin (q ^ 3 + 1),
      Inc u x → Inc v x → Inc u y → Inc v y → x = y)
    (s : Finset (Fin n)) (hscard : s.card = 2 ^ 24 * q ^ 2) :
    ((Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
      (ecount (GofInc Inc χ) s : ℝ) < ((2 ^ 24 * q ^ 2 : ℕ) : ℝ) ^ 2 / (256 * (q : ℝ)))).card : ℝ) ≤
      (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16)) := by
  let m : ℕ := 2 ^ 24 * q ^ 2
  let Bsz : ℕ := 2 ^ 22
  -- Partition each S_x = s.filter (Inc · x) into blocks of size <= Bsz
  let Sx : Fin (q ^ 3 + 1) → Finset (Fin n) := fun x => s.filter (fun v => Inc v x)
  let blocksOf : Fin (q ^ 3 + 1) → Finset (Finset (Fin n)) := fun x =>
    if (Sx x).card ≤ Bsz then
      if (Sx x).card ≥ 2 then {Sx x} else ∅
    else
      (Finset.range ((Sx x).card / Bsz)).image (fun j =>
        (((Sx x).toList.drop (j * Bsz)).take Bsz).toFinset)
  -- Every block in blocksOf x is a subset of Sx x, has card <= Bsz, and distinct blocks are disjoint
  have hblk_sub : ∀ x : Fin (q ^ 3 + 1), ∀ B ∈ blocksOf x, B ⊆ Sx x := by
    intro x B hB
    dsimp only [blocksOf] at hB
    split_ifs at hB with hle hge
    · rw [Finset.mem_singleton.mp hB]
    · simp at hB
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      intro v hv
      rw [List.mem_toFinset] at hv
      exact Finset.mem_toList.mp (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  have hblk_card_le : ∀ x : Fin (q ^ 3 + 1), ∀ B ∈ blocksOf x, B.card ≤ Bsz := by
    intro x B hB
    dsimp only [blocksOf] at hB
    split_ifs at hB with hle hge
    · rw [Finset.mem_singleton.mp hB]; exact hle
    · simp at hB
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      exact (List.toFinset_card_le _).trans (List.length_take_le Bsz _)
  have hblk_disj : ∀ x : Fin (q ^ 3 + 1), ∀ B₁ ∈ blocksOf x, ∀ B₂ ∈ blocksOf x, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro x B₁ hB₁ B₂ hB₂ hne
    dsimp only [blocksOf] at hB₁ hB₂
    split_ifs at hB₁ hB₂ with hle hge
    · rw [Finset.mem_singleton.mp hB₁, Finset.mem_singleton.mp hB₂] at hne; exact (hne rfl).elim
    · simp at hB₁
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hB₁
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hB₂
      have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rw [List.mem_toFinset] at hv1 hv2
      let L := (Sx x).toList
      have hnodup : L.Nodup := Finset.nodup_toList (Sx x)
      obtain ⟨k₁, hk₁, he1⟩ := List.mem_iff_getElem.mp hv1
      obtain ⟨k₂, hk₂, he2⟩ := List.mem_iff_getElem.mp hv2
      have hk1_lt : k₁ < Bsz := lt_of_lt_of_le hk₁ (List.length_take_le Bsz _)
      have hk2_lt : k₂ < Bsz := lt_of_lt_of_le hk₂ (List.length_take_le Bsz _)
      have hL : L.length = (Sx x).card := Finset.length_toList _
      have hidx1 : j₁ * Bsz + k₁ < L.length := by
        have h1 : j₁ + 1 ≤ (Sx x).card / Bsz := Finset.mem_range.mp hj₁
        have h2 : (j₁ + 1) * Bsz ≤ (Sx x).card :=
          (Nat.mul_le_mul_right Bsz h1).trans (Nat.div_mul_le_self _ _)
        have h3 : j₁ * Bsz + k₁ < (j₁ + 1) * Bsz := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk1_lt _
        rw [hL]; exact lt_of_lt_of_le h3 h2
      have hidx2 : j₂ * Bsz + k₂ < L.length := by
        have h1 : j₂ + 1 ≤ (Sx x).card / Bsz := Finset.mem_range.mp hj₂
        have h2 : (j₂ + 1) * Bsz ≤ (Sx x).card :=
          (Nat.mul_le_mul_right Bsz h1).trans (Nat.div_mul_le_self _ _)
        have h3 : j₂ * Bsz + k₂ < (j₂ + 1) * Bsz := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk2_lt _
        rw [hL]; exact lt_of_lt_of_le h3 h2
      have hget1 : L[j₁ * Bsz + k₁]'hidx1 = v := by simpa [L, List.getElem_take, List.getElem_drop] using he1
      have hget2 : L[j₂ * Bsz + k₂]'hidx2 = v := by simpa [L, List.getElem_take, List.getElem_drop] using he2
      have heq_idx := (List.Nodup.getElem_inj_iff hnodup).mp (hget1.trans hget2.symm)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · have hle1 : (j₁ + 1) * Bsz ≤ j₂ * Bsz := Nat.mul_le_mul_right Bsz hlt
        have hlt1 : j₁ * Bsz + k₁ < (j₁ + 1) * Bsz := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk1_lt _
        have hlt2 : j₁ * Bsz + k₁ < j₂ * Bsz + k₂ :=
          lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle1) (Nat.le_add_right _ _)
        exact absurd heq_idx (ne_of_lt hlt2)
      · have hle2 : (j₂ + 1) * Bsz ≤ j₁ * Bsz := Nat.mul_le_mul_right Bsz hgt
        have hlt2 : j₂ * Bsz + k₂ < (j₂ + 1) * Bsz := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk2_lt _
        have hlt1 : j₂ * Bsz + k₂ < j₁ * Bsz + k₁ :=
          lt_of_lt_of_le (lt_of_lt_of_le hlt2 hle2) (Nat.le_add_right _ _)
        exact absurd heq_idx (ne_of_gt hlt1)
  -- Collect all blocks as a Finset of pairs (x, B)
  let AllBlocks : Finset (Fin (q ^ 3 + 1) × Finset (Fin n)) :=
    Finset.univ.biUnion (fun x => (blocksOf x).image (fun B => (x, B)))
  -- Lower bound on E_block = ∑ b ∈ AllBlocks, C(b.2.card, 2)
  have hE_block_ge : (2 : ℝ) ^ 42 * (q : ℝ) ^ 3 ≤
      ∑ b ∈ AllBlocks, ((b.2.card.choose 2 : ℕ) : ℝ) := by
    -- First rewrite sum over AllBlocks as double sum over x ∈ Fin (q ^ 3 + 1), B ∈ blocksOf x
    have hsum_split : ∑ b ∈ AllBlocks, ((b.2.card.choose 2 : ℕ) : ℝ) =
        ∑ x : Fin (q ^ 3 + 1), ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) := by
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_image (fun B₁ _ B₂ _ h => congrArg Prod.snd h)]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne (congrArg Prod.fst h2').symm
    rw [hsum_split]
    -- Total incidences ∑ x, (Sx x).card = (q + 1) * m
    have hsum_d : ∑ x : Fin (q ^ 3 + 1), (Sx x).card = (q + 1) * m := by
      have h1 : ∑ x : Fin (q ^ 3 + 1), (Sx x).card = ∑ v ∈ s, (Finset.univ.filter (fun x : Fin (q ^ 3 + 1) => Inc v x)).card := by
        simp only [Sx, Finset.card_filter]
        rw [Finset.sum_comm]
      rw [h1, Finset.sum_congr rfl (fun v _ => hdeg_v v), Finset.sum_const, hscard, smul_eq_mul, mul_comm]
    let Psmall := Finset.univ.filter (fun x : Fin (q ^ 3 + 1) => (Sx x).card ≤ Bsz)
    let Pbig := Finset.univ.filter (fun x : Fin (q ^ 3 + 1) => ¬ (Sx x).card ≤ Bsz)
    have hW_sum : (∑ x ∈ Psmall, ((Sx x).card : ℝ)) + (∑ x ∈ Pbig, ((Sx x).card : ℝ)) =
        ((q + 1 : ℕ) : ℝ) * (m : ℝ) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (q ^ 3 + 1)))
        (fun x => (Sx x).card ≤ Bsz) (fun x => (Sx x).card)
      rw [hsum_d] at h
      exact_mod_cast h
    -- Lower bound on each x ∈ Pbig
    have hbig_term : ∀ x ∈ Pbig, ((Bsz - 1 : ℝ) / 4) * ((Sx x).card : ℝ) ≤
        ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) := by
      intro x hx
      have hgt : Bsz < (Sx x).card := lt_of_not_ge (Finset.mem_filter.mp hx).2
      have hnotle : ¬ (Sx x).card ≤ Bsz := not_le.mpr hgt
      simp only [blocksOf, if_neg hnotle]
      let L := (Sx x).toList
      have hL_len : L.length = (Sx x).card := Finset.length_toList _
      have hnodup : L.Nodup := Finset.nodup_toList _
      have hblk_card : ∀ j ∈ Finset.range ((Sx x).card / Bsz),
          (((L.drop (j * Bsz)).take Bsz).toFinset).card = Bsz := by
        intro j hj
        have hjlt : j < (Sx x).card / Bsz := Finset.mem_range.mp hj
        have hsub_nd : ((L.drop (j * Bsz)).take Bsz).Nodup := hnodup.drop.take
        rw [List.toFinset_card_of_nodup hsub_nd, List.length_take, List.length_drop, hL_len]
        have h1 : (j + 1) * Bsz ≤ ((Sx x).card / Bsz) * Bsz := Nat.mul_le_mul_right Bsz hjlt
        have h2 : ((Sx x).card / Bsz) * Bsz ≤ (Sx x).card := Nat.div_mul_le_self _ _
        have h3 : Bsz ≤ (Sx x).card - j * Bsz := by rw [add_mul, one_mul] at h1; omega
        exact Nat.min_eq_left h3
      have hinj : Set.InjOn (fun j => ((L.drop (j * Bsz)).take Bsz).toFinset)
          (Finset.range ((Sx x).card / Bsz)) := by
        intro j₁ hj₁ j₂ hj₂ heq
        by_contra hjne
        have hdisj : Disjoint (((L.drop (j₁ * Bsz)).take Bsz).toFinset)
            (((L.drop (j₂ * Bsz)).take Bsz).toFinset) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rw [List.mem_toFinset] at hv1 hv2
          obtain ⟨k₁, hk₁, he1⟩ := List.mem_iff_getElem.mp hv1
          obtain ⟨k₂, hk₂, he2⟩ := List.mem_iff_getElem.mp hv2
          have hk1_lt : k₁ < Bsz := lt_of_lt_of_le hk₁ (List.length_take_le Bsz _)
          have hk2_lt : k₂ < Bsz := lt_of_lt_of_le hk₂ (List.length_take_le Bsz _)
          have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂
          have h1' : (j₁ + 1) * Bsz ≤ (Sx x).card :=
            (Nat.mul_le_mul_right Bsz h1).trans (Nat.div_mul_le_self _ _)
          have h2' : (j₂ + 1) * Bsz ≤ (Sx x).card :=
            (Nat.mul_le_mul_right Bsz h2).trans (Nat.div_mul_le_self _ _)
          have hlt1' : j₁ * Bsz + k₁ < L.length := by
            rw [hL_len]
            exact lt_of_lt_of_le (by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk1_lt _) h1'
          have hlt2' : j₂ * Bsz + k₂ < L.length := by
            rw [hL_len]
            exact lt_of_lt_of_le (by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk2_lt _) h2'
          have hg1 : L[j₁ * Bsz + k₁]'hlt1' = v := by
            simpa [L, List.getElem_take, List.getElem_drop] using he1
          have hg2 : L[j₂ * Bsz + k₂]'hlt2' = v := by
            simpa [L, List.getElem_take, List.getElem_drop] using he2
          have heqi := (List.Nodup.getElem_inj_iff hnodup).mp (hg1.trans hg2.symm)
          rcases lt_or_gt_of_ne hjne with hlt | hgt'
          · have hle1 : (j₁ + 1) * Bsz ≤ j₂ * Bsz := Nat.mul_le_mul_right Bsz hlt
            have hlt1 : j₁ * Bsz + k₁ < (j₁ + 1) * Bsz := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk1_lt _
            exact absurd heqi (ne_of_lt (lt_of_lt_of_le (lt_of_lt_of_le hlt1 hle1) (Nat.le_add_right _ _)))
          · have hle2 : (j₂ + 1) * Bsz ≤ j₁ * Bsz := Nat.mul_le_mul_right Bsz hgt'
            have hlt2 : j₂ * Bsz + k₂ < (j₂ + 1) * Bsz := by rw [add_mul, one_mul]; exact Nat.add_lt_add_left hk2_lt _
            exact absurd heqi (ne_of_gt (lt_of_lt_of_le (lt_of_lt_of_le hlt2 hle2) (Nat.le_add_right _ _)))
        have hc := hblk_card j₁ hj₁
        dsimp only at heq
        rw [heq] at hdisj
        have h0 : ((L.drop (j₂ * Bsz)).take Bsz).toFinset = ∅ := disjoint_self.mp hdisj
        rw [heq, h0, Finset.card_empty] at hc
        dsimp [Bsz] at hc; omega
      rw [Finset.sum_image hinj]
      rw [Finset.sum_congr rfl (fun j hj => by rw [hblk_card j hj])]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hdiv_ge : ((Sx x).card : ℝ) ≤ 2 * (((Sx x).card / Bsz : ℕ) : ℝ) * (Bsz : ℝ) := by
        have hq1 : 1 ≤ (Sx x).card / Bsz := Nat.div_pos hgt.le (by dsimp [Bsz]; norm_num)
        have hrem : (Sx x).card < ((Sx x).card / Bsz + 1) * Bsz := by
          have := Nat.lt_div_mul_add (a := (Sx x).card) (b := Bsz) (by dsimp [Bsz]; norm_num)
          linarith
        have hnat : (Sx x).card ≤ 2 * ((Sx x).card / Bsz) * Bsz := by nlinarith only [hq1, hrem]
        exact_mod_cast hnat
      have hch : ((Bsz.choose 2 : ℕ) : ℝ) = (Bsz : ℝ) * ((Bsz : ℝ) - 1) / 2 := by
        have hnat : 2 * Bsz.choose 2 = Bsz * (Bsz - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
        have hr : (2 : ℝ) * ((Bsz.choose 2 : ℕ) : ℝ) = (Bsz : ℝ) * ((Bsz : ℝ) - 1) := by
          have h1 : ((2 * Bsz.choose 2 : ℕ) : ℝ) = ((Bsz * (Bsz - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by dsimp [Bsz]; norm_num),
            Nat.cast_one] at h1
          exact h1
        exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (by rw [mul_comm, hr])
      rw [hch]
      nlinarith only [hdiv_ge, show (0 : ℝ) ≤ (Bsz : ℝ) - 1 by dsimp [Bsz]; norm_num]
    -- Lower bound on each x ∈ Psmall
    have hsmall_term : ∀ x ∈ Psmall,
        (((Sx x).card : ℝ) ^ 2 - ((Sx x).card : ℝ)) / 2 ≤
        ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) := by
      intro x hx
      have hle : (Sx x).card ≤ Bsz := (Finset.mem_filter.mp hx).2
      simp only [blocksOf, if_pos hle]
      by_cases hge : (Sx x).card ≥ 2
      · rw [if_pos hge, Finset.sum_singleton]
        have hch : (((Sx x).card.choose 2 : ℕ) : ℝ) =
            ((Sx x).card : ℝ) * (((Sx x).card : ℝ) - 1) / 2 := by
          have hnat : 2 * (Sx x).card.choose 2 = (Sx x).card * ((Sx x).card - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
          have hr : (2 : ℝ) * (((Sx x).card.choose 2 : ℕ) : ℝ) =
              ((Sx x).card : ℝ) * (((Sx x).card : ℝ) - 1) := by
            have h1 : ((2 * (Sx x).card.choose 2 : ℕ) : ℝ) =
                (((Sx x).card * ((Sx x).card - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h1
            simpa using h1
          linarith
        rw [hch]; ring_nf; rfl
      · rw [if_neg hge, Finset.sum_empty]
        have hle1 : (Sx x).card ≤ 1 := by omega
        have h1 : ((Sx x).card : ℝ) ≤ 1 := by exact_mod_cast hle1
        have h0 : (0 : ℝ) ≤ ((Sx x).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hq_r : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hq40
    have hm_r : (m : ℝ) = (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := by dsimp [m]; push_cast; ring
    by_cases hcase : (q : ℝ) * (m : ℝ) / 2 ≤ ∑ x ∈ Pbig, ((Sx x).card : ℝ)
    · calc (2 : ℝ) ^ 42 * (q : ℝ) ^ 3
          ≤ ((Bsz - 1 : ℝ) / 4) * ((q : ℝ) * (m : ℝ) / 2) := by
            rw [hm_r]; dsimp [Bsz]; norm_num; nlinarith [pow_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) 3]
        _ ≤ ((Bsz - 1 : ℝ) / 4) * ∑ x ∈ Pbig, ((Sx x).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcase (by dsimp [Bsz]; norm_num)
        _ = ∑ x ∈ Pbig, ((Bsz - 1 : ℝ) / 4) * ((Sx x).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ x ∈ Pbig, ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum hbig_term
        _ ≤ ∑ x : Fin (q ^ 3 + 1), ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    · have hWsmall : (q : ℝ) * (m : ℝ) / 2 ≤ ∑ x ∈ Psmall, ((Sx x).card : ℝ) := by
        push_cast at hW_sum; linarith
      have hPsmall_card : (Psmall.card : ℝ) ≤ (q : ℝ) ^ 3 + 1 := by
        have : Psmall.card ≤ Fintype.card (Fin (q ^ 3 + 1)) := (Finset.card_le_univ _).trans_eq rfl
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      have hcauchy : (∑ x ∈ Psmall, ((Sx x).card : ℝ)) ^ 2 ≤
          (Psmall.card : ℝ) * ∑ x ∈ Psmall, ((Sx x).card : ℝ) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hsum_sq : (m : ℝ) ^ 2 / (8 * (q : ℝ)) ≤ ∑ x ∈ Psmall, ((Sx x).card : ℝ) ^ 2 := by
        have hP2 : (Psmall.card : ℝ) ≤ 2 * (q : ℝ) ^ 3 := by nlinarith
        have hW2 : ((q : ℝ) * (m : ℝ) / 2) ^ 2 ≤ (∑ x ∈ Psmall, ((Sx x).card : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hWsmall 2
        have hprod : ((q : ℝ) * (m : ℝ) / 2) ^ 2 ≤
            (2 * (q : ℝ) ^ 3) * ∑ x ∈ Psmall, ((Sx x).card : ℝ) ^ 2 := by
          refine hW2.trans (hcauchy.trans ?_)
          exact mul_le_mul_of_nonneg_right hP2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        have hq3_pos : (0 : ℝ) < 2 * (q : ℝ) ^ 3 := by positivity
        have hdiv := (div_le_iff₀ hq3_pos).mpr (by linarith : ((q : ℝ) * (m : ℝ) / 2) ^ 2 ≤
          (∑ x ∈ Psmall, ((Sx x).card : ℝ) ^ 2) * (2 * (q : ℝ) ^ 3))
        have heq : ((q : ℝ) * (m : ℝ) / 2) ^ 2 / (2 * (q : ℝ) ^ 3) = (m : ℝ) ^ 2 / (8 * (q : ℝ)) := by
          field_simp [show (q : ℝ) ≠ 0 by linarith]; ring
        rwa [heq] at hdiv
      have hWsmall_le : ∑ x ∈ Psmall, ((Sx x).card : ℝ) ≤ ((q : ℝ) + 1) * (m : ℝ) := by
        have : 0 ≤ ∑ x ∈ Pbig, ((Sx x).card : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        push_cast at hW_sum; linarith
      calc (2 : ℝ) ^ 42 * (q : ℝ) ^ 3
          ≤ ((m : ℝ) ^ 2 / (8 * (q : ℝ)) - ((q : ℝ) + 1) * (m : ℝ)) / 2 := by
            rw [hm_r]
            have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
            field_simp [hqpos.ne']
            nlinarith [sq_nonneg (q : ℝ), pow_nonneg hqpos.le 3]
        _ ≤ (∑ x ∈ Psmall, ((Sx x).card : ℝ) ^ 2 - ∑ x ∈ Psmall, ((Sx x).card : ℝ)) / 2 := by
            linarith
        _ = ∑ x ∈ Psmall, (((Sx x).card : ℝ) ^ 2 - ((Sx x).card : ℝ)) / 2 := by
            rw [← Finset.sum_sub_distrib, Finset.sum_div]
        _ ≤ ∑ x ∈ Psmall, ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) :=
            Finset.sum_le_sum hsmall_term
        _ ≤ ∑ x : Fin (q ^ 3 + 1), ∑ B ∈ blocksOf x, ((B.card.choose 2 : ℕ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  -- Now apply finite_prod_hoeffding on Ω_b = (b.1.2 → Bool) for b : AllBlocks
  let Ωb : AllBlocks → Type := fun b => (b.1.2 → Bool)
  let fb : ∀ b : AllBlocks, Ωb b → ℝ := fun b χb =>
    ((((Finset.univ : Finset b.1.2).powersetCard 2).filter
      (fun e => ∃ u ∈ e, ∃ v ∈ e, χb u ≠ χb v)).card : ℝ)
  let Rb : AllBlocks → ℝ := fun b => ((b.1.2.card.choose 2 : ℕ) : ℝ)
  have hRb_nn : ∀ b : AllBlocks, 0 ≤ Rb b := fun _ => Nat.cast_nonneg _
  have hfb_bnd : ∀ b : AllBlocks, ∀ χb : Ωb b, 0 ≤ fb b χb ∧ fb b χb ≤ Rb b := by
    intro b χb
    refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp [fb, Rb]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      (by rw [Finset.card_powersetCard, Finset.card_attach])
  have hfb_mean : ∀ b : AllBlocks,
      (∑ χb : Ωb b, fb b χb) / (Fintype.card (Ωb b) : ℝ) = Rb b / 2 := fun b => by
    dsimp only [fb, Rb, Ωb]
    rw [← Fintype.card_coe]
    exact bichromatic_pairs_avg (α := b.1.2)
  let Eblk : ℝ := ∑ b : AllBlocks, Rb b
  have hEblk_eq : Eblk = ∑ b ∈ AllBlocks, ((b.2.card.choose 2 : ℕ) : ℝ) := by
    dsimp [Eblk, Rb]
    exact Finset.sum_coe_sort AllBlocks (fun b => ((b.2.card.choose 2 : ℕ) : ℝ))
  have hEblk_ge : (2 : ℝ) ^ 42 * (q : ℝ) ^ 3 ≤ Eblk := hEblk_eq ▸ hE_block_ge
  have hq_r : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hq40
  have hm_r : (m : ℝ) = (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := by dsimp [m]; push_cast; ring
  have hEblk_pos : 0 < Eblk := lt_of_lt_of_le (by positivity) hEblk_ge
  have hRb_le : ∀ b : AllBlocks, Rb b ≤ (Bsz : ℝ) ^ 2 / 2 := by
    intro b
    dsimp [Rb]
    have hsub : b.1 ∈ AllBlocks := b.2
    obtain ⟨x, _, hBx⟩ := Finset.mem_biUnion.mp hsub
    obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hBx
    have hcard_le : b.1.2.card ≤ Bsz := by
      have h2 : b.1.2 = B := (congrArg Prod.snd hEq).symm
      rw [h2]; exact hblk_card_le x B hB
    have hnat : 2 * b.1.2.card.choose 2 ≤ Bsz * Bsz := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      exact Nat.mul_le_mul hcard_le ((Nat.sub_le _ _).trans hcard_le)
    have hr : (2 : ℝ) * ((b.1.2.card.choose 2 : ℕ) : ℝ) ≤ (Bsz : ℝ) ^ 2 := by
      have h1 : ((2 * b.1.2.card.choose 2 : ℕ) : ℝ) ≤ ((Bsz * Bsz : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← sq] at h1
      exact h1
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_comm]; exact hr)
  have hS2_le : ∑ b : AllBlocks, (Rb b) ^ 2 ≤ ((Bsz : ℝ) ^ 2 / 2) * Eblk := by
    calc ∑ b : AllBlocks, (Rb b) ^ 2
        = ∑ b : AllBlocks, Rb b * Rb b := Finset.sum_congr rfl (fun _ _ => sq _)
      _ ≤ ∑ b : AllBlocks, ((Bsz : ℝ) ^ 2 / 2) * Rb b :=
          Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_right (hRb_le b) (hRb_nn b))
      _ = ((Bsz : ℝ) ^ 2 / 2) * Eblk := (Finset.mul_sum _ _ _).symm
  let S2 : ℝ := ((Bsz : ℝ) ^ 2 / 2) * Eblk
  have hS2_pos : 0 < S2 := by dsimp [S2, Bsz]; positivity
  have hE_sum : ∑ b : AllBlocks, (∑ χb : Ωb b, fb b χb) / (Fintype.card (Ωb b) : ℝ) = Eblk / 2 := by
    rw [Finset.sum_congr rfl (fun b _ => hfb_mean b), ← Finset.sum_div]
  have hhoef := finite_prod_hoeffding Ωb fb Rb hRb_nn hfb_bnd
    (lam := Eblk / 4) (by linarith) hS2_pos hS2_le (cut := Eblk / 4)
    (by rw [hE_sum]; linarith)
  have hexp_bound : Real.exp (-2 * (Eblk / 4) ^ 2 / S2) ≤ Real.exp (-((q : ℝ) ^ 3 / 16)) := by
    apply Real.exp_le_exp.mpr
    have hcalc : -2 * (Eblk / 4) ^ 2 / S2 = -(Eblk / (4 * (Bsz : ℝ) ^ 2)) := by
      dsimp [S2]; field_simp [hEblk_pos.ne', show (Bsz : ℝ) ≠ 0 by dsimp [Bsz]; norm_num]; ring
    rw [hcalc]
    have h1 : (q : ℝ) ^ 3 / 16 ≤ Eblk / (4 * (Bsz : ℝ) ^ 2) := by
      have hB2 : (4 * (Bsz : ℝ) ^ 2) = (2 : ℝ) ^ 46 := by dsimp [Bsz]; norm_num
      rw [hB2]
      have : (q : ℝ) ^ 3 * (2 : ℝ) ^ 42 ≤ Eblk := by linarith
      linarith
    linarith
  have hhoef' : ((Finset.univ.filter (fun χp : ∀ b : AllBlocks, Ωb b =>
      (∑ b : AllBlocks, fb b (χp b)) ≤ Eblk / 4)).card : ℝ) ≤
      (Fintype.card (∀ b : AllBlocks, Ωb b) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16)) :=
    hhoef.trans (mul_le_mul_of_nonneg_left hexp_bound (Nat.cast_nonneg _))
  -- Connect ∑ b, fb b (proj χ b) <= ecount (GofInc Inc χ) s
  let proj : (Fin (q ^ 3 + 1) → Fin n → Bool) → (∀ b : AllBlocks, Ωb b) :=
    fun χ b v => χ b.1.1 v.1
  have hsum_le_ecount : ∀ χ : Fin (q ^ 3 + 1) → Fin n → Bool,
      (∑ b : AllBlocks, fb b (proj χ b)) ≤ (ecount (GofInc Inc χ) s : ℝ) := by
    intro χ
    have hnat : ∑ b : AllBlocks,
        (((Finset.univ : Finset b.1.2).powersetCard 2).filter
          (fun e => ∃ u ∈ e, ∃ v ∈ e, χ b.1.1 u.1 ≠ χ b.1.1 v.1)).card ≤ ecount (GofInc Inc χ) s := by
      unfold ecount
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      let T := (Finset.univ : Finset {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ (GofInc Inc χ).Adj p.1 p.2})
      let S_all : Finset (Σ b : AllBlocks, Finset b.1.2) :=
        Finset.univ.sigma (fun b : AllBlocks =>
          ((Finset.univ : Finset b.1.2).powersetCard 2).filter
            (fun e => ∃ u ∈ e, ∃ v ∈ e, χ b.1.1 u.1 ≠ χ b.1.1 v.1))
      have hS_card : S_all.card = ∑ b : AllBlocks,
          (((Finset.univ : Finset b.1.2).powersetCard 2).filter
            (fun e => ∃ u ∈ e, ∃ v ∈ e, χ b.1.1 u.1 ≠ χ b.1.1 v.1)).card :=
        Finset.card_sigma _ _
      rw [← hS_card]
      -- Map each (b, e) to the ordered pair (min, max) in T
      have hpair_of : ∀ z ∈ S_all,
          ∃ p : {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ (GofInc Inc χ).Adj p.1 p.2},
            z.2.image Subtype.val = {p.1.1, p.1.2} := by
        intro z hz
        have hz2 := (Finset.mem_sigma.mp hz).2
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hz2
        obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hz2.1.2
        have hne_val : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        have hcol : χ z.1.1.1 u.1 ≠ χ z.1.1.1 v.1 := by
          obtain ⟨a, ha, b', hb', hab⟩ := hz2.2
          rw [heq, Finset.mem_insert, Finset.mem_singleton] at ha hb'
          rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact (hab rfl).elim
          · exact hab
          · exact hab.symm
          · exact (hab rfl).elim
        have hmem_blk : z.1.1.2 ⊆ Sx z.1.1.1 := by
          obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp z.1.2
          obtain ⟨B, hB, hEq⟩ := Finset.mem_image.mp hx
          have h1 : z.1.1.1 = x := (congrArg Prod.fst hEq).symm
          have h2 : z.1.1.2 = B := (congrArg Prod.snd hEq).symm
          rw [h1, h2]; exact hblk_sub x B hB
        have huS : u.1 ∈ s ∧ Inc u.1 z.1.1.1 := Finset.mem_filter.mp (hmem_blk u.2)
        have hvS : v.1 ∈ s ∧ Inc v.1 z.1.1.1 := Finset.mem_filter.mp (hmem_blk v.2)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · refine ⟨⟨(u.1, v.1), hlt, huS.1, hvS.1, hne_val, z.1.1.1, huS.2, hvS.2, hcol⟩, ?_⟩
          rw [heq]; simp
        · refine ⟨⟨(v.1, u.1), hgt, hvS.1, huS.1, hne_val.symm, z.1.1.1, hvS.2, huS.2, hcol.symm⟩, ?_⟩
          rw [heq]; ext w; simp [or_comm]
      have hcard_inj : Fintype.card {z // z ∈ S_all} ≤
          Fintype.card {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ∈ s ∧ p.2 ∈ s ∧ (GofInc Inc χ).Adj p.1 p.2} := by
        refine Fintype.card_le_of_injective (fun z => Classical.choose (hpair_of z.1 z.2)) ?_
        intro z₁ z₂ hEq
        have h1 := Classical.choose_spec (hpair_of z₁.1 z₁.2)
        have h2 := Classical.choose_spec (hpair_of z₂.1 z₂.2)
        dsimp only at hEq
        rw [hEq] at h1
        have himg : z₁.1.2.image Subtype.val = z₂.1.2.image Subtype.val := h1.trans h2.symm
        set p := Classical.choose (hpair_of z₂.1 z₂.2)
        have hp1_mem1 : p.1.1 ∈ z₁.1.1.1.2 := by
          have : p.1.1 ∈ z₁.1.2.image Subtype.val := by rw [h1]; simp
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp this
          exact hu ▸ u.2
        have hp2_mem1 : p.1.2 ∈ z₁.1.1.1.2 := by
          have : p.1.2 ∈ z₁.1.2.image Subtype.val := by rw [h1]; simp
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp this
          exact hu ▸ u.2
        have hp1_mem2 : p.1.1 ∈ z₂.1.1.1.2 := by
          have : p.1.1 ∈ z₂.1.2.image Subtype.val := by rw [h2]; simp
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp this
          exact hu ▸ u.2
        have hp2_mem2 : p.1.2 ∈ z₂.1.1.1.2 := by
          have : p.1.2 ∈ z₂.1.2.image Subtype.val := by rw [h2]; simp
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp this
          exact hu ▸ u.2
        have hsub1 : z₁.1.1.1.2 ⊆ Sx z₁.1.1.1.1 := by
          obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp z₁.1.1.2
          obtain ⟨B, hB, hE⟩ := Finset.mem_image.mp hx
          rw [← (congrArg Prod.fst hE), ← (congrArg Prod.snd hE)]
          exact hblk_sub x B hB
        have hsub2 : z₂.1.1.1.2 ⊆ Sx z₂.1.1.1.1 := by
          obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp z₂.1.1.2
          obtain ⟨B, hB, hE⟩ := Finset.mem_image.mp hx
          rw [← (congrArg Prod.fst hE), ← (congrArg Prod.snd hE)]
          exact hblk_sub x B hB
        have hx_eq : z₁.1.1.1.1 = z₂.1.1.1.1 := hcommon_uniq p.1.1 p.1.2 p.2.1.ne
          z₁.1.1.1.1 z₂.1.1.1.1
          (Finset.mem_filter.mp (hsub1 hp1_mem1)).2 (Finset.mem_filter.mp (hsub1 hp2_mem1)).2
          (Finset.mem_filter.mp (hsub2 hp1_mem2)).2 (Finset.mem_filter.mp (hsub2 hp2_mem2)).2
        have hB_eq : z₁.1.1.1.2 = z₂.1.1.1.2 := by
          by_contra hne
          have hB1 : z₁.1.1.1.2 ∈ blocksOf z₁.1.1.1.1 := by
            obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp z₁.1.1.2
            obtain ⟨B, hB, hE⟩ := Finset.mem_image.mp hx
            have h1' : z₁.1.1.1.1 = x := (congrArg Prod.fst hE).symm
            have h2' : z₁.1.1.1.2 = B := (congrArg Prod.snd hE).symm
            rw [h1', h2']; exact hB
          have hB2 : z₂.1.1.1.2 ∈ blocksOf z₁.1.1.1.1 := by
            rw [hx_eq]
            obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp z₂.1.1.2
            obtain ⟨B, hB, hE⟩ := Finset.mem_image.mp hx
            have h1' : z₂.1.1.1.1 = x := (congrArg Prod.fst hE).symm
            have h2' : z₂.1.1.1.2 = B := (congrArg Prod.snd hE).symm
            rw [h1', h2']; exact hB
          exact Finset.disjoint_left.mp (hblk_disj z₁.1.1.1.1 _ hB1 _ hB2 hne) hp1_mem1 hp1_mem2
        have hb_eq : z₁.1.1 = z₂.1.1 := Subtype.ext (Prod.ext hx_eq hB_eq)
        apply Subtype.ext
        rcases z₁ with ⟨⟨b₁, e₁⟩, hz₁⟩
        rcases z₂ with ⟨⟨b₂, e₂⟩, hz₂⟩
        dsimp only at hb_eq himg ⊢
        subst hb_eq
        congr 1
        ext u
        have : u.1 ∈ e₁.image Subtype.val ↔ u.1 ∈ e₂.image Subtype.val := by rw [himg]
        simpa [Finset.mem_image] using this
      simpa [T] using hcard_inj
    dsimp only [fb, proj]
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  -- Lift Hoeffding bound from ∀ b : AllBlocks, Ωb b to Fin (q ^ 3 + 1) → Fin n → Bool via product equivalence
  let Cov : Finset (Fin (q ^ 3 + 1) × Fin n) :=
    AllBlocks.biUnion (fun b => b.2.image (fun v => (b.1, v)))
  -- Every (x, v) ∈ Cov belongs to a UNIQUE b ∈ AllBlocks
  have hcov_uniq : ∀ p ∈ Cov, ∃! b : AllBlocks, b.1.1 = p.1 ∧ p.2 ∈ b.1.2 := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨v, hv, hpv⟩ := Finset.mem_image.mp hpb
    refine ⟨⟨b, hb⟩, ⟨congrArg Prod.fst hpv, (congrArg Prod.snd hpv) ▸ hv⟩, ?_⟩
    rintro ⟨b', hb'⟩ ⟨h1, h2⟩
    apply Subtype.ext
    have hx : b'.1 = b.1 := h1.trans (congrArg Prod.fst hpv).symm
    have hv_in_b : p.2 ∈ b.2 := (congrArg Prod.snd hpv) ▸ hv
    have hB : b'.2 = b.2 := by
      by_contra hne
      have hB1 : b.2 ∈ blocksOf b.1 := by
        obtain ⟨x, _, hbx⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨B, hB, hE⟩ := Finset.mem_image.mp hbx
        rw [← (congrArg Prod.fst hE), ← (congrArg Prod.snd hE)]; exact hB
      have hB2 : b'.2 ∈ blocksOf b.1 := by
        rw [← hx]
        obtain ⟨x, _, hbx⟩ := Finset.mem_biUnion.mp hb'
        obtain ⟨B, hB, hE⟩ := Finset.mem_image.mp hbx
        rw [← (congrArg Prod.fst hE), ← (congrArg Prod.snd hE)]; exact hB
      exact Finset.disjoint_left.mp (hblk_disj b.1 _ hB2 _ hB1 hne) h2 hv_in_b
    exact Prod.ext hx hB
  let Rest := {p : Fin (q ^ 3 + 1) × Fin n // p ∉ Cov}
  let eSpace : (Fin (q ^ 3 + 1) → Fin n → Bool) ≃ (∀ b : AllBlocks, Ωb b) × (Rest → Bool) :=
    { toFun := fun χ => (proj χ, fun p => χ p.1.1 p.1.2)
      invFun := fun ⟨χp, χr⟩ x v =>
        if h : (x, v) ∈ Cov then
          let b := Classical.choose (hcov_uniq (x, v) h)
          χp b ⟨v, (Classical.choose_spec (hcov_uniq (x, v) h)).1.2⟩
        else χr ⟨(x, v), h⟩
      left_inv := fun χ => by
        funext x v
        by_cases h : (x, v) ∈ Cov
        · simp only [dif_pos h, proj]
          have h1 := (Classical.choose_spec (hcov_uniq (x, v) h)).1.1
          dsimp only at h1; rw [h1]
        · simp [dif_neg h]
      right_inv := fun ⟨χp, χr⟩ => by
        apply Prod.ext
        · funext b v
          simp only [proj]
          have hmem : (b.1.1, v.1) ∈ Cov :=
            Finset.mem_biUnion.mpr ⟨b.1, b.2, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩
          simp only [dif_pos hmem]
          have huniq := (Classical.choose_spec (hcov_uniq (b.1.1, v.1) hmem)).2 b ⟨rfl, v.2⟩
          have heq_b : Classical.choose (hcov_uniq (b.1.1, v.1) hmem) = b := huniq.symm
          have haux : ∀ (b' : AllBlocks) (hb' : v.1 ∈ b'.1.2), b' = b → χp b' ⟨v.1, hb'⟩ = χp b v := by
            rintro _ _ rfl; rfl
          exact haux _ _ heq_b
        · funext p
          rcases p with ⟨⟨px, pv⟩, hp⟩
          simp only [dif_neg hp] }
  have hbad_sub : (Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
      (ecount (GofInc Inc χ) s : ℝ) < (m : ℝ) ^ 2 / (256 * (q : ℝ)))).card ≤
      (Finset.univ.filter (fun χp : ∀ b : AllBlocks, Ωb b =>
        (∑ b : AllBlocks, fb b (χp b)) ≤ Eblk / 4)).card * Fintype.card (Rest → Bool) := by
    have hcard_prod : (Finset.univ.filter (fun χp : ∀ b : AllBlocks, Ωb b =>
        (∑ b : AllBlocks, fb b (χp b)) ≤ Eblk / 4)).card * Fintype.card (Rest → Bool) =
        ((Finset.univ.filter (fun χp : ∀ b : AllBlocks, Ωb b =>
          (∑ b : AllBlocks, fb b (χp b)) ≤ Eblk / 4)) ×ˢ (Finset.univ : Finset (Rest → Bool))).card := by
      rw [Finset.card_product, Finset.card_univ]
    rw [hcard_prod]
    refine Finset.card_le_card_of_injOn eSpace ?_ (fun _ _ _ _ h => eSpace.injective h)
    intro χ hχ
    have hlt := (Finset.mem_filter.mp hχ).2
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true, eSpace, Equiv.coe_fn_mk]
    have h1 := hsum_le_ecount χ
    have h2 : (m : ℝ) ^ 2 / (256 * (q : ℝ)) ≤ Eblk / 4 := by
      rw [hm_r]
      have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
      have h256 : ((2 : ℝ) ^ 24 * (q : ℝ) ^ 2) ^ 2 / (256 * (q : ℝ)) = (2 : ℝ) ^ 40 * (q : ℝ) ^ 3 := by
        field_simp [hqpos.ne']; ring
      rw [h256]; linarith
    linarith
  have hcard_total : (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) =
      (Fintype.card (∀ b : AllBlocks, Ωb b) : ℝ) * (Fintype.card (Rest → Bool) : ℝ) := by
    rw [Fintype.card_congr eSpace, Fintype.card_prod, Nat.cast_mul]
  calc ((Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
        (ecount (GofInc Inc χ) s : ℝ) < (m : ℝ) ^ 2 / (256 * (q : ℝ)))).card : ℝ)
      ≤ ((Finset.univ.filter (fun χp : ∀ b : AllBlocks, Ωb b =>
          (∑ b : AllBlocks, fb b (χp b)) ≤ Eblk / 4)).card : ℝ) *
          (Fintype.card (Rest → Bool) : ℝ) := by exact_mod_cast hbad_sub
    _ ≤ ((Fintype.card (∀ b : AllBlocks, Ωb b) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16))) *
          (Fintype.card (Rest → Bool) : ℝ) :=
        mul_le_mul_of_nonneg_right hhoef' (Nat.cast_nonneg _)
    _ = (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16)) := by
        rw [hcard_total]; ring

private lemma claim_4_prime (q : ℕ) (hq_prime : q.Prime) (hq40 : 2 ^ 40 ≤ q) :
    ∃ G : SimpleGraph (Fin (q ^ 2 * (q ^ 2 - q + 1))), k4free G ∧
      ∀ s : Finset (Fin (q ^ 2 * (q ^ 2 - q + 1))), 2 ^ 24 * q ^ 2 ≤ s.card →
        (s.card : ℝ) ^ 2 / (256 * (q : ℝ)) ≤ (ecount G s : ℝ) := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  let K := GaloisField q 2
  letI : Fintype (GaloisField q 2) := Fintype.ofFinite (GaloisField q 2)
  letI : Fintype K := ‹Fintype (GaloisField q 2)›
  let Pset : Finset (Fin 3 → K) := Finset.univ.filter (fun v => isCanon v ∧ hermSigma q v v = 0)
  let Vset : Finset (Fin 3 → K) := Finset.univ.filter (fun v => isCanon v ∧ hermSigma q v v ≠ 0)
  have hPcard : Pset.card = q ^ 3 + 1 := unital_points_card q hq_odd
  have hVcard : Vset.card = q ^ 2 * (q ^ 2 - q + 1) := secant_lines_card q hq_odd
  let n : ℕ := q ^ 2 * (q ^ 2 - q + 1)
  let eV : Fin n ≃ Vset := (Vset.equivFin.trans (Equiv.cast (congrArg Fin hVcard))).symm
  let eP : Fin (q ^ 3 + 1) ≃ Pset := (Pset.equivFin.trans (Equiv.cast (congrArg Fin hPcard))).symm
  let Inc : Fin n → Fin (q ^ 3 + 1) → Prop := fun v x => hermSigma q (eP x).1 (eV v).1 = 0
  have hdeg_v : ∀ v : Fin n, (Finset.univ.filter (fun x : Fin (q ^ 3 + 1) => Inc v x)).card = q + 1 := by
    intro v
    have hv := (Finset.mem_filter.mp (eV v).2).2
    have h := points_on_secant_card q hq_odd hv.1 hv.2
    rw [← h]
    refine Finset.card_bij (fun x _ => (eP x).1) ?_ ?_ ?_
    · intro x hx
      have hxP := (Finset.mem_filter.mp (eP x).2).2
      have hinc := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP.1, hxP.2, hinc⟩
    · intro x₁ _ x₂ _ heq; exact eP.injective (Subtype.ext heq)
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
      let xP : Pset := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      refine ⟨eP.symm xP, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [Inc]; rw [Equiv.apply_symm_apply]; exact h3
      · rw [Equiv.apply_symm_apply]
  have hcommon_uniq : ∀ u v : Fin n, u ≠ v → ∀ x y : Fin (q ^ 3 + 1),
      Inc u x → Inc v x → Inc u y → Inc v y → x = y := by
    intro u v huv x y hux hvx huy hvy
    have hu := (Finset.mem_filter.mp (eV u).2).2.1
    have hv := (Finset.mem_filter.mp (eV v).2).2.1
    have hx := (Finset.mem_filter.mp (eP x).2).2.1
    have hy := (Finset.mem_filter.mp (eP y).2).2.1
    have huv' : (eV u).1 ≠ (eV v).1 := fun h => huv (eV.injective (Subtype.ext h))
    exact eP.injective (Subtype.ext (common_point_unique q hu hv huv' hx hy hux hvx huy hvy))
  have hk4 : ∀ χ : Fin (q ^ 3 + 1) → Fin n → Bool, k4free (GofInc Inc χ) := by
    intro χ s hs hcl
    let e4 : Fin 4 ≃ s := (s.equivFin.trans (Equiv.cast (congrArg Fin hs))).symm
    let u : Fin 4 → Fin 3 → K := fun i => (eV (e4 i).1).1
    have hu_c : ∀ i, isCanon (u i) := fun i => (Finset.mem_filter.mp (eV (e4 i).1).2).2.1
    have hu_inj : Function.Injective u := fun i j hij =>
      e4.injective (Subtype.ext (eV.injective (Subtype.ext hij)))
    have hadj : ∀ i j : Fin 4, i ≠ j → ∃ x : Fin (q ^ 3 + 1), Inc (e4 i).1 x ∧ Inc (e4 j).1 x ∧
        χ x (e4 i).1 ≠ χ x (e4 j).1 := by
      intro i j hij
      have hne : (e4 i).1 ≠ (e4 j).1 := fun h => hij (e4.injective (Subtype.ext h))
      exact (hcl (e4 i).2 (e4 j).2 hne).2
    let p : Fin 4 → Fin 4 → Fin 3 → K := fun i j =>
      if h : i ≠ j then (eP (Classical.choose (hadj i j h))).1 else 0
    have hno := no_onan_config q u hu_c hu_inj p
      (fun i j hij => by dsimp [p]; rw [dif_pos hij]; exact (Finset.mem_filter.mp (eP (Classical.choose (hadj i j hij))).2).2.1)
      (fun i j hij => by dsimp [p]; rw [dif_pos hij]; exact (Finset.mem_filter.mp (eP (Classical.choose (hadj i j hij))).2).2.2)
      (fun i j hij => by dsimp [p]; rw [dif_pos hij]; exact (Classical.choose_spec (hadj i j hij)).1)
      (fun i j hij => by dsimp [p]; rw [dif_pos hij]; exact (Classical.choose_spec (hadj i j hij)).2.1)
    obtain ⟨i, j, k, hij, hik, hjk, x, hxc, hx0, hxi, hxj, hxk⟩ := hno
    let xP : Pset := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc, hx0⟩⟩
    let xF : Fin (q ^ 3 + 1) := eP.symm xP
    have hInc_xF : ∀ a : Fin 4, hermSigma q x (u a) = 0 → Inc (e4 a).1 xF := by
      intro a ha; dsimp [Inc, xF]; rw [Equiv.apply_symm_apply]; exact ha
    have hcij : χ xF (e4 i).1 ≠ χ xF (e4 j).1 := by
      obtain ⟨y, hyi, hyj, hcy⟩ := hadj i j hij
      have hne : (e4 i).1 ≠ (e4 j).1 := fun h => hij (e4.injective (Subtype.ext h))
      have hyx : y = xF := hcommon_uniq _ _ hne y xF hyi hyj (hInc_xF i hxi) (hInc_xF j hxj)
      rwa [← hyx]
    have hcik : χ xF (e4 i).1 ≠ χ xF (e4 k).1 := by
      obtain ⟨y, hyi, hyk, hcy⟩ := hadj i k hik
      have hne : (e4 i).1 ≠ (e4 k).1 := fun h => hik (e4.injective (Subtype.ext h))
      have hyx : y = xF := hcommon_uniq _ _ hne y xF hyi hyk (hInc_xF i hxi) (hInc_xF k hxk)
      rwa [← hyx]
    have hcjk : χ xF (e4 j).1 ≠ χ xF (e4 k).1 := by
      obtain ⟨y, hyj, hyk, hcy⟩ := hadj j k hjk
      have hne : (e4 j).1 ≠ (e4 k).1 := fun h => hjk (e4.injective (Subtype.ext h))
      have hyx : y = xF := hcommon_uniq _ _ hne y xF hyj hyk (hInc_xF j hxj) (hInc_xF k hxk)
      rwa [← hyx]
    cases h1 : χ xF (e4 i).1 <;> cases h2 : χ xF (e4 j).1 <;> cases h3 : χ xF (e4 k).1 <;> simp_all
  let m : ℕ := 2 ^ 24 * q ^ 2
  have hm_le_n : m ≤ n := by
    dsimp [m, n]
    have hq_le_q2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    have h1 : 2 ^ 24 + q ≤ q ^ 2 := by nlinarith only [hq40]
    have h2 : 2 ^ 24 ≤ q ^ 2 - q + 1 := by omega
    calc 2 ^ 24 * q ^ 2 = q ^ 2 * 2 ^ 24 := mul_comm _ _
      _ ≤ q ^ 2 * (q ^ 2 - q + 1) := Nat.mul_le_mul_left (q ^ 2) h2
  have hbad_s : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ((Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
        (ecount (GofInc Inc χ) s : ℝ) < (m : ℝ) ^ 2 / (256 * (q : ℝ)))).card : ℝ) ≤
        (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16)) :=
    fun s hs => block_partition_hoeffding hq40 Inc hdeg_v hcommon_uniq s (Finset.mem_powersetCard.mp hs).2
  -- Union bound over all m-subsets s ⊆ Fin n
  have hex_good : ∃ χ : Fin (q ^ 3 + 1) → Fin n → Bool,
      ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (m : ℝ) ^ 2 / (256 * (q : ℝ)) ≤ (ecount (GofInc Inc χ) s : ℝ) := by
    by_contra hall_bad
    push_neg at hall_bad
    have hcover : (Finset.univ : Finset (Fin (q ^ 3 + 1) → Fin n → Bool)) ⊆
        ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun s =>
          Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
            (ecount (GofInc Inc χ) s : ℝ) < (m : ℝ) ^ 2 / (256 * (q : ℝ)))) := by
      intro χ _
      obtain ⟨s, hs, hlt⟩ := hall_bad χ
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have hcard_le : (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) ≤
        ((n.choose m : ℕ) : ℝ) *
          ((Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16))) := by
      have h1 : Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) ≤
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            (Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
              (ecount (GofInc Inc χ) s : ℝ) < (m : ℝ) ^ 2 / (256 * (q : ℝ)))).card :=
        (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      have h1r : (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) ≤
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ((Finset.univ.filter (fun χ : Fin (q ^ 3 + 1) → Fin n → Bool =>
              (ecount (GofInc Inc χ) s : ℝ) < (m : ℝ) ^ 2 / (256 * (q : ℝ)))).card : ℝ) := by
        exact_mod_cast h1
      calc (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ)
          ≤ ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16)) :=
            h1r.trans (Finset.sum_le_sum hbad_s)
        _ = ((n.choose m : ℕ) : ℝ) *
              ((Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16))) := by
            simp [Finset.card_powersetCard]
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin (q ^ 3 + 1) → Fin n → Bool) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hchoose_le : ((n.choose m : ℕ) : ℝ) ≤ Real.exp ((2 : ℝ) ^ 25 * (q : ℝ) ^ 2 * Real.log (q : ℝ)) := by
      have hm_ge1 : 1 ≤ m := by dsimp [m]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h10 := prove_claim_10 n m hm_ge1 hm_le_n
      have hn_le_q4 : (n : ℝ) ≤ (q : ℝ) ^ 4 := by
        have hnat : n ≤ q ^ 4 := by
          dsimp [n]
          have hq1 : 1 ≤ q := by omega
          have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
          have : q ^ 2 - q + 1 ≤ q ^ 2 := by omega
          calc q ^ 2 * (q ^ 2 - q + 1) ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ this
            _ = q ^ 4 := by ring
        exact_mod_cast hnat
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hfrac_le : 4 * (n : ℝ) / (m : ℝ) ≤ (q : ℝ) ^ 2 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
        rw [div_le_iff₀ hm_pos]
        have hm_r : (m : ℝ) = (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := by dsimp [m]; push_cast; ring
        rw [hm_r]
        nlinarith only [hn_le_q4, pow_nonneg hq_pos.le 4]
      have hpow : (4 * (n : ℝ) / (m : ℝ)) ^ m ≤ ((q : ℝ) ^ 2) ^ m :=
        pow_le_pow_left₀ (by positivity) hfrac_le m
      have hexp : ((q : ℝ) ^ 2) ^ m = Real.exp ((2 : ℝ) ^ 25 * (q : ℝ) ^ 2 * Real.log (q : ℝ)) := by
        rw [← pow_mul, ← Real.exp_log (pow_pos hq_pos (2 * m)), Real.log_pow]
        congr 1
        have hm_r : (m : ℝ) = (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := by dsimp [m]; push_cast; ring
        push_cast; rw [hm_r]; ring
      exact h10.trans (hpow.trans_eq hexp)
    have hlt1 : ((n.choose m : ℕ) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16)) < 1 := by
      calc ((n.choose m : ℕ) : ℝ) * Real.exp (-((q : ℝ) ^ 3 / 16))
          ≤ Real.exp ((2 : ℝ) ^ 25 * (q : ℝ) ^ 2 * Real.log (q : ℝ)) * Real.exp (-((q : ℝ) ^ 3 / 16)) :=
            mul_le_mul_of_nonneg_right hchoose_le (Real.exp_pos _).le
        _ = Real.exp ((2 : ℝ) ^ 25 * (q : ℝ) ^ 2 * Real.log (q : ℝ) - (q : ℝ) ^ 3 / 16) := by
            rw [← Real.exp_add]; ring_nf
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [log_q_lt_q_div q hq40])
        _ = 1 := Real.exp_zero
    have hmul := mul_lt_mul_of_pos_right hlt1 htot_pos
    linarith
  obtain ⟨χ, hχ⟩ := hex_good
  refine ⟨GofInc Inc χ, hk4 χ, ?_⟩
  exact ecount_ge_of_powersetCard_ge (GofInc Inc χ) (256 * (q : ℝ)) (by positivity)
    (by dsimp [m]; nlinarith) hχ

-- ============================================================
-- Part 5: Final Subsampling and Proof of Audit.A2686.claim_1
-- ============================================================

private lemma choose_ratio_le_pow {N n t : ℕ} (htn : t ≤ n) (hnN : n ≤ N) (hN : 0 < N) :
    ((n.choose t : ℕ) : ℝ) / ((N.choose t : ℕ) : ℝ) ≤ ((n : ℝ) / (N : ℝ)) ^ t := by
  have hNt_pos : (0 : ℝ) < ((N.choose t : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (htn.trans hnN))
  rw [div_le_iff₀ hNt_pos]
  have hprod_id : ∀ a : ℕ, ((a.choose t : ℕ) : ℝ) * (t.factorial : ℝ) =
      ∏ i ∈ Finset.range t, ((a - i : ℕ) : ℝ) := by
    intro a
    have hnat : a.choose t * t.factorial = a.descFactorial t := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hr : ((a.choose t : ℕ) : ℝ) * (t.factorial : ℝ) = ((a.descFactorial t : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hr, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have htf_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
  suffices h : ((n.choose t : ℕ) : ℝ) * (t.factorial : ℝ) ≤
      ((n : ℝ) / (N : ℝ)) ^ t * (((N.choose t : ℕ) : ℝ) * (t.factorial : ℝ)) by
    nlinarith
  rw [hprod_id n, hprod_id N]
  have hpow_prod : ((n : ℝ) / (N : ℝ)) ^ t * ∏ i ∈ Finset.range t, ((N - i : ℕ) : ℝ) =
      ∏ i ∈ Finset.range t, (((n : ℝ) / (N : ℝ)) * ((N - i : ℕ) : ℝ)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hpow_prod]
  apply prod_mono_aux
  · intro _ _; exact Nat.cast_nonneg _
  · intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos]
    have h1 : ((n - i : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    have h2 : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    rw [h1, h2]
    have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
    nlinarith [Nat.cast_nonneg (α := ℝ) i]

private lemma log_t_pow_bound {t : ℕ} (ht : 2 ^ 80 ≤ t) :
    Real.log (t : ℝ) ≤ 16 * (t : ℝ) ^ (1 / 16 : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (2 : ℝ) ^ 80 ≤ (t : ℝ) := by exact_mod_cast ht
    positivity
  have h1 : Real.log ((t : ℝ) ^ (1 / 16 : ℝ)) ≤ (t : ℝ) ^ (1 / 16 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos _)
  rw [Real.log_rpow ht_pos] at h1
  linarith

theorem solution : Audit.A2686.claim_1 := by
  refine ⟨(2 : ℝ) ^ (-60 : ℤ), by positivity, 2 ^ 80, by norm_num, ?_⟩
  intro t ht n hn_lt
  -- Handle n < t trivially (empty graph is K4-free and has no indep set of size t)
  by_cases hnt : n < t
  · refine ⟨⊥, ?_, ?_⟩
    · intro s hs hcl
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      exact hcl ha hb hab
    · intro s _
      exact (Finset.card_le_univ s).trans_lt (by simpa using hnt)
  push_neg at hnt
  have ht_r : (2 : ℝ) ^ 80 ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
  have hlogt_le : Real.log (t : ℝ) ≤ 16 * (t : ℝ) ^ (1 / 16 : ℝ) := log_t_pow_bound ht
  -- Choose N = floor(2^(-15) * t / (log t)^2) and get prime q in (N, 2N] via Bertrand
  let N : ℕ := Nat.floor ((t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2))
  have hN_ge : 2 ^ 40 ≤ N := by
    have hlog2_le : (Real.log (t : ℝ)) ^ 2 ≤ 256 * (t : ℝ) ^ (1 / 8 : ℝ) := by
      have hsq := pow_le_pow_left₀ hlogt_pos.le hlogt_le 2
      have hrp : ((t : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (t : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      linarith [show (16 * (t : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = 256 * ((t : ℝ) ^ (1 / 16 : ℝ)) ^ 2 by ring, hrp]
    have hpow78 : (2 : ℝ) ^ 70 ≤ (t : ℝ) ^ (7 / 8 : ℝ) := by
      calc (2 : ℝ) ^ 70 = ((2 : ℝ) ^ (80 : ℝ)) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ = ((2 : ℝ) ^ 80) ^ (7 / 8 : ℝ) := by norm_cast
        _ ≤ (t : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) ht_r (by norm_num)
    have hsplit : (t : ℝ) ^ (1 / 8 : ℝ) * (t : ℝ) ^ (7 / 8 : ℝ) = (t : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hge_r : ((2 ^ 40 : ℕ) : ℝ) ≤ (t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have ht18 : (0 : ℝ) < (t : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      rw [show ((2 ^ 40 : ℕ) : ℝ) = (2 : ℝ) ^ 40 by norm_num]
      have hge1 : (2 : ℝ) ^ 40 * ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2) ≤
          (2 : ℝ) ^ 40 * ((2 : ℝ) ^ 15 * (256 * (t : ℝ) ^ (1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2_le (by positivity)) (by positivity)
      have heq : (2 : ℝ) ^ 40 * ((2 : ℝ) ^ 15 * (256 * (t : ℝ) ^ (1 / 8 : ℝ))) =
          (2 : ℝ) ^ 63 * (t : ℝ) ^ (1 / 8 : ℝ) := by ring
      have hle2 : (2 : ℝ) ^ 63 * (t : ℝ) ^ (1 / 8 : ℝ) ≤ (t : ℝ) := by
        have h63 : (2 : ℝ) ^ 63 ≤ (t : ℝ) ^ (7 / 8 : ℝ) := le_trans (by norm_num) hpow78
        calc (2 : ℝ) ^ 63 * (t : ℝ) ^ (1 / 8 : ℝ)
            ≤ (t : ℝ) ^ (7 / 8 : ℝ) * (t : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_right h63 ht18.le
          _ = (t : ℝ) := by rw [mul_comm, hsplit]
      exact hge1.trans (heq.le.trans hle2)
    exact Nat.le_floor hge_r
  obtain ⟨q, hq_prime, hNq, hq2N⟩ := prove_claim_8 N (by omega)
  have hq40 : 2 ^ 40 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hq40
    linarith
  have hq_lo : (t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2) < (q : ℝ) := by
    have h1 : (t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (N : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hNq
    linarith
  have hq_hi : (q : ℝ) ≤ (t : ℝ) / ((2 : ℝ) ^ 14 * (Real.log (t : ℝ)) ^ 2) := by
    have h1 : (N : ℝ) ≤ (t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2) :=
      Nat.floor_le (by positivity)
    have h2 : (q : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hq2N
    calc (q : ℝ) ≤ 2 * (N : ℝ) := h2
      _ ≤ 2 * ((t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2)) := by linarith
      _ = (t : ℝ) / ((2 : ℝ) ^ 14 * (Real.log (t : ℝ)) ^ 2) := by ring
  have hq_lt_t : (q : ℝ) < (t : ℝ) := by
    have hlog1 : 1 ≤ Real.log (t : ℝ) := by
      rw [Real.le_log_iff_exp_le ht_pos]
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hden : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 14 * (Real.log (t : ℝ)) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.log (t : ℝ)) ^ 2 := by
        simpa using pow_le_pow_left₀ (by norm_num) hlog1 2
      simpa using mul_le_mul_of_nonneg_left hsq1 (show (0 : ℝ) ≤ (2 : ℝ) ^ 14 by positivity)
    have hdiv : (t : ℝ) / ((2 : ℝ) ^ 14 * (Real.log (t : ℝ)) ^ 2) ≤ (t : ℝ) / (2 : ℝ) ^ 14 :=
      div_le_div_of_nonneg_left ht_pos.le (by positivity) hden
    linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hlogq_lt : Real.log (q : ℝ) < Real.log (t : ℝ) := Real.log_lt_log hq_pos hq_lt_t
  -- Construct K4-free dense graph G on nG = q^2 * (q^2 - q + 1) vertices
  obtain ⟨G, hG_k4, hG_dense⟩ := claim_4_prime q hq_prime hq40
  let nG : ℕ := q ^ 2 * (q ^ 2 - q + 1)
  have hq_le_q2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have hnG_ge : (q : ℝ) ^ 4 / 2 ≤ (nG : ℝ) := by
    have hnG_r : (nG : ℝ) = (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (q : ℝ) + 1) := by
      dsimp [nG]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hq_le_q2]
      push_cast; ring
    have hq_r : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hq40
    have hinner : (q : ℝ) ^ 2 / 2 ≤ (q : ℝ) ^ 2 - (q : ℝ) + 1 := by
      have : (2 : ℝ) * (q : ℝ) ≤ (q : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) hq_pos.le
      linarith
    rw [hnG_r]
    calc (q : ℝ) ^ 4 / 2 = (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 / 2) := by ring
      _ ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - (q : ℝ) + 1) := mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
  have hnG_le : (nG : ℝ) ≤ (q : ℝ) ^ 4 := by
    have : nG ≤ q ^ 4 := by
      dsimp [nG]
      have hq1 : 1 ≤ q := by omega
      have hsub_le : q ^ 2 - q + 1 ≤ q ^ 2 := by omega
      calc q ^ 2 * (q ^ 2 - q + 1) ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ hsub_le
        _ = q ^ 4 := by ring
    exact_mod_cast this
  have hn_lt_nG : n ≤ nG := by
    have h1 : (n : ℝ) < (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 := hn_lt
    -- q^4 / 2 > (t / (2^15 (log t)^2))^4 / 2 = 2^(-61) * t^4 / (log t)^8
    -- Since t / (log t)^4 >= 2^40 > 2, n < nG!
    have hlog4 : (Real.log (t : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 16 * (t : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 := pow_le_pow_left₀ hlogt_pos.le hlogt_le 4
      have hrp : ((t : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (t : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      have h16 : (16 * (t : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (2 : ℝ) ^ 16 * ((t : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := by ring
      linarith
    have hpow34 : (2 : ℝ) ^ 60 ≤ (t : ℝ) ^ (3 / 4 : ℝ) := by
      calc (2 : ℝ) ^ 60 = ((2 : ℝ) ^ (80 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ = ((2 : ℝ) ^ 80) ^ (3 / 4 : ℝ) := by norm_cast
        _ ≤ (t : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) ht_r (by norm_num)
    have hsplit34 : (t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (3 / 4 : ℝ) = (t : ℝ) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have ht_vs_log4 : 2 * (Real.log (t : ℝ)) ^ 4 ≤ (t : ℝ) := by
      have ht14 : (0 : ℝ) < (t : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
      have hcoef : (2 : ℝ) * (2 : ℝ) ^ 16 ≤ (t : ℝ) ^ (3 / 4 : ℝ) := le_trans (by norm_num) hpow34
      calc 2 * (Real.log (t : ℝ)) ^ 4
          ≤ 2 * ((2 : ℝ) ^ 16 * (t : ℝ) ^ (1 / 4 : ℝ)) := by linarith
        _ = (2 * (2 : ℝ) ^ 16) * (t : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ ≤ (t : ℝ) ^ (3 / 4 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoef ht14.le
        _ = (t : ℝ) := by rw [mul_comm, hsplit34]
    have hq4_lo : ((t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2)) ^ 4 < (q : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hq_lo (by positivity) (by norm_num)
    have hn_r : (n : ℝ) < (nG : ℝ) := by
      have hden : (0 : ℝ) < (Real.log (t : ℝ)) ^ 4 := pow_pos hlogt_pos 4
      have hden8 : (0 : ℝ) < (Real.log (t : ℝ)) ^ 8 := pow_pos hlogt_pos 8
      have hcomp : (2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 ≤
          ((t : ℝ) / ((2 : ℝ) ^ 15 * (Real.log (t : ℝ)) ^ 2)) ^ 4 / 2 := by
        rw [div_pow, mul_pow, ← pow_mul]
        have h260 : (2 : ℝ) ^ (-60 : ℤ) = 1 / (2 : ℝ) ^ 60 := by norm_num
        rw [h260]
        have hsimp_rhs : (t : ℝ) ^ 4 / ((2 : ℝ) ^ (15 * 4) * ((Real.log (t : ℝ)) ^ 2) ^ 4) / 2 =
            ((t : ℝ) ^ 3 / ((2 : ℝ) ^ 60 * (Real.log (t : ℝ)) ^ 4)) * ((t : ℝ) / (2 * (Real.log (t : ℝ)) ^ 4)) := by
          have hpow8 : ((Real.log (t : ℝ)) ^ 2) ^ 4 = (Real.log (t : ℝ)) ^ 8 := by ring
          rw [hpow8]
          field_simp [hden.ne', hden8.ne']
        have hsimp_lhs : 1 / (2 : ℝ) ^ 60 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 =
            ((t : ℝ) ^ 3 / ((2 : ℝ) ^ 60 * (Real.log (t : ℝ)) ^ 4)) * 1 := by ring
        rw [hsimp_lhs, hsimp_rhs]
        exact mul_le_mul_of_nonneg_left ((one_le_div (by positivity)).mpr ht_vs_log4) (by positivity)
      linarith
    exact_mod_cast hn_r.le
  -- Apply Kleitman-Winston container bound (prove_claim_6_local) to G
  let r : ℕ := Nat.ceil (1024 * (q : ℝ) * Real.log (q : ℝ))
  let R : ℕ := 2 ^ 24 * q ^ 2
  let α : ℝ := 1 / (256 * (q : ℝ))
  have hr_ge : 1024 * (q : ℝ) * Real.log (q : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ 1025 * (q : ℝ) * Real.log (q : ℝ) := by
    have h1 : (r : ℝ) < 1024 * (q : ℝ) * Real.log (q : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ (q : ℝ) * Real.log (q : ℝ) := by
      have hlogq1 : 1 ≤ Real.log (q : ℝ) := by
        rw [Real.le_log_iff_exp_le hq_pos]
        have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have : (2 : ℝ) ^ 40 ≤ (q : ℝ) := by exact_mod_cast hq40
        linarith
      simpa using mul_le_mul hq_gt1.le hlogq1 (by norm_num) hq_pos.le
    linarith
  have hr_lt_half_t : (r : ℝ) ≤ (t : ℝ) / 2 := by
    have hlog1 : 1 ≤ Real.log (t : ℝ) := by
      rw [Real.le_log_iff_exp_le ht_pos]
      have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    have hqlog : (q : ℝ) * Real.log (q : ℝ) ≤ (t : ℝ) / (2 : ℝ) ^ 14 := by
      calc (q : ℝ) * Real.log (q : ℝ)
          ≤ ((t : ℝ) / ((2 : ℝ) ^ 14 * (Real.log (t : ℝ)) ^ 2)) * Real.log (t : ℝ) :=
            mul_le_mul hq_hi hlogq_lt.le hlogq_pos.le (by positivity)
        _ = (t : ℝ) / ((2 : ℝ) ^ 14 * Real.log (t : ℝ)) := by
            field_simp [hlogt_pos.ne']
        _ ≤ (t : ℝ) / (2 : ℝ) ^ 14 := by
            apply div_le_div_of_nonneg_left ht_pos.le (by positivity)
            simpa using mul_le_mul_of_nonneg_left hlog1 (show (0 : ℝ) ≤ (2 : ℝ) ^ 14 by positivity)
    linarith
  have hrt : r ≤ t := by
    have : (r : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  have hexp_r : Real.exp (-α * (r : ℝ)) * (nG : ℝ) ≤ (R : ℝ) := by
    have h15 := prove_claim_15 (q : ℝ) (nG : ℝ) hq_pos (Nat.cast_nonneg nG)
    have hmon : Real.exp (-α * (r : ℝ)) ≤ Real.exp (-(α * (1024 * (q : ℝ) * Real.log (q : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have hα_pos : 0 < α := by dsimp [α]; positivity
      have hmul := mul_le_mul_of_nonneg_left hr_ge hα_pos.le
      linarith
    calc Real.exp (-α * (r : ℝ)) * (nG : ℝ)
        ≤ Real.exp (-(α * (1024 * (q : ℝ) * Real.log (q : ℝ)))) * (nG : ℝ) :=
          mul_le_mul_of_nonneg_right hmon (Nat.cast_nonneg nG)
      _ ≤ ((q : ℝ) ^ 4)⁻¹ * (nG : ℝ) := h15
      _ ≤ ((q : ℝ) ^ 4)⁻¹ * (q : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_left hnG_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ (R : ℝ) := by
          have : 1 ≤ R := by dsimp [R]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          exact_mod_cast this
  have hdense_G : ∀ s : Finset (Fin nG), R ≤ s.card → α * (s.card : ℝ) ^ 2 ≤ 2 * (ecount G s : ℝ) := by
    intro s hs
    have h := hG_dense s hs
    dsimp [α]
    rw [one_div_mul_eq_div]
    linarith [Nat.cast_nonneg (α := ℝ) (ecount G s)]
  have hI_card := prove_claim_6_local nG G r R t α (by dsimp [α]; positivity)
    (by dsimp [α]; rw [div_le_one (by positivity)]; linarith) hexp_r hdense_G hrt
  -- Bound I(G, t) * (n / nG)^t < 1
  let IndepT : Finset (Finset (Fin nG)) :=
    ((Finset.univ : Finset (Fin nG)).powersetCard t).filter (fun I => G.IsIndepSet (I : Set (Fin nG)))
  have hIndepT_eq : IndepT.card =
      Nat.card {s : Finset (Fin nG) // s.card = t ∧ G.IsIndepSet (s : Set (Fin nG))} := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun I hI => (⟨I, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2,
        (Finset.mem_filter.mp hI).2⟩ : {s : Finset (Fin nG) // s.card = t ∧ G.IsIndepSet (s : Set (Fin nG))}))
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro p _
      exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.2.1⟩, p.2.2⟩, rfl⟩
  have hIndepT_le : (IndepT.card : ℝ) ≤ (nG.choose r : ℝ) * (R.choose (t - r) : ℝ) := by
    rw [hIndepT_eq]; exact_mod_cast hI_card
  have hch_nG_r : (nG.choose r : ℝ) ≤ Real.exp ((t : ℝ) / 3) := by
    have hle_pow : (nG.choose r : ℝ) ≤ (nG : ℝ) ^ r := by
      have hnat : nG.choose r ≤ nG ^ r := by
        have h1 : nG.choose r ≤ r.factorial * nG.choose r :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
        exact h1.trans (Nat.descFactorial_le_pow nG r)
      exact_mod_cast hnat
    have hq4r : (nG : ℝ) ^ r ≤ ((q : ℝ) ^ 4) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hnG_le r
    have hexp_eq : ((q : ℝ) ^ 4) ^ r = Real.exp (4 * (r : ℝ) * Real.log (q : ℝ)) := by
      rw [← pow_mul, ← Real.exp_log (pow_pos hq_pos (4 * r)), Real.log_pow]
      congr 1; push_cast; ring
    have hexp_le : 4 * (r : ℝ) * Real.log (q : ℝ) ≤ (t : ℝ) / 3 := by
      have h1 : 4 * (r : ℝ) * Real.log (q : ℝ) ≤ 4100 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by
        calc 4 * (r : ℝ) * Real.log (q : ℝ)
            ≤ 4 * (1025 * (q : ℝ) * Real.log (q : ℝ)) * Real.log (q : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hlogq_pos.le
          _ = 4100 * (q : ℝ) * (Real.log (q : ℝ)) ^ 2 := by ring
      have h2 : (q : ℝ) * (Real.log (q : ℝ)) ^ 2 ≤ (t : ℝ) / (2 : ℝ) ^ 14 := by
        calc (q : ℝ) * (Real.log (q : ℝ)) ^ 2
            ≤ ((t : ℝ) / ((2 : ℝ) ^ 14 * (Real.log (t : ℝ)) ^ 2)) * (Real.log (t : ℝ)) ^ 2 :=
              mul_le_mul hq_hi (pow_le_pow_left₀ hlogq_pos.le hlogq_lt.le 2) (sq_nonneg _) (by positivity)
          _ = (t : ℝ) / (2 : ℝ) ^ 14 := by field_simp [hlogt_pos.ne']
      linarith
    exact hle_pow.trans (hq4r.trans (hexp_eq.le.trans (Real.exp_le_exp.mpr hexp_le)))
  have hch_R : (R.choose (t - r) : ℝ) ≤ (8 * (R : ℝ) / (t : ℝ)) ^ t := by
    have htr_pos : 1 ≤ t - r := by
      have : (r : ℝ) ≤ (t : ℝ) / 2 := hr_lt_half_t
      have : (2 : ℝ) ≤ (t : ℝ) := by linarith
      have : r + 1 ≤ t := by
        have h1 : (r : ℝ) + 1 ≤ (t : ℝ) := by linarith
        exact_mod_cast h1
      omega
    have htr_le_R : t - r ≤ R := by
      have h1 : (t : ℝ) ≤ (R : ℝ) := by
        have hlog4 : (Real.log (t : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 16 * (t : ℝ) ^ (1 / 4 : ℝ) := by
          have h4 := pow_le_pow_left₀ hlogt_pos.le hlogt_le 4
          have hrp : ((t : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (t : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
          have h16 : (16 * (t : ℝ) ^ (1 / 16 : ℝ)) ^ 4 = (2 : ℝ) ^ 16 * ((t : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := by ring
          linarith
        have hpow34 : (2 : ℝ) ^ 60 ≤ (t : ℝ) ^ (3 / 4 : ℝ) := by
          calc (2 : ℝ) ^ 60 = ((2 : ℝ) ^ (80 : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            _ = ((2 : ℝ) ^ 80) ^ (3 / 4 : ℝ) := by norm_cast
            _ ≤ (t : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) ht_r (by norm_num)
        have hsplit34 : (t : ℝ) ^ (1 / 4 : ℝ) * (t : ℝ) ^ (3 / 4 : ℝ) = (t : ℝ) := by
          rw [← Real.rpow_add ht_pos]; norm_num
        have hq2_lo : (t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4) < (q : ℝ) ^ 2 := by
          have hsq := pow_lt_pow_left₀ hq_lo (by positivity) (by norm_num : 2 ≠ 0)
          rw [div_pow, mul_pow] at hsq
          have : ((2 : ℝ) ^ 15) ^ 2 * ((Real.log (t : ℝ)) ^ 2) ^ 2 =
              (2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4 := by ring
          rwa [this] at hsq
        have hR_r : (R : ℝ) = (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := by dsimp [R]; push_cast; ring
        rw [hR_r]
        have hden : (0 : ℝ) < (2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4 := by positivity
        have ht14 : (0 : ℝ) < (t : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht_pos _
        have hkey : (2 : ℝ) ^ 6 * (Real.log (t : ℝ)) ^ 4 ≤ (t : ℝ) := by
          have hcoef : (2 : ℝ) ^ 6 * (2 : ℝ) ^ 16 ≤ (t : ℝ) ^ (3 / 4 : ℝ) := le_trans (by norm_num) hpow34
          calc (2 : ℝ) ^ 6 * (Real.log (t : ℝ)) ^ 4
              ≤ (2 : ℝ) ^ 6 * ((2 : ℝ) ^ 16 * (t : ℝ) ^ (1 / 4 : ℝ)) :=
                mul_le_mul_of_nonneg_left hlog4 (by positivity)
            _ = ((2 : ℝ) ^ 6 * (2 : ℝ) ^ 16) * (t : ℝ) ^ (1 / 4 : ℝ) := by ring
            _ ≤ (t : ℝ) ^ (3 / 4 : ℝ) * (t : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hcoef ht14.le
            _ = (t : ℝ) := by rw [mul_comm, hsplit34]
        have hstep : (t : ℝ) ≤ (2 : ℝ) ^ 24 * ((t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4)) := by
          rw [mul_div_assoc', le_div_iff₀ hden]
          calc (t : ℝ) * ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4)
              = (2 : ℝ) ^ 24 * (t : ℝ) * ((2 : ℝ) ^ 6 * (Real.log (t : ℝ)) ^ 4) := by ring
            _ ≤ (2 : ℝ) ^ 24 * (t : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_left hkey (by positivity)
            _ = (2 : ℝ) ^ 24 * (t : ℝ) ^ 2 := by ring
        have hstep2 : (2 : ℝ) ^ 24 * ((t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4)) <
            (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := mul_lt_mul_of_pos_left hq2_lo (by positivity)
        linarith
      have : ((t - r : ℕ) : ℝ) ≤ (R : ℝ) := by
        rw [Nat.cast_sub hrt]; linarith [Nat.cast_nonneg (α := ℝ) r]
      exact_mod_cast this
    have h10 := prove_claim_10 R (t - r) htr_pos htr_le_R
    have htr_ge_half : (t : ℝ) / 2 ≤ ((t - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrt]; linarith
    have htr_r_pos : (0 : ℝ) < ((t - r : ℕ) : ℝ) := by linarith
    have hbase_le : 4 * (R : ℝ) / ((t - r : ℕ) : ℝ) ≤ 8 * (R : ℝ) / (t : ℝ) := by
      rw [div_le_div_iff₀ htr_r_pos ht_pos]
      have hmul := mul_le_mul_of_nonneg_left htr_ge_half (show (0 : ℝ) ≤ 8 * (R : ℝ) by positivity)
      linarith
    have hbase_ge1 : 1 ≤ 8 * (R : ℝ) / (t : ℝ) := by
      rw [one_le_div ht_pos]
      have : ((t - r : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast htr_le_R
      linarith
    calc ((R.choose (t - r) : ℕ) : ℝ)
        ≤ (4 * (R : ℝ) / ((t - r : ℕ) : ℝ)) ^ (t - r) := h10
      _ ≤ (8 * (R : ℝ) / (t : ℝ)) ^ (t - r) :=
          pow_le_pow_left₀ (by positivity) hbase_le (t - r)
      _ ≤ (8 * (R : ℝ) / (t : ℝ)) ^ t :=
          pow_le_pow_right₀ hbase_ge1 (Nat.sub_le t r)
  have hprod_lt1 : (IndepT.card : ℝ) * (((n.choose t : ℕ) : ℝ) / ((nG.choose t : ℕ) : ℝ)) < 1 := by
    have hratio := choose_ratio_le_pow hnt hn_lt_nG (by
      have : (0 : ℝ) < (nG : ℝ) := by linarith [show (0 : ℝ) < (q : ℝ) ^ 4 / 2 by positivity]
      exact_mod_cast this)
    have hbase : (8 * (R : ℝ) / (t : ℝ)) * ((n : ℝ) / (nG : ℝ)) < 1 / 4 := by
      have hR_r : (R : ℝ) = (2 : ℝ) ^ 24 * (q : ℝ) ^ 2 := by dsimp [R]; push_cast; ring
      have hnG_pos : (0 : ℝ) < (nG : ℝ) := by linarith [show (0 : ℝ) < (q : ℝ) ^ 4 / 2 by positivity]
      have hq2_lo : (t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4) < (q : ℝ) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hq_lo (by positivity) (by norm_num : 2 ≠ 0)
        rw [div_pow, mul_pow] at hsq
        have : ((2 : ℝ) ^ 15) ^ 2 * ((Real.log (t : ℝ)) ^ 2) ^ 2 =
            (2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4 := by ring
        rwa [this] at hsq
      rw [hR_r, div_mul_div_comm, div_lt_iff₀ (mul_pos ht_pos hnG_pos)]
      have h1 : 8 * ((2 : ℝ) ^ 24 * (q : ℝ) ^ 2) * (n : ℝ) <
          (2 : ℝ) ^ 27 * (q : ℝ) ^ 2 * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4) := by
        have heq8 : 8 * ((2 : ℝ) ^ 24 * (q : ℝ) ^ 2) = (2 : ℝ) ^ 27 * (q : ℝ) ^ 2 := by ring
        rw [heq8]
        exact mul_lt_mul_of_pos_left hn_lt (by positivity)
      have h2 : (2 : ℝ) ^ 27 * (q : ℝ) ^ 2 * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4) =
          (2 : ℝ) ^ (-33 : ℤ) * (q : ℝ) ^ 2 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 := by
        have h2a : (2 : ℝ) ^ 27 * (2 : ℝ) ^ (-60 : ℤ) = (2 : ℝ) ^ (-33 : ℤ) := by norm_num
        calc (2 : ℝ) ^ 27 * (q : ℝ) ^ 2 * ((2 : ℝ) ^ (-60 : ℤ) * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4)
            = ((2 : ℝ) ^ 27 * (2 : ℝ) ^ (-60 : ℤ)) * (q : ℝ) ^ 2 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 := by ring
          _ = (2 : ℝ) ^ (-33 : ℤ) * (q : ℝ) ^ 2 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 := by rw [h2a]
      have h3 : (2 : ℝ) ^ (-33 : ℤ) * (q : ℝ) ^ 2 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 <
          (1 / 4 : ℝ) * ((t : ℝ) * ((q : ℝ) ^ 4 / 2)) := by
        have hmul_q : (q : ℝ) ^ 2 * ((t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4)) < (q : ℝ) ^ 4 := by
          calc (q : ℝ) ^ 2 * ((t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4))
              < (q : ℝ) ^ 2 * (q : ℝ) ^ 2 := mul_lt_mul_of_pos_left hq2_lo (sq_pos_of_pos hq_pos)
            _ = (q : ℝ) ^ 4 := by ring
        have heq_lhs : (2 : ℝ) ^ (-33 : ℤ) * (q : ℝ) ^ 2 * (t : ℝ) ^ 3 / (Real.log (t : ℝ)) ^ 4 =
            (1 / 8 : ℝ) * (t : ℝ) * ((q : ℝ) ^ 2 * ((t : ℝ) ^ 2 / ((2 : ℝ) ^ 30 * (Real.log (t : ℝ)) ^ 4))) := by
          have : (2 : ℝ) ^ (-33 : ℤ) = (1 / 8 : ℝ) / (2 : ℝ) ^ 30 := by norm_num
          rw [this]; field_simp [pow_ne_zero 4 hlogt_pos.ne']
        rw [heq_lhs]
        have hlt := mul_lt_mul_of_pos_left hmul_q (show (0 : ℝ) < (1 / 8 : ℝ) * (t : ℝ) by positivity)
        linarith
      have h4 : (1 / 4 : ℝ) * ((t : ℝ) * ((q : ℝ) ^ 4 / 2)) ≤ (1 / 4 : ℝ) * ((t : ℝ) * (nG : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnG_ge ht_pos.le) (by norm_num)
      linarith
    have hpow_lt : ((8 * (R : ℝ) / (t : ℝ)) * ((n : ℝ) / (nG : ℝ))) ^ t < (1 / 4 : ℝ) ^ t :=
      pow_lt_pow_left₀ hbase (by positivity) (by omega)
    have h14_lt : (1 / 4 : ℝ) ^ t ≤ Real.exp (-(t : ℝ)) := by
      have h1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      calc (1 / 4 : ℝ) ^ t ≤ (Real.exp (-1)) ^ t := pow_le_pow_left₀ (by norm_num) h1 t
        _ = Real.exp (-(t : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc (IndepT.card : ℝ) * (((n.choose t : ℕ) : ℝ) / ((nG.choose t : ℕ) : ℝ))
        ≤ (Real.exp ((t : ℝ) / 3) * (8 * (R : ℝ) / (t : ℝ)) ^ t) * ((n : ℝ) / (nG : ℝ)) ^ t := by
          apply mul_le_mul (hIndepT_le.trans (mul_le_mul hch_nG_r hch_R (Nat.cast_nonneg _) (Real.exp_pos _).le))
            hratio (by positivity) (by positivity)
      _ = Real.exp ((t : ℝ) / 3) * ((8 * (R : ℝ) / (t : ℝ)) * ((n : ℝ) / (nG : ℝ))) ^ t := by
          rw [mul_pow, mul_assoc]
      _ < Real.exp ((t : ℝ) / 3) * (1 / 4 : ℝ) ^ t :=
          mul_lt_mul_of_pos_left hpow_lt (Real.exp_pos _)
      _ ≤ Real.exp ((t : ℝ) / 3) * Real.exp (-(t : ℝ)) :=
          mul_le_mul_of_nonneg_left h14_lt (Real.exp_pos _).le
      _ = Real.exp ((t : ℝ) / 3 - (t : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  -- Double counting over all n-subsets U of Fin nG: some U contains no I ∈ IndepT!
  have hex_U : ∃ U ∈ (Finset.univ : Finset (Fin nG)).powersetCard n,
      ∀ I ∈ IndepT, ¬ I ⊆ U := by
    by_contra hall_U
    push_neg at hall_U
    have hsum_ge : (nG.choose n : ℕ) ≤
        ∑ U ∈ (Finset.univ : Finset (Fin nG)).powersetCard n,
          (IndepT.filter (fun I => I ⊆ U)).card := by
      calc (nG.choose n : ℕ)
          = ∑ _U ∈ (Finset.univ : Finset (Fin nG)).powersetCard n, 1 := by
            simp [Finset.card_powersetCard]
        _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin nG)).powersetCard n,
              (IndepT.filter (fun I => I ⊆ U)).card := by
            apply Finset.sum_le_sum
            intro U hU
            obtain ⟨I, hI, hIU⟩ := hall_U U hU
            exact Finset.card_pos.mpr ⟨I, Finset.mem_filter.mpr ⟨hI, hIU⟩⟩
    have hswap : ∑ U ∈ (Finset.univ : Finset (Fin nG)).powersetCard n,
        (IndepT.filter (fun I => I ⊆ U)).card =
        IndepT.card * (nG - t).choose (n - t) := by
      have h1 : ∑ U ∈ (Finset.univ : Finset (Fin nG)).powersetCard n,
          (IndepT.filter (fun I => I ⊆ U)).card =
          ∑ I ∈ IndepT, (((Finset.univ : Finset (Fin nG)).powersetCard n).filter (fun U => I ⊆ U)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      rw [h1]
      have hcnt : ∀ I ∈ IndepT,
          (((Finset.univ : Finset (Fin nG)).powersetCard n).filter (fun U => I ⊆ U)).card =
          (nG - t).choose (n - t) := by
        intro I hI
        have hIt : I.card = t := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
        let C := (Finset.univ : Finset (Fin nG)) \ I
        have hC_card : C.card = nG - t := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hIt]
        rw [← hC_card, ← Finset.card_powersetCard (n - t) C]
        refine Finset.card_bij (fun U _ => U \ I) ?_ ?_ ?_
        · intro U hU
          obtain ⟨hUp, hIU⟩ := Finset.mem_filter.mp hU
          have hUn : U.card = n := (Finset.mem_powersetCard.mp hUp).2
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), by
            rw [Finset.card_sdiff_of_subset hIU, hUn, hIt]⟩
        · intro U₁ h1 U₂ h2 hEq
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          rw [← Finset.union_sdiff_of_subset h1', ← Finset.union_sdiff_of_subset h2', hEq]
        · intro W hW
          obtain ⟨hWC, hWc⟩ := Finset.mem_powersetCard.mp hW
          have hdisj : Disjoint I W :=
            Finset.disjoint_of_subset_right hWC disjoint_sdiff_self_right
          refine ⟨I ∪ W, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
            rw [Finset.card_union_of_disjoint hdisj, hIt, hWc]; omega
          · rw [Finset.union_sdiff_cancel_left hdisj]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_const, smul_eq_mul]
    rw [hswap] at hsum_ge
    -- Use C(nG, n) * C(n, t) = C(nG, t) * C(nG - t, n - t)
    have hch_id : nG.choose n * n.choose t = nG.choose t * (nG - t).choose (n - t) := by
      have h := Nat.choose_mul (n := nG) (k := n) (s := t) hnt
      simpa [mul_comm] using h
    have hch_nG_t_pos : (0 : ℝ) < ((nG.choose t : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (hnt.trans hn_lt_nG))
    have hch_nG_n_pos : (0 : ℝ) < ((nG.choose n : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hn_lt_nG)
    have hratio_eq : ((nG - t).choose (n - t) : ℝ) / ((nG.choose n : ℕ) : ℝ) =
        ((n.choose t : ℕ) : ℝ) / ((nG.choose t : ℕ) : ℝ) := by
      rw [div_eq_div_iff hch_nG_n_pos.ne' hch_nG_t_pos.ne']
      have h1 : ((nG.choose n * n.choose t : ℕ) : ℝ) =
          ((nG.choose t * (nG - t).choose (n - t) : ℕ) : ℝ) := by exact_mod_cast hch_id
      push_cast at h1; linarith
    have hge1 : 1 ≤ (IndepT.card : ℝ) * (((nG - t).choose (n - t) : ℝ) / ((nG.choose n : ℕ) : ℝ)) := by
      rw [mul_div_assoc', one_le_div hch_nG_n_pos]
      exact_mod_cast hsum_ge
    rw [hratio_eq] at hge1
    linarith
  obtain ⟨U, hU, hU_no⟩ := hex_U
  have hU_card : U.card = n := (Finset.mem_powersetCard.mp hU).2
  let eU : Fin n ≃ U := (U.equivFin.trans (Equiv.cast (congrArg Fin hU_card))).symm
  let H : SimpleGraph (Fin n) := G.comap (fun i => (eU i).1)
  have heU_inj : Function.Injective (fun i : Fin n => (eU i).1) :=
    fun i j h => eU.injective (Subtype.ext h)
  refine ⟨H, ?_, ?_⟩
  · intro s hs hcl
    apply hG_k4 (s.image (fun i => (eU i).1))
    · rw [Finset.card_image_of_injective _ heU_inj, hs]
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact hcl ha hb (fun h => hxy (congrArg (fun i => (eU i).1) h))
  · intro s hind
    by_contra hge
    push_neg at hge
    obtain ⟨s', hs'sub, hs'card⟩ := Finset.exists_subset_card_eq hge
    let I := s'.image (fun i => (eU i).1)
    have hI_in : I ∈ IndepT := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ heU_inj, hs'card]
      · intro x hx y hy hxy hadj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
        exact hind (hs'sub ha) (hs'sub hb) (fun h => hxy (congrArg (fun i => (eU i).1) h)) hadj
    have hI_sub : I ⊆ U := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact (eU a).2
    exact hU_no I hI_in hI_sub

end Sub.S6508
