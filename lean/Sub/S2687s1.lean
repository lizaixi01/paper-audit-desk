import Mathlib
import Audit.A2687
import Audit.A2687s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s1

theorem solution : Audit.A2687.claim_1 ↔ Audit.A2687s1.claim_1 := by
  have hwt_eq : ∀ (f : ℕ → ℝ) (q : ℕ),
      Audit.A2687.weight f q = f q * (Nat.totient q : ℝ) / (q : ℝ) := by
    intro f q
    unfold Audit.A2687.weight
    rw [mul_comm]
  have hwt_clamp : ∀ (ψ : ℕ → ℝ) (q : ℕ),
      Audit.A2687.weight (fun n => if n = 0 then (0 : ℝ) else ψ n) q =
        ψ q * (Nat.totient q : ℝ) / (q : ℝ) := by
    intro ψ q
    unfold Audit.A2687.weight
    by_cases hq : q = 0
    · subst hq
      simp only [Nat.totient_zero, Nat.cast_zero, zero_mul, mul_zero, zero_div]
    · simp only [if_neg hq]; rw [mul_comm]
  have hsol_clamp : ∀ (ψ : ℕ → ℝ) (α : ℝ),
      Audit.A2687.solutionsLe (fun n => if n = 0 then (0 : ℝ) else ψ n) α =
        {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
          abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)} := by
    intro ψ α
    ext p
    simp only [Audit.A2687.solutionsLe, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp, hg, hl⟩
      rw [if_neg (Nat.ne_of_gt hp)] at hl
      exact ⟨hp, hg, hl⟩
    · rintro ⟨hp, hg, hl⟩
      exact ⟨hp, hg, by rwa [if_neg (Nat.one_le_iff_ne_zero.mp hp)]⟩
  have hsol_eq : ∀ (ψ : ℕ → ℝ) (α : ℝ),
      Audit.A2687.solutionsLe ψ α =
        {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
          abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)} := by
    intro ψ α
    ext p
    simp only [Audit.A2687.solutionsLe, Set.mem_setOf_eq]
    exact ⟨fun ⟨hp, hg, hl⟩ => ⟨hp, hg, hl⟩, fun ⟨hp, hg, hl⟩ => ⟨hp, hg, hl⟩⟩
  first
    | (constructor
       · intro h ψ hψ hns
         let ψ' : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else ψ n
         have hψ'_nn : ∀ q : ℕ, 0 ≤ ψ' q := by
           intro q
           dsimp only [ψ']
           by_cases hq : q = 0
           · rw [if_pos hq]
           · rw [if_neg hq]; exact hψ q (Nat.one_le_iff_ne_zero.mpr hq)
         have hns' : ¬ Summable (Audit.A2687.weight ψ') := by
           rwa [funext (hwt_clamp ψ)]
         have hres := h ψ' (by first | exact hψ'_nn | exact fun q _ => hψ'_nn q) hns'
         have htarget :
             {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
               Set.Infinite
                 {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
                   abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)}} =
             Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | (Audit.A2687.solutionsLe ψ' α).Infinite} := by
           ext α
           simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
           rw [← hsol_clamp ψ α]
         rw [htarget]
         first | exact hres | rwa [Set.inter_comm] at hres
       · intro h ψ hψ hns
         have hψ1 : ∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q := by
           first | exact fun q hq => hψ q hq | exact fun q _ => hψ q
         have hns' : ¬ Summable (fun q : ℕ => ψ q * (Nat.totient q : ℝ) / (q : ℝ)) := by
           rwa [← funext (hwt_eq ψ)]
         have hres := h ψ hψ1 hns'
         have htarget :
             {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
               Set.Infinite
                 {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
                   abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)}} =
             Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite} := by
           ext α
           simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
           rw [← hsol_eq ψ α]
         rw [htarget] at hres
         first | exact hres | rwa [Set.inter_comm] at hres)
    | (have hwt_nonneg : ∀ (f : ℕ → ℝ), (∀ q : ℕ, 1 ≤ q → 0 ≤ f q) →
           ∀ q : ℕ, 0 ≤ Audit.A2687.weight f q := by
         intro f hf q
         unfold Audit.A2687.weight
         by_cases hq : q = 0
         · subst hq; simp only [Nat.totient_zero, Nat.cast_zero, zero_mul, zero_div, le_refl]
         · exact div_nonneg
             (mul_nonneg (Nat.cast_nonneg _) (hf q (Nat.one_le_iff_ne_zero.mpr hq)))
             (Nat.cast_nonneg _)
       have hwt_zero : ∀ f : ℕ → ℝ, Audit.A2687.weight f 0 = 0 := by
         intro f
         unfold Audit.A2687.weight
         simp only [Nat.totient_zero, Nat.cast_zero, zero_mul, zero_div]
       have htsum_top_iff : ∀ (f : ℕ → ℝ), (∀ n : ℕ, 0 ≤ f n) →
           ((∑' n : ℕ, ENNReal.ofReal (f n) = ⊤) ↔ ¬ Summable f) := by
         intro f hf
         constructor
         · intro htop hs
           have hle : ∀ s : Finset ℕ,
               ∑ n ∈ s, ENNReal.ofReal (f n) ≤ ENNReal.ofReal (∑' n, f n) := by
             intro s
             rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hf n)]
             exact ENNReal.ofReal_le_ofReal (hs.sum_le_tsum s (fun n _ => hf n))
           have htsum : ∑' n, ENNReal.ofReal (f n) ≤ ENNReal.ofReal (∑' n, f n) :=
             ENNReal.tsum_le_of_sum_le hle
           rw [htop] at htsum
           exact ENNReal.ofReal_ne_top (top_le_iff.mp htsum)
         · intro hns
           by_contra hne
           apply hns
           refine summable_of_sum_range_le hf
             (c := (∑' n : ℕ, ENNReal.ofReal (f n)).toReal) (fun N => ?_)
           have hle : ∑ n ∈ Finset.range N, ENNReal.ofReal (f n) ≤
               ∑' n : ℕ, ENNReal.ofReal (f n) :=
             ENNReal.sum_le_tsum (Finset.range N)
           rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hf n)] at hle
           exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle
       have htend_range_iff : ∀ (f : ℕ → ℝ), (∀ n : ℕ, 0 ≤ f n) →
           (Filter.Tendsto (fun N : ℕ => ∑ q ∈ Finset.range N, f q) Filter.atTop Filter.atTop ↔
             ¬ Summable f) := by
         intro f hf
         constructor
         · intro htend hs
           rcases Filter.tendsto_atTop_atTop.mp htend (∑' q, f q + 1) with ⟨N, hN⟩
           have hge := hN N le_rfl
           have hle : ∑ q ∈ Finset.range N, f q ≤ ∑' q, f q :=
             hs.sum_le_tsum (Finset.range N) (fun n _ => hf n)
           linarith
         · intro hns
           rw [Filter.tendsto_atTop_atTop]
           intro B
           have hex : ∃ N : ℕ, B ≤ ∑ q ∈ Finset.range N, f q := by
             by_contra hno
             apply hns
             refine summable_of_sum_range_le hf (c := B) (fun N => ?_)
             by_contra hgt
             exact hno ⟨N, by linarith⟩
           rcases hex with ⟨N, hN⟩
           refine ⟨N, fun M hM => hN.trans ?_⟩
           exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) (fun n _ _ => hf n)
       have htend_Icc_iff : ∀ (f : ℕ → ℝ), (∀ n : ℕ, 0 ≤ f n) → f 0 = 0 →
           (Filter.Tendsto (fun N : ℕ => ∑ q ∈ Finset.Icc 1 N, f q) Filter.atTop Filter.atTop ↔
             ¬ Summable f) := by
         intro f hf hf0
         have hsum_eq : ∀ N : ℕ, ∑ q ∈ Finset.Icc 1 N, f q = ∑ q ∈ Finset.range (N + 1), f q := by
           intro N
           have h1 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
             ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
           rw [h1, Finset.sum_insert (by simp), hf0, zero_add]
         constructor
         · intro htend hs
           rcases Filter.tendsto_atTop_atTop.mp htend (∑' q, f q + 1) with ⟨N, hN⟩
           have hge := hN N le_rfl
           rw [hsum_eq N] at hge
           have hle : ∑ q ∈ Finset.range (N + 1), f q ≤ ∑' q, f q :=
             hs.sum_le_tsum (Finset.range (N + 1)) (fun n _ => hf n)
           linarith
         · intro hns
           have htr := (htend_range_iff f hf).mpr hns
           rw [Filter.tendsto_atTop_atTop] at htr ⊢
           intro B
           rcases htr B with ⟨N, hN⟩
           refine ⟨N, fun M hM => ?_⟩
           rw [hsum_eq M]
           exact hN (M + 1) (Nat.le_succ_of_le hM)
       have hmeas_sol : ∀ (ψ : ℕ → ℝ),
           MeasurableSet {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite} := by
         intro ψ
         have heq : {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite} =
             ⋂ N : ℕ, ⋃ p : ℤ × ℕ,
               ⋃ (_ : N ≤ p.2 ∧ 0 < p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1),
                 {α : ℝ | |α - (p.1 : ℝ) / (p.2 : ℝ)| ≤ ψ p.2 / (p.2 : ℝ)} := by
           ext α
           simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
           constructor
           · intro hinf N
             by_contra hno
             let B : Finset (ℤ × ℕ) :=
               (Finset.range N).biUnion (fun q =>
                 (Finset.Icc ⌈(q : ℝ) * α - ψ q⌉ ⌊(q : ℝ) * α + ψ q⌋).image (fun a => (a, q)))
             have hsub : Audit.A2687.solutionsLe ψ α ⊆ (B : Set (ℤ × ℕ)) := by
               intro p hp
               simp only [Audit.A2687.solutionsLe, Set.mem_setOf_eq] at hp
               have hlt : p.2 < N := by
                 by_contra hge
                 exact hno ⟨p, ⟨Nat.le_of_not_lt hge, hp.1, hp.2.1⟩, hp.2.2⟩
               have hqpos : (0 : ℝ) < (p.2 : ℝ) := Nat.cast_pos.mpr hp.1
               have hqne : (p.2 : ℝ) ≠ 0 := hqpos.ne'
               have hbounds := abs_le.mp hp.2.2
               have h1 : -(ψ p.2) ≤ (p.2 : ℝ) * α - (p.1 : ℝ) := by
                 have hm := mul_le_mul_of_nonneg_left hbounds.1 hqpos.le
                 have hmul : (p.2 : ℝ) * (-(ψ p.2 / (p.2 : ℝ))) = -(ψ p.2) := by
                   rw [mul_neg, mul_div_cancel₀ _ hqne]
                 have hmul2 : (p.2 : ℝ) * (α - (p.1 : ℝ) / (p.2 : ℝ)) =
                     (p.2 : ℝ) * α - (p.1 : ℝ) := by
                   rw [mul_sub, mul_div_cancel₀ _ hqne]
                 linarith
               have h2 : (p.2 : ℝ) * α - (p.1 : ℝ) ≤ ψ p.2 := by
                 have hm := mul_le_mul_of_nonneg_left hbounds.2 hqpos.le
                 have hmul : (p.2 : ℝ) * (ψ p.2 / (p.2 : ℝ)) = ψ p.2 := mul_div_cancel₀ _ hqne
                 have hmul2 : (p.2 : ℝ) * (α - (p.1 : ℝ) / (p.2 : ℝ)) =
                     (p.2 : ℝ) * α - (p.1 : ℝ) := by
                   rw [mul_sub, mul_div_cancel₀ _ hqne]
                 linarith
               have ha1 : ⌈(p.2 : ℝ) * α - ψ p.2⌉ ≤ p.1 := Int.ceil_le.mpr (by linarith)
               have ha2 : p.1 ≤ ⌊(p.2 : ℝ) * α + ψ p.2⌋ := Int.le_floor.mpr (by linarith)
               rw [Finset.mem_coe]
               refine Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_range.mpr hlt, ?_⟩
               exact Finset.mem_image.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨ha1, ha2⟩, rfl⟩
             exact hinf ((Finset.finite_toSet B).subset hsub)
           · intro hall hfin
             let M : ℕ := (hfin.toFinset.image Prod.snd).sup id
             rcases hall (M + 1) with ⟨p, ⟨hge, hp, hg⟩, hle⟩
             have hmem : p.2 ∈ hfin.toFinset.image Prod.snd :=
               Finset.mem_image.mpr ⟨p, hfin.mem_toFinset.mpr ⟨hp, hg, hle⟩, rfl⟩
             have hleM : p.2 ≤ M := Finset.le_sup (f := id) hmem
             exact Nat.not_lt_of_ge hleM (Nat.lt_of_lt_of_le (Nat.lt_succ_self M) hge)
         rw [heq]
         refine MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
           MeasurableSet.iUnion fun _ => ?_
         exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
           continuous_const).measurableSet
       have hvol_Icc_eq : ∀ S : Set ℝ, MeasurableSet S →
           (MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ S) = 1 ↔
             MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ S) = 0) := by
         intro S hS
         have hunion : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ S) +
             MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ S) = 1 := by
           rw [← MeasureTheory.measure_union
             (Set.disjoint_left.mpr (fun _ ⟨_, h1⟩ ⟨_, h2⟩ => h2 h1))
             (measurableSet_Icc.diff hS)]
           have hs : (Set.Icc (0 : ℝ) 1 ∩ S) ∪ (Set.Icc (0 : ℝ) 1 \ S) = Set.Icc (0 : ℝ) 1 := by
             ext x; by_cases hx : x ∈ S <;> simp [hx]
           rw [hs, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
         constructor
         · intro h1
           rw [h1] at hunion
           exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rwa [add_zero])
         · intro h0
           rwa [h0, add_zero] at hunion
       have hvol_sub : ∀ (I S : Set ℝ), Set.Ioo (0 : ℝ) 1 ⊆ I → I ⊆ Set.Icc (0 : ℝ) 1 →
           MeasureTheory.volume (I ∩ S) = MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ S) := by
         intro I S hlo hhi
         refine le_antisymm (MeasureTheory.measure_mono (fun _ ⟨h1, h2⟩ => ⟨hhi h1, h2⟩)) ?_
         have hdiff_Ioo : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1) = 0 := by
           refine (hvol_Icc_eq (Set.Ioo (0 : ℝ) 1) measurableSet_Ioo).mp ?_
           rw [Set.inter_eq_self_of_subset_right Set.Ioo_subset_Icc_self,
             Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
         have hdiff0 : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ I) = 0 :=
           MeasureTheory.measure_mono_null (fun _ ⟨h1, h2⟩ => ⟨h1, fun h => h2 (hlo h)⟩) hdiff_Ioo
         have hcov : Set.Icc (0 : ℝ) 1 ∩ S ⊆ (I ∩ S) ∪ (Set.Icc (0 : ℝ) 1 \ I) := by
           intro x ⟨hxI, hxS⟩
           by_cases hx : x ∈ I
           · exact Or.inl ⟨hx, hxS⟩
           · exact Or.inr ⟨hxI, hx⟩
         calc MeasureTheory.volume (Set.Icc (0 : ℝ) 1 ∩ S)
             ≤ MeasureTheory.volume ((I ∩ S) ∪ (Set.Icc (0 : ℝ) 1 \ I)) :=
               MeasureTheory.measure_mono hcov
           _ ≤ MeasureTheory.volume (I ∩ S) + MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ I) :=
               MeasureTheory.measure_union_le _ _
           _ = MeasureTheory.volume (I ∩ S) := by rw [hdiff0, add_zero]
       have hper : ∀ (ψ : ℕ → ℝ) (k : ℤ) (α : ℝ),
           (Audit.A2687.solutionsLe ψ (α + (k : ℝ))).Infinite ↔
             (Audit.A2687.solutionsLe ψ α).Infinite := by
         have hstep : ∀ (ψ : ℕ → ℝ) (k : ℤ) (α : ℝ),
             (Audit.A2687.solutionsLe ψ α).Infinite →
               (Audit.A2687.solutionsLe ψ (α + (k : ℝ))).Infinite := by
           intro ψ k α hinf
           let f : ℤ × ℕ → ℤ × ℕ := fun p => (p.1 + k * (p.2 : ℤ), p.2)
           have hinj : Function.Injective f := by
             intro p q hpq
             have h2 : p.2 = q.2 := congrArg Prod.snd hpq
             have h1 : p.1 + k * (p.2 : ℤ) = q.1 + k * (q.2 : ℤ) := congrArg Prod.fst hpq
             exact Prod.ext (by rw [h2] at h1; omega) h2
           have hmaps : Set.MapsTo f (Audit.A2687.solutionsLe ψ α)
               (Audit.A2687.solutionsLe ψ (α + (k : ℝ))) := by
             intro p hp
             simp only [Audit.A2687.solutionsLe, Set.mem_setOf_eq] at hp ⊢
             have hqne : (p.2 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.1).ne'
             have hgcd : Int.gcd (p.1 + k * (p.2 : ℤ)) (p.2 : ℤ) = Int.gcd p.1 (p.2 : ℤ) := by
               have hsub : ∀ (a b c : ℤ), Int.gcd (a + c * b) b ∣ Int.gcd a b := by
                 intro a b c
                 rw [← Int.natCast_dvd_natCast]
                 refine Int.dvd_gcd ?_ (by first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _)
                 have h1 : (Int.gcd (a + c * b) b : ℤ) ∣ a + c * b := by
                   first | exact Int.gcd_dvd_left | exact Int.gcd_dvd_left _ _
                 have h2 : (Int.gcd (a + c * b) b : ℤ) ∣ b := by
                   first | exact Int.gcd_dvd_right | exact Int.gcd_dvd_right _ _
                 have hd := dvd_sub h1 (dvd_mul_of_dvd_right h2 c)
                 rwa [add_sub_cancel_right] at hd
               refine Nat.dvd_antisymm (hsub p.1 (p.2 : ℤ) k) ?_
               have h := hsub (p.1 + k * (p.2 : ℤ)) (p.2 : ℤ) (-k)
               have heq : p.1 + k * (p.2 : ℤ) + (-k) * (p.2 : ℤ) = p.1 := by ring
               rwa [heq] at h
             have hcalc : (α + (k : ℝ)) - ((p.1 + k * (p.2 : ℤ) : ℤ) : ℝ) / (p.2 : ℝ) =
                 α - (p.1 : ℝ) / (p.2 : ℝ) := by
               push_cast
               rw [add_div, mul_div_cancel_right₀ _ hqne]
               ring
             refine ⟨hp.1, by rw [hgcd]; exact hp.2.1, ?_⟩
             simpa only [hcalc] using hp.2.2
           exact (hinf.image (hinj.injOn)).mono hmaps.image_subset
         intro ψ k α
         refine ⟨fun h => ?_, hstep ψ k α⟩
         have h2 := hstep ψ (-k) (α + (k : ℝ)) h
         have heq : α + (k : ℝ) + ((-k : ℤ) : ℝ) = α := by push_cast; ring
         rwa [heq] at h2
       constructor
       · intro h ψ hψ hns
         let ψ' : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else ψ n
         have hψ'_nn : ∀ q : ℕ, 0 ≤ ψ' q := by
           intro q
           dsimp only [ψ']
           by_cases hq : q = 0
           · rw [if_pos hq]
           · rw [if_neg hq]; exact hψ q (Nat.one_le_iff_ne_zero.mpr hq)
         have hwnn : ∀ q : ℕ, 0 ≤ Audit.A2687.weight ψ' q :=
           hwt_nonneg ψ' (fun q _ => hψ'_nn q)
         have hns' : ¬ Summable (Audit.A2687.weight ψ') := by
           rwa [funext (hwt_clamp ψ)]
         have hres := h ψ'
           (by first | exact hψ'_nn | exact fun q _ => hψ'_nn q)
           (by first
             | exact hns'
             | rwa [funext (fun q => (hwt_eq ψ' q).symm.trans (hwt_clamp ψ q))]
             | exact (htsum_top_iff (Audit.A2687.weight ψ') hwnn).mpr hns'
             | exact (htend_Icc_iff (Audit.A2687.weight ψ') hwnn (hwt_zero ψ')).mpr hns'
             | exact (htend_range_iff (Audit.A2687.weight ψ') hwnn).mpr hns')
         have htarget :
             {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
               Set.Infinite
                 {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
                   abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)}} =
             Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | (Audit.A2687.solutionsLe ψ' α).Infinite} := by
           ext α
           simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
           rw [← hsol_clamp ψ α]
         rw [htarget]
         first
           | exact hres
           | rwa [Set.inter_comm] at hres
           | exact (hvol_Icc_eq _ (hmeas_sol ψ')).mpr hres
           | (rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc, MeasureTheory.ae_iff] at hres
              have hd : {α : ℝ | ¬ (α ∈ Set.Icc (0 : ℝ) 1 →
                  (Audit.A2687.solutionsLe ψ' α).Infinite)} =
                Set.Icc (0 : ℝ) 1 \ {α : ℝ | (Audit.A2687.solutionsLe ψ' α).Infinite} := by
                ext α; simp only [Set.mem_setOf_eq, Set.mem_diff, not_imp]
              rw [hd] at hres
              exact (hvol_Icc_eq _ (hmeas_sol ψ')).mpr hres)
           | (try rw [MeasureTheory.ae_iff] at hres
              exact (hvol_Icc_eq _ (hmeas_sol ψ')).mpr
                (MeasureTheory.measure_mono_null (fun _ hx => hx.2) hres))
           | (rw [hvol_sub (Set.Ico (0 : ℝ) 1) _ Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self]
                at hres
              exact hres)
           | (rw [hvol_sub (Set.Ioo (0 : ℝ) 1) _ subset_rfl Set.Ioo_subset_Icc_self] at hres
              exact hres)
           | (rw [hvol_sub (Set.Ioc (0 : ℝ) 1) _ Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self]
                at hres
              exact hres)
       · intro h ψ hψ hns
         have hψ1 : ∀ q : ℕ, 1 ≤ q → 0 ≤ ψ q := by
           first | exact fun q hq => hψ q hq | exact fun q _ => hψ q
         have hwnn : ∀ q : ℕ, 0 ≤ Audit.A2687.weight ψ q := hwt_nonneg ψ hψ1
         have hns_w : ¬ Summable (Audit.A2687.weight ψ) := by
           first
             | exact hns
             | rwa [funext (hwt_eq ψ)] at hns
             | exact (htsum_top_iff (Audit.A2687.weight ψ) hwnn).mp hns
             | exact (htend_Icc_iff (Audit.A2687.weight ψ) hwnn (hwt_zero ψ)).mp hns
             | exact (htend_range_iff (Audit.A2687.weight ψ) hwnn).mp hns
         have hns_s1 : ¬ Summable (fun q : ℕ => ψ q * (Nat.totient q : ℝ) / (q : ℝ)) := by
           rwa [← funext (hwt_eq ψ)]
         have hres := h ψ hψ1 hns_s1
         have htarget :
             {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
               Set.Infinite
                 {p : ℤ × ℕ | 1 ≤ p.2 ∧ Int.gcd p.1 (p.2 : ℤ) = 1 ∧
                   abs (α - (p.1 : ℝ) / (p.2 : ℝ)) ≤ ψ p.2 / (p.2 : ℝ)}} =
             Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite} := by
           ext α
           simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
           rw [← hsol_eq ψ α]
         rw [htarget] at hres
         first
           | exact hres
           | rwa [Set.inter_comm] at hres
           | exact (hvol_Icc_eq _ (hmeas_sol ψ)).mp hres
           | (rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc, MeasureTheory.ae_iff]
              have hd : {α : ℝ | ¬ (α ∈ Set.Icc (0 : ℝ) 1 →
                  (Audit.A2687.solutionsLe ψ α).Infinite)} =
                Set.Icc (0 : ℝ) 1 \ {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite} := by
                ext α; simp only [Set.mem_setOf_eq, Set.mem_diff, not_imp]
              rw [hd]
              exact (hvol_Icc_eq _ (hmeas_sol ψ)).mp hres)
           | (try rw [MeasureTheory.ae_iff]
              have hdiff0 : MeasureTheory.volume
                  (Set.Icc (0 : ℝ) 1 \ {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite}) = 0 :=
                (hvol_Icc_eq _ (hmeas_sol ψ)).mp hres
              have hcov : {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite}ᶜ ⊆
                  ⋃ k : ℤ, (fun x : ℝ => x + -(k : ℝ)) ⁻¹'
                    (Set.Icc (0 : ℝ) 1 \ {α : ℝ | (Audit.A2687.solutionsLe ψ α).Infinite}) := by
                intro α hα
                refine Set.mem_iUnion.mpr ⟨⌊α⌋, ?_⟩
                refine ⟨⟨by linarith [Int.floor_le α], by linarith [Int.lt_floor_add_one α]⟩, ?_⟩
                intro hmem
                have hback := (hper ψ ⌊α⌋ (α + -(⌊α⌋ : ℝ))).mpr hmem
                have heq : α + -(⌊α⌋ : ℝ) + (⌊α⌋ : ℝ) = α := by ring
                rw [heq] at hback
                exact hα hback
              exact MeasureTheory.measure_mono_null hcov
                (MeasureTheory.measure_iUnion_null fun k => by
                  rw [MeasureTheory.measure_preimage_add_right]
                  exact hdiff0))
           | (rw [hvol_sub (Set.Ico (0 : ℝ) 1) _ Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self]
              exact hres)
           | (rw [hvol_sub (Set.Ioo (0 : ℝ) 1) _ subset_rfl Set.Ioo_subset_Icc_self]
              exact hres)
           | (rw [hvol_sub (Set.Ioc (0 : ℝ) 1) _ Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self]
              exact hres))

end Sub.S2687s1
