import Mathlib
import Audit.A9080

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11403

open Finset

noncomputable def pcKernel (u v : ℕ) : ℝ :=
  (Nat.gcd u v : ℝ) / (max u v : ℕ)

def pcGcdEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ (S : Finset ℕ), (∀ n ∈ S, 0 < n) → ∀ w : ℕ → ℝ, (∀ n ∈ S, 0 ≤ w n) →
    (∑ u ∈ S, ∑ v ∈ S, w u * w v * pcKernel u v) ≤
      C * (S.card : ℝ) ^ δ * (∑ u ∈ S, (w u)^2)

open Audit.A9080 Filter MeasureTheory Finset
open scoped Topology ENNReal

noncomputable def pcHit (u : ℕ) (t α : ℝ) : ℝ := by
  classical
  exact if nearestDist (α * u) ≤ t then 1 else 0

def pcHitEstimate : Prop :=
  ∀ u v : ℕ, 0 < u → 0 < v → ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
    Measurable (pcHit u t) ∧
    (∫ α in Set.Icc (0 : ℝ) 1, pcHit u t α) = 2*t ∧
    (∫ α in Set.Icc (0 : ℝ) 1, pcHit u t α * pcHit v t α)
      ≤ 4*t^2 + 4*t*pcKernel u v

def pcHyp (a : ℕ → ℤ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (additiveEnergy (truncation a N) : ℝ) ≤ C * (N : ℝ) ^ (3 - ε)

def pcGrowth (a : ℕ → ℤ) (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |(a (n + 1) : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ d

def pcBad (a : ℕ → ℤ) (s t : ℝ) (N : ℕ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) 1 | t ≤ |pairCorrelation a s N x - 2*s|}

def pcTail (a : ℕ → ℤ) (ε : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 < t → ∀ b : ℝ, 0 < b → b < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      volume (pcBad a s t N) ≤ ENNReal.ofReal (C * (N : ℝ)^(-b))

def pcVarEstimate : Prop :=
  pcGcdEstimate → pcHitEstimate →
  ∀ (a : ℕ → ℤ), distinctPositive a → ∀ ε : ℝ, 0 < ε → pcHyp a ε →
    ε ≤ 1 ∧ pcTail a ε

def pcInterpolation : Prop :=
  ∀ (a : ℕ → ℤ) (p : ℕ), 0 < p → ∀ x : ℝ,
    (∀ q : ℚ, 0 ≤ q →
      Tendsto (fun k : ℕ => pairCorrelation a (q : ℝ) (k^p) x)
        atTop (𝓝 (2 * (q : ℝ)))) →
    poissonian a x

def pcFullMeasure : Prop :=
  pcInterpolation → ∀ (a : ℕ → ℤ) (ε : ℝ), 0 < ε → ε ≤ 1 → pcTail a ε →
    almostAllUnit (poissonian a)

def pcDimension : Prop :=
  pcInterpolation → ∀ (a : ℕ → ℤ) (ε d : ℝ), 0 < ε → ε ≤ 1 → 0 < d →
    pcTail a ε → pcGrowth a d →
      (dimH {x : ℝ | ¬ poissonian a x}).toReal ≤ (d + 3 - ε) / (d + 3)

def pcgRat (m u v : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 m) ×ˢ (Icc 1 m)).filter fun p => u * p.1 = v * p.2

theorem pcgRat_mem {m u v a b : ℕ} :
    (a, b) ∈ pcgRat m u v ↔
      ((1 ≤ a ∧ a ≤ m) ∧ (1 ≤ b ∧ b ≤ m)) ∧ u * a = v * b := by
  simp only [pcgRat, mem_filter, mem_product, mem_Icc]

noncomputable def pcgH (m u v : ℕ) : ℝ :=
  ∑ p ∈ pcgRat m u v, (p.1 : ℝ)⁻¹

theorem pcgH_nonneg (m u v : ℕ) : 0 ≤ pcgH m u v :=
  sum_nonneg fun _ _ => by positivity

def pcgLinks (S : Finset ℕ) (m u v : ℕ) :
    Finset (Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
  S.sigma fun x => (pcgRat m u x) ×ˢ (pcgRat m x v)

def pcgSplits (m u v : ℕ) : Finset (Σ _ : ℕ × ℕ, ℕ × ℕ) :=
  (pcgRat m u v).sigma fun p => p.1.divisors ×ˢ p.2.divisors

def pcgEncode (z : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :
    Σ _ : ℕ × ℕ, ℕ × ℕ :=
  ⟨(z.2.1.1 * z.2.2.1, z.2.1.2 * z.2.2.2), z.2.1⟩

theorem pcgEncode_mem (S : Finset ℕ) (m u v : ℕ) :
    (pcgLinks S m u v).image pcgEncode ⊆ pcgSplits (m*m) u v := by
  intro p hp
  obtain ⟨⟨x, ⟨a,b⟩, c,d⟩, hz, rfl⟩ := mem_image.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_sigma.mp hz).2
  obtain ⟨⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩, hux⟩ := pcgRat_mem.mp h₁
  obtain ⟨⟨⟨hc,hc'⟩,⟨hd,hd'⟩⟩, hxv⟩ := pcgRat_mem.mp h₂
  have hac : 0 < a*c := Nat.mul_pos ha hc
  have hbd : 0 < b*d := Nat.mul_pos hb hd
  refine mem_sigma.mpr ⟨pcgRat_mem.mpr ⟨⟨⟨hac,Nat.mul_le_mul ha' hc'⟩,
    ⟨hbd,Nat.mul_le_mul hb' hd'⟩⟩, ?_⟩,
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a c, hac.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right b d, hbd.ne'⟩⟩⟩
  change u * (a*c) = v * (b*d)
  rw [← mul_assoc, hux, mul_right_comm x b c, hxv, mul_assoc, mul_comm d b]

theorem pcgEncode_inj (S : Finset ℕ) (m u v : ℕ) :
    Set.InjOn pcgEncode (pcgLinks S m u v) := by
  rintro ⟨x, ⟨a,b⟩, c,d⟩ hx ⟨y, ⟨A,B⟩, C,D⟩ hy he
  obtain ⟨⟨⟨ha,_⟩,⟨hb,_⟩⟩, hux⟩ :=
    pcgRat_mem.mp (mem_product.mp (mem_sigma.mp hx).2).1
  have huy := (pcgRat_mem.mp (mem_product.mp (mem_sigma.mp hy).2).1).2
  have h₁ : (a,b) = (A,B) := congrArg (fun t : Σ _ : ℕ × ℕ, ℕ × ℕ => t.2) he
  have h₂ : (a*c,b*d) = (A*C,B*D) := congrArg Sigma.fst he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  have hxy : x = y := Nat.eq_of_mul_eq_mul_right hb (hux.symm.trans huy)
  have hc : c = C := Nat.eq_of_mul_eq_mul_left ha (Prod.mk.inj h₂).1
  have hd : d = D := Nat.eq_of_mul_eq_mul_left hb (Prod.mk.inj h₂).2
  rw [hxy,hc,hd]

theorem pcgLinks_weight (S : Finset ℕ) (m u v : ℕ) :
    (∑ x ∈ S, pcgH m u x * pcgH m x v) =
      ∑ z ∈ pcgLinks S m u v, ((z.2.1.1 : ℝ)⁻¹ * (z.2.2.1 : ℝ)⁻¹) := by
  rw [pcgLinks, sum_sigma]
  apply sum_congr rfl
  intro x _
  rw [pcgH, pcgH, sum_mul_sum, sum_product]

theorem pcgLinks_le (S : Finset ℕ) (m u v : ℕ) :
    (∑ x ∈ S, pcgH m u x * pcgH m x v) ≤
      ∑ p ∈ pcgSplits (m*m) u v, (p.1.1 : ℝ)⁻¹ := by
  rw [pcgLinks_weight]
  apply sum_le_sum_of_injOn pcgEncode (pcgEncode_inj S m u v) (pcgEncode_mem S m u v)
  · intro z _
    simp only [pcgEncode, Nat.cast_mul, mul_inv]
    exact le_rfl
  · intro p _ _
    positivity

theorem pcgH_square (S : Finset ℕ) (m u v : ℕ) (D : ℝ)
    (hD : ∀ a : ℕ, 1 ≤ a → a ≤ m*m → (a.divisors.card : ℝ) ≤ D) :
    (∑ x ∈ S, pcgH m u x * pcgH m x v) ≤ D^2 * pcgH (m*m) u v := by
  refine (pcgLinks_le S m u v).trans ?_
  rw [pcgSplits, sum_sigma, pcgH, mul_sum]
  apply sum_le_sum
  rintro ⟨a,b⟩ hp
  obtain ⟨⟨⟨ha,ha'⟩, ⟨hb,hb'⟩⟩,_⟩ := pcgRat_mem.mp hp
  simp only [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hD a ha ha') (hD b hb hb') (by positivity)
      ((Nat.cast_nonneg _).trans (hD a ha ha'))) (by positivity)

theorem pcgH_harmonic (m u v : ℕ) (hv : 0 < v) :
    pcgH m u v ≤ ∑ a ∈ Icc 1 m, (a : ℝ)⁻¹ := by
  unfold pcgH
  apply sum_le_sum_of_injOn Prod.fst
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    change a = c at he
    subst c
    have h : b = d := Nat.eq_of_mul_eq_mul_left hv
      ((pcgRat_mem.mp hp).2.symm.trans (pcgRat_mem.mp hq).2)
    rw [h]
  · intro a ha
    obtain ⟨⟨b,c⟩, hp, rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr (pcgRat_mem.mp hp).1.1
  · intro _ _
    exact le_rfl
  · intro _ _ _
    positivity

theorem pcgH_log (m : ℕ) (hm : 0 < m) :
    (∑ a ∈ Icc 1 m, (a : ℝ)⁻¹) ≤ 1 + Real.log m := by
  change 1 ≤ m at hm
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one]
    have hx : 0 < (m : ℝ) := by exact_mod_cast hm
    have hy : 0 < (m : ℝ) + 1 := by positivity
    have ht := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at ht
    have he : (m : ℝ) / (m + 1) - 1 = -((m : ℝ)+1)⁻¹ := by
      field_simp
      ring
    rw [he] at ht
    linarith

theorem pcgH_bound (m u v : ℕ) (hm : 0 < m) (hv : 0 < v)
    (η : ℝ) (hη : 0 < η) :
    pcgH m u v ≤ (1 + η⁻¹) * (m : ℝ)^η := by
  refine (pcgH_harmonic m u v hv).trans ((pcgH_log m hm).trans ?_)
  have h₁ := Real.one_le_rpow (show (1 : ℝ) ≤ m by exact_mod_cast hm) hη.le
  have h₂ := Real.log_natCast_le_rpow_div m hη
  rw [div_eq_mul_inv] at h₂
  rw [add_mul, one_mul, mul_comm η⁻¹]
  exact add_le_add h₁ h₂

theorem pcg_parameters (δ : ℝ) (hδ : 0 < δ) :
    ∃ j : ℕ, 1 < δ * ((2^j : ℕ) : ℝ) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨j, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  exact (div_lt_iff₀ hδ).mp hj

theorem pcg_eta (δ : ℝ) (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hδ : 1 < δ * k) :
    ∃ η : ℝ, 0 < η ∧ 1 + ((k : ℝ) * η) * l = δ * k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  refine ⟨(δ*k-1) / ((k : ℝ)*l), div_pos (sub_pos.mpr hδ) (mul_pos hk' hl'), ?_⟩
  rw [mul_right_comm (k : ℝ), mul_div_cancel₀ _ (mul_pos hk' hl').ne']
  ring

theorem pcg_scale (δ η G : ℝ) (k l n : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hG : 1 ≤ G) (he : 1 + ((k : ℝ) * η) * l = δ * k) :
    (n : ℝ) * (G * ((n^k : ℕ) : ℝ)^η)^l ≤ (G^l * (n : ℝ)^δ)^k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : G^l ≤ (G^l)^k := le_self_pow₀ (one_le_pow₀ hG) hk.ne'
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul hn'.le, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hn'.le, ← Real.rpow_mul_natCast hn'.le, ← he,
    Real.rpow_add hn', Real.rpow_one, mul_left_comm]
  exact mul_le_mul_of_nonneg_right hg (by positivity)

theorem pcgd_prod (s : Finset ℕ) (f : ℕ → ℕ) (η : ℝ) :
    (∏ p ∈ s, (f p : ℝ) ^ η) = ((∏ p ∈ s, f p : ℕ) : ℝ) ^ η := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]

theorem pcgd_local (η a : ℝ) (p e : ℕ) (ha : 1 ≤ a)
    (hs : 1 ≤ a * ((p : ℝ) ^ η - 1)) :
    ((e + 1 : ℕ) : ℝ) ≤ a * ((p ^ e : ℕ) : ℝ) ^ η := by
  have hp : -1 ≤ (p : ℝ) ^ η :=
    (neg_nonpos.mpr zero_le_one).trans (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc
    ((e + 1 : ℕ) : ℝ) = 1 + (e : ℝ) * 1 := by
      rw [Nat.cast_add, Nat.cast_one, mul_one, add_comm]
    _ ≤ a + (e : ℝ) * (a * ((p : ℝ) ^ η - 1)) :=
      add_le_add ha (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg e))
    _ = a * (1 + (e : ℝ) * ((p : ℝ) ^ η - 1)) := by
      rw [mul_add, mul_one, mul_left_comm (e : ℝ)]
    _ ≤ a * ((p : ℝ) ^ η) ^ e :=
      mul_le_mul_of_nonneg_left (one_add_mul_sub_le_pow hp e) (zero_le_one.trans ha)
    _ = a * ((p ^ e : ℕ) : ℝ) ^ η := by
      rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _)]

theorem pcg_div (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℕ, 0 < x → ((Nat.divisors x).card : ℝ) ≤ C * (x : ℝ) ^ η := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ η⁻¹)
  let A : ℝ := max 1 (1 / ((2 : ℝ) ^ η - 1))
  have hA : 1 ≤ A := le_max_left _ _
  let f : ℕ → ℝ := fun p => if p < N then A else 1
  have hf (p : ℕ) : 1 ≤ f p := by
    dsimp [f]
    split
    · exact hA
    · exact le_rfl
  have hs (p : ℕ) (hp : 2 ≤ p) : 1 ≤ f p * ((p : ℝ) ^ η - 1) := by
    dsimp [f]
    split
    · have hd := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hη)
      have hA' : 1 ≤ A * ((2 : ℝ) ^ η - 1) := (div_le_iff₀ hd).mp (le_max_right _ _)
      exact hA'.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by exact_mod_cast hp) hη.le) le_rfl) (zero_le_one.trans hA))
    · rename_i h
      have hnp : ((2 : ℝ) ^ η⁻¹) ≤ (p : ℝ) := hN.trans (Nat.cast_le.mpr (le_of_not_gt h))
      have hpow := Real.rpow_le_rpow (by positivity) hnp hη.le
      rw [Real.rpow_inv_rpow (by norm_num) hη.ne'] at hpow
      rw [one_mul, le_sub_iff_add_le, one_add_one_eq_two]
      exact hpow
  refine ⟨A ^ N, one_le_pow₀ hA, fun x hx => ?_⟩
  have hfprod : (∏ p ∈ x.primeFactors, f p) ≤ A ^ N := by
    have hsub : x.primeFactors.filter (fun p => p < N) ⊆ Finset.range N :=
      fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    dsimp [f]
    rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hA ((Finset.card_le_card hsub).trans_eq (Finset.card_range N))
  rw [Nat.card_divisors hx.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ x.primeFactors, f p * ((p ^ x.factorization p : ℕ) : ℝ) ^ η :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p hp =>
        pcgd_local η (f p) p (x.factorization p) (hf p) (hs p (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = (∏ p ∈ x.primeFactors, f p) * (x : ℝ) ^ η := by
      rw [Finset.prod_mul_distrib, pcgd_prod, ← Nat.prod_primeFactors_pow_factorization hx.ne']
    _ ≤ A ^ N * (x : ℝ) ^ η :=
      mul_le_mul_of_nonneg_right hfprod (Real.rpow_nonneg (Nat.cast_nonneg _) _)

noncomputable def pcgB (n u v : ℕ) : ℝ :=
  if pcKernel u v < (n : ℝ)⁻¹ then 0 else pcKernel u v

theorem pcgB_symm (n u v : ℕ) : pcgB n u v = pcgB n v u := by
  unfold pcgB pcKernel
  rw [Nat.gcd_comm u v, max_comm u v]

theorem pcgB_nonneg (n u v : ℕ) : 0 ≤ pcgB n u v := by
  unfold pcgB pcKernel
  split
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pcgB_edge (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (hv : 0 < v)
    (h : pcgB n u v ≠ 0) :
    ∃ a ∈ Finset.Icc 1 n, ∃ b ∈ Finset.Icc 1 n,
      u * a = v * b ∧ pcgB n u v ≤ (a : ℝ)⁻¹ := by
  have hkeep : ¬ pcKernel u v < (n : ℝ)⁻¹ := by
    intro hc
    exact h (by rw [pcgB, ite_eq_left hc])
  have hm : 0 < ((max u v : ℕ) : ℝ) := by
    exact_mod_cast (hu.trans_le (le_max_left u v))
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmax : max u v ≤ u.gcd v * n := by
    have ht := le_of_not_gt hkeep
    rw [← one_div, pcKernel, div_le_div_iff₀ hr hm, one_mul] at ht
    exact_mod_cast ht
  let a := v / u.gcd v
  let b := u / u.gcd v
  have hg := Nat.gcd_pos_of_pos_left v hu
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_right u hv
  have hb : 0 < b := Nat.div_gcd_pos_of_pos_left v hu
  have hga : u.gcd v * a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hgb : u.gcd v * b = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hva : u.gcd v * a ≤ max u v := hga.le.trans (le_max_right _ _)
  have hub : u.gcd v * b ≤ max u v := hgb.le.trans (le_max_left _ _)
  refine ⟨a, Finset.mem_Icc.mpr ⟨ha, Nat.le_of_mul_le_mul_left (hva.trans hmax) hg⟩,
    b, Finset.mem_Icc.mpr ⟨hb, Nat.le_of_mul_le_mul_left (hub.trans hmax) hg⟩, ?_, ?_⟩
  · calc
      u * a = (u.gcd v * b) * a := congrArg (· * a) hgb.symm
      _ = (u.gcd v * a) * b := mul_right_comm _ _ _
      _ = v * b := congrArg (· * b) hga
  · have har : 0 < (a : ℝ) := by exact_mod_cast ha
    rw [pcgB, ite_eq_right hkeep, pcKernel, ← one_div, div_le_div_iff₀ hm har, one_mul]
    exact_mod_cast hva

theorem pcgB_cut (S : Finset ℕ) (hn : 0 < S.card) (w : ℕ → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    (∑ u ∈ S, ∑ v ∈ S, w u * w v * pcKernel u v) ≤
      (∑ u ∈ S, ∑ v ∈ S, w u * w v * pcgB S.card u v) + (∑ u ∈ S, (w u)^2) := by
  have hr : 0 < (S.card : ℝ) := by exact_mod_cast hn
  have hc : (∑ u ∈ S, w u)^2 ≤ (∑ u ∈ S, (w u)^2) * (S.card : ℝ) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S w (fun _ => (1 : ℝ))
  have ht : (∑ u ∈ S, ∑ v ∈ S, w u * w v * (S.card : ℝ)⁻¹) ≤
      (∑ u ∈ S, (w u)^2) := by
    rw [← div_le_iff₀ hr, sq, div_eq_mul_inv, Finset.sum_mul] at hc
    simpa only [Finset.sum_mul, Finset.mul_sum] using hc
  refine le_trans ?_ (add_le_add_right ht _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw u hu) (hw v hv))
  unfold pcgB
  split
  next h => exact le_trans h.le (le_add_of_nonneg_left le_rfl)
  next => exact le_add_of_nonneg_right (inv_nonneg.mpr hr.le)

noncomputable def pcgPow (S : Finset ℕ) (B : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => B
  | j + 1 => fun u v => ∑ x ∈ S, pcgPow S B j u x * pcgPow S B j x v

theorem pcgp_symm (S : Finset ℕ) (B : ℕ → ℕ → ℝ)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, B u v = B v u) (j : ℕ) :
    ∀ u ∈ S, ∀ v ∈ S, pcgPow S B j u v = pcgPow S B j v u := by
  induction j with
  | zero => simpa only [pcgPow] using hsymm
  | succ j ih =>
    intro u hu v hv
    simp only [pcgPow]
    refine sum_congr rfl fun x hx => ?_
    rw [ih u hu x hx, ih x hx v hv, mul_comm]

theorem pcgp_cs (S : Finset ℕ) (B : ℕ → ℕ → ℝ)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, B u v = B v u) (w : ℕ → ℝ) :
    (∑ u ∈ S, ∑ v ∈ S, w u * w v * B u v)^2 ≤
      (∑ u ∈ S, (w u)^2) *
      (∑ u ∈ S, ∑ v ∈ S, w u * w v * (∑ x ∈ S, B u x * B x v)) := by
  have he :
      (∑ x ∈ S, (∑ u ∈ S, w u * B x u)^2) =
      ∑ u ∈ S, ∑ v ∈ S, w u * w v * (∑ x ∈ S, B u x * B x v) := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hsymm x hx u hu, mul_mul_mul_comm]
  rw [← he]
  simpa only [mul_sum, mul_assoc] using
    sum_mul_sq_le_sq_mul_sq S w (fun x => ∑ v ∈ S, w v * B x v)

theorem pcgp_top (S : Finset ℕ) (B : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ u ∈ S, ∀ v ∈ S, B u v ≤ M) :
    (∑ u ∈ S, ∑ v ∈ S, w u * w v * B u v) ≤
      (S.card : ℝ) * M * (∑ u ∈ S, (w u)^2) := by
  have hc : (∑ u ∈ S, w u)^2 ≤ (S.card : ℝ) * (∑ u ∈ S, (w u)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w
  calc
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, w u * w v * M :=
      sum_le_sum fun u hu => sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (hb u hu v hv) (mul_nonneg (hw u hu) (hw v hv))
    _ = (∑ u ∈ S, w u)^2 * M := by rw [sq, sum_mul_sum]; simp only [sum_mul]
    _ ≤ ((S.card : ℝ) * (∑ u ∈ S, (w u)^2)) * M :=
      mul_le_mul_of_nonneg_right hc hM
    _ = _ := mul_right_comm _ _ _

theorem pcg_power (S : Finset ℕ) (B : ℕ → ℕ → ℝ)
    (hsymm : ∀ u ∈ S, ∀ v ∈ S, B u v = B v u)
    (w : ℕ → ℝ) (hw : ∀ u ∈ S, 0 ≤ w u)
    (j : ℕ) (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hb : ∀ u ∈ S, ∀ v ∈ S, pcgPow S B j u v ≤ M)
    (hm : (S.card : ℝ) * M ≤ R ^ (2^j : ℕ)) :
    (∑ u ∈ S, ∑ v ∈ S, w u * w v * B u v) ≤ R * (∑ u ∈ S, (w u)^2) := by
  have hw2 : 0 ≤ ∑ u ∈ S, (w u)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht := (pcgp_top S (pcgPow S B j) w hw M hM hb).trans
    (mul_le_mul_of_nonneg_right hm hw2)
  clear hb hm
  induction j with
  | zero => simpa only [pcgPow, pow_zero, pow_one] using ht
  | succ j ih =>
    apply ih
    have hc := pcgp_cs S (pcgPow S B j) (pcgp_symm S B hsymm j) w
    simp only [pcgPow] at ht
    refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg hR _) hw2)
    refine hc.trans ((mul_le_mul_of_nonneg_left ht hw2).trans_eq ?_)
    rw [pow_succ (2 : ℕ) j, pow_mul]
    ring

def pcgE : ℕ → ℕ
  | 0 => 0
  | j+1 => pcgE j + pcgE j + 2

theorem pcgH_term (m u v : ℕ) (p : ℕ × ℕ) (hp : p ∈ pcgRat m u v) :
    (p.1 : ℝ)⁻¹ ≤ pcgH m u v := by
  rw [pcgH]
  exact single_le_sum (s := pcgRat m u v) (a := p) (f := fun q : ℕ × ℕ => (q.1 : ℝ)⁻¹)
    (fun _ _ => by positivity) hp

theorem pcgB_le (n u v : ℕ) (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) :
    pcgB n u v ≤ pcgH n u v := by
  by_cases h : pcgB n u v = 0
  · rw [h]
    exact pcgH_nonneg n u v
  obtain ⟨a,ha,b,hb,he,h'⟩ := pcgB_edge n u v hn hu hv h
  have hp : (a,b) ∈ pcgRat n u v :=
    pcgRat_mem.mpr ⟨⟨mem_Icc.mp ha, mem_Icc.mp hb⟩, he⟩
  have ht : (a : ℝ)⁻¹ ≤ pcgH n u v := pcgH_term n u v (a,b) hp
  exact h'.trans ht

theorem pcgPow_nonneg (S : Finset ℕ) (n j u v : ℕ) :
    0 ≤ pcgPow S (pcgB n) j u v := by
  induction j generalizing u v with
  | zero => exact pcgB_nonneg n u v
  | succ j ih =>
    rw [pcgPow]
    exact sum_nonneg fun x _ => mul_nonneg (ih u x) (ih x v)

theorem pcgPow_bound (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a)
    (n : ℕ) (hn : 0 < n) (D : ℝ) (hD : 0 ≤ D) (j : ℕ)
    (hd : ∀ a : ℕ, 1 ≤ a → a ≤ n^(2^j : ℕ) → (a.divisors.card : ℝ) ≤ D) :
    ∀ u ∈ S, ∀ v ∈ S, pcgPow S (pcgB n) j u v ≤
      D^(pcgE j) * pcgH (n^(2^j : ℕ)) u v := by
  induction j with
  | zero =>
    intro u hu v hv
    rw [pcgPow, pcgE, pow_zero, one_mul, pow_zero, pow_one]
    exact pcgB_le n u v hn (hS u hu) (hS v hv)
  | succ j ih =>
    let m := n^(2^j : ℕ)
    have hm : 0 < m := pow_pos hn _
    have hm' : n^(2^(j+1) : ℕ) = m*m := by
      rw [pow_succ (2 : ℕ) j, pow_mul, sq]
    rw [hm'] at hd
    have hmd : m ≤ m*m := Nat.le_mul_of_pos_right m hm
    specialize ih (fun a h₁ h₂ => hd a h₁ (h₂.trans hmd))
    intro u hu v hv
    rw [pcgPow, pcgE, hm']
    calc
      _ ≤ ∑ x ∈ S, (D^(pcgE j) * pcgH m u x) * (D^(pcgE j) * pcgH m x v) :=
        sum_le_sum fun x hx => mul_le_mul (ih u hu x hx) (ih x hx v hv)
          (pcgPow_nonneg S n j x v) (mul_nonneg (pow_nonneg hD _) (pcgH_nonneg m u x))
      _ = (D^(pcgE j) * D^(pcgE j)) * ∑ x ∈ S, pcgH m u x * pcgH m x v := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
      _ ≤ (D^(pcgE j) * D^(pcgE j)) * (D^2 * pcgH (m*m) u v) :=
        mul_le_mul_of_nonneg_left (pcgH_square S m u v D hd) (by positivity)
      _ = _ := by rw [pow_add, pow_add, ← mul_assoc (D^(pcgE j) * D^(pcgE j))]

theorem pcgPow_top (S : Finset ℕ) (hS : ∀ a ∈ S, 0 < a)
    (n : ℕ) (hn : 0 < n) (η G : ℝ) (hη : 0 < η) (hG : 1 + η⁻¹ ≤ G)
    (hd : ∀ a : ℕ, 0 < a → (a.divisors.card : ℝ) ≤ G * (a : ℝ)^η)
    (j : ℕ) :
    ∀ u ∈ S, ∀ v ∈ S, pcgPow S (pcgB n) j u v ≤
      (G * ((n^(2^j : ℕ) : ℕ) : ℝ)^η)^(pcgE j + 1) := by
  let m := n^(2^j : ℕ)
  have hm : 0 < m := pow_pos hn _
  have hG' : 0 ≤ G := le_trans (by positivity : 0 ≤ 1 + η⁻¹) hG
  let D := G * (m : ℝ)^η
  have hD : 0 ≤ D := mul_nonneg hG' (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hbound (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ m) : (a.divisors.card : ℝ) ≤ D :=
    (hd a ha).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ha') hη.le) hG')
  intro u hu v hv
  refine (pcgPow_bound S hS n hn D hD j hbound u hu v hv).trans ?_
  rw [pow_succ _ (pcgE j)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hD _)
  exact (pcgH_bound m u v hm (hS v hv) η hη).trans
    (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem pc_gcd_bound : pcGcdEstimate := by
  intro δ hδ
  obtain ⟨j, hj⟩ := pcg_parameters δ hδ
  let k := 2^j
  let l := pcgE j + 1
  have hk : 0 < k := pow_pos (by norm_num) _
  have hl : 0 < l := Nat.succ_pos _
  obtain ⟨η, hη, he⟩ := pcg_eta δ k l hk hl hj
  obtain ⟨C, hC, hd⟩ := pcg_div η hη
  let G := max C (1 + η⁻¹)
  have hc : C ≤ G := le_max_left _ _
  have hG : 1 ≤ G := hC.trans hc
  have hG' : 0 < G := zero_lt_one.trans_le hG
  refine ⟨G^l + 1, by positivity, ?_⟩
  intro S hS w hw
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz]
  have hn : 0 < S.card := Nat.pos_of_ne_zero hz
  have hdiv (a : ℕ) (ha : 0 < a) : (a.divisors.card : ℝ) ≤ G * (a : ℝ)^η :=
    (hd a ha).trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have htop := pcgPow_top S hS S.card hn η G hη (le_max_right _ _) hdiv j
  have hscale := pcg_scale δ η G k l S.card hn hk hG he
  have hmain := pcg_power S (pcgB S.card) (fun u _ v _ => pcgB_symm _ u v)
    w hw j (G^l * (S.card : ℝ)^δ) ((G * ((S.card^k : ℕ) : ℝ)^η)^l)
    (by positivity) (by positivity) htop hscale
  have hone := Real.one_le_rpow (show (1 : ℝ) ≤ S.card by exact_mod_cast hn) hδ.le
  have hsq : 0 ≤ ∑ u ∈ S, (w u)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (pcgB_cut S hn w hw).trans ((add_le_add hmain le_rfl).trans ?_)
  rw [add_mul, one_mul, add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_left hsq hone)

open Audit.A9080 MeasureTheory Finset

theorem pch_integrable {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hf.aestronglyMeasurable
    (ae_of_all _ hb)

theorem pch_shift_integrable {f : ℝ → ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    (v j : ℕ) :
    IntervalIntegrable (fun x => f (((j : ℝ) + x) / v)) volume 0 1 := by
  apply pch_integrable
  · exact hf.comp (f := fun x : ℝ => ((j : ℝ) + x) / v)
      ((measurable_const.add measurable_id).div_const _)
  · exact fun _ => hb _

theorem pch_partition (v : ℕ) (hv : 0 < v) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) :
    (v : ℝ) * (∫ x in (0 : ℝ)..1, f x) =
      ∫ x in (0 : ℝ)..1, ∑ j ∈ range v, f (((j : ℝ) + x) / v) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => (j : ℝ) / v) (n := v) (f := f) (μ := volume)
    (fun _ _ => pch_integrable hf hb _ _)
  simp only [Nat.cast_zero, zero_div, div_self hv', Nat.cast_add, Nat.cast_one] at h
  rw [intervalIntegral.integral_finsetSum (s := range v)
      (f := fun (j : ℕ) (x : ℝ) => f (((j : ℝ) + x) / v))
      (fun j _ => pch_shift_integrable hf hb v j),
    ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [intervalIntegral.integral_comp_add_left (fun y => f (y / v)) (j : ℝ),
    add_zero, intervalIntegral.integral_comp_div f hv', smul_eq_mul]

theorem pch_partition_le (v : ℕ) (hv : 0 < v) {f g : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ 1) (hg : IntervalIntegrable g volume 0 1)
    (hle : ∀ x : ℝ, (∑ j ∈ range v, f (((j : ℝ) + x) / v)) ≤ g x) :
    (v : ℝ) * (∫ x in (0 : ℝ)..1, f x) ≤ ∫ x in (0 : ℝ)..1, g x := by
  rw [pch_partition v hv hf hb]
  refine intervalIntegral.integral_mono zero_le_one ?_ hg hle
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum (range v)
    (f := fun (j : ℕ) (x : ℝ) => f (((j : ℝ) + x) / v))
    (fun j _ => pch_shift_integrable hf hb v j)

theorem pch_norm (u : ℕ) (t x : ℝ) : ‖pcHit u t x‖ ≤ 1 := by
  unfold pcHit
  split <;> simp

theorem pch_nonneg (u : ℕ) (t x : ℝ) : 0 ≤ pcHit u t x := by
  unfold pcHit
  split <;> simp

theorem pch_mul_norm (u v : ℕ) (t x : ℝ) : ‖pcHit u t x * pcHit v t x‖ ≤ 1 := by
  rw [norm_mul]
  calc
    _ ≤ 1 * 1 := mul_le_mul (pch_norm u t x) (pch_norm v t x) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem pch_period (v : ℕ) (hv : 0 < v) (t x : ℝ) (j : ℕ) :
    pcHit v t (((j : ℝ) + x) / v) = pcHit 1 t x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  simp only [pcHit, nearestDist, div_mul_cancel₀ _ hv', Int.fract_natCast_add,
    Nat.cast_one, mul_one]

theorem pch_as_interval (f : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, f x) = ∫ x in (0 : ℝ)..1, f x := by
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

open Audit.A9080 MeasureTheory

theorem pch_meas (u : ℕ) (t : ℝ) : Measurable (pcHit u t) := by
  have hf : Measurable (fun x : ℝ => Int.fract (x * u)) :=
    (measurable_id.mul_const (u : ℝ)).fract
  have hd : Measurable (fun x : ℝ => nearestDist (x * u)) :=
    hf.min (measurable_const.sub hf)
  unfold pcHit
  exact Measurable.ite (measurableSet_le hd measurable_const) measurable_const measurable_const

theorem pchu_mem (t x : ℝ) (ht : 0 ≤ t) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    nearestDist x ≤ t ↔ x ∈ Set.Icc 0 t ∪ Set.Icc (1 - t) 1 := by
  rcases lt_or_eq_of_le hx.2 with h | h
  · have hr : 1 - x ≤ t ↔ 1 - t ≤ x := by constructor <;> intro <;> linarith
    simp only [nearestDist, Int.fract_eq_self.mpr ⟨hx.1, h⟩, min_le_iff, hr,
      Set.mem_union, Set.mem_Icc, hx.1, hx.2, true_and, and_true]
  · subst x
    refine iff_of_true ?_ (Or.inr ⟨sub_le_self _ ht, le_rfl⟩)
    rw [nearestDist, Int.fract_one]
    exact (min_le_left _ _).trans ht

theorem pch_unit (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ x in Set.Icc (0 : ℝ) 1, pcHit 1 t x) = 2*t := by
  let s := Set.Icc 0 t ∪ Set.Icc (1 - t) 1
  have hs : MeasurableSet s := measurableSet_Icc.union measurableSet_Icc
  have hsub : s ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.union_subset (Set.Icc_subset_Icc le_rfl (by linarith))
      (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hd : AEDisjoint volume (Set.Icc 0 t) (Set.Icc (1 - t) 1) := by
    refine measure_mono_null ?_ (measure_singleton t)
    intro x hx
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 ((show t ≤ 1 - t by linarith).trans hx.2.1))
  calc
    _ = ∫ x in Set.Icc (0 : ℝ) 1, s.indicator (fun _ => (1 : ℝ)) x := by
      refine setIntegral_congr_fun measurableSet_Icc ?_
      intro x hx
      have h : nearestDist x ≤ t ↔ x ∈ s := pchu_mem t x ht hx
      by_cases hxs : x ∈ s
      · rw [Set.indicator_of_mem hxs]
        simp only [pcHit, Nat.cast_one, mul_one, ite_eq_left (h.mpr hxs)]
      · rw [Set.indicator_of_notMem hxs]
        simp only [pcHit, Nat.cast_one, mul_one, ite_eq_right (mt h.mp hxs)]
    _ = volume.real s := by
      rw [setIntegral_indicator hs, Set.inter_eq_self_of_subset_right hsub, setIntegral_const,
        smul_eq_mul, mul_one]
    _ = 2*t := by
      have hfin (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top
      unfold s
      rw [measureReal_union₀ measurableSet_Icc.nullMeasurableSet hd (hfin _ _) (hfin _ _),
        Real.volume_real_Icc_of_le ht, Real.volume_real_Icc_of_le (sub_le_self _ ht)]
      linarith

open Audit.A9080 Finset

theorem pchc_int_card (a b : ℝ) (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  have hle : ⌈a⌉ ≤ ⌊b⌋ + 1 :=
    (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have hcard : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) =
      (⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le _ _ hle
  linarith only [hcard, Int.floor_le b, Int.le_ceil a]

theorem pchc_inj (u v i j : ℕ) (hv : 0 < v) (m n : ℤ)
    (h : (i : ℤ) * u - m * v = (j : ℤ) * u - n * v)
    (hq : i / (v / Nat.gcd u v) = j / (v / Nat.gcd u v)) : i = j := by
  have hm : Nat.ModEq v (i * u) (j * u) := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨n - m, ?_⟩
    push_cast
    linarith only [h]
  have hr : i % (v / Nat.gcd u v) = j % (v / Nat.gcd u v) := by
    rw [Nat.gcd_comm u v]
    exact hm.cancel_right_div_gcd hv
  calc
    i = v / Nat.gcd u v * (i / (v / Nat.gcd u v)) + i % (v / Nat.gcd u v) :=
      (Nat.div_add_mod _ _).symm
    _ = v / Nat.gcd u v * (j / (v / Nat.gcd u v)) + j % (v / Nat.gcd u v) := by
      rw [hq, hr]
    _ = j := Nat.div_add_mod _ _

theorem pchc_interval (u v j d : ℕ) (hv : 0 < v) (hd : 0 < d) (t x : ℝ)
    (k : ℤ) (hk : k * d = (j : ℤ) * u - round (((j : ℝ) + x) / v * u) * v)
    (hj : nearestDist (((j : ℝ) + x) / v * u) ≤ t) :
    k ∈ Finset.Icc ⌈(-t*v - x*u) / d⌉ ⌊(t*v - x*u) / d⌋ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  let y := ((j : ℝ) + x) / v * u
  have herr : |y - (round y : ℝ)| ≤ t := by
    rw [abs_sub_round_eq_min]
    exact hj
  have hkr : (k : ℝ) * d = (j : ℝ) * u - (round y : ℝ) * v := by
    exact_mod_cast hk
  have he : (y - (round y : ℝ)) * v = (k : ℝ) * d + x*u := by
    have hy : y * v = ((j : ℝ) + x) * u := by
      unfold y
      rw [mul_right_comm, div_mul_cancel₀ _ hv'.ne']
    rw [sub_mul, hy, hkr]
    ring
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hd', le_div_iff₀ hd']
  constructor
  · linarith only [he, mul_le_mul_of_nonneg_right (abs_le.mp herr).1 hv'.le]
  · linarith only [he, mul_le_mul_of_nonneg_right (abs_le.mp herr).2 hv'.le]

theorem pch_count (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (t x : ℝ)
    (ht : 0 ≤ t) (_ht' : t ≤ 1 / 2) :
    (∑ j ∈ Finset.range v, pcHit u t (((j : ℝ) + x) / v)) ≤
      2*t*v + 2*(Nat.gcd u v : ℝ) := by
  classical
  let d := Nat.gcd u v
  have hd : 0 < d := Nat.gcd_pos_of_pos_left v hu
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let m (j : ℕ) := round (((j : ℝ) + x) / v * u)
  let k (j : ℕ) := ((j : ℤ) * u - m j * v) / d
  have hk (j : ℕ) : k j * d = (j : ℤ) * u - m j * v := by
    apply Int.ediv_mul_cancel
    exact dvd_sub
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u v)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u v)) _)
  let a := (-t*v - x*u) / d
  let b := (t*v - x*u) / d
  let S := (Finset.range v).filter (fun j : ℕ => nearestDist (((j : ℝ) + x) / v * u) ≤ t)
  have hc : S.card ≤ (Finset.Icc ⌈a⌉ ⌊b⌋ ×ˢ Finset.range d).card := by
    refine Finset.card_le_card_of_injOn (fun j : ℕ => (k j, j / (v / d))) ?_ ?_
    · intro j hj
      obtain ⟨hjv, hjt⟩ := Finset.mem_filter.mp (show j ∈ S from hj)
      refine Finset.mk_mem_product
        (pchc_interval u v j d hv hd t x (k j) (hk j) hjt) (Finset.mem_range.mpr ?_)
      have hdiv : 0 < v / d := Nat.div_gcd_pos_of_pos_right u hv
      have hprod : d * (v / d) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
      exact (Nat.div_lt_iff_lt_mul hdiv).mpr ((Finset.mem_range.mp hjv).trans_eq hprod.symm)
    · intro i _ j _ hij
      have he : k i = k j := congrArg Prod.fst hij
      refine pchc_inj u v i j hv (m i) (m j) ?_ (congrArg Prod.snd hij)
      rw [← hk i, ← hk j, he]
  rw [Finset.card_product, Finset.card_range] at hc
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (neg_le_self ht) (Nat.cast_nonneg v)) _)
      hd'.le
  have hdiff : (b - a + 1) * d = 2*t*v + d := by
    unfold a b
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hd'.ne', div_mul_cancel₀ _ hd'.ne']
    ring
  unfold pcHit
  rw [Finset.sum_boole]
  calc
    (S.card : ℝ) ≤ ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) * d := by exact_mod_cast hc
    _ ≤ (b - a + 1) * d := mul_le_mul_of_nonneg_right (pchc_int_card a b hab) hd'.le
    _ = 2*t*v + d := hdiff
    _ ≤ 2*t*v + 2*(d : ℝ) := by linarith only [hd']

open Audit.A9080 MeasureTheory Finset

theorem pch_mean (u : ℕ) (hu : 0 < u) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ x in Set.Icc (0 : ℝ) 1, pcHit u t x) = 2*t := by
  have hunit := pch_unit t ht ht'
  rw [pch_as_interval] at hunit ⊢
  apply mul_left_cancel₀ (show (u : ℝ) ≠ 0 by exact_mod_cast hu.ne')
  rw [pch_partition u hu (pch_meas u t) (pch_norm u t)]
  simp_rw [pch_period u hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [intervalIntegral.integral_const_mul, hunit]

theorem pch_ordered (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (∫ x in Set.Icc (0 : ℝ) 1, pcHit u t x * pcHit v t x) ≤
      4*t^2 + 4*t*pcKernel u v := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hunit := pch_unit t ht ht'
  rw [pch_as_interval] at hunit ⊢
  apply (mul_le_mul_iff_right₀ hv').mp
  calc
    _ ≤ ∫ x in (0 : ℝ)..1, (2*t*v + 2*(Nat.gcd u v : ℝ)) * pcHit 1 t x := by
      refine pch_partition_le v hv (f := fun x => pcHit u t x * pcHit v t x)
        ((pch_meas u t).mul (pch_meas v t)) (pch_mul_norm u v t)
        ((pch_integrable (pch_meas 1 t) (pch_norm 1 t) 0 1).const_mul _) ?_
      intro x
      simp_rw [pch_period v hv]
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (pch_count u v hu hv t x ht ht') (pch_nonneg 1 t x)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, hunit, pcKernel, max_eq_right huv]
      field_simp
      ring

theorem pc_hit_bound : pcHitEstimate := by
  intro u v hu hv t ht ht'
  refine ⟨pch_meas u t, pch_mean u hu t ht ht', ?_⟩
  rcases le_total u v with huv | hvu
  · exact pch_ordered u v hu hv huv t ht ht'
  · have hk : pcKernel u v = pcKernel v u := by
      rw [pcKernel, pcKernel, Nat.gcd_comm u v, max_comm u v]
    rw [hk]
    simp_rw [mul_comm (pcHit u t _) (pcHit v t _)]
    exact pch_ordered v u hv hu hvu t ht ht'

open Audit.A9080 Finset

def pcvc_dist (a : ℕ → ℤ) (p : ℕ × ℕ) : ℕ :=
  (a (p.1+1) - a (p.2+1)).natAbs

theorem pcvc_inj (a : ℕ → ℤ) (ha : distinctPositive a) :
    Function.Injective (fun i : ℕ => a (i+1)) := by
  intro i j h
  exact Nat.succ.inj (ha (i+1) (j+1) (Nat.succ_pos i) (Nat.succ_pos j) h)

theorem pcvc_lower (a : ℕ → ℤ) (ha : distinctPositive a) (N : ℕ) :
    (N : ℝ)^2 ≤ (additiveEnergy (truncation a N) : ℝ) := by
  let A := truncation a N
  have hA : A.card = N := by
    unfold A truncation
    rw [card_image_of_injective _ (pcvc_inj a ha), card_range]
  have h : (A ×ˢ A).card ≤ additiveEnergy A := by
    unfold additiveEnergy
    apply card_le_card_of_injOn (fun p => (p, p))
    · intro p hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hp⟩, rfl⟩
    · intro p _ q _ he
      exact congrArg Prod.fst he
  rw [card_product, hA, ← pow_two] at h
  exact_mod_cast h

theorem pcvc_fibers (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    (∑ u ∈ s.image f, ((s.filter (fun p => f p = u)).card)^2) =
      ((s ×ˢ s).filter (fun q => f q.1 = f q.2)).card := by
  let T := (s ×ˢ s).filter (fun q => f q.1 = f q.2)
  have h : Set.MapsTo (fun q : (ℕ × ℕ) × (ℕ × ℕ) => f q.1) T (s.image f) := by
    intro q hq
    exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hq).1).1
  refine Eq.trans ?_ (card_eq_sum_card_fiberwise h).symm
  apply sum_congr rfl
  intro u _
  rw [pow_two, ← card_product]
  apply congrArg Finset.card
  ext q
  simp only [T, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hp, hf⟩, hq, hg⟩
    exact ⟨⟨⟨hp, hq⟩, hf.trans hg.symm⟩, hf⟩
  · rintro ⟨⟨⟨hp, hq⟩, he⟩, hf⟩
    exact ⟨⟨hp, hf⟩, hq, he.symm.trans hf⟩

theorem pcvc_bound_nat (a : ℕ → ℤ) (ha : distinctPositive a) (N : ℕ) :
    (∑ u ∈ (range N).offDiag.image (pcvc_dist a),
      (((range N).offDiag.filter (fun p => pcvc_dist a p = u)).card)^2) ≤
        2 * additiveEnergy (truncation a N) := by
  let f := fun i : ℕ => a (i+1)
  let A := truncation a N
  let E := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)
  let D := (range N).offDiag
  let T := (D ×ˢ D).filter (fun q => pcvc_dist a q.1 = pcvc_dist a q.2)
  let U := E.image (fun q => ((q.1.1, q.2.1), (q.2.2, q.1.2)))
  let V := E.image (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
  have hf : Function.Injective f := pcvc_inj a ha
  have hm : ∀ i ∈ range N, f i ∈ A := fun _ hi => mem_image_of_mem f hi
  rw [pcvc_fibers]
  change T.card ≤ 2 * E.card
  calc
    T.card ≤ (U ∪ V).card := by
      apply card_le_card_of_injOn
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ((f q.1.1, f q.1.2), (f q.2.1, f q.2.2)))
      · rintro ⟨⟨i,j⟩,k,l⟩ h
        change ((i,j),k,l) ∈ T at h
        simp only [T, D, mem_filter, mem_product, mem_offDiag] at h
        obtain ⟨⟨⟨hi,hj,_⟩,hk,hl,_⟩,he⟩ := h
        change (f i - f j).natAbs = (f k - f l).natAbs at he
        rcases Int.natAbs_eq_natAbs_iff.mp he with he | he
        · apply mem_union.mpr
          left
          refine mem_image.mpr ⟨((f i, f l), f j, f k), ?_, rfl⟩
          exact mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_product.mpr ⟨hm i hi, hm l hl⟩, mem_product.mpr ⟨hm j hj, hm k hk⟩⟩,
              show f i + f l = f j + f k by omega⟩
        · apply mem_union.mpr
          right
          refine mem_image.mpr ⟨((f i, f k), f j, f l), ?_, rfl⟩
          exact mem_filter.mpr ⟨mem_product.mpr
            ⟨mem_product.mpr ⟨hm i hi, hm k hk⟩, mem_product.mpr ⟨hm j hj, hm l hl⟩⟩,
              show f i + f k = f j + f l by omega⟩
      · rintro ⟨⟨i,j⟩,k,l⟩ _ ⟨⟨m,n⟩,p,q⟩ _ h
        simpa only [Prod.mk.injEq, hf.eq_iff] using h
    _ ≤ U.card + V.card := card_union_le _ _
    _ ≤ E.card + E.card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * E.card := (two_mul _).symm

theorem pcvc_bound (a : ℕ → ℤ) (ha : distinctPositive a) (N : ℕ) :
    (∑ u ∈ (Finset.range N).offDiag.image (pcvc_dist a),
      ((((Finset.range N).offDiag.filter (fun p => pcvc_dist a p = u)).card : ℝ))^2) ≤
        2 * (additiveEnergy (truncation a N) : ℝ) := by
  exact_mod_cast pcvc_bound_nat a ha N

open Audit.A9080 Finset

theorem pcve_nearest_neg (x : ℝ) : nearestDist (-x) = nearestDist x := by
  unfold nearestDist
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h, sub_sub_cancel, min_comm]

theorem pcve_abs_mul (x y : ℝ) : nearestDist (x * |y|) = nearestDist (x * y) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, pcve_nearest_neg]

theorem pcve_hits (a : ℕ → ℤ) (N : ℕ) (hN : 0 < (N : ℝ)) (s x : ℝ) :
    (N : ℝ) * pairCorrelation a s N x =
      ∑ p ∈ (range N).offDiag, pcHit (pcvc_dist a p) (s / (N : ℝ)) x := by
  classical
  unfold pairCorrelation
  rw [mul_div_cancel₀ _ hN.ne']
  simp only [pcHit, pcvc_dist, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, pcve_abs_mul,
    Finset.sum_boole]

theorem pcve_center (a : ℕ → ℤ) (N : ℕ) (hN : 0 < (N : ℝ)) (s x : ℝ) :
    (N : ℝ) * (pairCorrelation a s N x - 2*s) + 2*s =
      ∑ p ∈ (range N).offDiag, (pcHit (pcvc_dist a p) (s / (N : ℝ)) x - 2*(s/(N : ℝ))) := by
  have h : N ≤ N * N := Nat.le_mul_of_pos_right _ (by exact_mod_cast hN)
  rw [sum_sub_distrib, ← pcve_hits a N hN, sum_const, nsmul_eq_mul, offDiag_card,
    card_range, Nat.cast_sub h, Nat.cast_mul]
  field_simp
  ring

theorem pcve_model (a : ℕ → ℤ) (ha : distinctPositive a) (N : ℕ) (hN : 0 < (N : ℝ)) :
    ∃ (S : Finset ℕ) (w : ℕ → ℝ), (∀ u ∈ S, 0 < u) ∧ (∀ u ∈ S, 0 ≤ w u) ∧
      (S.card : ℝ) ≤ (N : ℝ)^2 ∧
      (∑ u ∈ S, (w u)^2) ≤ 2 * (additiveEnergy (truncation a N) : ℝ) ∧
      ∀ s x : ℝ, (N : ℝ) * (pairCorrelation a s N x - 2*s) + 2*s =
        ∑ u ∈ S, w u * (pcHit u (s/(N : ℝ)) x - 2*(s/(N : ℝ))) := by
  classical
  refine ⟨(range N).offDiag.image (pcvc_dist a),
    fun u => (((range N).offDiag.filter (fun p => pcvc_dist a p = u)).card : ℝ),
    ?_, ?_, ?_, pcvc_bound a ha N, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have hneq := (mem_offDiag.mp hp).2.2
    unfold pcvc_dist
    apply Int.natAbs_pos.mpr
    intro h
    exact hneq (pcvc_inj a ha (sub_eq_zero.mp h))
  · intro u hu
    exact Nat.cast_nonneg _
  · have h : ((range N).offDiag.image (pcvc_dist a)).card ≤ N^2 := by
      refine Finset.card_image_le.trans ?_
      rw [offDiag_card, card_range, sq]
      exact Nat.sub_le _ _
    exact_mod_cast h
  · intro s x
    rw [pcve_center a N hN s x]
    simpa only [nsmul_eq_mul] using
      (Finset.sum_comp (s := (range N).offDiag)
        (fun u => pcHit u (s/(N : ℝ)) x - 2*(s/(N : ℝ))) (pcvc_dist a))

theorem pcvm_norm (u : ℕ) (r x : ℝ) : ‖pcHit u r x‖ ≤ 1 := by
  unfold pcHit
  split <;> simp

theorem pcvm_cov (h : pcHitEstimate) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    Integrable (fun x => (pcHit u r x - 2*r) * (pcHit v r x - 2*r))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∫ x in Set.Icc (0 : ℝ) 1, (pcHit u r x - 2*r) * (pcHit v r x - 2*r))
      ≤ 4*r*pcKernel u v := by
  obtain ⟨mu, eu, euv⟩ := h u v hu hv r hr hr2
  obtain ⟨mv, ev, _⟩ := h v u hv hu r hr hr2
  have ic : Integrable (fun _ : ℝ => 2*r) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    integrable_const _
  have ec : (∫ _ in Set.Icc (0 : ℝ) 1, 2*r) = 2*r := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  have iu : Integrable (pcHit u r) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ)).mono'
      mu.aestronglyMeasurable
      (Filter.Eventually.of_forall (pcvm_norm u r))
  have iv : Integrable (pcHit v r) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (integrable_const (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (1 : ℝ)).mono'
      mv.aestronglyMeasurable
      (Filter.Eventually.of_forall (pcvm_norm v r))
  have iuv := iu.mul_bdd mv.aestronglyMeasurable
    (Filter.Eventually.of_forall (pcvm_norm v r))
  have splitCov :
      (fun x => (pcHit u r x - 2*r) * (pcHit v r x - 2*r)) =
      (fun x => (pcHit u r x * pcHit v r x - 2*r * pcHit v r x) -
        2*r * (pcHit u r x - 2*r)) := by
    funext x
    ring
  rw [splitCov]
  have il := iuv.sub' (iv.const_mul (2*r))
  have ir := (iu.sub' ic).const_mul (2*r)
  refine ⟨il.sub' ir, ?_⟩
  rw [integral_sub il ir, integral_sub iuv (iv.const_mul (2*r)),
    integral_const_mul, integral_const_mul, integral_sub iu ic, ec, eu, ev]
  linarith only [euv]

theorem pcvm_pair (h : pcHitEstimate) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    Integrable (fun x => a * (pcHit u r x - 2*r) * (b * (pcHit v r x - 2*r)))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
    (∫ x in Set.Icc (0 : ℝ) 1, a * (pcHit u r x - 2*r) * (b * (pcHit v r x - 2*r)))
      ≤ 4*r*(a*b*pcKernel u v) := by
  obtain ⟨hi, he⟩ := pcvm_cov h u v hu hv r hr hr2
  have eq : (fun x => a * (pcHit u r x - 2*r) * (b * (pcHit v r x - 2*r))) =
      (fun x => (a*b) * ((pcHit u r x - 2*r) * (pcHit v r x - 2*r))) := by
    funext x
    ring
  rw [eq]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg ha hb)).trans_eq (by ring)

theorem pcvm_bound (h : pcHitEstimate) (S : Finset ℕ) (w : ℕ → ℝ)
    (hS : ∀ u ∈ S, 0 < u) (hw : ∀ u ∈ S, 0 ≤ w u)
    (r : ℝ) (hr : 0 ≤ r) (hr2 : r ≤ 1 / 2) :
    IntegrableOn (fun x : ℝ => (∑ u ∈ S, w u * (pcHit u r x - 2*r))^2)
      (Set.Icc (0 : ℝ) 1) ∧
    (∫ x in Set.Icc (0 : ℝ) 1, (∑ u ∈ S, w u * (pcHit u r x - 2*r))^2)
      ≤ 4*r*(∑ u ∈ S, ∑ v ∈ S, w u * w v * pcKernel u v) := by
  let f := fun u v x => w u * (pcHit u r x - 2*r) * (w v * (pcHit v r x - 2*r))
  have pairs (u : ℕ) (hu : u ∈ S) (v : ℕ) (hv : v ∈ S) :=
    pcvm_pair h u v (hS u hu) (hS v hv) (w u) (w v) (hw u hu) (hw v hv) r hr hr2
  have rows (u : ℕ) (hu : u ∈ S) :=
    integrable_finsetSum S (f := f u) (fun v hv => (pairs u hu v hv).1)
  have eq : (fun x : ℝ => (∑ u ∈ S, w u * (pcHit u r x - 2*r))^2) =
      (fun x => ∑ u ∈ S, ∑ v ∈ S, f u v x) := by
    funext x
    rw [sq]
    exact Finset.sum_mul_sum S S (fun u => w u * (pcHit u r x - 2*r))
      (fun v => w v * (pcHit v r x - 2*r))
  rw [eq]
  refine ⟨integrable_finsetSum S (f := fun u x => ∑ v ∈ S, f u v x) rows, ?_⟩
  rw [integral_finsetSum S (f := fun u x => ∑ v ∈ S, f u v x) rows, Finset.mul_sum]
  refine Finset.sum_le_sum (fun u hu => ?_)
  rw [integral_finsetSum S (f := f u) (fun v hv => (pairs u hu v hv).1), Finset.mul_sum]
  exact Finset.sum_le_sum (fun v hv => (pairs u hu v hv).2)

open Audit.A9080 Filter MeasureTheory Finset

theorem pcv_exponent (a : ℕ → ℤ) (ε : ℝ) (h : pcHyp a ε)
    (hl : ∀ N : ℕ, (N : ℝ)^2 ≤ (additiveEnergy (truncation a N) : ℝ)) : ε ≤ 1 := by
  obtain ⟨C, _, N₀, hC⟩ := h
  by_contra! he
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hbig, hn, hn₀⟩ := ((ht.eventually (eventually_gt_atTop C)).and
    (((eventually_gt_atTop (0 : ℝ)).natCast_atTop).and (eventually_ge_atTop N₀))).exists
  have hpow : (N : ℝ) ^ (ε - 1) * (N : ℝ) ^ (3 - ε) = (N : ℝ)^2 := by
    rw [← Real.rpow_add hn, show ε - 1 + (3 - ε) = 2 by ring, Real.rpow_two]
  have hlt := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos hn (3 - ε))
  rw [hpow] at hlt
  exact (not_lt.mpr ((hl N).trans (hC N hn₀))) hlt

theorem pcv_shift (n s t y z : ℝ) (hn : 0 < n) (hs : 0 ≤ s) (ht : 0 < t)
    (hlarge : 4*s ≤ n*t) (hy : t ≤ |y|) (hz : n*y + 2*s = z) :
    (n*t/2)^2 ≤ z^2 := by
  have hm : n*t ≤ |z| + 2*s := by
    calc
      n*t ≤ n*|y| := mul_le_mul_of_nonneg_left hy hn.le
      _ = |n*y| := by rw [abs_mul, abs_of_pos hn]
      _ = |z + -(2*s)| := by rw [← hz, add_neg_cancel_right]
      _ ≤ |z| + |-(2*s)| := abs_add_le _ _
      _ = |z| + 2*s := by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2*s)]
  rw [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ n*t/2)]
  linarith only [hlarge, hm]

theorem pcv_markov (a : ℕ → ℤ) (N : ℕ) (s t : ℝ) (hn : 0 < (N : ℝ))
    (hs : 0 ≤ s) (ht : 0 < t) (hlarge : 4*s ≤ (N : ℝ)*t)
    (F : ℝ → ℝ) (hF : ∀ x, (N : ℝ) * (pairCorrelation a s N x - 2*s) + 2*s = F x)
    (hi : IntegrableOn (fun x => (F x)^2) (Set.Icc (0 : ℝ) 1)) :
    volume (pcBad a s t N) ≤ ENNReal.ofReal
      ((∫ x in Set.Icc (0 : ℝ) 1, (F x)^2) / ((N : ℝ)*t/2)^2) := by
  have hsub : pcBad a s t N ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => hx.1
  have hm : (volume.restrict (Set.Icc (0 : ℝ) 1)) (pcBad a s t N) =
      volume (pcBad a s t N) := by
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub]
  rw [← hm, ← integral_div]
  apply (hi.integrable.div_const (((N : ℝ)*t/2)^2)).measure_le_integral
  · exact Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (sq_nonneg _)
  intro x hx
  exact (one_le_div (by positivity)).2
    (pcv_shift (N : ℝ) s t _ (F x) hn hs ht hlarge hx.2 (hF x))

theorem pcv_scale_eq (n s t A G ε b δ : ℝ) (hn : 0 < n) (ht : 0 < t)
    (hd : 2*δ = ε - b) :
    4*(s/n)*(G*(n^2)^δ*(2*(A*n^(3-ε)))) / (n*t/2)^2 =
      32*s*G*A/t^2 * n^(-b) := by
  have hp : (n^2)^δ * n^(3-ε) = n^3 * n^(-b) := by
    rw [← Real.rpow_natCast_mul hn.le 2, ← Real.rpow_ofNat n 3,
      ← Real.rpow_add hn, ← Real.rpow_add hn]
    norm_num
    congr 1
    linarith only [hd]
  calc
    _ = 32*s*G*A * ((n^2)^δ * n^(3-ε)) / (n^3*t^2) := by
      field_simp
      ring
    _ = _ := by
      rw [hp]
      field_simp

theorem pcv_scale (n s t A G ε b δ I D K L E : ℝ) (hn : 0 < n) (hs : 0 ≤ s)
    (ht : 0 < t) (hG : 0 < G) (hd : 2*δ = ε - b) (hd0 : 0 < δ)
    (hK : 0 ≤ K) (hK' : K ≤ n^2) (hL : 0 ≤ L) (hL' : L ≤ 2*E)
    (hE : E ≤ A*n^(3-ε)) (hD : D ≤ G*K^δ*L) (hI : I ≤ 4*(s/n)*D) :
    I / (n*t/2)^2 ≤ (32*s*G*A/t^2 + 1) * n^(-b) := by
  have hg : D ≤ G*(n^2)^δ*(2*(A*n^(3-ε))) := by
    refine hD.trans (mul_le_mul ?_ ?_ hL (by positivity))
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK hK' hd0.le) hG.le
    · exact hL'.trans (mul_le_mul_of_nonneg_left hE (by norm_num))
  calc
    _ ≤ 4*(s/n)*(G*(n^2)^δ*(2*(A*n^(3-ε)))) / (n*t/2)^2 :=
      div_le_div_of_nonneg_right
        (hI.trans (mul_le_mul_of_nonneg_left hg (by positivity))) (sq_nonneg _)
    _ = 32*s*G*A/t^2 * n^(-b) := pcv_scale_eq n s t A G ε b δ hn ht hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

open Audit.A9080 Filter MeasureTheory Finset

theorem pc_variance_bound : pcVarEstimate := by
  intro hg hh a ha ε _ hyp
  refine ⟨pcv_exponent a ε hyp (pcvc_lower a ha), ?_⟩
  obtain ⟨A, hA, N₀, hE⟩ := hyp
  intro s hs t ht b _ hb
  let δ : ℝ := (ε-b)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hb)
  have heq : 2*δ = ε-b := mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)
  obtain ⟨G, hG, hkernel⟩ := hg δ hd
  refine ⟨32*s*G*A/t^2 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, (eventually_gt_atTop (0 : ℝ)).natCast_atTop,
    (eventually_ge_atTop (2*s)).natCast_atTop,
    (eventually_ge_atTop (4*s/t)).natCast_atTop] with N hn₀ hn hhalf hlarge
  have hr : 0 ≤ s/(N : ℝ) := div_nonneg hs hn.le
  have hr2 : s/(N : ℝ) ≤ 1/2 := by
    rw [div_le_div_iff₀ hn (by norm_num : (0 : ℝ) < 2)]
    linarith only [hhalf]
  obtain ⟨S, w, hS, hw, hcard, hsq, hcenter⟩ := pcve_model a ha N hn
  obtain ⟨hi, hI⟩ := pcvm_bound hh S w hS hw (s/(N : ℝ)) hr hr2
  have hk := hkernel S hS w hw
  have hm := pcv_markov a N s t hn hs ht ((div_le_iff₀ ht).mp hlarge)
    (fun x => ∑ u ∈ S, w u * (pcHit u (s/(N : ℝ)) x - 2*(s/(N : ℝ)))) (hcenter s) hi
  apply hm.trans
  apply ENNReal.ofReal_le_ofReal
  exact pcv_scale (N : ℝ) s t A G ε b δ _ _ (S.card : ℝ) _ _ hn hs ht hG heq hd
    (Nat.cast_nonneg _) hcard (sum_nonneg (fun _ _ => sq_nonneg _)) hsq (hE N hn₀) hk hI

open Audit.A9080 Filter
open scoped Topology

lemma pci_nonneg (a : ℕ → ℤ) (s : ℝ) (N : ℕ) (x : ℝ) :
    0 ≤ pairCorrelation a s N x := by
  unfold pairCorrelation
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma pci_count_mono (a : ℕ → ℤ) (x : ℝ) {n m : ℕ} {s t : ℝ}
    (hn : 0 < n) (hnm : n ≤ m) (hst : s / (n : ℝ) ≤ t / (m : ℝ)) :
    pairCorrelation a s n x * n ≤ pairCorrelation a t m x * m := by
  classical
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (hn.trans_le hnm)
  unfold pairCorrelation
  rw [div_mul_cancel₀ _ hn'.ne', div_mul_cancel₀ _ hm'.ne']
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro ij hij
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hij
  exact Finset.mem_filter.mpr
    ⟨Finset.offDiag_mono (Finset.range_mono hnm) hi, hd.trans hst⟩

lemma pci_lower (a : ℕ → ℤ) (x : ℝ) {s q : ℝ} {L N U : ℕ}
    (hs : 0 ≤ s) (hL : 0 < L) (hLN : L ≤ N) (hNU : N ≤ U)
    (hq : q ≤ s * ((L : ℝ) / U)) :
    (L : ℝ) / U * pairCorrelation a q L x ≤ pairCorrelation a s N x := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (hL.trans_le hLN)
  have hnu : (N : ℝ) ≤ U := Nat.cast_le.mpr hNU
  have hu := hn.trans_le hnu
  have hd : q / (L : ℝ) ≤ s / U := by
    rw [div_le_div_iff₀ hl hu]
    rwa [← mul_div_assoc, le_div_iff₀ hu] at hq
  rw [div_mul_eq_mul_div, div_le_iff₀ hu, mul_comm (L : ℝ)]
  exact (pci_count_mono a x hL hLN
    (hd.trans (div_le_div_of_nonneg_left hs hn hnu))).trans
    (mul_le_mul_of_nonneg_left hnu (pci_nonneg a s N x))

lemma pci_upper (a : ℕ → ℤ) (x : ℝ) {s q : ℝ} {L N U : ℕ}
    (hs : 0 ≤ s) (hL : 0 < L) (hLN : L ≤ N) (hNU : N ≤ U)
    (hq : s ≤ q * ((L : ℝ) / U)) :
    pairCorrelation a s N x ≤ (U : ℝ) / L * pairCorrelation a q U x := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hln : (L : ℝ) ≤ N := Nat.cast_le.mpr hLN
  have hu : 0 < (U : ℝ) := Nat.cast_pos.mpr ((hL.trans_le hLN).trans_le hNU)
  have hd : s / (L : ℝ) ≤ q / U := by
    rw [div_le_div_iff₀ hl hu]
    rwa [← mul_div_assoc, le_div_iff₀ hu] at hq
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm (U : ℝ)]
  exact (mul_le_mul_of_nonneg_left hln (pci_nonneg a s N x)).trans
    (pci_count_mono a x (hL.trans_le hLN) hNU
      ((div_le_div_of_nonneg_left hs hl hln).trans hd))

noncomputable def pciRatio (p k : ℕ) : ℝ :=
  ((k ^ p : ℕ) : ℝ) / (((k + 1) ^ p : ℕ) : ℝ)

lemma pci_ratio (p : ℕ) : Tendsto (pciRatio p) atTop (𝓝 1) := by
  unfold pciRatio
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, div_pow, one_pow] using
    (tendsto_natCast_div_add_atTop (1 : ℝ)).pow p

lemma pci_scale (p : ℕ) {s t : ℝ} (hst : s < t) :
    ∀ᶠ k : ℕ in atTop, s < t * pciRatio p k :=
  ((pci_ratio p).const_mul t).eventually_const_lt (by rwa [mul_one])

lemma pci_of_blocks {p : ℕ} (hp : 0 < p) {P : ℕ → Prop}
    (h : ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, k ^ p ≤ N → N ≤ (k + 1) ^ p → P N) :
    ∀ᶠ N : ℕ in atTop, P N := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨K ^ p, ?_⟩
  intro N hN
  have ht : Tendsto (fun k : ℕ => k ^ p) atTop atTop := tendsto_pow_atTop hp.ne'
  obtain ⟨k, hk, hl, hu⟩ := ht.exists_le_lt_succ (a := K) (x := N) hN
  exact hK k hk N hl hu.le

theorem pc_interpolation : pcInterpolation := by
  intro a p hp x h s hs
  apply tendsto_order.2
  constructor
  · intro b hb
    rcases hs.eq_or_lt with hz | hs'
    · rw [← hz, mul_zero] at hb
      exact Eventually.of_forall fun N => hb.trans_le (pci_nonneg a s N x)
    have hbs : b / 2 < s := (div_lt_iff₀' zero_lt_two).mpr hb
    obtain ⟨q, hq, hqs⟩ := exists_rat_btwn (max_lt hs' hbs)
    have hq0 : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq.le
    have hbq : b < 2 * (q : ℝ) :=
      (div_lt_iff₀' zero_lt_two).mp ((le_max_right _ _).trans_lt hq)
    have hl : Tendsto (fun k : ℕ => pciRatio p k * pairCorrelation a q (k ^ p) x)
        atTop (𝓝 (2 * (q : ℝ))) := by
      simpa only [one_mul] using (pci_ratio p).mul (h q (Rat.cast_nonneg.mp hq0))
    apply pci_of_blocks hp
    filter_upwards [eventually_gt_atTop (0 : ℕ), pci_scale p hqs,
      hl.eventually_const_lt hbq] with k hk hd hbound
    intro N hLN hNU
    exact hbound.trans_le (pci_lower a x hs (pow_pos hk p) hLN hNU hd.le)
  · intro b hb
    have hsb : s < b / 2 := (lt_div_iff₀' zero_lt_two).mpr hb
    obtain ⟨q, hsq, hqb⟩ := exists_rat_btwn hsb
    have hq0 : 0 ≤ q := Rat.cast_nonneg.mp (hs.trans hsq.le)
    have hqb' : 2 * (q : ℝ) < b := (lt_div_iff₀' zero_lt_two).mp hqb
    have hu : Tendsto (fun k : ℕ =>
        (pciRatio p k)⁻¹ * pairCorrelation a q ((k + 1) ^ p) x)
        atTop (𝓝 (2 * (q : ℝ))) := by
      simpa only [inv_one, one_mul, Function.comp_def] using
        ((pci_ratio p).inv₀ one_ne_zero).mul ((h q hq0).comp (tendsto_add_atTop_nat 1))
    apply pci_of_blocks hp
    filter_upwards [eventually_gt_atTop (0 : ℕ), pci_scale p hsq,
      hu.eventually_lt_const hqb'] with k hk hd hbound
    intro N hLN hNU
    rw [pciRatio, inv_div] at hbound
    exact (pci_upper a x hs (pow_pos hk p) hLN hNU hd.le).trans_lt hbound

open Audit.A9080 MeasureTheory Filter
open scoped Topology ENNReal

-- The bad events need not themselves be measurable for this first Borel--Cantelli argument.
theorem pcf_eventually_small (a : ℕ → ℤ) (ε b : ℝ) (hb : 0 < b) (hbe : b < ε)
    (htail : pcTail a ε) (p : ℕ) (hp : 0 < p) (hpb : 1 < (p : ℝ) * b)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ᶠ k : ℕ in atTop, x ∉ pcBad a s t (k^p) := by
  obtain ⟨C,hC,h⟩ := htail s hs t ht b hb hbe
  have hk : Tendsto (fun k : ℕ => k ^ p) atTop atTop := tendsto_pow_atTop hp.ne'
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hk.eventually h)
  let d : ℝ := (p : ℝ) * (-b)
  have hd : d < -1 := by unfold d; rw [mul_neg]; linarith
  let f : ℕ → ℝ := fun k => C * (k : ℝ) ^ d
  have hf : Summable f := (Real.summable_nat_rpow.mpr hd).mul_left C
  have hn : ∀ k, 0 ≤ f k := fun k => mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg k) d)
  let A : ℕ → Set ℝ := fun k => if K ≤ k then pcBad a s t (k^p) else ∅
  have hA (k : ℕ) : volume (A k) ≤ ENNReal.ofReal (f k) := by
    by_cases hk' : K ≤ k
    · simp only [A, hk', ↓reduceIte, f, d]
      have hh : volume (pcBad a s t (k^p)) ≤ ENNReal.ofReal (C * ((k^p : ℕ) : ℝ)^(-b)) := hK k hk'
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg k)] at hh
      exact hh
    · simp [A, hk']
  have hfin : (∑' k, volume (A k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum (f := fun k => volume (A k))
      (g := fun k => ENNReal.ofReal (f k)) hA)
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hf]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with x hx
  filter_upwards [hx, eventually_ge_atTop K] with k hkA hkle
  simpa only [A, hkle, ↓reduceIte] using hkA

theorem pc_full_measure : pcFullMeasure := by
  intro interp a ε he _ htail
  let b := ε / 2
  have hb : 0 < b := half_pos he
  have hbe : b < ε := half_lt_self he
  obtain ⟨p,hp⟩ := exists_nat_gt (1 / b)
  have hp' : 0 < p := by
    have h : (0 : ℝ) < p := lt_trans (by positivity : (0 : ℝ) < 1 / b) hp
    exact_mod_cast h
  have hpb := (div_lt_iff₀ hb).mp hp
  have all : ∀ᵐ x ∂(volume : Measure ℝ), ∀ q : {r : ℚ // 0 ≤ r}, ∀ t : {r : ℚ // 0 < r},
        ∀ᶠ k : ℕ in atTop, x ∉ pcBad a (q.val : ℝ) (t.val : ℝ) (k^p) := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun t => ?_
    exact pcf_eventually_small a ε b hb hbe htail p hp' hpb q.val t.val
      (by exact_mod_cast q.property) (by exact_mod_cast t.property)
  unfold almostAllUnit
  apply measure_mono_null _ (ae_iff.mp all)
  intro x hbad hgood
  apply hbad.2
  change poissonian a x
  refine interp a p hp' x ?_
  intro q hq
  refine Metric.tendsto_nhds.mpr ?_
  intro ρ hρ
  obtain ⟨t,ht,htρ⟩ := exists_rat_btwn hρ
  have ht' : 0 < t := by exact_mod_cast ht
  filter_upwards [hgood ⟨q,hq⟩ ⟨t,ht'⟩] with k hk
  rw [Real.dist_eq]
  exact lt_trans (lt_of_not_ge (fun h => hk ⟨hbad.1,h⟩)) htρ

open Audit.A9080 Filter MeasureTheory Finset

theorem pcds_near (u v : ℝ) :
    nearestDist v ≤ nearestDist u + |v - u| := by
  rw [nearestDist, nearestDist, ← abs_sub_round_eq_min, ← abs_sub_round_eq_min, add_comm]
  exact (round_le v (round u)).trans (abs_sub_le v u (round u : ℝ))

theorem pcds_radius (n d C e : ℝ) (hn : 0 < n) (he : 0 < e)
    (hlarge : 2*C/e ≤ n) :
    n ^ (-(d+2)) * (2*C * n ^ d) ≤ e / n := by
  have hC : 2*C ≤ n * e := (div_le_iff₀ he).mp hlarge
  calc
    _ = 2*C * (n ^ (-(d+2)) * n ^ d) := mul_left_comm _ _ _
    _ = 2*C * (n⁻¹ * n⁻¹) := by
      rw [← Real.rpow_add hn, show -(d+2) + d = (-1 : ℝ) + -1 by ring,
        Real.rpow_add hn, Real.rpow_neg_one]
    _ ≤ n * e * (n⁻¹ * n⁻¹) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = e / n := by
      rw [mul_comm n e, mul_assoc, ← mul_assoc n, mul_inv_cancel₀ hn.ne', one_mul,
        div_eq_mul_inv]

theorem pcds_diff (a : ℕ → ℤ) (d C : ℝ) (hd : 0 < d) (hC : 0 < C)
    (hg : ∀ k : ℕ, |(a (k + 1) : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ d)
    (N i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) :
    |(a (i+1) : ℝ) - (a (j+1) : ℝ)| ≤ 2*C * (N : ℝ)^d := by
  have h (k : ℕ) (hk : k ∈ range N) : |(a (k+1) : ℝ)| ≤ C * (N : ℝ)^d :=
    (hg k).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hk))) hd.le) hC.le)
  calc
    _ ≤ |(a (i+1) : ℝ)| + |(a (j+1) : ℝ)| := abs_sub _ _
    _ ≤ C * (N : ℝ)^d + C * (N : ℝ)^d := add_le_add (h i hi) (h j hj)
    _ = _ := by rw [← two_mul, mul_assoc]

theorem pcds_shift (a : ℕ → ℤ) (d C : ℝ) (hd : 0 < d) (hC : 0 < C)
    (hg : ∀ k : ℕ, |(a (k + 1) : ℝ)| ≤ C * ((k + 1 : ℕ) : ℝ) ^ d)
    (N : ℕ) (hn : 0 < (N : ℝ)) (e : ℝ) (he : 0 < e) (hlarge : 2*C/e ≤ (N : ℝ))
    (s x y : ℝ) (hxy : |y-x| ≤ (N : ℝ)^(-(d+2))) :
    pairCorrelation a s N x ≤ pairCorrelation a (s+e) N y := by
  classical
  unfold pairCorrelation
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) hn.le
  intro ij hij
  obtain ⟨hm, hu⟩ := mem_filter.mp hij
  refine mem_filter.mpr ⟨hm, ?_⟩
  obtain ⟨hi, hj, _⟩ := mem_offDiag.mp hm
  let w : ℝ := (a (ij.1+1) : ℝ) - (a (ij.2+1) : ℝ)
  have hw : |y*w - x*w| ≤ e / (N : ℝ) := by
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul hxy (pcds_diff a d C hd hC hg N _ _ hi hj) (abs_nonneg _)
      (by positivity)).trans (pcds_radius _ d C e hn he hlarge)
  rw [add_div]
  exact (pcds_near (x*w) (y*w)).trans (add_le_add hu hw)

theorem pcds_transfer (a : ℕ → ℤ) (N : ℕ) (s t x y : ℝ) (ht : 0 < t)
    (hx : x ∈ pcBad a s t N) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hup : pairCorrelation a s N x ≤ pairCorrelation a (s + t/8) N y)
    (hdown : pairCorrelation a (s - t/8) N y ≤ pairCorrelation a s N x) :
    y ∈ pcBad a (s + t/8) (t/2) N ∪ pcBad a (max 0 (s - t/8)) (t/2) N := by
  rcases le_abs.mp hx.2 with hh | hl
  · exact Or.inl ⟨hy, le_abs.mpr (.inl (by linarith only [hh, hup, ht]))⟩
  · have hnonneg : 0 ≤ pairCorrelation a s N x := by
      unfold pairCorrelation
      positivity
    have hs : 0 ≤ s - t/8 := by linarith only [ht, hl, hnonneg]
    rw [max_eq_right hs]
    exact Or.inr ⟨hy, le_abs.mpr (.inr (by linarith only [hl, hdown, ht]))⟩

theorem pcd_spread (a : ℕ → ℤ) (ε d : ℝ) (hd : 0 < d) (htail : pcTail a ε)
    (hg : pcGrowth a d) (s t b : ℝ) (hs : 0 ≤ s) (ht : 0 < t) (hb : 0 < b)
    (hbe : b < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ E : Set ℝ,
      volume E ≤ ENNReal.ofReal (C * (N : ℝ)^(-b)) ∧
      ∀ x ∈ pcBad a s t N, ∀ y ∈ Set.Icc (0 : ℝ) 1, |y-x| ≤ (N : ℝ)^(-(d+2)) → y ∈ E := by
  obtain ⟨C, hC, hG⟩ := hg
  obtain ⟨A, hA, hU⟩ := htail (s + t/8) (by positivity) (t/2) (by positivity) b hb hbe
  obtain ⟨B, hB, hL⟩ := htail (max 0 (s - t/8)) (le_max_left _ _) (t/2)
    (by positivity) b hb hbe
  refine ⟨A+B, add_pos hA hB, ?_⟩
  filter_upwards [hU, hL, (eventually_gt_atTop (0 : ℝ)).natCast_atTop,
    (eventually_ge_atTop (2*C/(t/8))).natCast_atTop] with N hu hl hn hlarge
  refine ⟨pcBad a (s + t/8) (t/2) N ∪ pcBad a (max 0 (s - t/8)) (t/2) N, ?_, ?_⟩
  · rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add hu hl)
  · intro x hx y hy hxy
    have hshift := pcds_shift a d C hd hC hG N hn (t/8) (by positivity) hlarge
    refine pcds_transfer a N s t x y ht hx hy (hshift s x y hxy) ?_
    have hrev := hshift (s - t/8) y x (by rw [abs_sub_comm]; exact hxy)
    rwa [sub_add_cancel] at hrev

open MeasureTheory

theorem pcdn_pack (B E : Set ℝ) (r L : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hL : 0 ≤ L)
    (hB : B ⊆ Set.Icc (0 : ℝ) 1) (hE : volume E ≤ ENNReal.ofReal L)
    (hn : ∀ x ∈ B, ∀ y ∈ Set.Icc (0 : ℝ) 1, |y-x| ≤ r → y ∈ E)
    (F : Finset ℝ) (hF : (F : Set ℝ) ⊆ B)
    (hs : (F : Set ℝ).Pairwise (fun x y => r < |x-y|)) :
    (F.card : ℝ) * r ≤ 2 * L := by
  let I := fun x : ℝ => Set.Icc (max 0 (x-r/2)) (max 0 (x-r/2) + r/2)
  have hI (x : ℝ) (hx : x ∈ F) (z : ℝ) (hz : z ∈ I x) :
      z ∈ Set.Icc (0 : ℝ) 1 ∧ |z-x| ≤ r/2 := by
    obtain ⟨hx0, hx1⟩ := hB (hF hx)
    obtain ⟨hz0, hz1⟩ := hz
    have hm : max 0 (x-r/2) ≤ x := max_le hx0 (by linarith)
    have hm' : max 0 (x-r/2) ≤ 1-r/2 := max_le (by linarith) (by linarith)
    have hm'' : x-r/2 ≤ z := (le_max_right _ _).trans hz0
    exact ⟨⟨(le_max_left _ _).trans hz0, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hd : (F : Set ℝ).PairwiseDisjoint I := by
    intro x hx y hy hxy
    refine Set.disjoint_left.mpr fun z hzx hzy => ?_
    obtain ⟨hzx₁, hzx₂⟩ := abs_le.mp (hI x hx z hzx).2
    obtain ⟨hzy₁, hzy₂⟩ := abs_le.mp (hI y hy z hzy).2
    exact (hs hx hy hxy).not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hsub : (⋃ x ∈ F, I x) ⊆ E := by
    intro z hz
    obtain ⟨x, hzx⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hx, hz'⟩ := Set.mem_iUnion.mp hzx
    obtain ⟨hunit, hdist⟩ := hI x hx z hz'
    exact hn x (hF hx) z hunit (hdist.trans (by linarith))
  have hvol : ENNReal.ofReal (∑ _x ∈ F, r/2) ≤ ENNReal.ofReal L := by
    refine le_trans ?_ ((measure_mono hsub).trans hE)
    rw [measure_biUnion_finset hd (fun _ _ => measurableSet_Icc),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => (half_pos hr).le)]
    simp only [I, Real.volume_Icc, add_sub_cancel_left, le_refl]
  have hs' := (ENNReal.ofReal_le_ofReal_iff hL).mp hvol
  rw [Finset.sum_const, nsmul_eq_mul] at hs'
  linarith

theorem pcd_net (B E : Set ℝ) (r L : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hL : 0 ≤ L)
    (hB : B ⊆ Set.Icc (0 : ℝ) 1) (hE : volume E ≤ ENNReal.ofReal L)
    (hn : ∀ x ∈ B, ∀ y ∈ Set.Icc (0 : ℝ) 1, |y-x| ≤ r → y ∈ E) :
    ∃ F : Finset ℝ, (B ⊆ ⋃ x ∈ F, Metric.closedBall x r) ∧ (F.card : ℝ) * r ≤ 2 * L := by
  classical
  by_contra h
  have hext (n : ℕ) : ∃ F : Finset ℝ, F.card = n ∧ (F : Set ℝ) ⊆ B ∧
      (F : Set ℝ).Pairwise (fun x y => r < |x-y|) := by
    induction n with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨F, hcard, hF, hs⟩ := ih
      have hc : ¬ B ⊆ ⋃ x ∈ F, Metric.closedBall x r :=
        fun hcov => h ⟨F, hcov, pcdn_pack B E r L hr hr1 hL hB hE hn F hF hs⟩
      obtain ⟨x, hx, hmiss⟩ := Set.not_subset.mp hc
      have hfar (y : ℝ) (hy : y ∈ F) : r < |x-y| := by
        apply lt_of_not_ge
        intro hxy
        apply hmiss
        refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, ?_⟩⟩
        rwa [Metric.mem_closedBall, Real.dist_eq]
      have hxF : x ∉ F := fun hxF => hr.not_gt (by simpa using hfar x hxF)
      refine ⟨insert x F, by rw [Finset.card_insert_of_notMem hxF, hcard], ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact Set.insert_subset hx hF
      · rw [Finset.coe_insert]
        exact hs.insert fun y hy _ => ⟨hfar y hy, by rw [abs_sub_comm]; exact hfar y hy⟩
  obtain ⟨n, hn'⟩ := exists_nat_gt (2 * L / r)
  obtain ⟨F, hcard, hF, hs⟩ := hext n
  have hbound := pcdn_pack B E r L hr hr1 hL hB hE hn F hF hs
  rw [hcard] at hbound
  exact ((div_lt_iff₀ hr).mp hn').not_ge hbound

open Audit.A9080 Filter MeasureTheory
open scoped Topology ENNReal

theorem pcdg_period (a : ℕ → ℤ) (s : ℝ) (N : ℕ) (x : ℝ) (m : ℤ) :
    pairCorrelation a s N (x + m) = pairCorrelation a s N x := by
  have hdist (i j : ℤ) :
      nearestDist ((x + m) * ((i : ℝ) - j)) = nearestDist (x * ((i : ℝ) - j)) := by
    rw [add_mul, ← Int.cast_sub, ← Int.cast_mul]
    simp only [nearestDist, Int.fract_add_intCast]
  simp only [pairCorrelation, hdist]

theorem pcdg_unit (hi : pcInterpolation) (a : ℕ → ℤ) (p : ℕ) (hp : 0 < p)
    (D : ℝ≥0∞) (h : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 < t →
      dimH {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ pcBad a s t (k^p)} ≤ D) :
    dimH {x ∈ Set.Icc (0 : ℝ) 1 | ¬ poissonian a x} ≤ D := by
  let E (q : {r : ℚ // 0 ≤ r}) (n : ℕ) : Set ℝ :=
    {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ pcBad a (q.val : ℝ) (1 / (n + 1 : ℝ)) (k^p)}
  have hsub : {x ∈ Set.Icc (0 : ℝ) 1 | ¬ poissonian a x} ⊆ ⋃ q, ⋃ n, E q n := by
    intro x hx
    by_contra hnot
    apply hx.2
    apply hi a p hp x
    intro q hq
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hq' : x ∉ E ⟨q, hq⟩ n :=
      fun he => hnot (Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Set.mem_iUnion.mpr ⟨n, he⟩⟩)
    have he : ∀ᶠ k : ℕ in atTop, x ∉ pcBad a (q : ℝ) (1 / (n + 1 : ℝ)) (k^p) :=
      not_frequently.mp hq'
    refine he.mono fun k hk => ?_
    rw [Real.dist_eq]
    exact lt_trans (lt_of_not_ge fun hge => hk ⟨hx.1, hge⟩) hn
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun q => ?_
  rw [dimH_iUnion]
  refine iSup_le fun n => ?_
  exact h (q.val : ℝ) (Rat.cast_nonneg.mpr q.property) (1 / (n + 1 : ℝ))
    (one_div_pos.mpr (Nat.cast_add_one_pos n))

theorem pcd_global (hi : pcInterpolation) (a : ℕ → ℤ) (p : ℕ) (hp : 0 < p)
    (D : ℝ≥0∞) (h : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, 0 < t →
      dimH {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ pcBad a s t (k^p)} ≤ D) :
    dimH {x : ℝ | ¬ poissonian a x} ≤ D := by
  let B := {x ∈ Set.Icc (0 : ℝ) 1 | ¬ poissonian a x}
  have hsub : {x : ℝ | ¬ poissonian a x} ⊆ ⋃ m : ℤ, (fun y : ℝ => y + m) '' B := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌊x⌋, Int.fract x, ?_, Int.fract_add_floor x⟩
    refine ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
    intro hfx
    apply hx
    rw [← Int.fract_add_floor x]
    intro s hs
    simp only [pcdg_period]
    exact hfx s hs
  refine (dimH_mono hsub).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun m => ?_
  rw [(isometry_add_right (m : ℝ)).dimH_image]
  exact pcdg_unit hi a p hp D h

open Filter MeasureTheory
open scoped Topology ENNReal NNReal

theorem pcd_fine_cover {ι : Type} [Countable ι] (U : ι → Set ℝ) (S : Set ℝ)
    (h : ℝ) (hh : 0 ≤ h)
    (hcover : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ →
      ∃ i, x ∈ U i ∧ Metric.ediam (U i) ≤ ENNReal.ofReal δ) :
    μH[h] S ≤ ∑' i, Metric.ediam (U i) ^ h := by
  classical
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let T (n : ℕ) (i : ι) := if Metric.ediam (U i) ≤ r n then U i else ∅
  have hT (n : ℕ) (i : ι) : Metric.ediam (T n i) ≤ r n := by
    unfold T
    split
    · assumption
    · simp
  have hcov (n : ℕ) : S ⊆ ⋃ i, T n i := by
    intro x hx
    obtain ⟨i, hi, hdi⟩ := hcover x hx (1 / ((n : ℝ) + 1)) (by positivity)
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    unfold T r
    rw [ite_eq_left hdi]
    exact hi
  refine (Measure.hausdorffMeasure_le_liminf_tsum (ι := fun _ => ι) h S r hr T
    (Eventually.of_forall hT) (Eventually.of_forall hcov)).trans ?_
  calc
    _ ≤ liminf (fun _ : ℕ => ∑' i, Metric.ediam (U i) ^ h) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun n => tsum_le_tsum fun i => ?_)
      refine ENNReal.rpow_le_rpow (Metric.ediam_mono ?_) hh
      unfold T
      split
      · exact Set.Subset.rfl
      · exact Set.empty_subset _
    _ = _ := liminf_const _

theorem pcd_ball_diam (x r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2*r) := by
  refine Metric.ediam_le_of_forall_dist_le fun y hy z hz => ?_
  rw [two_mul]
  exact (dist_triangle y x z).trans
    (add_le_add (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall'.mp hz))

theorem pcd_cost (F : Finset ℝ) (r h : ℝ) (hr : 0 ≤ r) (hh : 0 ≤ h) :
    (∑' x : F, Metric.ediam (Metric.closedBall (x : ℝ) r) ^ h) ≤
      ENNReal.ofReal ((F.card : ℝ) * (2*r) ^ h) := by
  calc
    _ ≤ ∑' _x : F, (ENNReal.ofReal (2*r)) ^ h :=
      tsum_le_tsum fun x => ENNReal.rpow_le_rpow (pcd_ball_diam x r) hh
    _ = _ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hh]
      simp [tsum_fintype, nsmul_eq_mul]

theorem pcd_limsup (B : ℕ → Set ℝ) (F : ℕ → Finset ℝ) (r : ℕ → ℝ) (h : ℝ)
    (hh : 0 ≤ h) (hr : ∀ k, 0 ≤ r k) (hr0 : Tendsto r atTop (𝓝 0))
    (hcover : ∀ᶠ k in atTop, B k ⊆ ⋃ x ∈ F k, Metric.closedBall x (r k))
    (hc : Summable fun k => ((F k).card : ℝ) * (2 * r k) ^ h) :
    dimH {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ B k} ≤ ENNReal.ofReal h := by
  classical
  let U (z : Σ k, ↥(F k)) := Metric.closedBall (z.2 : ℝ) (r z.1)
  have hf : ∀ x ∈ {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ B k}, ∀ δ : ℝ, 0 < δ →
      ∃ i, x ∈ U i ∧ Metric.ediam (U i) ≤ ENNReal.ofReal δ := by
    intro x hx δ hδ
    change ∃ᶠ k : ℕ in atTop, x ∈ B k at hx
    have hs : ∀ᶠ k in atTop, r k < δ / 2 := hr0.eventually (gt_mem_nhds (half_pos hδ))
    obtain ⟨k, hxb, hcov, hk⟩ := (hx.and_eventually (hcover.and hs)).exists
    obtain ⟨c, hcf, hxc⟩ := Set.mem_iUnion₂.mp (hcov hxb)
    refine ⟨⟨k, ⟨c, hcf⟩⟩, hxc, (pcd_ball_diam c (r k)).trans ?_⟩
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hu : (∑' i, Metric.ediam (U i) ^ h) ≤
      ∑' k, ENNReal.ofReal (((F k).card : ℝ) * (2 * r k) ^ h) := by
    rw [tsum_sigma']
    exact tsum_le_tsum fun k => pcd_cost (F k) (r k) h (hr k) hh
  have hfin := ((pcd_fine_cover U _ h hh hf).trans hu).trans_lt hc.tsum_ofReal_lt_top
  rw [ENNReal.ofReal_eq_coe_nnreal hh]
  exact dimH_le_of_hausdorffMeasure_ne_top (d := ⟨h, hh⟩) hfin.ne

open Audit.A9080 Filter MeasureTheory
open scoped Topology ENNReal

theorem pcd_exponents (ε d h : ℝ) (he : 0 < ε) (hd : 0 < d)
    (hdef : h = (d + 3 - ε) / (d + 3)) :
    ∃ b : ℝ, 0 < b ∧ b < ε ∧ ∃ p : ℕ, 0 < p ∧
      (p : ℝ) * ((d+2) * (1-h) - b) < -1 := by
  have hd3 : 0 < d + 3 := by positivity
  have hh : h < 1 := hdef.trans_lt ((div_lt_one₀ hd3).mpr (by linarith))
  have heq : (d+3) * (1-h) = ε := by
    rw [mul_sub, mul_one, hdef, mul_div_cancel₀ _ hd3.ne']
    ring
  obtain ⟨b, hbl, hbu⟩ := exists_between (show (d+2) * (1-h) < ε by linarith)
  have hb : 0 < b := lt_trans (mul_pos (by positivity) (sub_pos.mpr hh)) hbl
  have hgap := sub_pos.mpr hbl
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / (b - (d+2) * (1-h)))
  have hp' : 0 < p := Nat.cast_pos.mp ((one_div_pos.mpr hgap).trans hp)
  refine ⟨b, hb, hbu, p, hp', ?_⟩
  linarith only [(div_lt_iff₀ hgap).mp hp]

theorem pcd_scale_cost (f N C e b h : ℝ) (hN : 0 < N)
    (hf : f * N ^ (-e) ≤ 2 * (C * N ^ (-b))) :
    f * (2 * N ^ (-e)) ^ h ≤
      ((2 : ℝ)^h * (2*C)) * N ^ (e*(1-h) - b) := by
  calc
    _ = (2 : ℝ)^h * ((f * N ^ (-e)) * N ^ (e*(1-h))) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN.le,
        mul_assoc f (N ^ (-e)), ← Real.rpow_add hN, show -e + e*(1-h) = -e*h by ring]
      ring
    _ ≤ (2 : ℝ)^h * ((2 * (C * N ^ (-b))) * N ^ (e*(1-h))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
    _ = _ := by
      rw [show e*(1-h) - b = -b + e*(1-h) by ring, Real.rpow_add hN]
      ring

theorem pcd_scale_dim (B : ℕ → Set ℝ) (r : ℕ → ℝ) (h C z : ℝ)
    (hh : 0 ≤ h) (hr : ∀ k, 0 ≤ r k) (hr0 : Tendsto r atTop (𝓝 0))
    (hC : 0 ≤ C) (hz : z < -1)
    (hsize : ∀ᶠ k : ℕ in atTop, ∃ F : Finset ℝ,
      (B k ⊆ ⋃ x ∈ F, Metric.closedBall x (r k)) ∧
      (F.card : ℝ) * (2 * r k)^h ≤ C * (k : ℝ)^z) :
    dimH {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ B k} ≤ ENNReal.ofReal h := by
  classical
  obtain ⟨m, hm⟩ := eventually_atTop.1 hsize
  have hchoose (k : ℕ) : ∃ F : Finset ℝ,
      (m ≤ k → B k ⊆ ⋃ x ∈ F, Metric.closedBall x (r k)) ∧
      (F.card : ℝ) * (2 * r k)^h ≤ C * (k : ℝ)^z := by
    by_cases hk : m ≤ k
    · obtain ⟨F, hc, hs⟩ := hm k hk
      exact ⟨F, fun _ => hc, hs⟩
    · refine ⟨∅, fun hmk => (hk hmk).elim, ?_⟩
      rw [Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  let F := fun k => (hchoose k).choose
  refine pcd_limsup B F r h hh hr hr0 ?_ ?_
  · exact eventually_atTop.2 ⟨m, fun k hk => (hchoose k).choose_spec.1 hk⟩
  · refine Summable.of_nonneg_of_le ?_ (fun k => (hchoose k).choose_spec.2)
      ((Real.summable_nat_rpow.mpr hz).mul_left C)
    intro k
    have hkr := hr k
    positivity

theorem pcd_fixed_dim (a : ℕ → ℤ) (ε d : ℝ) (hd : 0 < d)
    (htail : pcTail a ε) (hg : pcGrowth a d)
    (b h : ℝ) (hb : 0 < b) (hbe : b < ε) (hh : 0 ≤ h)
    (p : ℕ) (hp : 0 < p) (hz : (p : ℝ) * ((d+2) * (1-h) - b) < -1)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (ht : 0 < t) :
    dimH {x : ℝ | ∃ᶠ k : ℕ in atTop, x ∈ pcBad a s t (k^p)} ≤ ENNReal.ofReal h := by
  obtain ⟨C, hC, hE⟩ := pcd_spread a ε d hd htail hg s t b hs ht hb hbe
  let r (k : ℕ) : ℝ := ((k^p : ℕ) : ℝ) ^ (-(d+2))
  have hkp : Tendsto (fun k : ℕ => k^p) atTop atTop := tendsto_pow_atTop hp.ne'
  have hd2 : 0 < d+2 := by positivity
  have hr0 : Tendsto r atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd2).comp (tendsto_natCast_atTop_atTop.comp hkp)
  refine pcd_scale_dim (fun k => pcBad a s t (k^p)) r h ((2 : ℝ)^h * (2*C)) _
    hh (fun k => by unfold r; positivity) hr0 (by positivity) hz ?_
  filter_upwards [hkp.eventually hE, hkp.eventually (eventually_ge_atTop 1)] with k hk hnk
  obtain ⟨E, hv, hn⟩ := hk
  have hN1 : (1 : ℝ) ≤ ((k^p : ℕ) : ℝ) := by
    change 1 ≤ k ^ p at hnk
    exact_mod_cast hnk
  have hN := lt_of_lt_of_le zero_lt_one hN1
  have hr : 0 < r k := Real.rpow_pos_of_pos hN _
  have hr1 : r k ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (neg_nonpos.mpr hd2.le)
  obtain ⟨F, hcov, hcard⟩ := pcd_net (pcBad a s t (k^p)) E (r k)
    (C * ((k^p : ℕ) : ℝ)^(-b)) hr hr1 (by positivity) (fun _ hx => hx.1) hv hn
  refine ⟨F, hcov, (pcd_scale_cost F.card _ C (d+2) b h hN hcard).trans ?_⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]

theorem pc_dim_bound : pcDimension := by
  intro hi a ε d he he1 hd htail hg
  let h : ℝ := (d + 3 - ε) / (d + 3)
  have hh : 0 ≤ h := div_nonneg (by linarith) (by positivity)
  obtain ⟨b, hb, hbe, p, hp, hz⟩ := pcd_exponents ε d h he hd rfl
  exact ENNReal.toReal_le_of_le_ofReal hh
    (pcd_global hi a p hp (ENNReal.ofReal h)
      (pcd_fixed_dim a ε d hd htail hg b h hb hbe hh p hp hz))

open Audit.A9080 MeasureTheory Filter

-- Integer shifts suffice for the formulation on the entire line in Theorem 1.
theorem pc_ae_real (a : ℕ → ℤ) (h : almostAllUnit (poissonian a)) :
    ∀ᵐ x ∂(volume : Measure ℝ), poissonian a x := by
  let B := Set.Icc (0 : ℝ) 1 \ {x | poissonian a x}
  let A (m : ℤ) := (fun x : ℝ => x + (m : ℝ)) ⁻¹' B
  have hA : ∀ m : ℤ, volume (A m) = 0 := by
    intro m
    exact (measure_preimage_add_right volume (m : ℝ) B).trans h
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null hA)
  intro x hx
  refine Set.mem_iUnion.mpr ⟨-⌊x⌋, ?_⟩
  change x + ((-⌊x⌋ : ℤ) : ℝ) ∈ B
  rw [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract]
  refine ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
  intro hfx
  apply hx
  rw [← Int.fract_add_floor x]
  intro s hs
  simp only [pcdg_period]
  exact hfx s hs

theorem pc_conclude (hgcd : pcGcdEstimate) (hhit : pcHitEstimate)
    (hvar : pcVarEstimate) (hdim : pcDimension) : Audit.A9080.claim_1 := by
  intro a hd ε he hE
  obtain ⟨hle, ht⟩ := hvar hgcd hhit a hd ε he hE
  refine ⟨pc_full_measure pc_interpolation a ε he hle ht, ?_⟩
  intro d hd' hg
  exact hdim pc_interpolation a ε d he hle hd' ht hg

open Audit.A9080 MeasureTheory Filter
open scoped ENNReal

-- In L115, the polynomial growth condition for distinct integers already entails d > 0.
theorem pc_growth_positive {a : ℕ → ℤ} {d : ℝ} (hd : distinctPositive a)
    (hg : pcGrowth a d) : 0 < d := by
  by_contra! hn
  obtain ⟨C, hC, hc⟩ := hg
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hI (n : ℕ) : a (n + 1) ∈ Set.Icc (-(M : ℤ)) (M : ℤ) := by
    have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h2 := Real.rpow_le_one_of_one_le_of_nonpos h1 hn
    have hh : |(a (n + 1) : ℝ)| ≤ (M : ℝ) := by
      exact (hc n).trans ((mul_le_of_le_one_right hC.le h2).trans hM.le)
    have hh' : |a (n + 1)| ≤ (M : ℤ) := by exact_mod_cast hh
    exact abs_le.mp hh'
  let f : ℕ → Set.Icc (-(M : ℤ)) (M : ℤ) := fun n => ⟨a (n + 1), hI n⟩
  apply not_injective_infinite_finite f
  intro i j heq
  exact Nat.succ.inj (hd (i+1) (j+1) (Nat.succ_pos i) (Nat.succ_pos j)
    (congrArg Subtype.val heq))

-- Retain the ENNReal upper bound before any conversion to a real number.
theorem pc_enn_dim (hi : pcInterpolation) (hv : pcVarEstimate)
    (h1 : pcGcdEstimate) (h2 : pcHitEstimate)
    (a : ℕ → ℤ) (ha : distinctPositive a) (ε : ℝ) (he : 0 < ε)
    (hE : pcHyp a ε) (d : ℝ) (hg : pcGrowth a d) :
    dimH {x : ℝ | ¬ poissonian a x} ≤ ENNReal.ofReal ((d + 3 - ε) / (d + 3)) := by
  obtain ⟨he1, htail⟩ := hv h1 h2 a ha ε he hE
  have hd := pc_growth_positive ha hg
  let h : ℝ := (d + 3 - ε) / (d + 3)
  have hh : 0 ≤ h := div_nonneg (by linarith) (by positivity)
  obtain ⟨b, hb, hbe, p, hp, hz⟩ := pcd_exponents ε d h he hd rfl
  exact pcd_global hi a p hp (ENNReal.ofReal h)
    (pcd_fixed_dim a ε d hd htail hg b h hb hbe hh p hp hz)

open Audit.A9080 MeasureTheory

-- [REPAIR] IMPLICIT_GUARD: 0 < d follows from distinctness and absolute growth. The proof pc_growth_positive shows that d ≤ 0 would force an infinite family into a finite integer interval.
theorem prove_claim_1 : Audit.A9080.claim_1 :=
  pc_conclude pc_gcd_bound pc_hit_bound pc_variance_bound pc_dim_bound

theorem pc_paper_ae (a : ℕ → ℤ) (hd : distinctPositive a) (ε : ℝ) (he : 0 < ε)
    (hE : pcHyp a ε) : ∀ᵐ x ∂(volume : Measure ℝ), poissonian a x :=
  pc_ae_real a (prove_claim_1 a hd ε he hE).1

theorem pc_paper_dim (a : ℕ → ℤ) (ha : distinctPositive a) (ε : ℝ) (he : 0 < ε)
    (hE : pcHyp a ε) (d : ℝ) (hg : pcGrowth a d) :
    dimH {x : ℝ | ¬ poissonian a x} ≤ ENNReal.ofReal ((d + 3 - ε) / (d + 3)) :=
  pc_enn_dim pc_interpolation pc_variance_bound pc_gcd_bound pc_hit_bound
    a ha ε he hE d hg

end Sub.S11403
