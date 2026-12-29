import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Audit.A4011

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10922

open Audit.A4011 Filter Finset
open scoped Topology

-- Rivoal, §3. The dimension argument is followed by the three
-- auxiliary proofs needed for a self-contained file over the frozen module.
-- [NOTE] Dimension at least one settles the range F ≤ G without a decay
-- hypothesis. If G < F the series rate is positive by its first surviving
-- term, and small enough after scaling. We allow an arbitrary positive
-- slack in the coefficient exponent, then remove it in the dimension bound.

lemma block_factorial (m n : ℕ) :
    n.factorial ^ m ≤ (m*n).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul,← Nat.add_choose_mul_factorial_mul_factorial]
    exact Nat.mul_le_mul_right _ (ih.trans (Nat.le_mul_of_pos_left _
      (Nat.choose_pos (Nat.le_add_left n (m*n)))))

lemma min_factorial_ratio (m n : ℕ) :
    1 / (2:ℝ)^(m+n+1+n) ≤
      (m.factorial:ℝ) * n.factorial / (m+n+1).factorial := by
  have h : (m+n+1).factorial ≤ (m.factorial * n.factorial) * 2^(m+n+1+n) := by
    rw [show m+n+1=m+(n+1) by omega, ← Nat.add_choose_mul_factorial_mul_factorial]
    rw [Nat.factorial_succ n,pow_add 2 (m+(n+1))]
    calc
      _ ≤ 2^(m+(n+1)) * m.factorial * (2^n * n.factorial) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
          (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=n)))
      _ = _ := by ring
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

lemma term_in_reals {a r : ℕ} (ar : admissibleRivoal a r) (n k : ℕ) :
    let K := (2*r+1)*n+1
    let m := r*n+k
    (rivoalTerm a r n 1 m).re =
      (K.factorial:ℝ) / (n.factorial:ℝ)^(2*r+1) * ((k+K).choose K:ℝ) *
        ((m.factorial:ℝ)*n.factorial / (m+n+1).factorial)^(a+1) := by
  let K := (2*r+1)*n+1
  let m := r*n+k
  have eq : rivoalTerm a r n 1 m =
      (((K.factorial:ℝ) / (n.factorial:ℝ)^(2*r+1) * ((k+K).choose K:ℝ) *
        ((m.factorial:ℝ)*n.factorial / (m+n+1).factorial)^(a+1):ℝ):ℂ) := by
    unfold rivoalTerm
    rw [one_zpow,mul_one]
    push_cast
    exact rivoal_beta_coefficient ar n k
  exact congrArg Complex.re eq

lemma re_term_le_sum {f : ℕ → ℂ} (h : Summable f) (i : ℕ)
    (hn : ∀ j, 0 ≤ (f j).re) : (f i).re ≤ ‖∑' j, f j‖ := by
  have hr : HasSum (fun j => (f j).re) (∑' j, f j).re := Complex.reCLM.hasSum h.hasSum
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [← hr.tsum_eq]
  exact hr.summable.le_tsum i fun j _ => hn j

lemma initial_lower {a r : ℕ} (ar : admissibleRivoal a r) {n : ℕ} (hn : 0 < n) :
    (1 / (2:ℝ)^(r+3))^((a+1)*n) ≤ ‖rivoalSeries a r n 1‖ := by
  have nn (j : ℕ) : 0 ≤ (rivoalTerm a r n 1 j).re := by
    rcases lt_or_ge j (r*n) with h|h
    · rw [rivoal_series_prefix_zero a r n 1 h,Complex.zero_re]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [term_in_reals ar n k]
    positivity
  unfold rivoalSeries
  have hs := prove_claim_7 a r n 1 ar (by simp)
  refine le_trans ?_ (re_term_le_sum hs (r*n+0) nn)
  rw [term_in_reals ar n 0]
  simp only [zero_add,add_zero,Nat.choose_self,Nat.cast_one,mul_one]
  have fac : 1 ≤ ((((2*r+1)*n+1).factorial:ℝ) / (n.factorial:ℝ)^(2*r+1)) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast (block_factorial (2*r+1) n).trans (Nat.factorial_le (Nat.le_succ _))
  rw [mul_comm (a+1) n,pow_mul,one_div,inv_pow (2 ^ (r+3) : ℝ) n,← pow_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) fac)
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (min_factorial_ratio (r*n) n)
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [Nat.add_mul]
  omega

lemma series_rate_pos {a r : ℕ} (ar : admissibleRivoal a r) {L : ℝ}
    (h : Tendsto (fun n : ℕ => ‖rivoalSeries a r n 1‖ ^ (1 / (n:ℝ))) atTop (𝓝 L)) :
    0 < L := by
  refine lt_of_lt_of_le (by positivity : 0 < (1 / (2:ℝ)^(r+3))^(a+1)) ?_
  apply ge_of_tendsto h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have u := initial_lower ar hn
  rw [pow_mul] at u
  have k := Real.rpow_le_rpow (by positivity) u (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [Real.pow_rpow_inv_natCast (by positivity) hn.ne'] at k
  simpa only [one_div] using k

noncomputable def polyRate (a r : ℕ) : ℝ :=
  (2:ℝ)^(a-2*r)*(2*(r:ℝ)+1)^(2*r+1)

lemma one_le_polyRate (a r : ℕ) : 1 ≤ polyRate a r :=
  one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (one_le_pow₀ (le_add_of_nonneg_left (by positivity)))

lemma growth_identity {a r : ℕ} (ar : admissibleRivoal a r) :
    rivoalBoundG a r = a + Real.log (polyRate a r) := by
  unfold rivoalBoundG polyRate
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Nat.cast_sub ar.2.le]
  push_cast
  ring

lemma rate_log_estimate {a r : ℕ} (ar : admissibleRivoal a r)
    {L : ℝ} (hp : 0 < L)
    (hL : L ≤ (2*(r:ℝ)+1)^(2*r+1)*((r*a+r:ℕ):ℝ)^(r*a+r)*
      ((a-2*r:ℕ):ℝ)^(a-2*r)/((r*a+a-r:ℕ):ℝ)^(r*a+a-r)) :
    (a:ℝ) + Real.log L ≤ rivoalBoundG a r - rivoalBoundF a r := by
  have hr := ar.1
  have ha := ar.2
  have hm : 0 < r*a+r := by omega
  have hx : 0 < a-2*r := by omega
  have hd : 0 < r*a+a-r := by omega
  have e := Real.log_le_log hp hL
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub ha.le, Nat.cast_sub (show r ≤ r*a+a by omega)] at e
  push_cast at e
  unfold rivoalBoundG rivoalBoundF
  linarith only [e]

lemma lcm_equals (n : ℕ) : rivoalLCM n = Nat.lcmUpto n := by
  unfold rivoalLCM Nat.lcmUpto
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro k hk
    have h : k+1 ∈ Finset.Icc 1 n := mem_Icc.mpr ⟨by omega,mem_range.mp hk⟩
    exact Finset.dvd_lcm (f := id) h
  · apply Finset.lcm_dvd
    intro j hj
    have g := mem_Icc.mp hj
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    exact Finset.dvd_lcm (f := fun i => i+1) (mem_range.mpr (by omega : k<n))

lemma tendsto_double : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun n => (by omega : n ≤ 2*n)) tendsto_id

lemma log_lcm_rate :
    Tendsto (fun n : ℕ => Real.log (rivoalLCM (2*n)) / (n:ℝ)) atTop (𝓝 2) := by
  have h := (Nat.tendsto_log_lcmUpto_div_atTop.comp tendsto_double).const_mul (2:ℝ)
  rw [mul_one] at h
  apply h.congr
  intro n
  rw [lcm_equals]
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma log_series_rate {a r : ℕ} (ar : admissibleRivoal a r) {L : ℝ}
    (h : Tendsto (fun n : ℕ => ‖rivoalSeries a r n 1‖ ^ (1 / (n:ℝ))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => Real.log ‖rivoalSeries a r (2*n) 1‖ / (n:ℝ))
      atTop (𝓝 (2 * Real.log L)) := by
  have p := series_rate_pos ar h
  apply ((h.log p.ne').comp tendsto_double |>.const_mul (2:ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have v : 0 < ‖rivoalSeries a r (2*n) 1‖ :=
    lt_of_lt_of_le (by positivity) (initial_lower ar (show 0<2*n by omega))
  simp only [Function.comp_apply,Real.log_rpow v,Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma error_of_rate {u : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n : ℕ => u n / (n:ℝ)) atTop (𝓝 L)) :
    sublinearError (fun n => u n - n*L) := by
  have k := h.sub (tendsto_const_nhds (x:=L))
  rw [sub_self] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [sub_div,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

lemma d_pos (n : ℕ) : 0 < (rivoalLCM n:ℝ) := by
  rw [lcm_equals]
  exact_mod_cast Nat.lcmUpto_pos n

lemma value_asymptotic {a r : ℕ} (ar : admissibleRivoal a r) {L : ℝ}
    (h : Tendsto (fun n : ℕ => ‖rivoalSeries a r n 1‖ ^ (1 / (n:ℝ))) atTop (𝓝 L))
    {u : ℕ → ℝ} (hu : ∀ n, |u n| =
      (rivoalLCM (2*n):ℝ)^a * ‖rivoalSeries a r (2*n) 1‖) :
    ∃ e : ℕ → ℝ, sublinearError e ∧ ∀ᶠ n : ℕ in atTop,
      u n ≠ 0 ∧ Real.log |u n| = n*Real.log (Real.exp (2*(a+Real.log L))) + e n := by
  have pos (n : ℕ) (hn : 0<n) : 0 < ‖rivoalSeries a r (2*n) 1‖ :=
    lt_of_lt_of_le (by positivity) (initial_lower ar (show 0<2*n by omega))
  have rate : Tendsto (fun n : ℕ => Real.log |u n| / (n:ℝ)) atTop
      (𝓝 (2*(a+Real.log L))) := by
    rw [show 2*((a:ℝ)+Real.log L) = a*2 + 2*Real.log L by ring]
    apply ((log_lcm_rate.const_mul (a:ℝ)).add (log_series_rate ar h)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [hu,Real.log_mul (pow_pos (d_pos _) _).ne' (pos n hn).ne',Real.log_pow]
    ring
  refine ⟨_,error_of_rate (u:=fun n => Real.log |u n|) rate,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact ⟨abs_pos.mp ((hu n).symm ▸ mul_pos (pow_pos (d_pos (2*n)) a) (pos n hn)),
    by rw [Real.log_exp,add_sub_cancel]⟩

lemma coefficient_asymptotic {a r i : ℕ} (ar : admissibleRivoal a r) (hi : i ≤ a)
    {p : ℕ → ℤ} (hp : ∀ n, |(p n:ℝ)| =
      (rivoalLCM (2*n):ℝ)^a * ‖rivoalP a r (2*n) i 1‖)
    {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℕ → ℝ, sublinearError e ∧ ∀ᶠ n : ℕ in atTop,
      p n = 0 ∨ Real.log |(p n:ℝ)| ≤ n*Real.log (Real.exp (2*(rivoalBoundG a r+ε))) + e n := by
  have lim : Tendsto (fun n : ℕ =>
      ((a:ℝ)*Real.log (rivoalLCM (2*n))) / (n:ℝ)) atTop (𝓝 (a*2:ℝ)) := by
    simpa only [mul_div_assoc] using log_lcm_rate.const_mul (a:ℝ)
  refine ⟨_,error_of_rate (u:=fun n => a*Real.log (rivoalLCM (2*n))) lim,?_⟩
  let C := polyRate a r
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one (one_le_polyRate a r)
  let η := Real.exp (Real.log C+ε) - C
  have hη : 0 < η := sub_pos.mpr ((Real.log_lt_iff_lt_exp cp).mp (lt_add_of_pos_right _ he))
  have hq := tendsto_double.eventually (prove_claim_12 a r i ar hi η hη)
  filter_upwards [hq,eventually_gt_atTop (0:ℕ)] with n hn hpos
  by_cases eq : p n = 0
  · exact Or.inl eq
  right
  have pn : 0 < |(p n:ℝ)| := abs_pos.mpr (by exact_mod_cast eq)
  have dp := pow_pos (d_pos (2*n)) a
  rw [hp] at pn
  have pp := pos_of_mul_pos_right pn dp.le
  have q : ‖rivoalP a r (2*n) i 1‖ ^ (1 / ((2*n:ℕ):ℝ)) ≤ Real.exp (Real.log C+ε) :=
    hn.trans_eq (show C + η = Real.exp (Real.log C+ε) by unfold η; ring)
  have u := Real.log_le_log (Real.rpow_pos_of_pos pp _) q
  rw [Real.log_rpow pp,Real.log_exp,one_div,inv_mul_eq_div] at u
  have v := (div_le_iff₀ (by positivity : (0:ℝ)<((2*n:ℕ):ℝ))).mp u
  rw [hp, Real.log_mul dp.ne' pp.ne',Real.log_pow,Real.log_exp,growth_identity ar]
  push_cast at v
  unfold C at v
  linarith only [v]

def oddSlot (i : ℕ) : ℕ := if i=0 then 0 else 2*i+1

noncomputable def oddVector (a : ℕ) (i : Fin ((a-1)/2+1)) : ℝ :=
  if i.val=0 then 1 else rivoalZetaAt (2*i.val+1)

lemma slot_le {a : ℕ} (i : Fin ((a-1)/2+1)) : oddSlot i.val ≤ a := by
  unfold oddSlot
  split <;> omega

lemma dimension_comparison (a : ℕ) :
    1 ≤ rivoalDelta a ∧ Module.finrank ℚ (Submodule.span ℚ (Set.range (oddVector a))) ≤
      rivoalDelta a := by
  let I := {j : ℕ | 3 ≤ j ∧ j ≤ a ∧ Odd j}
  let S := insert (1:ℝ) (rivoalZetaAt '' I)
  have fi : I.Finite := (Set.finite_Icc 3 a).subset fun j h => ⟨h.1,h.2.1⟩
  have fs : S.Finite := (fi.image rivoalZetaAt).insert 1
  have : Module.Finite ℚ (Submodule.span ℚ S) := Module.Finite.span_of_finite ℚ fs
  have one : {(1:ℝ)} ⊆ S := Set.singleton_subset_iff.mpr (Set.mem_insert _ _)
  have inc : Set.range (oddVector a) ⊆ S := by
    rintro _ ⟨i,rfl⟩
    unfold oddVector
    split
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨2*i.val+1,⟨by omega,by omega,⟨i.val,rfl⟩⟩,rfl⟩
  have h1 := Submodule.finrank_mono (Submodule.span_mono (R:=ℚ) one)
  rw [finrank_span_singleton one_ne_zero] at h1
  exact ⟨h1,Submodule.finrank_mono (Submodule.span_mono (R:=ℚ) inc)⟩

lemma real_zeta_cast (k : ℕ) : (rivoalZetaAt k : ℂ) = zetaPositive k := by
  unfold rivoalZetaAt zetaPositive
  rw [Complex.ofReal_tsum]
  push_cast
  rfl

lemma integral_slots (h13 : Audit.A4011.claim_13) {a r : ℕ} (ar : admissibleRivoal a r) :
    ∃ p : Fin ((a-1)/2+1) → ℕ → ℤ, ∀ i n,
      (p i n:ℂ) = (rivoalLCM (2*n):ℂ)^a * rivoalP a r (2*n) (oddSlot i.val) 1 := by
  have g (i : Fin ((a-1)/2+1)) (n : ℕ) :
      ∃ z : ℤ, (z:ℂ) = (rivoalLCM (2*n):ℂ)^a * rivoalP a r (2*n) (oddSlot i.val) 1 := by
    obtain ⟨b,eq⟩ := h13 a r (2*n) (oddSlot i.val) ar (slot_le i)
    refine ⟨(rivoalLCM (2*n):ℤ)^(oddSlot i.val)*b,?_⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← eq, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le (slot_le i)]
  choose p hp using g
  exact ⟨p,hp⟩

lemma series_vector (h9 : Audit.A4011.claim_9) {a r : ℕ} (ar : admissibleRivoal a r)
    (ao : Odd a) (ha : 3 ≤ a) (n : ℕ) :
    (∑ i : Fin ((a-1)/2+1), rivoalP a r (2*n) (oddSlot i.val) 1 *
      (oddVector a i : ℂ)) = rivoalSeries a r (2*n) 1 := by
  rw [h9 a r (2*n) ar (even_two_mul n) ao ha, Fin.sum_univ_succ,
    ← Fin.sum_univ_eq_sum_range]
  simp only [oddSlot,oddVector,Fin.val_zero,ite_true,Complex.ofReal_one,mul_one,Fin.val_succ,
    Nat.succ_ne_zero,ite_false,real_zeta_cast]

lemma scaled_vector (h9 : Audit.A4011.claim_9) {a r : ℕ} (ar : admissibleRivoal a r)
    (ao : Odd a) (ha : 3 ≤ a) {p : Fin ((a-1)/2+1) → ℕ → ℤ}
    (hp : ∀ i n, (p i n:ℂ) = (rivoalLCM (2*n):ℂ)^a * rivoalP a r (2*n) (oddSlot i.val) 1)
    (n : ℕ) :
    |∑ i, (p i n:ℝ)*oddVector a i| = (rivoalLCM (2*n):ℝ)^a * ‖rivoalSeries a r (2*n) 1‖ := by
  have iden : ((∑ i, (p i n:ℝ)*oddVector a i : ℝ):ℂ) =
      (rivoalLCM (2*n):ℂ)^a * rivoalSeries a r (2*n) 1 := by
    rw [Complex.ofReal_sum, ← series_vector h9 ar ao ha, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul,Complex.ofReal_intCast,hp,mul_assoc]
  have e := congrArg norm iden
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,Complex.norm_natCast] at e
  exact e

lemma apply_rates {D G F A : ℝ} (dp : 1 ≤ D) (gp : 0 < G) (ub : A ≤ G-F)
    (bound : A < 0 → ∀ ε : ℝ, 0 < ε → 1 - (2*A)/(2*(G+ε)) ≤ D) :
    F/G ≤ D := by
  rw [div_le_iff₀ gp]
  by_contra! h
  have ap : A < 0 := by linarith only [h,ub,mul_le_mul_of_nonneg_right dp gp.le]
  have d : 0 < D := zero_lt_one.trans_le dp
  let ε := (F-D*G)/D
  have ep : 0 < ε := div_pos (sub_pos.mpr h) d
  have ee : ε*D = F-D*G := div_mul_cancel₀ _ d.ne'
  have g := bound ap ε ep
  have j : 1-D ≤ (2*A)/(2*(G+ε)) := by linarith only [g]
  have k := (le_div_iff₀ (by positivity : 0<2*(G+ε))).mp j
  linarith only [k,ee,ub,ep]

lemma dimension_argument (h8 : Audit.A4011.claim_8) (h9 : Audit.A4011.claim_9)
    (h13 : Audit.A4011.claim_13) : Audit.A4011.claim_14 := by
  intro a r ao ha hr har
  have ar : admissibleRivoal a r := ⟨hr,har⟩
  obtain ⟨low,comp⟩ := dimension_comparison a
  obtain ⟨L,hL,upper⟩ := prove_claim_11 a r ar
  have lp := series_rate_pos ar hL
  have rate := rate_log_estimate ar lp upper
  have gp : 0 < rivoalBoundG a r := by
    rw [growth_identity ar]
    exact add_pos_of_pos_of_nonneg (by positivity) (Real.log_nonneg (one_le_polyRate _ _))
  apply apply_rates (by exact_mod_cast low) gp rate
  intro ap ε ep
  obtain ⟨p,hp⟩ := integral_slots h13 ar
  have coeff (i : Fin ((a-1)/2+1)) (n : ℕ) :
      |(p i n:ℝ)| = (rivoalLCM (2*n):ℝ)^a * ‖rivoalP a r (2*n) (oddSlot i.val) 1‖ := by
    rw [← Complex.norm_intCast, hp,norm_mul,norm_pow,Complex.norm_natCast]
  have form := value_asymptotic ar hL
    (u:=fun n => ∑ i, (p i n:ℝ)*oddVector a i) (scaled_vector h9 ar ao ha hp)
  have b := h8 ((a-1)/2+1) (oddVector a) (by omega) p
    (Real.exp (2*(a+Real.log L))) (Real.exp (2*(rivoalBoundG a r+ε)))
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith only [ap]))
    (Real.one_lt_exp_iff.mpr (by positivity)) form
    (fun i => coefficient_asymptotic ar (slot_le i) (coeff i) ep)
  rw [Real.log_exp,Real.log_exp] at b
  exact b.trans (by exact_mod_cast comp)

/- Rivoal, Lemme 5. The order-m Taylor coefficient at the point x
   multiplied by d^m will be integral. We first prove closure under products
   by Leibniz, including order zero. -/
open Finset Audit.A4011
open scoped BigOperators

def ZValue (z : ℂ) : Prop := ∃ b : ℤ, z = b

lemma zvalue_one : ZValue 1 := ⟨1,by simp⟩
lemma ZValue.neg {z : ℂ} (h : ZValue z) : ZValue (-z) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨-b,by simp⟩

lemma ZValue.mul {z w : ℂ} (h : ZValue z) (g : ZValue w) : ZValue (z*w) := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨c,rfl⟩ := g
  exact ⟨b*c,by simp⟩

lemma ZValue.pow {z : ℂ} (h : ZValue z) (i : ℕ) : ZValue (z^i) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b^i,by simp⟩

lemma zvalue_sum {α : Type*} {s : Finset α} {f : α → ℂ}
    (h : ∀ i ∈ s, ZValue (f i)) : ZValue (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a,ha⟩ := h x (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    exact ⟨a+b,by rw [sum_insert hx,ha,hb,Int.cast_add]⟩

noncomputable def jet (d x : ℂ) (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  d^m * iteratedDeriv m f x / m.factorial

structure GoodJet (d x : ℂ) (f : ℂ → ℂ) : Prop where
  regular : AnalyticAt ℂ f x
  integral : ∀ m, ZValue (jet d x f m)

variable {d x : ℂ} {f g : ℂ → ℂ}

lemma const_jet (d x b : ℂ) (hb : ZValue b) : GoodJet d x (fun _ => b) := by
  refine ⟨analyticAt_const,?_⟩
  rintro (_|m)
  · simpa [jet] using hb
  · exact ⟨0,by simp [jet,iteratedDeriv_const]⟩

lemma jet_leibniz (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (m : ℕ) :
    jet d x (fun t => f t * g t) m =
    ∑ i ∈ range (m+1), jet d x f i * jet d x g (m-i) := by
  unfold jet
  rw [iteratedDeriv_fun_mul (hf.contDiffAt) (hg.contDiffAt),mul_sum,Finset.sum_div]
  refine sum_congr rfl ?_
  intro i hi
  have le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have comb : (m.choose i : ℂ) * i.factorial * (m-i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have dd : d^m = d^i * d^(m-i) := by rw [← pow_add,Nat.add_sub_of_le le]
  have p : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have q : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have r : ((m-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [dd]
  field_simp
  rw [← comb]
  ring

lemma GoodJet.mul (hf : GoodJet d x f) (hg : GoodJet d x g) :
    GoodJet d x (fun t => f t * g t) := by
  refine ⟨hf.regular.mul hg.regular,fun m => ?_⟩
  rw [jet_leibniz hf.regular hg.regular]
  exact zvalue_sum fun i _ => (hf.integral i).mul (hg.integral _)

lemma GoodJet.pow (hf : GoodJet d x f) (m : ℕ) :
    GoodJet d x (fun t => (f t)^m) := by
  induction m with
  | zero => simp only [pow_zero];exact const_jet _ _ _ zvalue_one
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

lemma product_jet {ι : Type*} {s : Finset ι} {u : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, GoodJet d x (u i)) : GoodJet d x (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const_jet _ _ _ zvalue_one
  | @insert i s ne ih =>
    simp only [prod_insert ne]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma GoodJet.add (hf : GoodJet d x f) (hg : GoodJet d x g) :
    GoodJet d x (fun t => f t + g t) := by
  refine ⟨hf.regular.add hg.regular,fun m => ?_⟩
  obtain ⟨a,ha⟩ := hf.integral m
  obtain ⟨b,hb⟩ := hg.integral m
  refine ⟨a+b,?_⟩
  unfold jet at *
  change d^m * iteratedDeriv m (f+g) x / _ = _
  rw [iteratedDeriv_add hf.regular.contDiffAt hg.regular.contDiffAt,mul_add,add_div,ha,hb,Int.cast_add]

lemma GoodJet.inv_one (hf : GoodJet d x f) (hx : f x = 1) :
    GoodJet d x (fun t => (f t)⁻¹) := by
  let h := fun t => (f t)⁻¹
  have ne : f x ≠ 0 := by rw [hx]; exact one_ne_zero
  have hn : (fun t => h t * f t) =ᶠ[nhds x] (fun _ => 1) := by
    filter_upwards [hf.regular.continuousAt.eventually_ne ne] with y hy
    exact inv_mul_cancel₀ hy
  have hh : AnalyticAt ℂ h x := hf.regular.inv ne
  refine ⟨hh,?_⟩
  change ∀ m, ZValue (jet d x h m)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _|m
    · simpa [jet,h,hx] using zvalue_one
    have z : jet d x (fun t => h t * f t) (m+1) = 0 := by
      unfold jet
      rw [hn.iteratedDeriv_eq]
      simp [iteratedDeriv_const]
    rw [jet_leibniz hh hf.regular,sum_range_succ,Nat.sub_self,
      show jet d x f 0 = 1 by simp [jet,hx],mul_one] at z
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans z)]
    exact (zvalue_sum fun i hi => (ih i (mem_range.mp hi)).mul (hf.integral _)).neg

lemma GoodJet.sub (hf : GoodJet d x f) (hg : GoodJet d x g) :
    GoodJet d x (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    hf.add ((const_jet d x _ zvalue_one.neg).mul hg)

lemma linear_jet {a c : ℂ} (e : x + a = c) (hc : c ≠ 0) (h : ZValue (d/c)) :
    GoodJet d x (fun t => (t + a) / c) := by
  refine ⟨(analyticAt_id.add analyticAt_const).div analyticAt_const hc,?_⟩
  intro m
  unfold jet
  rw [iteratedDeriv_div_const,iteratedDeriv_fun_add (f:= fun z : ℂ => z) (g:= fun _ => a) contDiffAt_id contDiffAt_const,
      iteratedDeriv_fun_id,iteratedDeriv_const]
  match m with
  | 0 => simpa [e, hc] using zvalue_one
  | 1 => simpa [div_eq_mul_inv] using h
  | n+2 => exact ⟨0, by simp⟩

lemma divides_lcm {N k : ℕ} (h : 0 < k) (le : k ≤ N) :
    ZValue ((rivoalLCM N : ℂ)/k) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨z,hz⟩ : k+1 ∣ rivoalLCM N := Finset.dvd_lcm (f:=fun i => i+1)
      (mem_range.mpr (show k < N from le))
    have ne : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact ⟨z,by rw [hz,Nat.cast_mul,mul_div_cancel_left₀ _ ne,Int.cast_natCast]⟩

noncomputable def consecutive (x : ℂ) (m : ℕ) (q : ℤ) (t : ℂ) : ℂ :=
  rising (t-x+q+1) m / m.factorial

lemma consecutive_at_zero {N m : ℕ} (le : m ≤ N) :
    GoodJet (rivoalLCM N) x (consecutive x m 0) := by
  induction m with
  | zero =>
    have e : consecutive x 0 0 = fun _ => 1 := by ext; simp [consecutive,rising]
    rw [e]
    exact const_jet _ _ _ zvalue_one
  | succ m ih =>
    have e : consecutive x (m+1) 0 =
        fun t => consecutive x m 0 t * ((t+(-x+(m+1 : ℕ)))/(m+1 : ℕ)) := by
      funext t
      simp only [consecutive,rising,prod_range_succ,Nat.factorial_succ,Nat.cast_mul,
        Int.cast_zero,add_zero,div_mul_div_comm]
      congr 1 <;> push_cast <;> ring
    rw [e]
    apply (ih (by omega)).mul
    exact linear_jet (by abel) (by exact_mod_cast Nat.succ_ne_zero m)
      (divides_lcm (Nat.succ_pos m) le)

lemma consecutive_diff (x : ℂ) (m : ℕ) (q : ℤ) (t : ℂ) :
    consecutive x (m+1) (q+1) t = consecutive x (m+1) q t + consecutive x m (q+1) t := by
  let s := t-x+(q:ℂ)+1
  have e : rising s (m+1) = rising (s+1) m * s := by
    unfold rising
    rw [prod_range_succ']
    simp only [Nat.cast_zero,add_zero]
    congr 1
    exact prod_congr rfl fun j _ => by push_cast;ring
  have ee : rising (s+1) (m+1) = rising (s+1) m * (s+1+m) := by
    unfold rising
    rw [prod_range_succ]
  have h : t-x+((q+1 : ℤ):ℂ)+1 = s+1 := by unfold s;push_cast;ring
  unfold consecutive
  rw [h,ee,e,Nat.factorial_succ,Nat.cast_mul]
  have p : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have a : ((m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  push_cast
  ring

lemma consecutive_jet {N m : ℕ} (le : m ≤ N) (q : ℤ) :
    GoodJet (rivoalLCM N) x (consecutive x m q) := by
  induction m generalizing q with
  | zero =>
    have e : consecutive x 0 q = fun _ => 1 := by ext; simp [consecutive,rising]
    rw [e]
    exact const_jet _ _ _ zvalue_one
  | succ m ih =>
    have prev := ih (by omega)
    induction q using Int.induction_on with
    | zero => exact consecutive_at_zero le
    | succ i hi =>
      rw [show consecutive x (m+1) (i+1) =
        fun t => consecutive x (m+1) i t + consecutive x m (i+1) t from
        funext (consecutive_diff x m i)]
      exact hi.add (prev _)
    | pred i hi =>
      have e : consecutive x (m+1) (-↑i-1) =
          fun t => consecutive x (m+1) (-↑i) t - consecutive x m (-↑i) t := by
        funext t
        have j := consecutive_diff x m (-↑i-1) t
        rw [sub_add_cancel] at j
        exact (eq_sub_of_add_eq j.symm)
      rw [e]
      exact hi.sub (prev _)

/- Split the two long rising products into blocks of n consecutive factors. -/
lemma long_jet {a : ℂ} (hx : ZValue x) (ha : ZValue a) (N r : ℕ) :
    GoodJet (rivoalLCM N) x (fun t => rising (t+a) (r*N) / (N.factorial:ℂ)^r) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := ha
  induction r with
  | zero =>
    simp only [Nat.zero_mul,rising,range_zero,prod_empty,pow_zero,div_one]
    exact const_jet _ _ _ zvalue_one
  | succ r ih =>
    let q : ℤ := u + v + ↑(r*N) - 1
    have h := consecutive_jet (x:=(u:ℂ)) (le_refl N) q
    have f : (fun t : ℂ => rising (t+v) ((r+1)*N) / (N.factorial:ℂ)^(r+1)) =
        fun t => rising (t+v) (r*N) / (N.factorial:ℂ)^r * consecutive (u:ℂ) N q t := by
      funext t
      simp only [consecutive,rising,Nat.succ_mul,prod_range_add,pow_succ,div_mul_div_comm]
      congr 2
      exact prod_congr rfl fun i _ => by unfold q;push_cast;ring
    rw [f]
    exact ih.mul h

lemma deleted_constant {N j : ℕ} (le : j ≤ N) :
    (∏ l ∈ (range (N+1)).erase j, ((l:ℂ)-j)) =
      (-1 : ℂ)^j * (j.factorial:ℂ) * (N-j).factorial := by
  let f : ℕ → ℂ := fun l => if l ≠ j then (l:ℂ)-j else 1
  rw [← filter_ne',prod_filter]
  change (∏ l ∈ range (N+1), f l) = _
  rw [show N+1 = j+(N-j+1) by omega,prod_range_add]
  congr 1
  · rw [← prod_range_reflect f j,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    have p : (-1:ℂ)^j = ∏ _l ∈ range j, (-1:ℂ) := by simp
    rw [p,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    have h : ((j-1-i : ℕ) : ℂ) + i + 1 = j := by exact_mod_cast (by omega : j-1-i+i+1=j)
    unfold f
    rw [ite_eq_left (by omega : j-1-i ≠ j)]
    push_cast
    linear_combination h
  · rw [prod_range_succ',show f (j+0) = 1 by simp [f],mul_one,
        Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    unfold f
    rw [ite_eq_left (by omega : j+(i+1) ≠ j)]
    push_cast
    ring

lemma deleted_scaled {N j : ℕ} (le : j ≤ N) :
    ((-1 : ℂ)^j * (N.choose j:ℂ)) * (∏ l ∈ (range (N+1)).erase j, ((l:ℂ)-j))
      = N.factorial := by
  have comb : (N.choose j : ℂ) * j.factorial * (N-j).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have h : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_pow];simp
  rw [deleted_constant le,← comb]
  linear_combination (N.choose j:ℂ) * j.factorial * (N-j).factorial * h

lemma diff_lcm {N j l : ℕ} (hl : l ≤ N) (hj : j ≤ N) (ne : l ≠ j) :
    ZValue ((rivoalLCM N:ℂ)/((l:ℂ)-j)) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have p := (divides_lcm (N:=N) (by omega : 0 < j-l) (by omega)).neg
    rw [Nat.cast_sub lt.le,← div_neg,neg_sub] at p
    exact p
  · have p := divides_lcm (N:=N) (by omega : 0 < l-j) (by omega)
    rw [Nat.cast_sub gt.le] at p
    exact p

lemma denominator_jet {N j : ℕ} (le : j ≤ N) :
    GoodJet (rivoalLCM N) (-((j:ℂ)+1))
      (fun t => (N.factorial:ℂ)/(∏ l ∈ (range (N+1)).erase j, (t+l+1))) := by
  let s := (range (N+1)).erase j
  let b := (-1 : ℂ)^j * (N.choose j : ℂ)
  have hz : ZValue b := zvalue_one.neg.pow j |>.mul ⟨N.choose j,by simp⟩
  have split : (fun t : ℂ => (N.factorial:ℂ)/(∏ l ∈ s, (t+l+1))) =
      fun t => b * ∏ l ∈ s, ((t + ((l:ℂ)+1)) / ((l:ℂ)-j))⁻¹ := by
    funext t
    simp only [inv_div,prod_div_distrib,← mul_div_assoc,← add_assoc]
    rw [show b * (∏ l ∈ s, ((l:ℂ)-j)) = N.factorial from deleted_scaled le]
  rw [split]
  apply (const_jet _ _ _ hz).mul
  apply product_jet (u:=fun (l : ℕ) (t : ℂ) => ((t+((l:ℂ)+1))/((l:ℂ)-j))⁻¹)
  intro l hl
  obtain ⟨ne,h⟩ := mem_erase.mp hl
  have eq : -((j : ℂ)+1) + (l+1) = (l:ℂ)-j := by ring
  have nz : (l:ℂ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  exact (linear_jet eq nz (diff_lcm (Nat.le_of_lt_succ (mem_range.mp h)) le ne)).inv_one
    (by rw [eq,div_self nz])

lemma regroup {a r : ℕ} (h : 2*r ≤ a) {u : ℂ} (hu : u ≠ 0) (L R v : ℂ) :
    u^(a-2*r) * L * R / v^a = L / u^r * (R / u^r) * (u/v)^a := by
  have e : u^a = u^r * u^r * u^(a-2*r) := by
    rw [← pow_add,← pow_add,show r+r+(a-2*r) = a by omega]
  rw [div_pow,← mul_div_assoc,e,div_mul_div_comm,← mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu))]
  ring

lemma integer_coeff {a r N j : ℕ} (ar : admissibleRivoal a r) (le : j ≤ N) (i : ℕ) :
    ZValue ((rivoalLCM N:ℂ)^(a-i) * rivoalCoeff a r N i j) := by
  have z : ZValue (-((j:ℂ)+1)) := ⟨-((j:ℤ)+1),by simp⟩
  have l := long_jet z (show ZValue (-((r*N:ℕ):ℂ)+1) from ⟨-↑(r*N)+1,by simp⟩) N r
  have b := long_jet z (show ZValue ((N:ℂ)+2) from ⟨(N:ℤ)+2,by simp⟩) N r
  have t := ((l.mul b).mul ((denominator_jet le).pow a)).integral (a-i)
  have p : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  simp only [jet,← regroup ar.2.le p,← add_assoc] at t
  unfold rivoalCoeff
  rw [← mul_div_assoc]
  simp only [rivoalNumerator,prod_pow,sub_eq_add_neg]
  exact t

/- At z = 1 the extra harmonic factors in the constant term are paid
   for by the remaining i powers of the same least common multiple. -/
lemma constant_summand {a r N j k : ℕ} (ar : admissibleRivoal a r)
    (le : j ≤ N) (lt : k < j) {i : ℕ} (hi : i ≤ a) :
    ZValue ((rivoalLCM N:ℂ)^a * (rivoalCoeff a r N i j * (1/((k:ℂ)+1)^i))) := by
  have h := (integer_coeff ar le i).mul
    ((divides_lcm (Nat.succ_pos k) (show k+1 ≤ N by omega)).pow i)
  rw [Nat.cast_succ,div_pow] at h
  convert h using 1
  rw [show (rivoalLCM N:ℂ)^a = (rivoalLCM N:ℂ)^(a-i) * (rivoalLCM N:ℂ)^i by
      rw [← pow_add,Nat.sub_add_cancel hi]]
  ring

lemma auxiliary_result_13 : Audit.A4011.claim_13 := by
  intro a r N i ar hi
  change ZValue _
  unfold rivoalP
  by_cases e : i = 0
  · subst i
    simp only [ite_true,Nat.sub_zero,one_pow,mul_neg,Finset.mul_sum]
    apply ZValue.neg
    apply zvalue_sum
    intro l hl
    apply zvalue_sum
    intro j hj
    apply zvalue_sum
    intro k hk
    exact constant_summand ar (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hl)
  · simp only [ite_eq_right e,one_pow,mul_one,Finset.mul_sum]
    exact zvalue_sum fun j hj => integer_coeff ar (Nat.le_of_lt_succ (mem_range.mp hj)) i

open Audit.A4011 Filter Finset
open scoped Topology

-- [NOTE] Asymptotics only constrain a tail. The real logarithmic equality
-- is for a nonzero form on this tail. In a logarithmic upper bound, a
-- vanishing coefficient satisfies the equivalent exponential bound
-- automatically. No finite logarithm of zero is used in the argument.

lemma boxes_simultaneous {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℝ)
    (M : ℕ) (hM : 0 < M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^(Fintype.card ι) ∧
      ∃ z : ι → ℤ, ∀ i, |(q:ℝ) * y i - z i| < 1 / (M:ℝ) := by
  let K := M^(Fintype.card ι)
  have hm : (0:ℝ)<M := by exact_mod_cast hM
  let t (k : ℕ) (i : ι) := Int.fract ((k:ℝ) * y i) * M
  have pos (k : ℕ) (i : ι) : 0 ≤ t k i := mul_nonneg (Int.fract_nonneg _) hm.le
  let f (k : Fin (K+1)) (i : ι) : Fin M :=
    ⟨⌊t k i⌋₊,(Nat.floor_lt (pos k i)).mpr (by
      unfold t
      exact (mul_lt_mul_of_pos_right (Int.fract_lt_one _) hm).trans_eq (one_mul _))⟩
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [K])
  obtain ⟨i,j,lt,e⟩ : ∃ i j : Fin (K+1), j < i ∧ f i = f j :=
    (lt_or_gt_of_ne ne).elim (fun h => ⟨v,u,h,eq.symm⟩) (fun h => ⟨u,v,h,eq⟩)
  refine ⟨i.val-j.val, Nat.sub_pos_of_lt lt, Nat.le_trans (Nat.sub_le _ _)
    (Nat.le_of_lt_succ i.isLt),fun a => ⌊(i.val:ℝ)*y a⌋-⌊(j.val:ℝ)*y a⌋,?_⟩
  intro a
  have h : ⌊t i a⌋₊ = ⌊t j a⌋₊ := congrArg Fin.val (congrFun e a)
  have uu := Nat.lt_floor_add_one (t i a)
  have ul := Nat.floor_le (pos i a)
  rw [h] at uu ul
  have p : |t i a-t j a| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Nat.floor_le (pos j a),Nat.lt_floor_add_one (t j a)]
  rw [lt_div_iff₀ hm,← abs_of_pos hm,← abs_mul]
  dsimp only
  rw [Nat.cast_sub (show j.val ≤ i.val from le_of_lt lt),Int.cast_sub]
  convert p using 2
  unfold t Int.fract
  ring

lemma approximate_basis {d : ℕ} (w : Fin d → ℝ) (k : Fin d) (hk : w k ≠ 0)
    (M : ℕ) (hM : 0<M) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^(d-1) ∧
      ∃ z : Fin d → ℤ, ∀ i, |(q:ℝ) * (w i / w k) - z i| ≤ 1 / (M:ℝ) := by
  let s := (univ : Finset (Fin d)).erase k
  obtain ⟨q,qp,qu,z,hz⟩ := boxes_simultaneous (fun i : ↥s => w i / w k) M hM
  have card : Fintype.card ↥s = d-1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [card] at qu
  refine ⟨q,qp,qu,fun i => if h : i ∈ s then z ⟨i,h⟩ else (q:ℤ),?_⟩
  intro i
  by_cases e : i=k
  · subst i
    simp [s,hk]
  · have hi : i ∈ s := mem_erase.mpr ⟨e,mem_univ i⟩
    simp only [dite_eq_left hi]
    exact (hz ⟨i,hi⟩).le

lemma clear_coords {N d : ℕ} (c : Fin N → Fin d → ℚ) :
    ∃ D : ℕ, 0<D ∧ ∃ v : Fin N → Fin d → ℤ, ∀ i j, (D:ℝ) * c i j = v i j := by
  let D := ∏ i, ∏ j, (c i j).den
  have dp : 0<D := prod_pos fun i _ => prod_pos fun j _ => Rat.den_pos _
  have ex (i : Fin N) (j : Fin d) : ∃ z : ℤ, (D:ℝ)*(c i j:ℝ)=z := by
    have h : (c i j).den ∣ D :=
      (dvd_prod_of_mem (fun k => (c i k).den) (mem_univ j)).trans
        (dvd_prod_of_mem (fun k => ∏ l, (c k l).den) (mem_univ i))
    obtain ⟨u,hu⟩ := h
    have mul : ((c i j).den:ℝ)*(c i j:ℝ)=(c i j).num := by
      exact_mod_cast congrArg (fun q : ℚ => (q:ℝ)) (Rat.den_mul_eq_num (c i j))
    refine ⟨↑u*(c i j).num,?_⟩
    rw [hu,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← mul]
    ring
  choose v hv using ex
  exact ⟨D,dp,v,hv⟩

noncomputable def spanDim {N : ℕ} (θ : Fin N → ℝ) :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range θ))

lemma scaled_coordinates {N : ℕ} (θ : Fin N → ℝ) (ne : ∃ i, θ i ≠ 0) :
    ∃ (w : Fin (spanDim θ) → ℝ) (k : Fin (spanDim θ)) (D : ℕ)
      (v : Fin N → Fin (spanDim θ) → ℤ),
      w k ≠ 0 ∧ 0 < D ∧ ∀ i, (D:ℝ) * θ i = ∑ j, (v i j:ℝ) * w j := by
  let S := Submodule.span ℚ (Set.range θ)
  let y (i : Fin N) : S := ⟨θ i, Submodule.subset_span ⟨i,rfl⟩⟩
  have : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  obtain ⟨i0,e⟩ := ne
  have : Nontrivial S := ⟨y i0,0,fun h => e (congrArg Subtype.val h)⟩
  let B := Module.finBasis ℚ S
  let c (i : Fin N) := fun j => B.repr (y i) j
  let w := fun j => (B j).val
  let k : Fin (spanDim θ) := ⟨0,Module.finrank_pos (R:=ℚ) (M:=S)⟩
  obtain ⟨D,hD,v,hv⟩ := clear_coords c
  refine ⟨w,k,D,v,fun h => (B.ne_zero k) (Subtype.ext h),hD,?_⟩
  intro i
  have z : ∑ j, (c i j:ℝ)*w j = θ i := by
    have t := congrArg Subtype.val (B.sum_repr (y i))
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Rat.smul_def] using t
  rw [← z,mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_assoc,hv]

lemma span_approximation {N : ℕ} (θ : Fin N → ℝ) (ne : ∃ i, θ i ≠ 0) :
    ∃ K C : ℝ, K ≠ 0 ∧ 0<C ∧ ∀ M : ℕ, 0<M →
      ∃ q : ℕ, 0<q ∧ q≤M^(spanDim θ-1) ∧
      ∃ z : Fin N → ℤ, ∀ i, |K*q*θ i-z i| ≤ C/M := by
  obtain ⟨w,k,D,v,hk,hD,eq⟩ := scaled_coordinates θ ne
  let C := 1 + ∑ i, ∑ j, |(v i j:ℝ)|
  have hC : 0<C := by unfold C; positivity
  refine ⟨D / w k,C,div_ne_zero (by positivity) hk,hC,?_⟩
  intro M hM
  obtain ⟨q,qp,qu,u,hu⟩ := approximate_basis w k hk M hM
  refine ⟨q,qp,qu,fun i => ∑ j, v i j * u j,?_⟩
  intro i
  have a : ∑ j, |(v i j:ℝ)| ≤ C := by
    have h := single_le_sum (f:=fun i => ∑ j, |(v i j:ℝ)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have ident : (D:ℝ) / w k * q * θ i - (↑(∑ j, v i j * u j) : ℝ) =
      ∑ j, (v i j:ℝ) * ((q:ℝ)*(w j/w k) - u j) := by
    rw [show (D:ℝ)/w k*q*θ i=(q:ℝ)/w k*((D:ℝ)*θ i) by ring,
       eq i,Finset.mul_sum,Int.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_mul]
    ring
  rw [ident]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right a (Nat.cast_nonneg M))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (hu j) (abs_nonneg (v i j:ℝ))

lemma little_error_bound {e : ℕ → ℝ} (he : sublinearError e)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, |e n| ≤ δ * n := by
  filter_upwards [Metric.tendsto_nhds.mp he δ hd, eventually_ge_atTop 1] with n h hn
  change dist (e n / (n:ℝ)) 0 < δ at h
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n)] at h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact ((div_lt_iff₀ hn').mp h).le

lemma entry_bound {p : ℕ → ℤ} {B δ : ℝ} (hd : 0 < δ)
    (co : ∃ e : ℕ → ℝ, sublinearError e ∧
        ∀ᶠ n : ℕ in atTop, p n = 0 ∨ Real.log |(p n:ℝ)| ≤ n * B + e n) :
    ∀ᶠ n : ℕ in atTop, |(p n:ℝ)| ≤ Real.exp ((B+δ) * n) := by
  obtain ⟨e,he,hh⟩ := co
  filter_upwards [little_error_bound he hd,hh] with n err h
  by_cases z : p n = 0
  · simpa only [z,Int.cast_zero,abs_zero] using (Real.exp_pos ((B+δ)*n)).le
  have hp : 0 < |(p n:ℝ)| := abs_pos.mpr (by exact_mod_cast z)
  apply (Real.log_le_log_iff hp (Real.exp_pos _)).mp
  rw [Real.log_exp]
  linarith only [h.resolve_left z,(abs_le.mp err).2]

lemma room_for_margin {m A B : ℝ} (hm : 0 ≤ m) (lt : m*B < A) :
    ∃ δ : ℝ, 0 < δ ∧ m*(B+7*δ)+3*δ < A := by
  have pos : 0 < 7*m+4 := by positivity
  let δ := (A-m*B)/(7*m+4)
  have hp : 0 < δ := div_pos (sub_pos.mpr lt) pos
  refine ⟨δ,hp,?_⟩
  have eq : δ*(7*m+4) = A-m*B := div_mul_cancel₀ _ pos.ne'
  linarith only [hp,eq]

lemma choose_scale (N n₀ : ℕ) {A K C δ : ℝ}
    (hk : K ≠ 0) (hd : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ 1 ≤ δ*T ∧ A ≤ δ*T ∧ n₀*A ≤ δ*T ∧
      2*|K| < Real.exp (δ*T) ∧ N*C < |K| * Real.exp (δ*T) := by
  have kp := abs_pos.mpr hk
  obtain ⟨Y,hy⟩ := exists_gt (max (max 1 A) (max (n₀*A) (max (2*|K|) (N*C/|K|))))
  simp only [max_lt_iff] at hy
  have hY : 0 < Y := lt_trans zero_lt_one hy.1.1
  refine ⟨Y/δ,div_pos hY hd,?_⟩
  rw [mul_div_cancel₀ _ hd.ne']
  have ex : Y < Real.exp Y := lt_of_lt_of_le (by linarith : Y < Y+1) (Real.add_one_le_exp _)
  refine ⟨hy.1.1.le,hy.1.2.le,hy.2.1.le,hy.2.2.1.trans ex,?_⟩
  rw [mul_comm |K|]
  exact (div_lt_iff₀ kp).mp (hy.2.2.2.trans ex)

lemma mesh_bounds {B δ T : ℝ} (hb : 0 < B) (hd : 0 < δ)
    (ht : 0 < T) (h1 : 1 ≤ δ*T) :
    ∃ M : ℕ, 0 < M ∧ Real.exp ((B+6*δ)*T) ≤ (M:ℝ) ∧
      (M:ℝ) ≤ Real.exp ((B+7*δ)*T) := by
  let X := (B+6*δ)*T
  have hX : 0 ≤ X := by unfold X; positivity
  have h : Real.exp X ≤ (⌈Real.exp X⌉₊:ℝ) := Nat.le_ceil _
  have big : 2 ≤ Real.exp (δ*T) := by linarith only [h1,Real.add_one_le_exp (δ*T)]
  refine ⟨⌈Real.exp X⌉₊,Nat.ceil_pos.mpr (Real.exp_pos _),h,?_⟩
  rw [show (B+7*δ)*T=X+δ*T by unfold X; ring, Real.exp_add]
  refine (Nat.ceil_lt_add_one (Real.exp_pos X).le).le.trans ?_
  have lo : 1 ≤ Real.exp X := Real.one_le_exp hX
  linarith only [lo, mul_le_mul_of_nonneg_left big (Real.exp_pos X).le]

lemma denom_bounds {q M m : ℕ} {B δ T : ℝ} (hq : 0 < q) (hu : q ≤ M^m)
    (hm : 0 < M) (mx : (M:ℝ) ≤ Real.exp ((B+7*δ)*T)) :
    0 ≤ Real.log q ∧ Real.log q ≤ m*(B+7*δ)*T := by
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have mp : (0:ℝ)<M := by exact_mod_cast hm
  have ju : (q:ℝ) ≤ (M:ℝ)^m := by exact_mod_cast hu
  have u := Real.log_le_log mp mx
  rw [Real.log_exp] at u
  refine ⟨Real.log_nonneg (by exact_mod_cast hq), (Real.log_le_log qp ju).trans ?_⟩
  rw [Real.log_pow,mul_assoc (m:ℝ)]
  exact mul_le_mul_of_nonneg_left u (Nat.cast_nonneg _)

lemma pick_index {A x T δ : ℝ} {n₀ : ℕ} (ha : 0 < A) (hδ : 0 < δ)
    (ht : 0 < T) (htA : A ≤ δ*T) (htN : n₀*A ≤ δ*T)
    (hx : 0 ≤ x) (hu : x+3*(δ*T) ≤ T*A) :
    ∃ n : ℕ, n₀ ≤ n ∧ (n:ℝ) ≤ T ∧ 2*(δ*T) ≤ n*A - x ∧ n*A - x ≤ 3*(δ*T) := by
  let y := (x+2*(δ*T))/A
  have hy : 0 ≤ y := by unfold y; positivity
  let n := ⌈y⌉₊
  have low : y ≤ (n:ℝ) := Nat.le_ceil y
  have high : (n:ℝ) < y+1 := Nat.ceil_lt_add_one hy
  have ya : y*A = x+2*(δ*T) := div_mul_cancel₀ _ ha.ne'
  have bot : x+2*(δ*T) ≤ n*A := (div_le_iff₀ ha).mp low
  have top : n*A ≤ x+3*(δ*T) := by
    linarith only [mul_lt_mul_of_pos_right high ha,ya,htA]
  refine ⟨n,?_,le_of_mul_le_mul_right (top.trans hu) ha,?_,?_⟩
  · have h : (n₀:ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ ha
      linarith only [hx,htN,bot,mul_pos hδ ht]
    exact_mod_cast h
  · linarith only [bot]
  · linarith only [top]

lemma linear_form_size {A δ T x K : ℝ} {n q : ℕ} (hk : K ≠ 0) (hq : 0 < q)
    (hx : x ≠ 0) (hd : 0 < δ) (hn : (n:ℝ) ≤ T)
    (he : |Real.log |x| + n*A| ≤ δ*n)
    (hl : 2*(δ*T) ≤ n*A - Real.log q) (hu : n*A - Real.log q ≤ 3*(δ*T))
    (big : 2*|K| < Real.exp (δ*T)) :
    |K| * Real.exp (-(4*(δ*T))) ≤ |K*q*x| ∧ |K*q*x| < 1/2 := by
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have px : 0 < (q:ℝ)*|x| := mul_pos qp (abs_pos.mpr hx)
  have e := abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hn hd.le))
  have eq : Real.log ((q:ℝ)*|x|) = Real.log q + Real.log |x| :=
    Real.log_mul qp.ne' (abs_pos.mpr hx).ne'
  rw [abs_mul, abs_mul, abs_of_pos qp, mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
    apply (Real.log_le_log_iff (Real.exp_pos _) px).mp
    rw [Real.log_exp,eq]
    linarith only [hu,e.1]
  · have up : (q:ℝ)*|x| ≤ Real.exp (-(δ*T)) := by
      apply (Real.log_le_log_iff px (Real.exp_pos _)).mp
      rw [eq,Real.log_exp]
      linarith only [hl,e.2]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left up (abs_pos.mpr hk).le) ?_
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith only [big])

lemma integral_rounding {N : ℕ} {B δ C T K : ℝ} {q M : ℕ}
    {θ : Fin N → ℝ} {p z : Fin N → ℤ}
    (hc : 0 < C)
    (mx : Real.exp ((B+6*δ)*T) ≤ (M:ℝ))
    (big : N*C < |K| * Real.exp (δ*T))
    (co : ∀ i, |(p i:ℝ)| ≤ Real.exp ((B+δ)*T))
    (ap : ∀ i, |K*q*θ i-z i| ≤ C/M) :
    |K*q*(∑ i, (p i:ℝ)*θ i) - ((∑ i, p i*z i : ℤ):ℝ)| <
        |K| * Real.exp (-(4*(δ*T))) := by
  have eq : K*q*(∑ i, (p i:ℝ)*θ i) - ((∑ i, p i*z i : ℤ):ℝ) =
      ∑ i, (p i:ℝ)*(K*q*θ i-z i) := by
    rw [Finset.mul_sum,Int.cast_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Int.cast_mul]
    ring
  rw [eq]
  calc
    _ ≤ ∑ i, |(p i:ℝ)*(K*q*θ i-z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, Real.exp ((B+δ)*T)*(C/M) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (co i) (ap i) (abs_nonneg _) (Real.exp_pos _).le
    _ = N*C*(Real.exp ((B+δ)*T)/M) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ N*C*(Real.exp ((B+δ)*T)/Real.exp ((B+6*δ)*T)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (Real.exp_pos _) mx) (by positivity)
    _ = N*C*Real.exp (-(5*(δ*T))) := by
      rw [← Real.exp_sub]
      ring_nf
    _ < |K| * Real.exp (δ*T)*Real.exp (-(5*(δ*T))) :=
      mul_lt_mul_of_pos_right big (Real.exp_pos _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

lemma no_close_integer {x : ℝ} {z : ℤ} (h : |x| < 1/2) (u : |x-(z:ℝ)| < |x|) : False := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at u
  have low : 1 ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have e := abs_lt.mp (u.trans h)
  have v := abs_lt.mp h
  have high : |(z:ℝ)| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  exact (not_lt.mpr low) high

lemma exclusion_by_approximation {N : ℕ} (θ : Fin N → ℝ)
    (p : Fin N → ℕ → ℤ) (ne : ∃ i, θ i ≠ 0)
    {A B δ : ℝ} (ha : 0 < A) (hb : 0 < B) (hd : 0 < δ)
    (room : ((spanDim θ-1:ℕ):ℝ)*(B+7*δ)+3*δ < A)
    (good : ∀ᶠ n : ℕ in atTop,
      (∑ i, (p i n:ℝ)*θ i) ≠ 0 ∧
      |Real.log |∑ i, (p i n:ℝ)*θ i| + n*A| ≤ δ*n ∧
      ∀ i, |(p i n:ℝ)| ≤ Real.exp ((B+δ)*n)) : False := by
  obtain ⟨n₀,tail⟩ := eventually_atTop.1 good
  obtain ⟨K,C,hk,hc,approximation⟩ := span_approximation θ ne
  obtain ⟨T,ht,h1,hA,hN,big,large⟩ := choose_scale N n₀ (A:=A) (C:=C) hk hd
  obtain ⟨M,hm,lo,hi⟩ := mesh_bounds hb hd ht h1
  obtain ⟨q,qp,qu,z,hz⟩ := approximation M hm
  obtain ⟨ql,qu'⟩ := denom_bounds qp qu hm hi
  have bound : Real.log q + 3*(δ*T) ≤ T*A := by
    linarith only [qu', mul_lt_mul_of_pos_right room ht]
  obtain ⟨n,bot,nt,low,high⟩ := pick_index ha hd ht hA hN ql bound
  obtain ⟨nx,he,co⟩ := tail n bot
  obtain ⟨lower,upper⟩ := linear_form_size hk qp nx hd nt he low high big
  have entries : ∀ i, |(p i n:ℝ)| ≤ Real.exp ((B+δ)*T) := fun i =>
    (co i).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left nt (add_pos hb hd).le))
  have gap := integral_rounding (p := fun i => p i n) hc lo large entries hz
  exact no_close_integer upper (gap.trans_le lower)

lemma auxiliary_result_8 : Audit.A4011.claim_8 := by
  intro N θ _ p α β ha ha' hb small coeff
  obtain ⟨e,err,forms⟩ := small
  have ne : ∃ i, θ i ≠ 0 := by
    obtain ⟨n,g⟩ := forms.exists
    by_contra! h
    exact g.1 (by simp [h])
  have pos : 1 ≤ spanDim θ := by
    obtain ⟨_,k,_⟩ := scaled_coordinates θ ne
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
  let A := -Real.log α
  let B := Real.log β
  have hA : 0 < A := neg_pos.mpr (Real.log_neg ha ha')
  have hB : 0 < B := Real.log_pos hb
  change 1 - Real.log α / B ≤ (spanDim θ:ℝ)
  by_contra! h
  have lt : ((spanDim θ-1:ℕ):ℝ)*B < A := by
    rw [Nat.cast_sub pos, Nat.cast_one]
    have u : Real.log α / B < 1 - (spanDim θ:ℝ) := by linarith only [h]
    unfold A
    linarith only [(div_lt_iff₀ hB).mp u]
  obtain ⟨δ,hd,room⟩ := room_for_margin (Nat.cast_nonneg _) lt
  have entries : ∀ᶠ n : ℕ in atTop, ∀ i, |(p i n:ℝ)| ≤ Real.exp ((B+δ)*n) :=
    Filter.eventually_all.mpr fun i => entry_bound (p:=p i) hd (coeff i)
  apply exclusion_by_approximation θ p ne hA hB hd room
  filter_upwards [forms,little_error_bound err hd,entries] with n hx he hp
  refine ⟨hx.1,?_,hp⟩
  rw [hx.2, show (n:ℝ)*Real.log α + e n + n*A = e n by unfold A; ring]
  exact he

open Polynomial Finset Audit.A4011 Filter
open scoped Topology BigOperators

noncomputable def pole (j : ℕ) : ℂ[X] := X + C ((j:ℂ)+1)
noncomputable def many (a : ℕ) (s : Finset ℕ) : ℂ[X] := ∏ j ∈ s, pole j ^ a
noncomputable def up (m : ℕ) (b : ℂ) : ℂ[X] := ∏ l ∈ range m, (X + C (b+l))
noncomputable def topPoly (a r n : ℕ) : ℂ[X] :=
  C ((n.factorial:ℂ)^(a-2*r)) * up (r*n) (-((r*n:ℕ):ℂ)+1) * up (r*n) (n+2)
noncomputable def piece (a n j k : ℕ) : ℂ[X] :=
  (pole j)^k * many a ((range (n+1)).erase j)
noncomputable def parts (a n : ℕ) (b : ℕ → ℕ → ℂ) : ℂ[X] :=
  ∑ j ∈ range (n+1), ∑ k ∈ range a, C (b j k) * piece a n j k

lemma pole_monic (j : ℕ) : (pole j).Monic := monic_X_add_C _
lemma many_monic (a : ℕ) (s : Finset ℕ) : (many a s).Monic :=
  monic_prod_of_monic _ _ fun j _ => (pole_monic j).pow a
lemma many_deg (a : ℕ) (s : Finset ℕ) : (many a s).natDegree = s.card * a := by
  unfold many
  rw [natDegree_prod_of_monic _ _ (fun i _ => (pole_monic i).pow a)]
  simp only [pole,natDegree_pow,natDegree_X_add_C,mul_one]
  simp

lemma piece_monic (a n j k : ℕ) : (piece a n j k).Monic :=
  ((pole_monic j).pow k).mul (many_monic _ _)
lemma piece_deg (a n j k : ℕ) (hj : j ∈ range (n+1)) :
    (piece a n j k).natDegree = k + n*a := by
  rw [piece,natDegree_mul ((pole_monic _).pow _).ne_zero (many_monic _ _).ne_zero,
      many_deg,card_erase_of_mem hj,card_range]
  simp only [pole,natDegree_pow,natDegree_X_add_C,mul_one]
  simp

lemma up_deg (m : ℕ) (b : ℂ) : (up m b).natDegree = m := by
  unfold up
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C]
  simp
lemma top_deg {a r n : ℕ} (ar : admissibleRivoal a r) :
    (topPoly a r n).natDegree + 1 < (n+1)*a := by
  have e := Nat.mul_le_mul_right n ar.2.le
  unfold topPoly
  apply lt_of_le_of_lt (Nat.add_le_add_right natDegree_mul_le _)
  apply lt_of_le_of_lt (Nat.add_le_add_right
    (Nat.add_le_add_right natDegree_mul_le _) _)
  rw [Polynomial.natDegree_C,up_deg,up_deg]
  have an := ar.1
  have atwo := ar.2
  nlinarith

lemma parts_deg {a n : ℕ} (ha : 0 < a) (b : ℕ → ℕ → ℂ) :
    (parts a n b).natDegree ≤ (n+1)*a - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C,piece_deg a n j k hj,Nat.succ_mul]
  have := mem_range.mp hk
  omega

lemma partial_decomposition {a r n : ℕ} (ar : admissibleRivoal a r) :
    ∃ b : ℕ → ℕ → ℂ, topPoly a r n = parts a n b := by
  let s := range (n+1)
  have cop : (↑s : Set ℕ).Pairwise fun i j => IsCoprime (pole i) (pole j) := by
    intro i _ j _ ne
    have h : -((i:ℂ)+1) ≠ -((j:ℂ)+1) := by simpa using ne
    simpa only [pole,map_neg,sub_neg_eq_add] using
      isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))
  obtain ⟨q,u,hu,h⟩ := Polynomial.eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow
    (topPoly a r n) (fun j (_ : j ∈ s) => pole_monic j) cop (fun _ => a)
  let b := fun (j k : ℕ) => if hk : k<a then (u j ⟨k,hk⟩).coeff 0 else (0:ℂ)
  have eq : topPoly a r n = q * many a s + parts a n b := by
    rw [h]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [← Fin.sum_univ_eq_sum_range (fun k => C (b j k) * piece a n j k)]
    apply sum_congr rfl
    intro k _
    have dat : (u j k).degree < 1 := by simpa only [pole,degree_X_add_C] using hu j hj k
    have de : (u j k).natDegree = 0 := by
      by_cases e : u j k = 0
      · simp [e]
      · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
          ((natDegree_lt_iff_degree_lt e).mpr (by simpa using dat)))
    simp only [b,dite_eq_left k.isLt,Fin.eta,piece,← eq_C_of_natDegree_eq_zero de,mul_assoc]
    rfl
  refine ⟨b,?_⟩
  by_cases z : q=0
  · simpa [z] using eq
  have deg := top_deg (n:=n) ar
  have diff := natDegree_sub_le (topPoly a r n) (parts a n b)
  have ps := parts_deg (n:=n) (show 0<a by have:=ar.2;omega) b
  rw [eq_sub_iff_add_eq.mpr eq.symm |>.symm, natDegree_mul z (many_monic _ _).ne_zero,
      many_deg,show s.card=n+1 from card_range _] at diff
  omega

/- No term of order d-1 occurs in the numerator, so the simple residues sum to zero. -/
lemma total_residue {a r n : ℕ} (ar : admissibleRivoal a r)
    {b : ℕ → ℕ → ℂ} (he : topPoly a r n = parts a n b) :
    ∑ j ∈ range (n+1), b j (a-1) = 0 := by
  let h := (n+1)*a-1
  have low := top_deg (n:=n) ar
  have ha : 0 < a := by have := ar.2;omega
  have eq : (topPoly a r n).coeff h = 0 :=
    coeff_eq_zero_of_natDegree_lt (by unfold h;omega)
  rw [he,parts] at eq
  simp only [finsetSum_coeff,coeff_C_mul] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro j hj
  have form : h = (a-1) + n*a := by unfold h;rw [Nat.succ_mul];omega
  rw [sum_eq_single_of_mem (a-1) (mem_range.mpr (by omega))]
  · rw [form,← piece_deg a n j (a-1) hj,(piece_monic _ _ _ _).coeff_natDegree,mul_one]
  · intro k hk ne
    have := mem_range.mp hk
    rw [coeff_eq_zero_of_natDegree_lt (by rw [piece_deg a n j k hj];omega),mul_zero]

lemma eval_up (m : ℕ) (b x : ℂ) : (up m b).eval x = rising (x+b) m := by
  simp only [up,eval_prod,eval_add,eval_X,eval_C,rising,add_assoc]
lemma eval_top (a r n : ℕ) (x : ℂ) :
    (topPoly a r n).eval x = rivoalNumerator a r n x := by
  simp only [topPoly,eval_mul,eval_C,eval_up,rivoalNumerator,sub_eq_add_neg,add_assoc]
lemma eval_pole (j : ℕ) (x : ℂ) : (pole j).eval x = x+j+1 := by
  rw [pole,eval_add,eval_X,eval_C,add_assoc]
lemma eval_many (a : ℕ) (s : Finset ℕ) (x : ℂ) :
    (many a s).eval x = ∏ j ∈ s, (x+j+1)^a := by
  simp only [many,eval_prod,eval_pow,eval_pole]

noncomputable def localPart (a j : ℕ) (b : ℕ → ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ range a, C (b j k) * pole j ^ k

lemma separate_pole {a r n j : ℕ} {b : ℕ → ℕ → ℂ}
    (he : topPoly a r n = parts a n b) (hj : j ∈ range (n+1)) :
    ∃ p : ℂ[X], topPoly a r n =
        localPart a j b * many a ((range (n+1)).erase j) + pole j ^ a * p := by
  let s := range (n+1)
  let f := fun l => localPart a l b * many a (s.erase l)
  have eq : parts a n b = ∑ l ∈ s, f l := by
    apply sum_congr rfl
    intro l _
    simp only [f,localPart,sum_mul,mul_assoc,piece,s]
  have dv : pole j ^ a ∣ ∑ l ∈ s.erase j, f l := by
    apply Finset.dvd_sum
    intro l hl
    have p : j ∈ s.erase l := mem_erase.mpr ⟨(mem_erase.mp hl).1.symm,hj⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => pole i ^ a) p) _
  obtain ⟨p,hp⟩ := dv
  refine ⟨p,?_⟩
  rw [he,eq,← add_sum_erase _ f hj,hp]

lemma powers_at_center (x : ℂ) (k m : ℕ) :
    iteratedDeriv m (fun t => (t-x)^k) x =
      if k=m then (m.factorial:ℂ) else 0 := by
  rw [iteratedDeriv_comp_sub_const m (fun z : ℂ => z^k)]
  simp only [iteratedDeriv_pow,sub_self]
  rcases lt_trichotomy k m with h|h|h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h,h.ne]
  · subst k
    simp [Nat.descFactorial_self]
  · simp [zero_pow (by omega : k-m ≠ 0),h.ne']

lemma local_coefficient (a j m : ℕ) (b : ℕ → ℕ → ℂ) (hm : m<a) :
    iteratedDeriv m (fun t => (localPart a j b).eval t) (-((j:ℂ)+1)) =
      b j m * m.factorial := by
  let x := -((j:ℂ)+1)
  have f : (fun t => (localPart a j b).eval t) =
      fun t => ∑ k ∈ range a, b j k * (t-x)^k := by
    funext t
    simp only [localPart,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_pole,x,
      sub_neg_eq_add,add_assoc]
  rw [f]
  change iteratedDeriv m _ x = _
  rw [iteratedDeriv_fun_sum (f:=fun k t => b j k * (t-x)^k)
    (fun k _ => by fun_prop)]
  simp only [iteratedDeriv_const_mul_field,powers_at_center]
  rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
  · simp
  · intro k _ ne
    simp [ne]

lemma eval_many_ne {j n : ℕ} (a : ℕ) :
    (many a ((range (n+1)).erase j)).eval (-((j:ℂ)+1)) ≠ 0 := by
  rw [eval_many]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  apply pow_ne_zero
  have ne : (l:ℂ) ≠ j := by exact_mod_cast (mem_erase.mp hl).1
  rw [show -((j:ℂ)+1)+l+1 = l-(j:ℂ) by ring]
  exact sub_ne_zero.mpr ne

lemma term_vanish {x : ℂ} {g : ℂ → ℂ} {m a : ℕ}
    (hg : AnalyticAt ℂ g x) (hm : m<a) :
    iteratedDeriv m (fun t => (t-x)^a * g t) x = 0 := by
  rw [iteratedDeriv_fun_mul (f:=fun t => (t-x)^a) (by fun_prop) hg.contDiffAt]
  apply Finset.sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  rw [powers_at_center,ite_eq_right (by omega : a ≠ i),mul_zero,zero_mul]

lemma coefficients_agree {a r n j m : ℕ} {b : ℕ → ℕ → ℂ}
    (he : topPoly a r n = parts a n b) (hj : j ∈ range (n+1)) (hm : m<a) :
    rivoalCoeff a r n (a-m) j = b j m := by
  let x := -((j:ℂ)+1)
  let H := many a ((range (n+1)).erase j)
  obtain ⟨p,hp⟩ := separate_pole he hj
  have nz : H.eval x ≠ 0 := eval_many_ne a
  have gh : AnalyticAt ℂ (fun t => p.eval t / H.eval t) x :=
    (p.differentiable.analyticAt x).div (H.differentiable.analyticAt x) nz
  have eh : (fun t : ℂ => rivoalNumerator a r n t /
      (∏ l ∈ (range (n+1)).erase j, (t+l+1)^a)) =ᶠ[𝓝 x]
      (fun t => (localPart a j b).eval t + (t-x)^a * (p.eval t/H.eval t)) := by
    filter_upwards [(H.differentiable.continuous.continuousAt (x:=x)).eventually_ne nz] with t ht
    rw [← eval_top,← eval_many,hp,eval_add,eval_mul,eval_mul,eval_pow,eval_pole]
    change (_ * H.eval t + _)/H.eval t = _
    rw [add_div,mul_div_cancel_right₀ _ ht,mul_div_assoc]
    simp only [x,sub_neg_eq_add,add_assoc]
  have hl : AnalyticAt ℂ (fun t => (localPart a j b).eval t) x :=
    (localPart a j b).differentiable.analyticAt x
  have hg : AnalyticAt ℂ (fun t => (t-x)^a * (p.eval t/H.eval t)) x :=
    ((analyticAt_id.sub analyticAt_const).pow _).mul gh
  unfold rivoalCoeff
  rw [Nat.sub_sub_self hm.le]
  change iteratedDeriv m _ x / _ = _
  rw [eh.iteratedDeriv_eq,iteratedDeriv_fun_add hl.contDiffAt hg.contDiffAt,
    term_vanish gh hm,add_zero,local_coefficient a j m b hm,
    mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)]

lemma sum_simple_zero {a r n : ℕ} (ar : admissibleRivoal a r) :
    ∑ j ∈ range (n+1), rivoalCoeff a r n 1 j = 0 := by
  obtain ⟨b,hb⟩ := partial_decomposition (n:=n) ar
  refine Eq.trans ?_ (total_residue ar hb)
  apply sum_congr rfl
  intro j hj
  have := ar.2
  simpa only [Nat.sub_sub_self (show 1 ≤ a by omega)] using
    coefficients_agree hb hj (show a-1<a by omega)

lemma linear_ne (k j : ℕ) : (k:ℂ)+j+1 ≠ 0 := by
  exact_mod_cast (by omega : k+j+1≠0)

lemma single_fraction {a n j : ℕ} (k m : ℕ) (c : ℂ)
    (hj : j ∈ range (n+1)) (hm : m < a) :
    (C c * piece a n j m).eval (k:ℂ) /
        (∏ l ∈ range (n+1), ((k:ℂ)+l+1)^a) = c / ((k:ℂ)+j+1)^(a-m) := by
  have nz : (∏ l ∈ (range (n+1)).erase j, ((k:ℂ)+l+1)^a) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (linear_ne k l))
  rw [eval_mul,eval_C,piece,eval_mul,eval_many,eval_pow,eval_pole,
    ← mul_prod_erase _ (fun l : ℕ => ((k:ℂ)+l+1)^a) hj,← mul_assoc,mul_div_mul_right _ _ nz]
  have e : ((k:ℂ)+j+1)^a = ((k:ℂ)+j+1)^(a-m)*((k:ℂ)+j+1)^m := by
    rw [← pow_add,Nat.sub_add_cancel hm.le]
  rw [e,mul_div_mul_right _ _ (pow_ne_zero _ (linear_ne k j))]

lemma expanded {a r n : ℕ} (ar : admissibleRivoal a r) (k : ℕ) :
    rivoalTerm a r n 1 k =
      ∑ i ∈ range a, ∑ j ∈ range (n+1),
        rivoalCoeff a r n (i+1) j / ((k:ℂ)+j+1)^(i+1) := by
  obtain ⟨b,hb⟩ := partial_decomposition (n:=n) ar
  have den : rising ((k:ℂ)+1) (n+1)^a =
      ∏ l ∈ range (n+1), ((k:ℂ)+l+1)^a := by
    rw [rising,prod_pow]
    congr 1
    exact prod_congr rfl fun l _ => by ring
  rw [rivoalTerm,one_zpow,mul_one,rivoalRational,den,← eval_top,hb,
      parts,eval_finsetSum,Finset.sum_div,Finset.sum_comm (s:=range a)]
  apply sum_congr rfl
  intro j hj
  rw [eval_finsetSum,Finset.sum_div,← sum_range_reflect
    (fun i => rivoalCoeff a r n (i+1) j / ((k:ℂ)+j+1)^(i+1))]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [single_fraction k i _ hj h,show a-1-i+1=a-i by omega,coefficients_agree hb hj h]

lemma reflect_top (a r n : ℕ) (z : ℂ) :
    rivoalNumerator a r n (-((n:ℂ)+2)-z) = rivoalNumerator a r n z := by
  unfold rivoalNumerator
  rw [rivoal_rising_reflect _ (r*n),rivoal_rising_reflect (-((n:ℂ)+2)-z+n+2) (r*n)]
  have h : (-1:ℂ)^(r*n) * (-1:ℂ)^(r*n) = 1 := by rw [← mul_pow];simp
  rw [show 1 - (-((n:ℂ)+2)-z-↑(r*n)+1) - ↑(r*n) = z+n+2 by ring,
      show 1 - (-((n:ℂ)+2)-z+n+2) - ↑(r*n) = z-↑(r*n)+1 by ring]
  linear_combination (n.factorial:ℂ)^(a-2*r) * rising (z-↑(r*n)+1) (r*n)
    * rising (z+n+2) (r*n) * h

lemma reflect_den {n j : ℕ} (hn : Even n) (hj : j ≤ n) (a : ℕ) (z : ℂ) :
    (∏ l ∈ (range (n+1)).erase (n-j), (-((n:ℂ)+2)-z+l+1)^a) =
      ∏ l ∈ (range (n+1)).erase j, (z+l+1)^a := by
  trans ∏ l ∈ (range (n+1)).erase j, (-(z+l+1))^a
  · apply prod_bij (fun l _ => n-l)
    · intro l hl
      simp only [mem_erase,mem_range] at *
      omega
    · intro l hl m hm
      simp only [mem_erase,mem_range] at *
      omega
    · intro m hm
      simp only [mem_erase,mem_range] at *
      exact ⟨n-m,by omega, by omega⟩
    · intro l hl
      have h := mem_range.mp (mem_erase.mp hl).2
      rw [Nat.cast_sub (show l ≤ n by omega)]
      congr 1
      ring
  · simp only [← neg_one_mul (z+_+1)]
    rw [prod_pow,prod_pow,prod_mul_distrib,prod_const,
      card_erase_of_mem (mem_range.mpr (show j < n+1 by omega)),card_range,
      Nat.add_sub_cancel,hn.neg_one_pow,one_mul]

lemma even_cancel {a n i : ℕ} (r : ℕ) (hn : Even n) (ha : Odd a)
    (hi : Even i) (le : i ≤ a) :
    ∑ j ∈ range (n+1), rivoalCoeff a r n i j = 0 := by
  let f := fun (j : ℕ) (t : ℂ) => rivoalNumerator a r n t /
    (∏ l ∈ (range (n+1)).erase j, (t+l+1)^a)
  have reflect (j : ℕ) (hj : j ≤ n) :
      rivoalCoeff a r n i j = -rivoalCoeff a r n i (n-j) := by
    have eq : f j = fun z => f (n-j) (-((n:ℂ)+2)-z) := by
      funext z
      unfold f
      rw [reflect_top,reflect_den hn hj]
    change iteratedDeriv (a-i) (f j) _ / _ = -(iteratedDeriv (a-i) (f (n-j)) _ / _)
    rw [eq,iteratedDeriv_comp_const_sub]
    simp only [smul_eq_mul,(Nat.Odd.sub_even le ha hi).neg_one_pow,neg_one_mul,neg_div]
    rw [Nat.cast_sub hj,show -((n:ℂ)+2) - (-(j+1)) = -((n:ℂ)-j+1) by ring]
  have eq : (∑ j ∈ range (n+1), rivoalCoeff a r n i j) =
      -(∑ j ∈ range (n+1), rivoalCoeff a r n i j) := by
    conv_rhs => rw [← sum_range_reflect,← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    simpa using reflect j (Nat.le_of_lt_succ (mem_range.mp hj))
  apply (mul_eq_zero.mp (show (2:ℂ)*_ = 0 from by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr eq)).resolve_left
  norm_num

/- Shift the finite sums first. Only after cancelling the whole simple
   residue do we pass to a limit. In particular no divergent sum is split. -/
noncomputable def inverseTerm (p k : ℕ) : ℂ := (((k:ℂ)+1)^p)⁻¹
noncomputable def invBlock (p N : ℕ) : ℂ := ∑ k ∈ range N, inverseTerm p k
noncomputable def lastBlock (p N j : ℕ) : ℂ := ∑ k ∈ range j, inverseTerm p (N+k)

lemma shift_blocks (p N j : ℕ) :
    ∑ k ∈ range N, inverseTerm p (k+j) = invBlock p N - invBlock p j + lastBlock p N j := by
  have h := sum_range_add (inverseTerm p) j N
  rw [Nat.add_comm j N,sum_range_add] at h
  simp only [Nat.add_comm j] at h
  unfold invBlock lastBlock
  linear_combination -h

lemma end_tends_zero (p j : ℕ) (hp : 0<p) :
    Tendsto (fun N => lastBlock p N j) atTop (𝓝 0) := by
  have h : Tendsto (inverseTerm p) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => 1/((n:ℂ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    unfold inverseTerm
    simpa only [one_div,inv_pow,zero_pow hp.ne'] using t.pow p
  have hs := tendsto_finsetSum (f:=fun k (N:ℕ) => inverseTerm p (N+k))
    (a:=fun _ => (0:ℂ)) (range j) fun i _ => h.comp (tendsto_add_atTop_nat i)
  simpa [lastBlock] using hs

lemma inv_summable {p : ℕ} (hp : 1<p) : Summable (inverseTerm p) := by
  rw [← summable_norm_iff]
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp)
  have hpos (n : ℕ) : |(n:ℝ)+1| = (n:ℝ)+1 := abs_of_nonneg (by positivity)
  simpa [inverseTerm,hpos,norm_pow,one_div,← Complex.ofReal_natCast,← Complex.ofReal_one,
    ← Complex.ofReal_add] using h

lemma weighted_limit (p n : ℕ) (hp : 0<p) (w : ℕ → ℂ)
    (zero : p=1 → ∑ j ∈ range (n+1), w j = 0) :
    Tendsto (fun N => ∑ j ∈ range (n+1), ∑ k ∈ range N,
        w j * inverseTerm p (k+j)) atTop
      (𝓝 ((∑ j ∈ range (n+1), w j) * zetaPositive p -
        ∑ j ∈ range (n+1), w j * invBlock p j)) := by
  let s := range (n+1)
  have main : Tendsto (fun N => (∑ j ∈ s, w j) * invBlock p N) atTop
      (𝓝 ((∑ j ∈ s, w j) * zetaPositive p)) := by
    by_cases e : p=1
    · rw [show (∑ j ∈ s, w j) = 0 from zero e]
      simp
    · exact tendsto_const_nhds.mul (inv_summable (p:=p) (by omega)).hasSum.tendsto_sum_nat
  have tail : Tendsto (fun N => ∑ j ∈ s, w j * lastBlock p N j) atTop (𝓝 0) := by
    have t := tendsto_finsetSum (f:=fun j N => w j * lastBlock p N j)
      (a:=fun _ => (0:ℂ)) s (fun j _ =>
        by simpa using (end_tends_zero p j hp).const_mul (w j))
    simpa using t
  have ht := (main.sub_const (∑ j ∈ s, w j * invBlock p j)).add tail
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with N
  simp only [← Finset.mul_sum,shift_blocks,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    Finset.sum_mul,s]

lemma keep_odd (F : ℕ → ℂ) (d : ℕ) (h : F 1 = 0)
    (he : ∀ i, i<d → F (2*(i+1))=0) :
    ∑ i ∈ range (2*d+1), F (i+1) = ∑ i ∈ range d, F (2*(i+1)+1) := by
  induction d with
  | zero => simp [h]
  | succ d ih =>
    rw [show 2*(d+1)+1 = 2*d+1+1+1 by omega,
      sum_range_succ,sum_range_succ,ih (fun i hi => he i (by omega)),
      sum_range_succ _ d,show 2*d+1+1=2*(d+1) by omega,he d (by omega),add_zero]

lemma odd_part {a r n : ℕ} (ar : admissibleRivoal a r) (hn : Even n) (ha : Odd a) :
    (∑ i ∈ range a, (∑ j ∈ range (n+1), rivoalCoeff a r n (i+1) j) *
      zetaPositive (i+1)) =
    ∑ i ∈ range ((a-1)/2), rivoalP a r n (2*(i+1)+1) 1 * zetaPositive (2*(i+1)+1) := by
  let F := fun i => (∑ j ∈ range (n+1), rivoalCoeff a r n i j) * zetaPositive i
  have h0 : F 1 = 0 := by unfold F;rw [sum_simple_zero ar,zero_mul]
  have de : a = 2*((a-1)/2)+1 := by obtain ⟨k,hk⟩ := ha;omega
  have he (i : ℕ) (hi : i<(a-1)/2) : F (2*(i+1)) = 0 := by
    unfold F
    rw [even_cancel r hn ha (even_two_mul _) (by omega),zero_mul]
  have t := keep_odd F _ h0 he
  rw [← de] at t
  simpa [F,rivoalP] using t

lemma correction_part (a r n : ℕ) :
    -(∑ i ∈ range a, ∑ j ∈ range (n+1), rivoalCoeff a r n (i+1) j *
        invBlock (i+1) j) = rivoalP a r n 0 1 := by
  unfold rivoalP
  simp only [ite_true,one_pow,one_div]
  rw [neg_inj]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ']
  simp [invBlock,inverseTerm]

lemma auxiliary_result_9 : Audit.A4011.claim_9 := by
  intro a r n ar hn ha _
  let f := fun (i j : ℕ) => rivoalCoeff a r n (i+1) j
  have h := tendsto_finsetSum (range a) (fun i (_ : i ∈ range a) =>
    weighted_limit (i+1) n (Nat.succ_pos i) (f i)
      (fun h => by
        have hi : i=0 := by omega
        subst i
        exact sum_simple_zero ar))
  have hs := (Audit.A4011.prove_claim_7 a r n 1 ar (by simp)).hasSum.tendsto_sum_nat
  have link : (fun N => ∑ k ∈ range N, rivoalTerm a r n 1 k) =
      fun N => ∑ i ∈ range a, ∑ j ∈ range (n+1), ∑ k ∈ range N,
        f i j * inverseTerm (i+1) (k+j) := by
    funext N
    simp only [expanded ar,f,inverseTerm,Nat.cast_add,div_eq_mul_inv]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [link] at hs
  have eq := tendsto_nhds_unique hs h
  unfold f at eq
  rw [sum_sub_distrib,odd_part ar hn ha,sub_eq_add_neg,correction_part] at eq
  exact eq.trans (add_comm _ _)

theorem prove_claim_14 : Audit.A4011.claim_14 :=
  dimension_argument auxiliary_result_8 auxiliary_result_9 auxiliary_result_13

end Sub.S10922
