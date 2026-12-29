import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Audit.A4011

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10913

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

theorem prove_claim_8 : Audit.A4011.claim_8 := by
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

end Sub.S10913
