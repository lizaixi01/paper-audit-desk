import Mathlib
import Audit.A2546

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8465

open Audit.A2546

open Finset

def HardCloud (d q : ℕ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Finite I) (u : I → E d),
    (∀ i, dist (u i) 0 ^ 2 = r) ∧
    (∀ i j, dist (u i) (u j) ≤ 1) ∧
    ∀ f : I → Fin q, ∃ i j, dist (u i) (u j) = 1 ∧ f i = f j

variable {d q : ℕ} {r : ℝ}

lemma obstructs (h : HardCloud d q r) (hq : 0 < q) : ¬ Enough d q := by
  rintro he
  obtain ⟨I,hI,u,_,hmax,hcol⟩ := h
  have hb := (Set.finite_range u).isBounded
  obtain ⟨i,j,hij,_⟩ := hcol (fun _ => ⟨0,hq⟩)
  have hd : Metric.diam (Set.range u) = 1 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le zero_le_one
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      exact hmax a b
    rw [← hij]
    exact Metric.dist_le_diam_of_mem hb (Set.mem_range_self _) (Set.mem_range_self _)
  obtain ⟨P,hu,_,hp⟩ := he _ hd
  have hm (i : I) : ∃ a, u i ∈ P a := Set.mem_iUnion.mp (hu ▸ Set.mem_range_self i)
  choose f hf using hm
  obtain ⟨x,y,hd,hf'⟩ := hcol f
  have hsub : P (f y) ⊆ Set.range u := hu.symm ▸ Set.subset_iUnion P (f y)
  have hxy := Metric.dist_le_diam_of_mem (hb.subset hsub) (hf' ▸ hf x) (hf y)
  exact (hp _).not_ge (hd ▸ hxy)

noncomputable def liftPoint (t : ℝ) (x : E d) : E (d+1) :=
  WithLp.toLp 2 (Fin.cons t (fun i => x i))

lemma lift_dist (x y : E d) (s t : ℝ) :
    dist (liftPoint s x) (liftPoint t y)^2 = (s-t)^2 + dist x y^2 := by
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ]
  simp [liftPoint,Real.dist_eq,sq_abs]

lemma lift_zero (x : E d) (s : ℝ) :
    dist (liftPoint s x) 0 ^ 2 = s^2 + dist x 0 ^ 2 := by
  have hh : liftPoint 0 (0:E d) = 0 := by
    ext i
    cases i using Fin.cases <;> simp [liftPoint]
  simpa only [hh,sub_zero] using lift_dist x 0 s 0

lemma lift_same (x y : E d) (s : ℝ) : dist (liftPoint s x) (liftPoint s y) = dist x y := by
  have he := lift_dist x y s s
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at he
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

lemma raise_cloud (h : HardCloud d q r) (hr : r ≤ 1/2) :
    HardCloud (d+1) q (1/2) := by
  obtain ⟨I,hI,u,hn,hm,hf⟩ := h
  let s := Real.sqrt (1/2-r)
  refine ⟨I,hI,fun i => liftPoint s (u i),?_,?_,?_⟩
  · intro i
    rw [lift_zero,hn,show s^2 = 1/2-r from Real.sq_sqrt (sub_nonneg.mpr hr)]
    ring
  · exact fun i j => (lift_same _ _ _).trans_le (hm i j)
  · intro f
    obtain ⟨i,j,he,hij⟩ := hf f
    exact ⟨i,j,(lift_same _ _ _).trans he,hij⟩

-- Put a new point on the extra coordinate axis. It must use a new color.
lemma extend_cloud (h : HardCloud d q (1/2)) :
    HardCloud (d+1) (q+1) (1/2) := by
  classical
  obtain ⟨I,hI,u,hn,hm,hf⟩ := h
  let s := Real.sqrt (1/2)
  let v : Option I → E (d+1) := fun x =>
    match x with | none => liftPoint s 0 | some i => liftPoint 0 (u i)
  have hs : s^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have he (i : I) : dist (v (some i)) (v none) = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    change dist (liftPoint 0 (u i)) (liftPoint s 0)^2 = _
    rw [lift_dist,zero_sub,neg_sq,hn,hs]
    norm_num
  have hv (i j : I) : dist (v (some i)) (v (some j)) = dist (u i) (u j) := lift_same _ _ _
  refine ⟨Option I,inferInstance,v,?_,?_,?_⟩
  · rintro (_|i)
    · change dist (liftPoint s (0:E d)) 0 ^ 2 = 1/2
      rw [lift_zero,hs,dist_self]; norm_num
    change dist (liftPoint 0 (u i)) 0 ^ 2 = 1/2
    rw [lift_zero,hn]; norm_num
  · rintro (_|i) (_|j)
    · simp
    · rw [dist_comm,he]
    · exact (he _).le
    exact (hv _ _).trans_le (hm i j)
  intro f
  by_cases h0 : ∃ i, f (some i) = f none
  · obtain ⟨i,hi⟩ := h0
    exact ⟨some i,none,he _,hi⟩
  push Not at h0
  let R := univ.erase (f none)
  let g := Fintype.equivFinOfCardEq (show Fintype.card R = q by
    unfold R
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin,Nat.add_sub_cancel])
  let a (i : I) : R := ⟨f (some i),mem_erase.mpr ⟨h0 i,mem_univ _⟩⟩
  obtain ⟨i,j,hi,hj⟩ := hf (fun i => g (a i))
  exact ⟨some i,some j,(hv i j).trans hi,congrArg Subtype.val (g.injective hj)⟩

-- An explicit isometry from the zero-sum hyperplane of d+1 coordinates
-- to d coordinates. The same multiple of the omitted coordinate is
-- added to every remaining one.
lemma flatten {U : Finset Block} (hU : U.card = d+1) (hd : 0 < d) :
    ∃ Φ : (Block → ℝ) → E d, Φ 0 = 0 ∧
      ∀ f g : Block → ℝ, (∑ t ∈ U, f t) = 0 → (∑ t ∈ U, g t) = 0 →
        dist (Φ f) (Φ g)^2 = ∑ t ∈ U, (f t-g t)^2 := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < U.card by omega)
  let V := U.erase z
  have hv : V.card = d := by unfold V; rw [card_erase_of_mem hz,hU,Nat.add_sub_cancel]
  let e : Fin d ≃ ↥V := (Fintype.equivFinOfCardEq ((Fintype.card_coe V).trans hv)).symm
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  let a := (1+Real.sqrt (d+1:ℝ))/d
  have ha : (d:ℝ)*a^2-2*a=1 := by
    have he : (d:ℝ)*a-1 = Real.sqrt (d+1:ℝ) := by unfold a; field_simp; ring
    have hs := congrArg (· ^ 2) he
    rw [Real.sq_sqrt (by positivity)] at hs
    apply mul_left_cancel₀ hr.ne'
    linarith
  let Φ (f : Block → ℝ) : E d := WithLp.toLp 2 fun i => f (e i).val + a*f z
  refine ⟨Φ,?_,?_⟩
  · ext i; simp [Φ]
  intro f g hf hg
  let w (t : Block) := f t-g t
  have hw : ∑ t ∈ V, w t = -w z := by
    apply eq_neg_of_add_eq_zero_left
    rw [show (∑ t ∈ V, w t)+w z = ∑ t ∈ U, w t from sum_erase_add _ _ hz]
    simp only [w,sum_sub_distrib,hf,hg,sub_self]
  let X (t : Block) := (w t+a*w z)^2
  rw [EuclideanSpace.dist_sq_eq]
  calc
    _ = ∑ i, X (e i).val := by
      refine sum_congr rfl fun i _ => ?_
      change dist (f (e i).val+a*f z) (g (e i).val+a*g z)^2 = _
      rw [Real.dist_eq,sq_abs]
      unfold X w
      ring
    _ = ∑ t ∈ V, X t := (e.sum_comp (fun i => X i.val)).trans (sum_attach V X)
    _ = ∑ t ∈ V, (w t^2 + (2*a*w z)*w t + a^2*w z^2) := by
      refine sum_congr rfl fun i _ => ?_
      unfold X
      ring
    _ = (∑ t ∈ V, w t^2) + w z^2 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,hw,sum_const,nsmul_eq_mul,hv]
      linear_combination (w z)^2 * ha
    _ = _ := sum_erase_add U (fun t => w t^2) hz

noncomputable def bit (A : Finset Block) (i : Block) : ℝ := if i ∈ A then 1 else 0

lemma sum_bits {U A : Finset Block} (h : A ⊆ U) : (∑ i ∈ U, bit A i) = (A.card:ℝ) := by
  unfold bit
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr h]

lemma bit_square (A : Finset Block) (i : Block) : bit A i ^ 2 = bit A i := by
  unfold bit
  split_ifs <;> simp

lemma bit_cross (A B : Finset Block) (i : Block) : bit A i * bit B i = bit (A ∩ B) i := by
  simp only [bit,mem_inter]
  split_ifs <;> simp_all

noncomputable def centered (A : Finset Block) (i : Block) : ℝ := bit A i / 26 - 1/51

lemma centered_sum {U A : Finset Block} (h : A ⊆ U) (hU : U.card = 1326) (ha : A.card=676) :
    ∑ i ∈ U, centered A i = 0 := by
  unfold centered
  rw [sum_sub_distrib,← sum_div,sum_bits h,sum_const,nsmul_eq_mul,hU,ha]
  norm_num

lemma centered_radius {U A : Finset Block} (h : A ⊆ U) (hU : U.card = 1326) (ha : A.card=676) :
    ∑ i ∈ U, centered A i ^ 2 = (25:ℝ)/51 := by
  have he (i) : centered A i ^ 2 = bit A i / 676 - 2*bit A i/(26*51)+1/51^2 := by
    unfold centered
    linear_combination (1/676)*bit_square A i
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,← sum_div,← mul_sum,sum_bits h,
    sum_const,nsmul_eq_mul,hU,ha]
  norm_num

lemma centered_gap {U A B : Finset Block} (h : A ⊆ U) (h' : B ⊆ U)
    (ha : A.card=676) (hb : B.card=676) :
    (∑ i ∈ U, (centered A i - centered B i)^2) = 2 - ((A∩B).card:ℝ)/338 := by
  have he (i) : (centered A i - centered B i)^2 =
      (bit A i+bit B i)/676 - bit (A∩B) i/338 := by
    unfold centered
    linear_combination (1/676)*bit_square A i + (1/676)*bit_square B i -
      (1/338)*bit_cross A B i
  simp_rw [he]
  rw [sum_sub_distrib,← sum_div,← sum_div,sum_add_distrib,sum_bits h,sum_bits h',
    sum_bits (inter_subset_left.trans h),ha,hb]
  push_cast
  ring

-- All combinatorial arguments keep the parameters and the family abstract.
lemma representative_family {k : ℕ} (hk : 0 < k) :
    ∃ S : Finset Block, (∀ A ∈ S, rep k A) ∧
      S.card = Nat.choose (4*k-1) (2*k-1) := by
  let h := 4*k-1
  let T := (range h).powersetCard (2*k-1)
  have hm (A : Block) (ha : A ∈ T) : h ∉ A :=
    fun hA => (lt_irrefl h) (mem_range.mp ((mem_powersetCard.mp ha).1 hA))
  refine ⟨T.image (insert h),?_,?_⟩
  · intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
    have ht : h < 4*k := by unfold h; omega
    refine ⟨⟨insert_subset (mem_range.mpr ht) (hs.trans (range_mono ht.le)),?_⟩,
      mem_insert_self _ _⟩
    rw [card_insert_of_notMem (hm X hx),hc]
    omega
  have hi : Set.InjOn (fun X : Block => insert h X) (T : Set Block) := by
    intro A ha C hc he
    simpa only [erase_insert (hm A ha),erase_insert (hm C hc)] using
      congrArg (fun Z : Block => Z.erase h) he
  rw [card_image_of_injOn hi]
  exact (card_powersetCard _ _).trans (by rw [card_range])

lemma cut_collision {k : ℕ} (hk : IsPrimePow k) (hq : 0 < q)
    (S : Finset Block) (hs : ∀ A ∈ S, rep k A)
    (hsize : q*Nat.choose (4*k-1) (k-1) < S.card) (f : ↥S → Fin q) :
    ∃ A C : ↥S, (A.val ∩ C.val).card=k ∧ f A = f C := by
  classical
  let g (A : Block) := if h : A ∈ S then f ⟨A,h⟩ else ⟨0,hq⟩
  by_contra hn
  have hb (i : Fin q) (_ : i ∈ univ) :
      (S.filter (fun A => g A=i)).card ≤ Nat.choose (4*k-1) (k-1) := by
    refine halfBound k hk _ (fun A ha => hs A (mem_filter.mp ha).1) ?_
    intro A ha C hc _ he
    obtain ⟨ha,h1⟩ := mem_filter.mp ha
    obtain ⟨hc,h2⟩ := mem_filter.mp hc
    exact hn ⟨⟨A,ha⟩,⟨C,hc⟩,he,by simpa [g,ha,hc] using h1.trans h2.symm⟩
  have h := sum_le_sum hb
  have hm := sum_fiberwise S g (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hm
  rw [hm,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact hsize.not_ge h

lemma cut_cloud {k : ℕ} (hk : IsPrimePow k) (hq : 0 < q) (hd : 0 < d)
    (S : Finset Block) (hs : ∀ A ∈ S, rep k A)
    (hsize : q*Nat.choose (4*k-1) (k-1) < S.card)
    (U : Finset Block) (hu : U.card = d+1) (hu' : U.card=1326)
    (hcut : ∀ i : ↥S, cut k i.val ⊆ U ∧ (cut k i.val).card=676)
    (hc : 2*k^2 = 338) : HardCloud d q (25/51) := by
  obtain ⟨Φ,h0,hiso⟩ := flatten hu hd
  let C (i : ↥S) := cut k i.val
  let v (i : ↥S) := Φ (centered (C i))
  have hh (i) := centered_sum (hcut i).1 hu' (hcut i).2
  have hdist (i j) : dist (v i) (v j)^2 = 2 - ((C i ∩ C j).card:ℝ)/338 :=
    (hiso _ _ (hh i) (hh j)).trans (centered_gap (hcut i).1 (hcut j).1 (hcut i).2 (hcut j).2)
  have hi (i j : ↥S) : 338 ≤ (C i ∩ C j).card ∧
      ((C i ∩ C j).card = 338 ↔ (i.val ∩ j.val).card = k) := by
    rw [← hc]
    exact prove_claim_9 k hk _ _ (hs _ i.property).1 (hs _ j.property).1
  refine ⟨↥S,inferInstance,v,?_,?_,?_⟩
  · intro i
    unfold v
    rw [← h0,hiso _ _ (hh i) (by simp)]
    simpa only [Pi.zero_apply,sub_zero] using centered_radius (hcut i).1 hu' (hcut i).2
  · intro i j
    have h : (338:ℝ) ≤ (C i ∩ C j).card := by exact_mod_cast (hi i j).1
    nlinarith [hdist i j]
  intro f
  obtain ⟨i,j,hij,he⟩ := cut_collision hk hq S hs hsize f
  have ht : (C i ∩ C j).card = 338 := (hi i j).2.mpr hij
  refine ⟨i,j,(sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_,he⟩
  rw [hdist,ht]
  norm_num

def ratioTest (k : ℕ) : Prop :=
  let a := 4*k-1
  let b := k-1
  let c := 2*k-1
  1327 * (a.factorial / (b.factorial * (a-b).factorial)) <
    a.factorial / (c.factorial * (a-c).factorial)

lemma parametric_cloud (k : ℕ) (hk : IsPrimePow k) (hd : 0 < d)
    (hu : (4*k)*(4*k-1)/2=d+1) (hd' : d+1=1326)
    (h1 : (4*k)^2/4=676) (h2 : 2*k^2=338) (hr : ratioTest k)
    (hq : 0 < q) (hq' : q ≤ 1327) : HardCloud d q (25/51) := by
  obtain ⟨S,hs,he⟩ := representative_family hk.pos
  have hsize : q*Nat.choose (4*k-1) (k-1) < S.card := by
    rw [he,Nat.choose_eq_factorial_div_factorial (by omega : k-1 ≤ 4*k-1),
      Nat.choose_eq_factorial_div_factorial (by omega : 2*k-1 ≤ 4*k-1)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hq') hr
  let U := (range (4*k)).powersetCard 2
  have hU : U.card = d+1 := by
    unfold U
    rw [card_powersetCard,card_range,Nat.choose_two_right,hu]
  refine cut_cloud hk hq hd S hs hsize U hU (hU.trans hd') ?_ h2
  intro i
  have hi := prove_claim_8 k hk _ (hs _ i.property).1
  exact ⟨hi.1,hi.2.1.trans h1⟩

lemma base_cloud (hq : 0 < q) (hq' : q ≤ 1327) : HardCloud 1325 q (25/51) := by
  have h13 : IsPrimePow 13 := (by decide : Nat.Prime 13).isPrimePow
  have he : ratioTest 13 := by unfold ratioTest; decide
  exact parametric_cloud 13 h13 (by decide) (by decide) (by decide)
    (by decide) (by decide) he hq hq'

lemma all_clouds {d : ℕ} (hd : 1326 ≤ d) : HardCloud d (d+1) (1/2) := by
  induction d,hd using Nat.le_induction with
  | base => exact raise_cloud (base_cloud (by decide) (by decide)) (by norm_num)
  | succ _ _ ih => exact extend_cloud ih

theorem counterexamples_from_1325 (d : ℕ) (hd : 1325 ≤ d) : ¬ Enough d (d+1) := by
  rcases hd.eq_or_lt with he|he
  · subst d
    exact obstructs (base_cloud (by decide) (by decide)) (by decide)
  exact obstructs (all_clouds he) (Nat.succ_pos _)

theorem prove_claim_13 : Audit.A2546.claim_13 :=
  ⟨counterexamples_from_1325 _ le_rfl,fun d hd => counterexamples_from_1325 d (by omega)⟩

end Sub.S8465
