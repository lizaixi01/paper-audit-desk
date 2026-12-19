import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8396

open Audit.A4248

open Finset Filter
open scoped Classical

private def intervalN (n : ℕ) := Icc (1:ℤ) n
private def isSchurFree (S : Finset ℤ) := ∀ a ∈ S, ∀ b ∈ S, a+b ∉ S

private noncomputable def schurSets (n : ℕ) :=
  (intervalN n).powerset.filter (stSolutionFree
    (fun (_ : Fin 1) (j : Fin 3) => if j.val = 2 then (-1:ℤ) else 1) (fun _ => 0))

private lemma schur_eq {n : ℕ} {S : Finset ℤ} :
    S ∈ schurSets n ↔ S ⊆ intervalN n ∧ isSchurFree S := by
  unfold schurSets
  rw [mem_filter,mem_powerset]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h a ha b hb hab
    apply h ![a,b,a+b] (by intro i; fin_cases i <;> simp [ha,hb,hab])
    ext i
    simp [stLinearValue,Fin.sum_univ_succ]
  intro h x hx he
  have h0 := congrFun he 0
  simp [stLinearValue,Fin.sum_univ_succ] at h0
  have hs : x 0 + x 1 = x 2 := by linarith
  exact h _ (hx 0) _ (hx 1) (hs.symm ▸ hx 2)

private lemma size_intervalN (n : ℕ) : (intervalN n).card = n := by
  rw [intervalN,Int.card_Icc]
  omega

private lemma large_half (n : ℕ) :
    ∃ m : ℕ, n ≤ 2*m ∧ 2^m ≤ (schurSets n).card := by
  let D := Icc ((n/2:ℕ)+1:ℤ) n
  refine ⟨D.card,?_,?_⟩
  · rw [show D = _ from rfl,Int.card_Icc]
    omega
  have hs : D.powerset ⊆ schurSets n := by
    intro S hS
    have h (a : ℤ) (ha : a ∈ S) := mem_Icc.mp (show a ∈ D from mem_powerset.mp hS ha)
    apply schur_eq.mpr
    refine ⟨fun a ha => mem_Icc.mpr ⟨by have := h a ha; omega,(h a ha).2⟩,?_⟩
    intro a ha b hb hab
    have := h a ha
    have := h b hb
    have := h (a+b) hab
    omega
  rw [← card_powerset]
  exact card_le_card hs

private def smallSets (D : Finset ℤ) (k : ℕ) :=
  D.powerset.filter fun A => A.card ≤ k

private lemma small_card (D : Finset ℤ) (k : ℕ) : (smallSets D k).card ≤ (D.card+1)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply card_le_one.mpr
    intro A hA B hB
    have ha := (mem_filter.mp hA).2
    have hb := (mem_filter.mp hB).2
    rw [card_eq_zero.mp (by omega : A.card = 0),card_eq_zero.mp (by omega : B.card = 0)]
  | succ k ih =>
    let L := smallSets D k
    let B := D.biUnion fun a => L.image (insert a)
    have hs : smallSets D (k+1) ⊆ L ∪ B := by
      intro S hS
      obtain ⟨hD,hk⟩ := mem_filter.mp hS
      by_cases h : S.card ≤ k
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hD,h⟩))
      obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
      have he : S.erase a ∈ L := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hD)),
          by rw [card_erase_of_mem ha]; omega⟩
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨a,mem_powerset.mp hD ha,
        mem_image.mpr ⟨_,he,insert_erase ha⟩⟩))
    have hb : B.card ≤ D.card*L.card := by
      apply card_biUnion_le.trans
      have h : (∑ a ∈ D, (L.image (insert a)).card) ≤ ∑ _ ∈ D, L.card :=
        sum_le_sum fun _ _ => card_image_le
      simpa only [sum_const,smul_eq_mul] using h
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    change L.card ≤ _ at ih
    rw [pow_succ]
    nlinarith

-- Record the k smallest members as the seed. Every element left over
-- is larger than every seed element.
private lemma prefix_exists (S : Finset ℤ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k ∧ ∀ x ∈ S \ A, ∀ a ∈ A, a < x := by
  obtain ⟨A,hA,hmin⟩ := (S.powersetCard k).exists_min_image
    (fun A => ∑ a ∈ A, a) (powersetCard_nonempty.mpr hk)
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp hA
  refine ⟨A,hs,hk,?_⟩
  intro x hx a ha
  obtain ⟨hx,hna⟩ := mem_sdiff.mp hx
  have hne : x ∉ A.erase a := fun h => hna (mem_erase.mp h).2
  have hb : insert x (A.erase a) ∈ S.powersetCard k := mem_powersetCard.mpr
    ⟨insert_subset hx ((erase_subset _ _).trans hs),by rw [card_insert_of_notMem hne,
      card_erase_add_one ha,hk]⟩
  have ht := hmin _ hb
  rw [sum_insert hne,← add_sum_erase A (fun a => a) ha] at ht
  exact (le_of_add_le_add_right ht).lt_of_ne (fun h => hna (h ▸ ha))

private def tailPoints (D A : Finset ℤ) := D.filter fun x => ∀ a ∈ A, a < x

private def nextPoints (A Z : Finset ℤ) (x : ℤ) :=
  (A.filter fun a => x+a ∈ Z).image (fun a => x+a)

private lemma next_sub (A Z : Finset ℤ) (x : ℤ) : nextPoints A Z x ⊆ Z := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp ha).2

private lemma next_count (A Z : Finset ℤ) :
    (∑ x ∈ Z, (nextPoints A Z x).card) = ∑ a ∈ A, (Z.filter (fun x => x+a ∈ Z)).card := by
  have he (x : ℤ) : (nextPoints A Z x).card = (A.filter fun a => x+a ∈ Z).card :=
    card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  simp only [he,card_filter]
  rw [sum_comm]

-- If Z is in the tail and a is in the seed then both Z and Z-a
-- lie inside [1,n]. Their overlap forces many forbidden pairs in Z.
private lemma difference_count {n : ℕ} {A Z : Finset ℤ}
    (ha : A ⊆ intervalN n) (hz : Z ⊆ tailPoints (intervalN n) A) {a : ℤ} (h : a ∈ A) :
    2*Z.card ≤ n + (Z.filter (fun x => x+a ∈ Z)).card := by
  let Y := Z.image (fun z => z-a)
  have hy : Y ⊆ intervalN n := by
    intro v hv
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hv
    have ht := (mem_filter.mp (hz hz')).2 a h
    have hlo := (mem_Icc.mp (ha h)).1
    have hu := (mem_Icc.mp (mem_filter.mp (hz hz')).1).2
    apply mem_Icc.mpr
    omega
  have hsize : Y.card = Z.card := card_image_of_injective _ (fun _ _ h => by omega)
  have hi : Z ∩ Y = Z.filter (fun x => x+a ∈ Z) := by
    ext x
    rw [mem_inter,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      simpa using hz
    intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩
  have htotal := card_union_add_card_inter Z Y
  have hmax := card_le_card (union_subset (hz.trans (filter_subset _ _)) hy)
  rw [size_intervalN] at hmax
  rw [hi,hsize] at htotal
  omega

private lemma find_dense {n q : ℕ} (hq : 0 < q) {A Z : Finset ℤ}
    (ha : A ⊆ intervalN n) (hk : A.card = q^3) (hz : Z ⊆ tailPoints (intervalN n) A)
    (hbig : n*q+n < 2*Z.card*q) :
    ∃ x ∈ Z, q^2 ≤ (nextPoints A Z x).card := by
  by_contra! hsmall
  have hu : (∑ x ∈ Z, (nextPoints A Z x).card) ≤ ∑ _ ∈ Z, q^2 :=
    sum_le_sum fun x hx => (hsmall x hx).le
  rw [next_count,sum_const,smul_eq_mul] at hu
  have hl : (∑ _ ∈ A, 2*Z.card) ≤ ∑ a ∈ A, (n + (Z.filter (fun x => x+a ∈ Z)).card) :=
    sum_le_sum fun _ h => difference_count ha hz h
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hk] at hl
  have hzn := card_le_card (hz.trans (filter_subset _ _))
  rw [size_intervalN] at hzn
  have h1 := Nat.mul_le_mul_right (q^2) hzn
  have h2 := Nat.mul_lt_mul_of_pos_right hbig (by positivity : 0 < q^2)
  linarith

private def choices (A Z : Finset ℤ) :=
  Z.powerset.filter fun S => ∀ x ∈ S, ∀ a ∈ A, x+a ∉ S

private lemma branch (A Z : Finset ℤ) (x : ℤ) :
    (choices A Z).card ≤ (choices A (Z.erase x)).card + (choices A (Z \ nextPoints A Z x)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro S hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  have hsz := mem_powerset.mp hs
  apply mem_union.mpr
  by_cases hx : x ∈ S
  · refine .inr (mem_filter.mpr ⟨mem_powerset.mpr ?_,hp⟩)
    intro y hy
    refine mem_sdiff.mpr ⟨hsz hy,?_⟩
    intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hp x hx a (mem_filter.mp ha).1 hy
  exact .inl (mem_filter.mpr ⟨mem_powerset.mpr fun y hy =>
    mem_erase.mpr ⟨fun h => hx (h ▸ hy),hsz hy⟩,hp⟩)

private noncomputable def growth (q : ℕ) : ℝ := 1 + 1/(q:ℝ)

private lemma branch_cost {q d n : ℕ} (hq : 0 < q) (hd : q^2 ≤ d) (he : d ≤ n) :
    growth q ^ (n-1) + growth q ^ (n-d) ≤ growth q ^ n := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : 1 ≤ growth q := le_add_of_nonneg_right (by positivity)
  have h2 : (q:ℝ)+1 ≤ growth q ^ d := by
    apply le_trans _ (pow_le_pow_right₀ h1 hd)
    have hu := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(q:ℝ) by
      linarith [show (0:ℝ) ≤ 1/(q:ℝ) by positivity]) (q^2)
    unfold growth
    apply le_trans _ hu
    push_cast
    apply le_of_eq
    field_simp
    ring
  have hq' : (growth q)^n * q = (growth q)^(n-1) * ((q:ℝ)+1) := by
    have hn : 1 ≤ n := (show 0 < q^2 by positivity).trans_le (hd.trans he)
    calc
      _ = (growth q)^(n-1) * (growth q * q) := by
        rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hn]
      _ = _ := by rw [show growth q*q = (q:ℝ)+1 by
                         unfold growth; field_simp]
  have hd' := mul_le_mul_of_nonneg_left h2 (pow_nonneg (zero_le_one.trans h1) (n-d))
  rw [← pow_add,Nat.sub_add_cancel he] at hd'
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < q+1)
  linarith

private noncomputable def cutoff (n q : ℕ) := (n:ℝ)/2 + (n:ℝ)/q

private lemma choice_bound {n q : ℕ} (hq : 0 < q) {A : Finset ℤ}
    (ha : A ⊆ intervalN n) (hk : A.card = q^3)
    (Z : Finset ℤ) (hz : Z ⊆ tailPoints (intervalN n) A) :
    ((choices A Z).card:ℝ) ≤ Real.exp (Real.log 2 * cutoff n q) * growth q ^ Z.card := by
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    by_cases h : n*q+n < 2*Z.card*q
    · obtain ⟨x,hx,hd⟩ := find_dense hq ha hk hz h
      have hs := next_sub A Z x
      have hne : (nextPoints A Z x).Nonempty := card_pos.mp ((by positivity : 0 < q^2).trans_le hd)
      have h1 := ih (Z.erase x) (erase_ssubset hx) ((erase_subset _ _).trans hz)
      have h2 := ih (Z \ nextPoints A Z x) (sdiff_ssubset hs hne) (sdiff_subset.trans hz)
      have hh : ((choices A Z).card:ℝ) ≤ (choices A (Z.erase x)).card +
          ((choices A (Z \ nextPoints A Z x)).card:ℝ) := by exact_mod_cast branch A Z x
      apply (hh.trans (add_le_add h1 h2)).trans
      rw [← mul_add,card_erase_of_mem hx,card_sdiff_of_subset hs]
      exact mul_le_mul_of_nonneg_left (branch_cost hq hd (card_le_card hs)) (Real.exp_pos _).le
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    have hb : (Z.card:ℝ) ≤ cutoff n q := by
      have h0 : 2*(Z.card:ℝ)*q ≤ n*(q:ℝ)+n := by exact_mod_cast le_of_not_gt h
      unfold cutoff
      apply le_of_mul_le_mul_right _ hp
      rw [add_mul,div_mul_cancel₀ _ hp.ne']
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hl : ((choices A Z).card:ℝ) ≤ (2:ℝ)^Z.card := by
      have hs : (choices A Z).card ≤ Z.powerset.card := card_filter_le _ _
      rw [card_powerset] at hs
      exact_mod_cast hs
    apply hl.trans
    apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le
      (one_le_pow₀ (show 1 ≤ growth q from le_add_of_nonneg_right (by positivity))))
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul]
    simp only [Real.log_exp]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])

private def endings (n q : ℕ) (A : Finset ℤ) :=
  if A.card = q^3 then choices A (tailPoints (intervalN n) A) else {∅}

private lemma ending_cover (n q : ℕ) :
    schurSets n ⊆ (smallSets (intervalN n) (q^3)).biUnion
      (fun A => (endings n q A).image (fun T => A ∪ T)) := by
  intro S hS
  obtain ⟨hs,hf⟩ := schur_eq.mp hS
  apply mem_biUnion.mpr
  by_cases h : q^3 ≤ S.card
  · obtain ⟨A,ha,hk,hz⟩ := prefix_exists S (q^3) h
    refine ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (ha.trans hs),hk.le⟩,
      mem_image.mpr ⟨S \ A,?_,union_sdiff_of_subset ha⟩⟩
    rw [endings,ite_eq_left hk]
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (fun x hx => mem_filter.mpr ⟨hs (mem_sdiff.mp hx).1,hz x hx⟩),?_⟩
    intro x hx a hA hy
    exact hf x (mem_sdiff.mp hx).1 a (ha hA) (mem_sdiff.mp hy).1
  refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,le_of_not_ge h⟩,
    mem_image.mpr ⟨∅,?_,union_empty _⟩⟩
  rw [endings,ite_eq_right (by omega : S.card ≠ q^3)]
  exact mem_singleton_self _

private lemma ending_size {q n : ℕ} (hq : 0 < q) (A : Finset ℤ) (ha : A ⊆ intervalN n) :
    ((endings n q A).card:ℝ) ≤ Real.exp (Real.log 2 * cutoff n q) * growth q ^ n := by
  have hg : 1 ≤ growth q := le_add_of_nonneg_right (by positivity)
  unfold endings
  split
  next hk =>
    apply (choice_bound hq ha hk _ (Subset.refl _)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_right₀ hg
    exact (card_filter_le _ _).trans (size_intervalN n).le
  rw [card_singleton,Nat.cast_one]
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hg)
  apply Real.one_le_exp_iff.mpr
  unfold cutoff
  positivity

private lemma total_count {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ((schurSets n).card:ℝ) ≤ Real.exp (((q^3:ℕ):ℝ)*Real.log ((n:ℝ)+1) +
       (Real.log 2 * cutoff n q + (n:ℝ)/q)) := by
  let S := smallSets (intervalN n) (q^3)
  let B := fun A => (endings n q A).image (fun T => A ∪ T)
  have h1 : (schurSets n).card ≤ ∑ A ∈ S, (B A).card :=
    (card_le_card (ending_cover n q)).trans card_biUnion_le
  have h2 : ((schurSets n).card:ℝ) ≤ ∑ A ∈ S, ((B A).card:ℝ) := by exact_mod_cast h1
  apply h2.trans
  have h3 (A : Finset ℤ) (hA : A ∈ S) :
      ((B A).card:ℝ) ≤ Real.exp (Real.log 2 * cutoff n q) * growth q ^ n := by
    have hs : (B A).card ≤ (endings n q A).card := card_image_le
    exact (by exact_mod_cast hs : ((B A).card:ℝ) ≤ (endings n q A).card).trans
      (ending_size hq A (mem_powerset.mp (mem_filter.mp hA).1))
  apply (sum_le_sum h3).trans
  rw [sum_const,nsmul_eq_mul,Real.exp_add,Real.exp_add]
  have h4 : (S.card:ℝ) ≤ Real.exp (((q^3:ℕ):ℝ) * Real.log ((n:ℝ)+1)) := by
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
    have hu : S.card ≤ (n+1)^(q^3) := by
      simpa only [S,size_intervalN] using small_card (intervalN n) (q^3)
    exact_mod_cast hu
  have h5 : growth q ^ n ≤ Real.exp ((n:ℝ)/q) := by
    rw [show (n:ℝ)/q = n*(1/(q:ℝ)) by ring,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by unfold growth; positivity)
    unfold growth
    linarith [Real.add_one_le_exp (1/(q:ℝ))]
  exact mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
    (by unfold growth; positivity) (Real.exp_pos _).le

private lemma schur_positive (n : ℕ) : (0:ℝ) < (schurSets n).card := by
  obtain ⟨m,_,hm⟩ := large_half n
  exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^m) hm)

private noncomputable def schurError (n : ℕ) :=
  Real.log (schurSets n).card / Real.log 2 - (n:ℝ)/2

private lemma schur_bounds {q : ℕ} (hq : 0 < q) (n : ℕ) :
    0 ≤ schurError n ∧
    Real.log 2 * schurError n ≤ ((q^3:ℕ):ℝ)*Real.log ((n:ℝ)+1) + ((Real.log 2+1)/q)*n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := schur_positive n
  obtain ⟨m,h1,h2⟩ := large_half n
  have hn : (n:ℝ) ≤ 2*m := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity : (0:ℝ) < 2^m)
    (by exact_mod_cast h2 : (2:ℝ)^m ≤ (schurSets n).card)
  rw [Real.log_pow] at h3
  have h4 := Real.log_le_log hp (total_count hq n)
  rw [Real.log_exp] at h4
  unfold schurError
  constructor
  · rw [sub_nonneg,le_div_iff₀ hl]
    linarith [mul_le_mul_of_nonneg_right hn hl.le]
  rw [mul_sub,mul_div_cancel₀ _ hl.ne']
  unfold cutoff at h4
  apply (sub_le_sub_right h4 _).trans
  exact le_of_eq (by ring)

private lemma log_scale :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/((n:ℝ)+1)) atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : (n:ℝ) ≤ n+1))
      tendsto_natCast_atTop_atTop
  exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht

private lemma schur_limit : Tendsto (fun n : ℕ => schurError n/n) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := ε*Real.log 2/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt ((Real.log 2+1)/a)
  have hq' : (0:ℝ) < q := lt_trans (by positivity) hq
  have hu : (Real.log 2+1)/q < a := by
    apply (div_lt_iff₀ hq').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp hq
  have ht : Tendsto (fun n : ℕ => (2*((q^3:ℕ):ℝ)) * (Real.log ((n:ℝ)+1)/((n:ℝ)+1)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using log_scale.const_mul (2*((q^3:ℕ):ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds ha)] with n hn hlog
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  change 2*((q^3:ℕ):ℝ) * (Real.log ((n:ℝ)+1)/((n:ℝ)+1)) < a at hlog
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hlog
  obtain ⟨he,hu'⟩ := schur_bounds (Nat.cast_pos.mp hq') n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg he hn0.le),div_lt_iff₀ hn0]
  apply lt_of_mul_lt_mul_left _ hl.le
  have hh : Real.log 2 * schurError n < 2*a*n := by
    linarith [mul_lt_mul_of_pos_right hu hn0,mul_le_mul_of_nonneg_left hn' ha.le]
  unfold a at hh
  linarith

theorem prove_claim_20 : Audit.A4248.claim_20 := by
  refine ⟨schurError,schur_limit,Eventually.of_forall ?_⟩
  intro n
  change ((schurSets n).card:ℝ) = (2:ℝ)^((n:ℝ)/2+schurError n)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold schurError
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),add_sub_cancel,
    mul_div_cancel₀ _ hl.ne',Real.exp_log (schur_positive n)]

open Finset Filter
open scoped Classical

private def squareEdges : STEdges 4 := {{0,1},{1,2},{2,3},{3,0}}

variable {n : ℕ}
private noncomputable def squareFree (V : Finset (Fin n)) :=
  (V.powersetCard 2).powerset.filter (stHFree squareEdges)

private def ng (G : STEdges n) (x : Fin n) :=
  univ.filter fun y => x ≠ y ∧ ({x,y} : Finset (Fin n)) ∈ G

private lemma mem_ng {G : STEdges n} {x y : Fin n} :
    y ∈ ng G x ↔ x ≠ y ∧ ({x,y} : Finset (Fin n)) ∈ G := by simp [ng]

private lemma flip_ng {G : STEdges n} {x y : Fin n} : y ∈ ng G x ↔ x ∈ ng G y := by
  rw [mem_ng,mem_ng,Finset.pair_comm,ne_comm]

private lemma ng_sub {V : Finset (Fin n)} {G : STEdges n} (hg : G ∈ squareFree V) (x : Fin n) :
    ng G x ⊆ V.erase x := by
  intro y hy
  obtain ⟨hne,h⟩ := mem_ng.mp hy
  have hs := (mem_powersetCard.mp (mem_powerset.mp (mem_filter.mp hg).1 h)).1
  exact mem_erase.mpr ⟨hne.symm,hs (by simp)⟩

private lemma avoid_square {G : STEdges n} (hg : stHFree squareEdges G)
    {x y z w : Fin n} (hxz : x ≠ z) (hyw : y ≠ w)
    (h1 : y ∈ ng G x) (h2 : z ∈ ng G y) (h3 : w ∈ ng G z) (h4 : x ∈ ng G w) : False := by
  obtain ⟨a,b⟩ := mem_ng.mp h1
  obtain ⟨c,d⟩ := mem_ng.mp h2
  obtain ⟨e,f⟩ := mem_ng.mp h3
  obtain ⟨g,h⟩ := mem_ng.mp h4
  have hinj : Function.Injective ![x,y,z,w] := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [a,a.symm,c,c.symm,e,e.symm,g,g.symm,hxz,hxz.symm,hyw,hyw.symm]
  let r : Fin 4 ↪ Fin n := ⟨![x,y,z,w],hinj⟩
  apply hg r
  simp only [stCopyEdges,squareEdges,Function.Embedding.coeFn_mk,map_insert,map_singleton,insert_subset_iff,singleton_subset_iff]
  exact ⟨b,d,f,h⟩

-- Two possible neighbours of a removed vertex conflict if they already
-- have a common neighbour. The sets in this union are disjoint since G
-- itself contains no four-cycle.
private def forbiddenAt (G : STEdges n) (X : Finset (Fin n)) (x : Fin n) :=
  (ng G x).biUnion fun u => (ng G u ∩ X).erase x

private lemma forbidden_sub (G : STEdges n) (X : Finset (Fin n)) (x : Fin n) :
    forbiddenAt G X x ⊆ X := by
  intro z hz
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hz
  exact (mem_inter.mp (mem_erase.mp h).2).2

private lemma forbidden_size {G : STEdges n} (hg : stHFree squareEdges G)
    {X : Finset (Fin n)} {x : Fin n} (hx : x ∈ X) :
    (forbiddenAt G X x).card = ∑ u ∈ ng G x, ((ng G u ∩ X).card-1) := by
  unfold forbiddenAt
  rw [card_biUnion]
  · apply sum_congr rfl
    intro u hu
    exact card_erase_of_mem (mem_inter.mpr ⟨flip_ng.mp hu,hx⟩)
  intro u hu w hw hn
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  have hzu := (mem_inter.mp hz).1
  have hzw := (mem_inter.mp (mem_erase.mp hz').2).1
  exact avoid_square hg hne.symm hn hu hzu (flip_ng.mp hzw) (flip_ng.mp hw)

private lemma switch_sums (G : STEdges n) (X : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ x ∈ X, ∑ u ∈ ng G x, f u) = ∑ u, (ng G u ∩ X).card*f u := by
  have step (x : Fin n) :
      (∑ u ∈ ng G x, f u) = ∑ u, if x ∈ ng G u then f u else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [mem_filter,mem_univ,true_and]
    exact flip_ng
  simp only [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,inter_comm]

private lemma collision_count {G : STEdges n} (hg : stHFree squareEdges G) (X : Finset (Fin n)) :
    (∑ x ∈ X, (ng G x).card)^2 ≤
      n*((∑ x ∈ X, (forbiddenAt G X x).card) + ∑ x ∈ X, (ng G x).card) := by
  let u := fun i => (ng G i ∩ X).card
  have h1 : (∑ x ∈ X, (ng G x).card) = ∑ i, u i := by
    simpa [u] using switch_sums G X (fun _ => 1)
  have h2 : (∑ x ∈ X, (forbiddenAt G X x).card) = ∑ i, u i*(u i-1) := by
    rw [← switch_sums G X (fun i => u i-1)]
    exact sum_congr rfl (fun _ hx => forbidden_size hg hx)
  have he : (∑ i, u i*(u i-1)) + (∑ i, u i) = ∑ i, (u i)^2 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases u i <;> simp
    ring
  rw [h1,h2,he]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => 1) u

private lemma conflict_arith {n m d L D P : ℝ} (hn : 0 < n)
    (hL : Real.sqrt n < L*d) (hmd : 4*n < d*m)
    (hl : d*m ≤ 2*D) (hu : D^2 ≤ n*(P+D)) :
    m^2 ≤ 8*L^2*P := by
  have hD : 2*n ≤ D := by linarith
  have hU : D^2 ≤ 2*n*P := by nlinarith [mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ D)]
  have h1 : d^2*m^2 ≤ 8*n*P := by
    linarith [pow_le_pow_left₀ (by linarith : 0 ≤ d*m) hl 2]
  have h2 : n ≤ L^2*d^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg n) hL.le 2
    rwa [Real.sq_sqrt hn.le,mul_pow] at h
  apply le_of_mul_le_mul_left _ hn
  linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg m),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg L)]

private lemma dense_conflict {V X : Finset (Fin n)} {G : STEdges n} {d : ℕ} {L : ℝ}
    (hn : 0 < (n:ℝ)) (hsub : X ⊆ V) (hg : stHFree squareEdges G)
    (hd : ∀ x ∈ V, d ≤ 2*(ng G x).card) (hL : Real.sqrt n < L*d)
    (hbig : 4*(n:ℝ) < d*(X.card:ℝ)) :
    ∃ x ∈ X, (X.card:ℝ) ≤ 8*L^2*(forbiddenAt G X x).card := by
  let D := ∑ x ∈ X, (ng G x).card
  let P := ∑ x ∈ X, (forbiddenAt G X x).card
  have h1 : d * X.card ≤ 2*D := by
    have h : (∑ _ ∈ X, d) ≤ ∑ x ∈ X, 2*(ng G x).card :=
      sum_le_sum fun x hx => hd x (hsub hx)
    simpa only [sum_const,smul_eq_mul,← mul_sum,mul_comm X.card d] using h
  have h2 : (D:ℝ)^2 ≤ n*((P:ℝ)+D) := by
    unfold D P
    exact_mod_cast collision_count hg X
  have h3 : (X.card:ℝ)^2 ≤ 8*L^2*P :=
    conflict_arith hn hL hbig (by exact_mod_cast h1) h2
  have hx : 0 < (X.card:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) h]
  obtain ⟨x,hx',hmax⟩ := X.exists_max_image (fun y => (forbiddenAt G X y).card)
    (card_pos.mp (Nat.cast_pos.mp hx))
  refine ⟨x,hx',?_⟩
  have h4 : P ≤ X.card * (forbiddenAt G X x).card := by
    have hc := sum_le_sum (s := X) hmax
    simpa only [sum_const,smul_eq_mul] using hc
  have h4' : (P:ℝ) ≤ X.card*((forbiddenAt G X x).card:ℝ) := by exact_mod_cast h4
  apply le_of_mul_le_mul_left _ hx
  linarith [mul_le_mul_of_nonneg_left h4' (sq_nonneg L)]

private noncomputable def lg (n : ℕ) := Real.log ((n:ℝ)+1)
private noncomputable def budget (n : ℕ) : ℕ := ⌈16*lg n ^ 3⌉₊

private lemma scale_ok {n : ℕ} (hn : 0 < n) (hl : 1000000 ≤ lg n) :
    1 ≤ lg n ∧ lg n ≤ Real.sqrt n ∧ (budget n:ℝ)*lg n ≤ Real.sqrt n := by
  have h0 : 1 ≤ lg n := by linarith
  have hpos : 0 < lg n := by linarith
  have he := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ lg n/2) 5
  rw [Real.exp_half,show Real.exp (lg n) = (n:ℝ)+1 from Real.exp_log (by positivity)] at he
  norm_num [Nat.factorial] at he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hu : Real.sqrt ((n:ℝ)+1) ≤ 2*Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  have h4 : 17 * lg n ^ 4 ≤ Real.sqrt n := by
    linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ lg n ^ 4),
      show 0 ≤ lg n ^ 4 by positivity]
  have h1 : lg n ≤ lg n ^ 4 := by
    simpa using pow_le_pow_right₀ h0 (by decide : 1 ≤ 4)
  have hk : (budget n:ℝ) < 16*lg n ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  exact ⟨h0,by linarith,by linarith [mul_le_mul_of_nonneg_right hk.le hpos.le]⟩

-- A polynomial potential deals with the two branches. Dropping a single
-- point saves at least one power. The other branch shrinks by a fraction
-- at least 1/(16 log(n+1)^2), paying for that power.
private lemma shrink_power {m r : ℕ} (hl : 1 ≤ lg n)
    (hm : 0 < m) (hmn : m ≤ n) (hr : r ≤ m)
    (hd : (m:ℝ) ≤ 8*lg n ^ 2*r) :
    ((m:ℝ)-r+1)^budget n ≤ ((m:ℝ)+1)^(budget n-1) := by
  let k := budget n
  let u := (m:ℝ)+1
  have hp : 0 < lg n := by linarith
  have hk : 16*lg n ^ 3 ≤ (k:ℝ) := Nat.le_ceil _
  have hk0 : 1 ≤ k := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hu : 0 < u := by unfold u; positivity
  have hru : (r:ℝ) ≤ u := by
    unfold u
    linarith [show (r:ℝ) ≤ m by exact_mod_cast hr]
  have hub : u ≤ 16*lg n ^ 2*r := by unfold u; linarith
  have hkm : lg n*u ≤ k*(r:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left hub hp.le]
  have hratio : (u-r)/u ≤ Real.exp (-(r:ℝ)/u) := by
    rw [sub_div,div_self hu.ne',neg_div]
    linarith [Real.add_one_le_exp (-((r:ℝ)/u))]
  have h1 := pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hru) hu.le) hratio k
  rw [div_pow,← Real.exp_nat_mul] at h1
  have h2 : (k:ℝ) * (-(r:ℝ)/u) ≤ -lg n := by
    rw [← mul_div_assoc,div_le_iff₀ hu]
    linarith
  have h3 := h1.trans (Real.exp_le_exp.mpr h2)
  rw [Real.exp_neg,show Real.exp (lg n) = (n:ℝ)+1 from Real.exp_log (by positivity),← one_div] at h3
  have hmn' : u ≤ n+1 := by
    unfold u
    exact add_le_add_left (by exact_mod_cast hmn : (m:ℝ) ≤ n) _
  have h4 := h3.trans (one_div_le_one_div_of_le hu hmn')
  rw [div_le_div_iff₀ (by positivity) hu,one_mul] at h4
  change ((m:ℝ)-r+1)^k ≤ u^(k-1)
  rw [show (m:ℝ)-r+1 = u-r by unfold u; ring]
  apply le_of_mul_le_mul_right _ hu
  rw [← pow_succ,Nat.sub_add_cancel hk0]
  exact h4

private lemma branch_powers {m r : ℕ} (hl : 1 ≤ lg n)
    (hm : 0 < m) (hmn : m ≤ n) (hr : r ≤ m)
    (hd : (m:ℝ) ≤ 8*lg n ^ 2*r) :
    ((m:ℝ)-1+1)^budget n + ((m:ℝ)-r+1)^budget n ≤ ((m:ℝ)+1)^budget n := by
  have hp : 0 < lg n := by linarith
  have hk : 1 ≤ budget n :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < 16*lg n ^ 3) (Nat.le_ceil _))
  have he : ∀ a : ℝ, a^budget n = a^(budget n-1)*a :=
    fun a => by rw [← pow_succ,Nat.sub_add_cancel hk]
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith : (m:ℝ) ≤ m+1) (budget n-1)
  rw [sub_add_cancel,he (m:ℝ),he ((m:ℝ)+1)]
  linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m),shrink_power hl hm hmn hr hd]

private def allowNeighbourhood (G : STEdges n) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ∀ u ∈ ng G x, z ∉ ng G u

private noncomputable def optionsFor (G : STEdges n) (X : Finset (Fin n)) (d : ℕ) :=
  (X.powersetCard d).filter (allowNeighbourhood G)

private lemma split_options (G : STEdges n) (X : Finset (Fin n)) (x : Fin n) (d : ℕ) :
    (optionsFor G X d).card ≤
      (optionsFor G (X.erase x) d).card + (optionsFor G (X \ forbiddenAt G X x) d).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro S hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  apply mem_union.mpr
  by_cases hx : x ∈ S
  · refine .inr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,hc⟩,hp⟩)
    intro z hz
    refine mem_sdiff.mpr ⟨hs hz,?_⟩
    intro hf
    obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp hf
    obtain ⟨hne,hzu⟩ := mem_erase.mp hzu
    exact hp x hx z hz hne.symm u hu (mem_inter.mp hzu).1
  exact .inl (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz =>
    mem_erase.mpr ⟨fun h => hx (h ▸ hz),hs hz⟩,hc⟩,hp⟩)

private lemma option_trivial (G : STEdges n) (X : Finset (Fin n)) (d : ℕ) :
    ((optionsFor G X d).card:ℝ) ≤ (X.card.choose d:ℝ) := by
  have h : (optionsFor G X d).card ≤ (X.powersetCard d).card := card_filter_le _ _
  rw [card_powersetCard] at h
  exact_mod_cast h

private lemma short_options {m d : ℕ} (hn : 0 < (n:ℝ)) (hd : 0 < d)
    (hm : d*(m:ℝ) ≤ 4*n) : (m.choose d:ℝ) ≤ Real.exp (5*Real.sqrt n) := by
  let a := (d:ℝ)*m/Real.sqrt n
  let b := Real.sqrt n/d
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have he : a*b = m := by unfold a b; field_simp
  have hr := Real.sqrt_pos_of_pos hn
  have h1 : a ≤ 4*Real.sqrt n := by
    apply (div_le_iff₀ hr).mpr
    linarith [Real.sq_sqrt hn.le]
  have h2 : b^d ≤ Real.exp (Real.sqrt n) := by
    have h : b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
    apply (pow_le_pow_left₀ hb h d).trans
    rw [← Real.exp_nat_mul,show (d:ℝ)*b = Real.sqrt n by unfold b; field_simp]
  apply (Nat.choose_le_pow_div d m).trans
  calc
    _ = a^d/d.factorial * b^d := by rw [div_mul_eq_mul_div,← mul_pow,he]
    _ ≤ Real.exp a * Real.exp (Real.sqrt n) :=
      mul_le_mul (Real.pow_div_factorial_le_exp _ ha d) h2 (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith

private lemma option_potential {V : Finset (Fin n)} {G : STEdges n} {d : ℕ}
    (hn : 0 < (n:ℝ)) (hl : 1 ≤ lg n) (hg : stHFree squareEdges G)
    (hd : ∀ x ∈ V, d ≤ 2*(ng G x).card) (hd' : 0 < d)
    (hL : Real.sqrt n < lg n*d) (X : Finset (Fin n)) (hx : X ⊆ V) :
    ((optionsFor G X d).card:ℝ) ≤ Real.exp (5*Real.sqrt n) * ((X.card:ℝ)+1)^budget n := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hs : d*(X.card:ℝ) ≤ 4*n
    · have h := (option_trivial G X d).trans (short_options hn hd' hs)
      exact h.trans (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ (by simp)))
    obtain ⟨x,hx',hm⟩ := dense_conflict hn hx hg hd hL (lt_of_not_ge hs)
    have hm0 : 0 < X.card := card_pos.mpr ⟨x,hx'⟩
    have hne : (forbiddenAt G X x).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero] at hm
      exact (not_lt.mpr hm) (by exact_mod_cast hm0)
    have hf := forbidden_sub G X x
    have h1 := ih (X.erase x) (erase_ssubset hx') ((erase_subset _ _).trans hx)
    have h2 := ih (X \ forbiddenAt G X x) (sdiff_ssubset hf hne) (sdiff_subset.trans hx)
    have hh : ((optionsFor G X d).card:ℝ) ≤ (optionsFor G (X.erase x) d).card +
        ((optionsFor G (X \ forbiddenAt G X x) d).card:ℝ) := by exact_mod_cast split_options G X x d
    apply (hh.trans (add_le_add h1 h2)).trans
    rw [← mul_add,card_erase_of_mem hx',card_sdiff_of_subset hf,Nat.cast_sub hm0,
      Nat.cast_one,Nat.cast_sub (card_le_card hf)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact branch_powers hl hm0 (by simpa using card_le_univ X) (card_le_card hf) hm

private lemma option_count {V : Finset (Fin n)} {G : STEdges n} {d : ℕ}
    (hn : 0 < n) (hl : 1000000 ≤ lg n) (hg : stHFree squareEdges G)
    (hd : ∀ x ∈ V, d ≤ (ng G x).card + 1) :
    ((optionsFor G V d).card:ℝ) ≤ Real.exp (6*Real.sqrt n) := by
  obtain ⟨h1,h2,h3⟩ := scale_ok hn hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hv : V.card ≤ n := by simpa using card_le_univ V
  by_cases hd' : lg n*d ≤ Real.sqrt n
  · apply (option_trivial G V d).trans
    have h : V.card.choose d ≤ (n+1)^d :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
    apply (by exact_mod_cast h : (V.card.choose d:ℝ) ≤ ((n:ℝ)+1)^d).trans
    rw [← Real.exp_log (by positivity : (0:ℝ) < n+1),← Real.exp_nat_mul,Real.exp_le_exp]
    unfold lg at hd'
    linarith [Real.sqrt_nonneg (n:ℝ)]
  have hlow : 2 ≤ d := by
    by_contra! h
    have : (d:ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
    exact hd' ((mul_le_of_le_one_right (by linarith : 0 ≤ lg n) this).trans h2)
  have hw (x : Fin n) (hx : x ∈ V) : d ≤ 2*(ng G x).card := by
    have := hd x hx
    omega
  apply (option_potential hn' h1 hg hw (by omega) (lt_of_not_ge hd') V (Subset.refl _)).trans
  have hb : ((V.card:ℝ)+1)^budget n ≤ Real.exp (Real.sqrt n) := by
    apply (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hv 1 : (V.card:ℝ)+1 ≤ (n:ℝ)+1) _).trans
    rw [← Real.exp_log (by positivity : (0:ℝ) < n+1),← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr h3
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

private def strip (G : STEdges n) (v : Fin n) := G.filter (fun e => v ∉ e)

private lemma strip_member {V : Finset (Fin n)} {G : STEdges n} (hG : G ∈ squareFree V) (v : Fin n) :
    strip G v ∈ squareFree (V.erase v) := by
  obtain ⟨hG,hf⟩ := mem_filter.mp hG
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,fun r h => hf r (h.trans (filter_subset _ _))⟩
  intro e he
  obtain ⟨he,hv⟩ := mem_filter.mp he
  obtain ⟨he,hc⟩ := mem_powersetCard.mp (mem_powerset.mp hG he)
  exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx),he hx⟩,hc⟩

private lemma strip_near {G : STEdges n} {x v : Fin n} (h : x ≠ v) :
    (ng G x).card ≤ (ng (strip G v) x).card+1 := by
  have hs : ng G x ⊆ insert v (ng (strip G v) x) := by
    intro z hz
    by_cases hv : z = v
    · exact mem_insert.mpr (.inl hv)
    obtain ⟨hn,he⟩ := mem_ng.mp hz
    exact mem_insert.mpr (.inr (mem_ng.mpr ⟨hn,mem_filter.mpr ⟨he,by simp [h.symm,Ne.symm hv]⟩⟩))
  exact (card_le_card hs).trans (card_insert_le _ _)

private lemma strip_allowed {G : STEdges n} (hg : stHFree squareEdges G) (v : Fin n) :
    allowNeighbourhood (strip G v) (ng G v) := by
  intro x hx z hz hxz u hu hzu
  have hxa := mem_ng.mp hu
  have hza := mem_ng.mp hzu
  have hx' : u ∈ ng G x := mem_ng.mpr ⟨hxa.1,(mem_filter.mp hxa.2).1⟩
  have hz' : z ∈ ng G u := mem_ng.mpr ⟨hza.1,(mem_filter.mp hza.2).1⟩
  have hne : v ≠ u := by
    intro he
    apply (mem_filter.mp hxa.2).2
    simp [he]
  exact avoid_square hg hne hxz hx hx' hz' (flip_ng.mp hz)

private def restore (G : STEdges n) (v : Fin n) (S : Finset (Fin n)) : STEdges n :=
  G ∪ S.image fun x => {v,x}

private lemma strip_restore {V : Finset (Fin n)} {G : STEdges n} (hG : G ∈ squareFree V) (v : Fin n) :
    restore (strip G v) v (ng G v) = G := by
  apply Subset.antisymm
  · apply union_subset (filter_subset _ _)
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (mem_ng.mp hx).2
  intro e he
  apply mem_union.mpr
  by_cases h : v ∈ e
  · right
    have h2 := (mem_powersetCard.mp (mem_powerset.mp (mem_filter.mp hG).1 he)).2
    obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp h2
    rcases mem_insert.mp h with h|h
    · subst v
      exact mem_image.mpr ⟨y,mem_ng.mpr ⟨hne,he⟩,rfl⟩
    have hy := mem_singleton.mp h
    subst v
    rw [Finset.pair_comm] at he ⊢
    exact mem_image.mpr ⟨x,mem_ng.mpr ⟨hne.symm,he⟩,rfl⟩
  exact .inl (mem_filter.mpr ⟨he,h⟩)

private noncomputable def extensions (V : Finset (Fin n)) (v : Fin n) (G : STEdges n) (d : ℕ) :=
  if ∀ x ∈ V, d ≤ (ng G x).card + 1 then (optionsFor G V d).image (restore G v) else ∅

private lemma expansion_cover (V : Finset (Fin n)) (hv : V.Nonempty) :
    squareFree V ⊆ V.biUnion (fun v =>
      (squareFree (V.erase v)).biUnion fun G =>
        (range (n+1)).biUnion (extensions (V.erase v) v G)) := by
  intro G hG
  obtain ⟨v,hv,hmin⟩ := V.exists_min_image (fun x => (ng G x).card) hv
  let d := (ng G v).card
  have hd : d ≤ n := by simpa [d] using card_le_univ (ng G v)
  have hs : ∀ x ∈ V.erase v, d ≤ (ng (strip G v) x).card+1 := by
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact (hmin x hx).trans (strip_near hne)
  refine mem_biUnion.mpr ⟨v,hv,mem_biUnion.mpr ⟨_,strip_member hG v,
    mem_biUnion.mpr ⟨d,mem_range.mpr (Nat.lt_succ_of_le hd),?_⟩⟩⟩
  rw [extensions,ite_eq_left hs]
  refine mem_image.mpr ⟨ng G v,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ng_sub hG v,rfl⟩,?_⟩,strip_restore hG v⟩
  exact strip_allowed (mem_filter.mp hG).2 v

private lemma union_bound {α β : Type} [DecidableEq β] {S : Finset α} {F : α → Finset β}
    {r : ℝ} (h : ∀ i ∈ S, ((F i).card:ℝ) ≤ r) :
    ((S.biUnion F).card:ℝ) ≤ S.card*r := by
  have hh : ((S.biUnion F).card:ℝ) ≤ ∑ i ∈ S, ((F i).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s := S) (t := F))
  apply hh.trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

private lemma square_count (hn : 0 < n) (hl : 1000000 ≤ lg n) (V : Finset (Fin n)) :
    ((squareFree V).card:ℝ) ≤ Real.exp (8*Real.sqrt n*V.card) := by
  have hb : ((n:ℝ)+1) ≤ Real.exp (Real.sqrt n) := by
    have hh := Real.exp_le_exp.mpr (scale_ok hn hl).2.1
    unfold lg at hh
    rwa [Real.exp_log (by positivity)] at hh
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases hv : V.Nonempty
    · let R := Real.sqrt n
      let M := Real.exp (8*R*((V.card:ℝ)-1))
      have hs (v : Fin n) (hv : v ∈ V) :
          (((squareFree (V.erase v)).biUnion fun G =>
             (range (n+1)).biUnion (extensions (V.erase v) v G)).card:ℝ) ≤
             M * (Real.exp R * Real.exp (6*R)) := by
        have hm : ((squareFree (V.erase v)).card:ℝ) ≤ M := by
          have h := ih (V.erase v) (erase_ssubset hv)
          rwa [card_erase_of_mem hv,Nat.cast_sub (card_pos.mpr ⟨v,hv⟩),Nat.cast_one] at h
        have hrow (G : STEdges n) (hg : G ∈ squareFree (V.erase v)) :
            (((range (n+1)).biUnion (extensions (V.erase v) v G)).card:ℝ) ≤
               Real.exp R*Real.exp (6*R) := by
          have hd (d : ℕ) (_ : d ∈ range (n+1)) :
              ((extensions (V.erase v) v G d).card:ℝ) ≤ Real.exp (6*R) := by
            unfold extensions
            split
            next h =>
              apply le_trans _ (option_count hn hl (mem_filter.mp hg).2 h)
              exact_mod_cast card_image_le
            rw [card_empty,Nat.cast_zero]
            exact (Real.exp_pos _).le
          have hh := union_bound hd
          rw [card_range,Nat.cast_add,Nat.cast_one] at hh
          exact hh.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
        exact (union_bound hrow).trans (mul_le_mul_of_nonneg_right hm (by positivity))
      have hV : (V.card:ℝ) ≤ Real.exp R := by
        apply le_trans _ hb
        have h : (V.card:ℝ) ≤ n := by exact_mod_cast (show V.card ≤ n by simpa using card_le_univ V)
        linarith
      have hu := union_bound hs
      apply le_trans (b := ((V.biUnion (fun v => (squareFree (V.erase v)).biUnion
        fun G => (range (n+1)).biUnion (extensions (V.erase v) v G))).card:ℝ))
        (by exact_mod_cast card_le_card (expansion_cover V hv))
      apply (hu.trans (mul_le_mul_of_nonneg_right hV (by unfold M; positivity))).trans
      unfold M R
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
      exact le_of_eq (by congr 1; ring)
    rw [not_nonempty_iff_eq_empty.mp hv]
    have h : (squareFree (∅ : Finset (Fin n))).card ≤ 1 := by
      apply card_le_one.mpr
      intro G hG H hH
      have hempty (F : STEdges n) (hF : F ∈ squareFree ∅) : F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨h1,h2⟩ := mem_powersetCard.mp (mem_powerset.mp (mem_filter.mp hF).1 he)
        have := card_le_card h1
        simp [h2] at this
      rw [hempty G hG,hempty H hH]
    simpa using h

theorem prove_claim_9 : Audit.A4248.claim_9 := by
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1) : (n:ℝ) ≤ n+1))
      tendsto_natCast_atTop_atTop
  have hlog : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_ge_atTop 1,hlog.eventually (eventually_ge_atTop 1000000)] with n hn hl
  apply (square_count hn hl univ).trans
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hpow : (n:ℝ)^(3/2:ℝ) = (n:ℝ)*Real.sqrt n := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,Real.rpow_add hn',Real.rpow_one,Real.sqrt_eq_rpow]
  rw [card_univ,Fintype.card_fin,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    hpow,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
    (by positivity : 0 ≤ n*Real.sqrt n),show 0 ≤ n*Real.sqrt n by positivity]

end Sub.S8396
