import Mathlib
import Audit.A2546

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8484

open Audit.A2546

open Finset
open scoped symmDiff

variable {U S A B D : Block} {n s a k p : ℕ}

noncomputable def flipSign (S : Block) (i : ℕ) : ℝ := if i ∈ S then -1 else 1
noncomputable def walsh (S D : Block) : ℝ := ∏ i ∈ D, flipSign S i
noncomputable def eigen (U : Block) (s : ℕ) (S : Block) : ℝ :=
  ∑ D ∈ U.powersetCard s, walsh S D

lemma xorSub (ha : A ⊆ U) (hb : B ⊆ U) : A ∆ B ⊆ U :=
  Finset.symmDiff_subset_union.trans (union_subset ha hb)

lemma xorCard (A B : Block) :
    (A ∆ B).card + 2*(A ∩ B).card = A.card+B.card := by
  have h : Disjoint (A \ B) (B \ A) := by
    exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  rw [Finset.symmDiff_def,card_union_of_disjoint h]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  omega

lemma walshPower (S D : Block) : walsh S D = (-1:ℝ)^(D ∩ S).card := by
  unfold walsh flipSign
  rw [← prod_filter,prod_const,filter_mem_eq_inter]

lemma walshComm (S D : Block) : walsh S D = walsh D S := by
  rw [walshPower,walshPower,inter_comm]

lemma walshMul (A B S : Block) : walsh (A ∆ B) S = walsh A S * walsh B S := by
  unfold walsh
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [flipSign,mem_symmDiff,a,b]

lemma orthogonal (ha : A ⊆ U) (hb : B ⊆ U) :
    (∑ S ∈ U.powerset, walsh A S * walsh B S) = if A=B then (2:ℝ)^U.card else 0 := by
  simp_rw [← walshMul,walsh]
  rw [← prod_one_add]
  by_cases h : A=B
  · subst B
    simp [flipSign]
    norm_num
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := symmDiff_nonempty.mpr h
  exact prod_eq_zero (xorSub ha hb hi) (by simp [flipSign,hi])

lemma eigenZero (U : Block) (s : ℕ) : eigen U s ∅ = (U.card.choose s:ℝ) := by
  simp [eigen,walsh,flipSign]

lemma eigenCompl (hs : Even s) (ha : A ⊆ U) : eigen U s (U \ A) = eigen U s A := by
  have h : U ∆ A = U \ A := by
    ext x
    simp only [mem_symmDiff,mem_sdiff]
    exact ⟨fun v => v.resolve_right (fun e => e.2 (ha e.1)),Or.inl⟩
  rw [← h]
  unfold eigen
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hd,he⟩ := mem_powersetCard.mp hD
  rw [walshMul,walshPower U,inter_eq_left.mpr hd,he,hs.neg_one_pow,one_mul]

open Polynomial

noncomputable def Kraw (n s a : ℕ) : ℝ :=
  ((1 - X : ℝ[X])^a * (1+X)^(n-a)).coeff s

lemma eigenKraw (ha : A ⊆ U) (s : ℕ) : eigen U s A = Kraw U.card s A.card := by
  let P (i : ℕ) := (1:ℝ[X]) + C (flipSign A i) * X
  have left : (∏ i ∈ U, P i) =
      (1-X : ℝ[X])^A.card * (1+X)^(U.card-A.card) := by
    rw [← prod_sdiff ha]
    have hx : (∏ i ∈ A, P i) = (1-X:ℝ[X])^A.card := by
      rw [← prod_const]
      exact prod_congr rfl (fun i hi => by simp [P,flipSign,hi,sub_eq_add_neg])
    have hy : (∏ i ∈ U \ A, P i) = (1+X:ℝ[X])^(U.card-A.card) := by
      rw [← card_sdiff_of_subset ha,← prod_const]
      exact prod_congr rfl (fun i hi => by simp [P,flipSign,(mem_sdiff.mp hi).2])
    rw [hx,hy,mul_comm]
  have right : (∏ i ∈ U, P i) = ∑ D ∈ U.powerset, C (walsh A D)*X^D.card := by
    unfold P
    rw [prod_one_add]
    refine sum_congr rfl fun D _ => ?_
    rw [prod_mul_distrib,prod_const,walsh,map_prod]
  rw [Kraw,← left,right,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul_X_pow]
  rw [eigen,powersetCard_eq_filter,sum_filter]
  exact sum_congr rfl fun D _ => by simp [eq_comm]

lemma eigenFlip (_ha : A ⊆ U) (s : ℕ) :
    (∑ i ∈ U, eigen U s (A ∆ {i})) = (U.card-2*(s:ℝ)) * eigen U s A := by
  have h (D : Block) (hd : D ∈ U.powersetCard s) :
      (∑ i ∈ U, walsh {i} D) = (U.card-2*(s:ℝ)) := by
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hd
    have hi (i : ℕ) : walsh {i} D = 1 - 2 * (if i ∈ D then (1:ℝ) else 0) := by
      rw [walshComm,walsh,prod_singleton]
      by_cases h : i ∈ D <;> norm_num [flipSign,h]
    simp_rw [hi]
    rw [sum_sub_distrib,← mul_sum,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs,he]
    simp
  unfold eigen
  simp_rw [walshMul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun D hd => ?_
  rw [← mul_sum,h D hd,mul_comm]

lemma krawRec (ha : A ⊆ U) (s : ℕ) :
    (U.card - (A.card:ℝ)) * Kraw U.card s (A.card+1) =
    (U.card - 2*(s:ℝ))*Kraw U.card s A.card - A.card*Kraw U.card s (A.card-1) := by
  have h := eigenFlip ha s
  rw [← sum_sdiff ha,eigenKraw ha] at h
  have hin (i) (hi : i ∈ A) : eigen U s (A ∆ {i}) = Kraw U.card s (A.card-1) := by
    have h : A ∆ {i} = A.erase i := by
      ext j
      by_cases hj : j=i <;> simp [mem_symmDiff,hj,hi]
    rw [h,eigenKraw ((erase_subset i A).trans ha),card_erase_of_mem hi]
  have hout (i) (hi : i ∈ U \ A) :
      eigen U s (A ∆ {i}) = Kraw U.card s (A.card+1) := by
    obtain ⟨hu,hx⟩ := mem_sdiff.mp hi
    have h : A ∆ {i} = insert i A := by
      ext j
      by_cases hj : j=i <;> simp [mem_symmDiff,hj,hx]
    rw [h,eigenKraw (insert_subset hu ha),card_insert_of_notMem hx]
  rw [sum_congr rfl hout,sum_congr rfl hin,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha)] at h
  exact eq_sub_of_add_eq h

-- The first few eigenvalues are nonnegative. A one-sided ratio bound
-- in the three-term recurrence keeps us to the left of the first zero.
lemma krawPos (r : ℝ) (hr : 1 ≤ r) (ha : a ≤ n)
    (h : (n:ℝ)+(r^2-1)*a ≤ r*(n-2*(s:ℝ))) :
    0 ≤ Kraw n s a ∧ Kraw n s (a-1) ≤ r*Kraw n s a := by
  have hp : 0 < r := by linarith
  have hr2 : 0 ≤ r^2-1 := by nlinarith
  induction a with
  | zero =>
    have he : Kraw n s 0 = (n.choose s:ℝ) := by
      simpa using (eigenKraw (empty_subset (range n)) s).symm.trans (eigenZero _ _)
    rw [Nat.zero_sub,he]
    exact ⟨by positivity,le_mul_of_one_le_left (by positivity) hr⟩
  | succ a ih =>
    have h1 : (n:ℝ)+(r^2-1)*a ≤ r*(n-2*(s:ℝ)) := by
      refine le_trans ?_ h
      gcongr
      omega
    obtain ⟨hx,hy⟩ := ih (by omega) h1
    have he : (n - (a:ℝ))*Kraw n s (a+1) =
        (n - 2*(s:ℝ))*Kraw n s a - a*Kraw n s (a-1) := by
      simpa using krawRec (range_mono (by omega : a ≤ n)) s
    have hn : (0:ℝ) < n-(a:ℝ) := sub_pos.mpr (by exact_mod_cast ha)
    have hb : Kraw n s a ≤ r*Kraw n s (a+1) := by
      apply le_of_mul_le_mul_left _ hn
      rw [mul_left_comm,he]
      linarith only [mul_le_mul_of_nonneg_right h1 hx,
        mul_le_mul_of_nonneg_left hy (show 0 ≤ r*(a:ℝ) by positivity)]
    rw [Nat.add_sub_cancel]
    exact ⟨nonneg_of_mul_nonneg_right (hx.trans hb) hp,hb⟩

lemma coeffShift {P : ℝ[X]} {z R : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ R)
    (h : ∀ i, |P.coeff i| *z^i ≤ R) (b s : ℕ) :
    |(X^b*P).coeff s| * z^s ≤ z^b * R := by
  rw [coeff_X_pow_mul']
  split
  · rename_i hb
    calc
      _ = z^b * (|P.coeff (s-b)| *z^(s-b)) := by
        conv_lhs => rhs; rw [← Nat.add_sub_of_le hb,pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h _) (by positivity)
  simpa using mul_nonneg (pow_nonneg hz b) hr

lemma coeffPlus {z : ℝ} (hz : 0 ≤ z) (b s : ℕ) :
    |((1+X:ℝ[X])^b).coeff s| *z^s ≤ (1+z)^b := by
  induction b generalizing s with
  | zero =>
    rw [pow_zero,pow_zero,coeff_one]
    split <;> simp_all
  | succ b ih =>
    have hi := coeffShift hz (by positivity) ih 1 s
    rw [pow_one,pow_one] at hi
    rw [pow_succ',add_mul,one_mul,coeff_add,pow_succ',add_mul,one_mul]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hz s)).trans ?_
    rw [add_mul]
    exact add_le_add (ih s) hi

lemma coeffMinus {z : ℝ} (hz : 0 ≤ z) (a b s : ℕ) :
    |((1-X^2:ℝ[X])^a*(1+X)^b).coeff s| *z^s ≤ (1+z^2)^a*(1+z)^b := by
  induction a generalizing s with
  | zero => simpa using coeffPlus hz b s
  | succ a ih =>
    have hi := coeffShift hz (by positivity) ih 2 s
    rw [pow_succ',mul_assoc,sub_mul,one_mul,coeff_sub,pow_succ' (1+z^2),mul_assoc,add_mul,one_mul]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg hz s)).trans ?_
    rw [add_mul]
    exact add_le_add (ih s) hi

-- At z = s/(n-s) the central term of the tilted binomial sum is maximal.
lemma binPeak {z : ℝ} (hz : 0 < z) (hs : s ≤ n)
    (he : ((n:ℝ)-s)*z=s) : (1+z)^n ≤ (n+1:ℝ)*(z^s*n.choose s) := by
  let f (i : ℕ) := z^i * (n.choose i:ℝ)
  have step (i : ℕ) (hi : i < n) :
      f (i+1)*((i:ℝ)+1) = f i * (((n:ℝ)-i)*z) := by
    have hb := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq n i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi.le,Nat.cast_add,Nat.cast_one] at hb
    unfold f
    rw [pow_succ]
    linear_combination z^i*z * hb
  have maxTerm (i : ℕ) (hi : i ∈ range (n+1)) : f i ≤ f s := by
    have ht : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rcases le_total i s with h|h
    · clear hi ht
      induction h using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i h ih =>
        refine le_trans ?_ ih
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
        rw [step i (by omega)]
        apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
        have hr : (i:ℝ)+1 ≤ s := by exact_mod_cast h
        nlinarith
    clear hi
    induction i,h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      refine le_trans ?_ (ih (by omega))
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (i:ℝ)+1)
      rw [step i (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by unfold f; positivity)
      have hr : (s:ℝ) ≤ i := by exact_mod_cast h
      nlinarith
  have h := sum_le_sum maxTerm
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [add_comm,add_pow]
  simpa only [one_pow,mul_one,f] using h

lemma boundKraw {z L : ℝ} (hz : 0 < z) (hs : s ≤ n) (he : ((n:ℝ)-s)*z=s)
    (ha : 2*a ≤ n) (hL : 0 ≤ L) (hb : 1+z^2 ≤ L*(1+z)^2) :
    |Kraw n s a| ≤ L^a*(n+1:ℝ)*n.choose s := by
  have hP : (1-X:ℝ[X])^a * (1+X)^(n-a) =
      (1-X^2)^a * (1+X)^(n-2*a) := by
    rw [show n-a = a+(n-2*a) by omega,pow_add,← mul_assoc,← mul_pow]
    congr 2
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hz s)
  unfold Kraw
  rw [hP]
  calc
    _ ≤ (1+z^2)^a*(1+z)^(n-2*a) := coeffMinus hz.le _ _ _
    _ ≤ (L*(1+z)^2)^a*(1+z)^(n-2*a) := by gcongr
    _ = L^a*(1+z)^n := by
      rw [mul_pow,← pow_mul,mul_assoc,← pow_add,Nat.add_sub_of_le ha]
    _ ≤ L^a*((n+1:ℝ)*(z^s*n.choose s)) :=
      mul_le_mul_of_nonneg_left (binPeak hz hs he) (pow_nonneg hL _)
    _ = _ := by ring

noncomputable def err (n : ℕ) : ℝ := 0.982^n*((n:ℝ)+1)

lemma krawLow (hn : 0 < n) (hl : n ≤ 10*s) (hu : 10*s ≤ 3*n) (ha : 2*a ≤ n) :
    -(err n * (n.choose s:ℝ)) ≤ Kraw n s a := by
  have hs : s < n := by omega
  have hz0 : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn0 : (0:ℝ) < n - (s:ℝ) := sub_pos.mpr (by exact_mod_cast hs)
  let z := (s:ℝ)/(n-(s:ℝ))
  have hz : 0 < z := by unfold z; positivity
  have he : (n-(s:ℝ))*z=s := mul_div_cancel₀ _ hn0.ne'
  have hz1 : z ≤ 1 := by
    unfold z
    rw [div_le_iff₀ hn0]
    have h : 2*(s:ℝ) ≤ n := by exact_mod_cast (by omega : 2*s ≤ n)
    linarith
  have nonpos : -(err n * (n.choose s:ℝ)) ≤ 0 := by unfold err; apply neg_nonpos.mpr; positivity
  have pos (r : ℝ) (hr : 1 ≤ r) (h : (n:ℝ)+(r^2-1)*a ≤ r*(n-2*(s:ℝ))) :
      -(err n * (n.choose s:ℝ)) ≤ Kraw n s a :=
    nonpos.trans (krawPos r hr (by omega) h).1
  have mid (m : ℕ) (L : ℝ) (hL : 0 ≤ L) (hm : n ≤ m*a)
      (h : 1+z^2 ≤ L*(1+z)^2) (hx : L ≤ 0.982^m) :
      -(err n * (n.choose s:ℝ)) ≤ Kraw n s a := by
    apply (abs_le.mp _).1
    refine (boundKraw hz hs.le he ha hL h).trans ?_
    have hh : L^a ≤ (0.982:ℝ)^n := by
      refine (pow_le_pow_left₀ hL hx a).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    unfold err
    gcongr
  by_cases h5 : 5*s ≤ n
  · by_cases h10 : 10*a ≤ n
    · apply pos 3 (by norm_num)
      have h : 5*(s:ℝ) ≤ n := by exact_mod_cast h5
      have h' : 10*(a:ℝ) ≤ n := by exact_mod_cast h10
      linarith
    have h : 1/9 ≤ z := by
      unfold z
      rw [le_div_iff₀ hn0]
      have hr : (n:ℝ) ≤ 10*s := by exact_mod_cast hl
      linarith
    apply mid 10 0.82 (by norm_num) (by omega) _ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 9-z)]
  by_cases h4 : 4*s ≤ n
  · by_cases h16 : 16*a ≤ n
    · apply pos 4 (by norm_num)
      have h : 4*(s:ℝ) ≤ n := by exact_mod_cast h4
      have h' : 16*(a:ℝ) ≤ n := by exact_mod_cast h16
      linarith
    have h : 1/4 ≤ z := by
      unfold z
      rw [le_div_iff₀ hn0]
      have hr : (n:ℝ) ≤ 5*s := by exact_mod_cast (by omega : n ≤ 5*s)
      linarith
    apply mid 16 0.68 (by norm_num) (by omega) _ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 4-z)]
  by_cases h25 : 25*a ≤ n
  · apply pos 5 (by norm_num)
    have h : 10*(s:ℝ) ≤ 3*n := by exact_mod_cast hu
    have h' : 25*(a:ℝ) ≤ n := by exact_mod_cast h25
    linarith
  have h : 1/3 ≤ z := by
    unfold z
    rw [le_div_iff₀ hn0]
    have hr : (n:ℝ) ≤ 4*s := by exact_mod_cast (by omega : n ≤ 4*s)
    linarith
  apply mid 25 0.625 (by norm_num) (by omega) _ (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 3-z)]

lemma eigenLow (hn : 0 < U.card) (hl : U.card ≤ 10*s) (hu : 10*s ≤ 3*U.card)
    (hs : Even s) (ha : A ⊆ U) :
    -(err U.card * (U.card.choose s:ℝ)) ≤ eigen U s A := by
  by_cases h : 2*A.card ≤ U.card
  · rw [eigenKraw ha]
    exact krawLow hn hl hu h
  rw [← eigenCompl hs ha,eigenKraw sdiff_subset]
  apply krawLow hn hl hu
  rw [card_sdiff_of_subset ha]
  omega

variable {F : Finset Block}

def pairsAt (F : Finset Block) (D : Block) : Finset Block :=
  F.filter (fun A => A ∆ D ∈ F)

noncomputable def energy (F : Finset Block) (S : Block) : ℝ :=
  (∑ A ∈ F, walsh A S)^2

lemma correlation (hf : ∀ A ∈ F, A ⊆ U) (hd : D ⊆ U) :
    ∑ S ∈ U.powerset, walsh D S * energy F S =
      2^U.card * ((pairsAt F D).card : ℝ) := by
  have step (S : Block) : walsh D S * energy F S =
      ∑ A ∈ F, ∑ B ∈ F, walsh (A ∆ D) S * walsh B S := by
    simp_rw [walshMul,← mul_sum]
    rw [← sum_mul,← sum_mul,energy,sq]
    ring
  simp_rw [step]
  rw [sum_comm]
  unfold pairsAt
  rw [← sum_boole,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  rw [sum_comm]
  have h (B) (hb : B ∈ F) := orthogonal (xorSub (hf A ha) hd) (hf B hb)
  rw [sum_congr rfl h,sum_ite_eq]
  split <;> simp

lemma parsevalCube (hf : ∀ A ∈ F, A ⊆ U) :
    ∑ S ∈ U.powerset, energy F S = 2^U.card * (F.card:ℝ) := by
  simpa [walsh,flipSign,pairsAt,Finset.symmDiff_def] using correlation hf (empty_subset U)

lemma eigenEnergy (hf : ∀ A ∈ F, A ⊆ U) :
    ∑ S ∈ U.powerset, eigen U s S * energy F S =
      2^U.card * ∑ D ∈ U.powersetCard s, ((pairsAt F D).card:ℝ) := by
  simp_rw [eigen,sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun D hd => ?_
  simp_rw [walshComm _ D]
  exact correlation hf (mem_powersetCard.mp hd).1

lemma pairLower (hf : ∀ A ∈ F, A ⊆ U)
    (hn : 0 < U.card) (hl : U.card ≤ 10*s) (hu : 10*s ≤ 3*U.card) (hs : Even s) :
    U.card.choose s * (F.card:ℝ)^2 ≤
      2^U.card * (∑ D ∈ U.powersetCard s, ((pairsAt F D).card:ℝ)) +
      err U.card * (U.card.choose s:ℝ) * (2^U.card * (F.card:ℝ)) := by
  have h (S : Block) (hS : S ∈ U.powerset) :
      (if S = ∅ then U.card.choose s * (F.card:ℝ)^2 else 0) ≤
        eigen U s S * energy F S + err U.card * (U.card.choose s:ℝ) * energy F S := by
    have hp : 0 ≤ energy F S := by unfold energy; positivity
    by_cases e : S = ∅
    · subst S
      rw [ite_eq_left rfl,eigenZero]
      have he : energy F ∅ = (F.card:ℝ)^2 := by simp [energy,walsh]
      rw [he]
      exact le_add_of_nonneg_right (by unfold err; positivity)
    rw [ite_eq_right e,← add_mul]
    exact mul_nonneg (neg_le_iff_add_nonneg.mp (eigenLow hn hl hu hs (mem_powerset.mp hS))) hp
  have hh := sum_le_sum h
  rw [sum_ite_eq',ite_eq_left (mem_powerset.mpr (empty_subset _)),sum_add_distrib,
    eigenEnergy hf,← mul_sum,parsevalCube hf] at hh
  exact hh

-- Indicator vectors of the (k-1)-subsets have diagonal Gram matrix
-- over the prime field unless there is an intersection of size k-1.
lemma layerRank {V : Block} {k : ℕ} (hk : IsPrimePow k) (K : Finset Block)
    (hK : ∀ A ∈ K, A ⊆ V ∧ A.card=2*k-1)
    (ha : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ k-1) :
    K.card ≤ Nat.choose V.card (k-1) := by
  classical
  obtain ⟨p,a,hp,_,he⟩ := (isPrimePow_nat_iff k).mp hk
  let : Fact p.Prime := ⟨hp⟩
  have hpos := hk.pos
  let J := V.powersetCard (k-1)
  let members (A : ↥K) := A.val.powersetCard (k-1)
  let v (A : ↥K) (T : ↥J) : ZMod p := if T.val ∈ members A then 1 else 0
  have hg (i j : ↥K) : (∑ x, v i x * v j x) = if i = j then 1 else 0 := by
    obtain ⟨si,ci⟩ := hK i i.property
    obtain ⟨_,cj⟩ := hK j j.property
    have hs : members i ⊆ J := powersetCard_mono si
    unfold v
    rw [incGram J _ _ hs]
    unfold members
    rw [← powersetCard_inter,card_powersetCard]
    have h := lucasStep (p:=p) a ((i.val ∩ j.val).card + 1) (Nat.succ_pos _)
    rw [he,Nat.add_sub_cancel] at h
    rw [h]
    by_cases hij : i = j
    · subst j
      rw [inter_self,ci,show 2*k-1+1=2*k by omega]
      simp
    have hne : i.val ≠ j.val := fun e => hij (Subtype.ext e)
    have hl : (i.val ∩ j.val).card + 1 < 2*k := by
      by_contra! h
      have e : i.val ∩ j.val = i.val := eq_of_subset_of_card_le inter_subset_left (by omega)
      have f : i.val ∩ j.val = j.val := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (e.symm.trans f)
    have hn : ¬ k ∣ (i.val ∩ j.val).card + 1 := by
      intro hm
      have hh := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero _) hm hl
      exact ha i i.property j j.property hne (by omega)
    simp [hn,hij]
  have bound : Fintype.card ↥K ≤ Fintype.card ↥J := by
    apply gramCard v
    intro c h j
    have w := h j
    simpa only [hg,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using w
  simpa only [J,Fintype.card_coe,card_powersetCard] using bound

lemma shift_count (hf : ∀ X ∈ F, X ⊆ U) (ha : A ⊆ U) :
    (U.powerset.filter (fun X => X ∆ A ∈ F)).card = F.card := by
  refine card_bij (fun X _ => X ∆ A) (fun X hx => (mem_filter.mp hx).2) ?_ ?_
  · intro X _ Y _ h
    simpa only [symmDiff_symmDiff_cancel_right] using congrArg (fun Z => Z ∆ A) h
  intro X hx
  have he : X ∆ A ∆ A = X := symmDiff_symmDiff_cancel_right _ _
  exact ⟨X ∆ A,mem_filter.mpr ⟨mem_powerset.mpr (xorSub (hf X hx) ha),he.symm ▸ hx⟩,he⟩

lemma layerCount {V : Block} {l t : ℕ} (hf : ∀ X ∈ F, X ⊆ U) (hv : V ⊆ U)
    (ht : ∀ X, ((V.powersetCard l).filter (fun A => X ∆ A ∈ F)).card ≤ t) :
    V.card.choose l * F.card ≤ 2^U.card * t := by
  have hs (A) (ha : A ∈ V.powersetCard l) :
      (∑ X ∈ U.powerset, if X ∆ A ∈ F then 1 else 0) = F.card := by
    rw [sum_boole,shift_count hf ((mem_powersetCard.mp ha).1.trans hv)]
    simp
  have h := sum_le_sum (s:=U.powerset) (fun X _ => show
      (∑ A ∈ V.powersetCard l, if X ∆ A ∈ F then 1 else 0) ≤ t by
        simpa only [sum_boole,Nat.cast_id] using ht X)
  rw [sum_comm,sum_congr rfl hs,sum_const,sum_const,card_powersetCard,card_powerset,
    smul_eq_mul,smul_eq_mul] at h
  exact h

lemma pair_upper (hf : avoid (4*k) F) (hp : IsPrimePow p) (hl : p ≤ k)
    (hd : D ∈ (range (4*k)).powersetCard (2*(k-p))) :
    Nat.choose (4*p) (2*p-1) * (pairsAt F D).card ≤ 2^(4*k) * Nat.choose (4*p) (p-1) := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hd
  have hh : 4*p ≤ (range (4*k) \ D).card := by
    rw [card_sdiff_of_subset hs,card_range,he]
    omega
  obtain ⟨V,hv,hn⟩ := exists_subset_card_eq hh
  have hsub (X) (hx : X ∈ pairsAt F D) : X ⊆ range (4*k) :=
    (hf.1 X (mem_filter.mp hx).1).1
  have cap (X : Block) :
      ((V.powersetCard (2*p-1)).filter (fun A => X ∆ A ∈ pairsAt F D)).card ≤
        V.card.choose (p-1) := by
    refine layerRank hp _ (fun A h => mem_powersetCard.mp (mem_filter.mp h).1) ?_
    intro A ha B hb _ h
    obtain ⟨ha,h1⟩ := mem_filter.mp ha
    obtain ⟨hb,h2⟩ := mem_filter.mp hb
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
    have hdis : Disjoint (A ∆ B) D := by
      exact disjoint_left.mpr fun i hi => (mem_sdiff.mp (hv (xorSub sa sb hi))).2
    have hac : (A ∆ B).card = 2*p := by
      have := xorCard A B
      have := hp.pos
      omega
    have hab : ((X ∆ A) ∆ ((X ∆ B) ∆ D)).card = 2*k := by
      rw [← symmDiff_assoc,symmDiff_assoc X A,symmDiff_left_comm A X B,
        symmDiff_symmDiff_cancel_left,Finset.symmDiff_eq_union hdis,
        card_union_of_disjoint hdis,hac,he]
      omega
    have hA := (mem_filter.mp h1).1
    have hB := (mem_filter.mp h2).2
    have cA := (hf.1 _ hA).2
    have cB := (hf.1 _ hB).2
    have hneq : X ∆ A ≠ X ∆ B ∆ D := by
      intro h
      rw [h,symmDiff_self] at hab
      have hp' := hp.pos
      simp at hab
      omega
    exact hf.2 _ hA _ hB hneq (by have := xorCard (X ∆ A) (X ∆ B ∆ D); omega)
  simpa only [hn,card_range] using layerCount hsub (hv.trans sdiff_subset) cap

lemma rankCoef (hp : 0 < p) :
    (27:ℝ)^p * ((4*p).choose (p-1) : ℝ) ≤ 16^p * 16^p := by
  have h := single_le_sum (s:=range (4*p+1))
    (f:=fun i => (1:ℝ)^i * 3^(4*p-i) * (Nat.choose (4*p) i : ℝ))
    (fun _ _ => by positivity) (show p-1 ∈ range (4*p+1) from mem_range.mpr (by omega))
  rw [← add_pow,one_pow,one_mul,show 4*p-(p-1)=3*p+1 by omega,
    pow_succ,pow_mul,pow_mul] at h
  rw [← mul_pow]
  norm_num at h ⊢
  linarith [show 0 ≤ (27:ℝ)^p*((4*p).choose (p-1):ℝ) by positivity]

lemma middleCoef (hp : 16 ≤ p) :
    (16:ℝ)^p ≤ (4*p:ℝ) * ((4*p).choose (2*p-1) : ℝ) := by
  have h := Nat.four_pow_lt_mul_centralBinom (2*p) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(2*p)=4*p by ring,pow_mul] at h
  have he := Nat.choose_succ_right_eq (4*p) (2*p-1)
  rw [show 2*p-1+1=2*p by omega,show 4*p-(2*p-1)=2*p+1 by omega] at he
  have hn : 16^p ≤ 4*p*(4*p).choose (2*p-1) := by
    calc
      _ ≤ (4*p).choose (2*p)*(2*p) := by rw [mul_comm]; exact h.le
      _ = (4*p).choose (2*p-1)*(2*p+1) := he
      _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast hn

lemma factorDecay (hp : 16 ≤ p) : (8*p:ℝ)*(2/3)^p ≤ 1 := by
  induction p,hp using Nat.le_induction with
  | base => norm_num
  | succ p hp ih =>
    have hh : ((p:ℝ)+1)*(2/3) ≤ p := by
      have : (16:ℝ) ≤ p := by exact_mod_cast hp
      linarith
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (2/3)^p by positivity)]

lemma layerScale (hp : 16 ≤ p) (hl : 4*k ≤ 10*p) :
    2*((4*p).choose (p-1):ℝ) ≤ ((0.995:ℝ)^(4*k))^2 * (4*p).choose (2*p-1) := by
  have hz : (16:ℝ)^p ≤ (2/3)^p * (27^p * ((0.995:ℝ)^(4*k))^2) := by
    have h : (16:ℝ) ≤ (2/3) * (27 * 0.995^20) := by norm_num
    have h' := pow_le_pow_left₀ (by norm_num) h p
    rw [mul_pow,mul_pow,← pow_mul] at h'
    refine h'.trans ?_
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)) (by positivity)
  have hz' : (8*p:ℝ)*16^p ≤ 27^p*((0.995:ℝ)^(4*k))^2 := by
    refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (8*p:ℝ))).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (factorDecay hp)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 27^p)
  calc
    _ = 2 * ((27:ℝ)^p * ((4*p).choose (p-1) : ℝ)) := by ring
    _ ≤ 2 * (16^p*16^p) := mul_le_mul_of_nonneg_left (rankCoef (p:=p) (by omega)) (by norm_num)
    _ ≤ 2 * (16^p * ((4*p:ℝ) * ((4*p).choose (2*p-1) : ℝ))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (middleCoef hp)
        (by positivity)) (by norm_num)
    _ = 8*p*16^p * ((4*p).choose (2*p-1) : ℝ) := by ring
    _ ≤ _ := by rw [← mul_assoc (27^p)]; exact mul_le_mul_of_nonneg_right hz' (by positivity)

lemma errorSmall (hn : 560 ≤ n) : 2*err n ≤ (0.995:ℝ)^n := by
  unfold err
  induction n,hn using Nat.le_induction with
  | base =>
    have hb : (0.982:ℝ)^20 ≤ 0.77 * 0.995^20 := by norm_num
    have hp := pow_le_pow_left₀ (by positivity) hb 28
    rw [mul_pow,← pow_mul,← pow_mul] at hp
    have hx : 2 * ((0.77:ℝ)^28 * (560+1)) ≤ 1 := by norm_num
    push_cast
    calc
      _ ≤ 2 * ((0.77^28 * (0.995:ℝ)^(20*28)) * (560+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by norm_num)) (by norm_num)
      _ = (2*(0.77^28*(560+1))) * (0.995:ℝ)^560 := by
        rw [show 20*28=(560:ℕ) by decide,mul_right_comm (0.77^28:ℝ),← mul_assoc]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hx
  | succ n hn ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have h : (560:ℝ) ≤ n := by exact_mod_cast hn
    have e : 0.982*((n:ℝ)+1+1) ≤ ((n:ℝ)+1)*0.995 := by linarith
    linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (0.982:ℝ)^n by positivity),
      mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 0.995 by norm_num)]

lemma centralBound (m : ℕ) :
    (3*m+1:ℝ) * (m.centralBinom:ℝ)^2 ≤ 16^m := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have he := congrArg (Nat.cast (R:=ℝ)) (Nat.succ_mul_centralBinom_succ m)
    push_cast at he ⊢
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (m+1:ℝ)^2 by positivity)
    have h : (3*((m:ℝ)+1)+1)*(2*(2*m+1))^2 ≤
        ((m:ℝ)+1)^2*16*(3*m+1) := by
      linarith [Nat.cast_nonneg (α:=ℝ) m]
    calc
      _ = (3*((m:ℝ)+1)+1)*(((m:ℝ)+1)*((m+1).centralBinom:ℝ))^2 := by ring
      _ = (3*((m:ℝ)+1)+1)*(2*(2*m+1))^2*(m.centralBinom:ℝ)^2 := by rw [he]; ring
      _ ≤ (((m:ℝ)+1)^2*16*(3*m+1))*(m.centralBinom:ℝ)^2 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by
        rw [mul_assoc (((m:ℝ)+1)^2*16),pow_succ' 16]
        rw [← mul_assoc (((m:ℝ)+1)^2) 16]
        exact mul_le_mul_of_nonneg_left ih (by positivity)

lemma smallFactor (hk : k ≤ 140) :
    1 ≤ (6*k+1:ℝ)*((0.995:ℝ)^8)^k := by
  by_cases h : k ≤ 25
  · clear hk
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hh : (k:ℝ) ≤ 24 := by exact_mod_cast (by omega : k ≤ 24)
      have step : (6*k+1:ℝ) ≤ (6*((k:ℝ)+1)+1)*0.995^8 := by linarith
      rw [Nat.cast_succ,pow_succ',← mul_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_right step (by positivity))
  induction hk using Nat.decreasingInduction with
  | self =>
    have h1 : (0.96:ℝ) ≤ 0.995^8 := by norm_num
    have h2 : (1:ℝ) ≤ (6*140+1)*0.96^140 := by norm_num
    push_cast
    exact h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 140) (by norm_num))
  | of_succ k _ ih =>
    have hh : (25:ℝ) ≤ k := by exact_mod_cast (by omega : 25 ≤ k)
    have step : (6*((k:ℝ)+1)+1)*0.995^8 ≤ (6*k+1:ℝ) := by linarith
    have hi := ih (by omega)
    rw [Nat.cast_succ,pow_succ' ((0.995:ℝ)^8),← mul_assoc] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right step (by positivity))

lemma middleSmall (hk : k ≤ 140) : ((2*k).centralBinom:ℝ) ≤ 1.99^(4*k) := by
  have h := centralBound (2*k)
  rw [Nat.cast_mul,Nat.cast_ofNat,show (3:ℝ)*(2*k)=6*k by ring] at h
  have hh := mul_le_mul_of_nonneg_right (smallFactor hk) (by positivity : (0:ℝ) ≤ 16^(2*k))
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 6*k+1 by positivity)
  refine h.trans ?_
  rw [one_mul] at hh
  refine hh.trans_eq ?_
  rw [show (1.99:ℝ)=0.995*2 by norm_num,← pow_mul,← pow_mul,mul_pow,← mul_assoc,
    show 4*k*2=8*k by ring,show (16:ℝ)=2^4 by norm_num,← pow_mul,
    show 4*(2*k)=8*k by ring]

lemma avoidSmall (hf : avoid (4*k) F) (hk : k ≤ 140) :
    (F.card:ℝ) ≤ 1.99^(4*k) := by
  have hs : F ⊆ (range (4*k)).powersetCard (2*k) := by
    intro A ha
    exact mem_powersetCard.mpr (by simpa only [show 4*k/2=2*k by omega] using hf.1 A ha)
  have h := card_le_card hs
  rw [card_powersetCard,card_range,show 4*k=2*(2*k) by ring,← Nat.centralBinom_eq_two_mul_choose] at h
  exact (show (F.card:ℝ) ≤ (2*k).centralBinom by exact_mod_cast h).trans (middleSmall hk)

lemma pairScaled (hf : avoid (4*k) F) (hp : IsPrimePow p) (h0 : 16 ≤ p)
    (hl : 4*k ≤ 10*p) (hu : p ≤ k) (hd : D ∈ (range (4*k)).powersetCard (2*(k-p))) :
    2*((pairsAt F D).card:ℝ) ≤ ((0.995:ℝ)^(4*k))^2 * 2^(4*k) := by
  have h : ((4*p).choose (2*p-1):ℝ) * (pairsAt F D).card ≤
      2^(4*k) * ((4*p).choose (p-1) : ℝ) := by exact_mod_cast pair_upper hf hp hu hd
  have hx : (0:ℝ) < (4*p).choose (2*p-1) := by exact_mod_cast Nat.choose_pos (by omega)
  apply le_of_mul_le_mul_left _ hx
  linarith only [h,mul_le_mul_of_nonneg_right (layerScale h0 hl)
    (show (0:ℝ) ≤ 2^(4*k) by positivity)]

lemma densityBound {c b x e f u : ℝ} (hc : 0 < c) (hb : 0 < b) (hx : 0 < x)
    (hl : c*f^2 ≤ b*u+e*c*(b*f)) (hu : 2*u ≤ c*(x^2*b)) (he : 2*e ≤ x) :
    f ≤ x*b := by
  by_contra! h
  have hf : 0 < f := (mul_pos hx hb).trans h
  have h1 : c*(x*b)^2 < c*f^2 := by gcongr
  have h2 : c*(x*b)*f < c*f*f := by gcongr
  linarith only [hl,mul_le_mul_of_nonneg_left hu hb.le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ c*(b*f) by positivity),h1,h2]

lemma avoidLarge (hf : avoid (4*k) F) (hk : 140 ≤ k) :
    (F.card:ℝ) ≤ 1.99^(4*k) := by
  obtain ⟨p,hp,hp1,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (2*k/5) (by omega)
  let s := 2*(k-p)
  let U := range (4*k)
  have hc : U.card = 4*k := card_range _
  have hs : Even s := even_two_mul _
  have h1 : U.card ≤ 10*s := by unfold s; omega
  have h2 : 10*s ≤ 3*U.card := by unfold s; omega
  have hs0 : s ≤ 4*k := by omega
  have hv : (0:ℝ) < (4*k).choose s := by exact_mod_cast Nat.choose_pos hs0
  have lower := pairLower (F:=F) (U:=U) (fun A ha => (hf.1 A ha).1)
    (by omega) h1 h2 hs
  rw [hc] at lower
  have upper := sum_le_sum (s:=U.powersetCard s) (fun D hD =>
    pairScaled hf hp.isPrimePow (by omega) (by omega) (by omega) hD)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_powersetCard,hc] at upper
  rw [show (1.99:ℝ)=0.995*2 by norm_num,mul_pow]
  exact densityBound hv (by positivity) (by positivity) lower upper (errorSmall (by omega))

theorem prove_claim_5 : Audit.A2546.claim_5 := by
  intro n _ hn F hf
  obtain ⟨k,rfl⟩ := hn
  rcases le_total k 140 with hk|hk
  · exact avoidSmall hf hk
  exact avoidLarge hf hk

end Sub.S8484
