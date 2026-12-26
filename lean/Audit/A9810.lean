import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9810

open Finset
open scoped symmDiff

def initialN (n : ℕ) : Finset ℕ := Icc 1 n

def layer (U : Finset ℕ) (r : ℕ) := powersetCard r U

def uniformFam (n r : ℕ) (F : Finset (Finset ℕ)) : Prop := F ⊆ layer (initialN n) r

theorem in_initial {n x : ℕ} : x ∈ initialN n ↔ 1 ≤ x ∧ x ≤ n := mem_Icc

theorem initial_card (n : ℕ) : (initialN n).card = n := by simp [initialN,Nat.card_Icc]

theorem initial_mono {m n : ℕ} (h : m ≤ n) : initialN m ⊆ initialN n :=
  fun _ hu => in_initial.mpr ⟨(in_initial.mp hu).1,(in_initial.mp hu).2.trans h⟩

theorem in_layer {U A : Finset ℕ} {r : ℕ} :
    A ∈ layer U r ↔ A ⊆ U ∧ A.card = r := mem_powersetCard

open scoped Classical

def beforeX (A B : Finset ℕ) : Prop :=
  ∃ x ∈ A, x ∉ B ∧ ∀ i < x, (i ∈ A ↔ i ∈ B)

def traceX (U : Finset ℕ) (k : ℕ) (T P : Finset ℕ) : Finset (Finset ℕ) :=
  (U.powersetCard k).filter fun A => A ∩ T = P

theorem traceX_mem {U T P X : Finset ℕ} {k : ℕ} :
    X ∈ traceX U k T P ↔ (X ⊆ U ∧ X.card = k) ∧ X ∩ T = P := by
  rw [traceX, mem_filter, mem_powersetCard]

theorem traceX_card {U T P : Finset ℕ} {k : ℕ}
    (ht : T ⊆ U) (hp : P ⊆ T) (hk : P.card ≤ k) :
    (traceX U k T P).card = (U.card-T.card).choose (k-P.card) := by
  have he : (traceX U k T P) = ((U \ T).powersetCard (k-P.card)).image (fun X => X ∪ P) := by
    ext A
    simp only [traceX_mem,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨⟨ha,he⟩,rfl⟩
      exact ⟨A \ T, ⟨sdiff_subset_sdiff ha (Subset.refl _),
        by have := card_sdiff_add_card_inter A T; omega⟩,by ext; simp⟩
    · rintro ⟨X,⟨hx,hc⟩,rfl⟩
      have hd : Disjoint X T := disjoint_sdiff_self_left.mono_left hx
      refine ⟨⟨union_subset (hx.trans sdiff_subset) (hp.trans ht),?_⟩,?_⟩
      · rw [card_union_of_disjoint (hd.mono_right hp)]; omega
      · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,
          inter_eq_left.mpr hp]
  rw [he,card_image_of_injOn,card_powersetCard,card_sdiff_of_subset ht]
  intro X hx Y hy he
  have h (Z : Finset ℕ) (hz : Z ∈ (U \ T).powersetCard (k-P.card)) :
      (Z ∪ P) \ T = Z := by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hp,union_empty,
      sdiff_eq_self_of_disjoint (disjoint_sdiff_self_left.mono_left (mem_powersetCard.mp hz).1)]
  exact (h X hx).symm.trans ((congrArg (· \ T) he).trans (h Y hy))

def crossX (F G : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, ¬Disjoint A B

def lexFam (n k : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  uniformFam n k F ∧ ∀ A ∈ F, ∀ B ∈ layer (initialN n) k, beforeX B A → B ∈ F

def coreX (n a j : ℕ) := (layer (initialN n) a).filter (initialN j ⊆ ·)

def hitX (n b j : ℕ) := (layer (initialN n) b).filter (fun B => ¬Disjoint B (initialN j))

theorem core_memX {n a j : ℕ} {A : Finset ℕ} :
    A ∈ coreX n a j ↔ A ∈ layer (initialN n) a ∧ initialN j ⊆ A := mem_filter

theorem hit_memX {n b j : ℕ} {B : Finset ℕ} :
    B ∈ hitX n b j ↔ B ∈ layer (initialN n) b ∧ ¬Disjoint B (initialN j) := mem_filter

theorem hit_lexX (n b j : ℕ) : lexFam n b (hitX n b j) := by
  refine ⟨filter_subset _ _,?_⟩
  intro A ha B hb h
  refine hit_memX.mpr ⟨hb,?_⟩
  obtain ⟨i,hia,hij⟩ := not_disjoint_iff.mp (hit_memX.mp ha).2
  obtain ⟨x,hx,_,he⟩ := h
  by_cases hi : i < x
  · exact not_disjoint_iff.mpr ⟨i,(he i hi).mpr hia,hij⟩
  · exact not_disjoint_iff.mpr ⟨x,hx,in_initial.mpr
      ⟨(in_initial.mp ((in_layer.mp hb).1 hx)).1,(le_of_not_gt hi).trans (in_initial.mp hij).2⟩⟩

theorem core_cardX {n a j : ℕ} (hj : j ≤ a) (ha : a ≤ n) :
    (coreX n a j).card = (n-j).choose (a-j) := by
  have e : coreX n a j = traceX (initialN n) a (initialN j) (initialN j) := by
    ext; simp only [core_memX,traceX_mem,in_layer,inter_eq_right]
  rw [e,traceX_card (initial_mono (hj.trans ha)) (Subset.refl _) (by rw [initial_card]; exact hj),
    initial_card,initial_card]

theorem hit_cardX {n : ℕ} (b : ℕ) {j : ℕ} (hj : j ≤ n) :
    (hitX n b j).card + (n-j).choose b = n.choose b := by
  have e : layer (initialN n) b \ hitX n b j = layer (initialN n \ initialN j) b := by
    ext B
    simp only [mem_sdiff,hit_memX,in_layer,subset_sdiff]
    tauto
  have h := card_sdiff_add_card_eq_card (hit_lexX n b j).1
  rw [e,layer,layer,card_powersetCard,card_powersetCard,card_sdiff_of_subset (initial_mono hj),
    initial_card,initial_card,add_comm] at h
  exact h

theorem avoid_extendX {n a b : ℕ} {B S : Finset ℕ}
    (hn : a+b ≤ n) (hb : B ∈ layer (initialN n) b)
    (hs : S ⊆ initialN n) (hd : Disjoint S B) (hc : S.card ≤ a) :
    ∃ A ∈ layer (initialN n) a, S ⊆ A ∧ Disjoint A B := by
  obtain ⟨sb,cb⟩ := in_layer.mp hb
  have hi : S ⊆ initialN n \ B := subset_sdiff.mpr ⟨hs,hd⟩
  obtain ⟨A,hA,ha,ca⟩ := exists_subsuperset_card_eq hi hc
    (by rw [card_sdiff_of_subset sb,initial_card,cb]; omega)
  obtain ⟨s,d⟩ := subset_sdiff.mp ha
  exact ⟨A,in_layer.mpr ⟨s,ca⟩,hA,d⟩

noncomputable def rcX (x : ℝ) (r : ℕ) : ℝ := Ring.choose x r

theorem rcX_nat (m r : ℕ) : rcX m r = m.choose r := Ring.choose_natCast _ _

theorem rcX_step (x : ℝ) (n : ℕ) :
    rcX x (n+1) * (n+1 : ℝ) = rcX x n * (x-n) := by
  have h := Ring.choose_smul_choose x (Nat.le_succ n)
  rw [Nat.choose_succ_self_right,Nat.succ_eq_add_one,Nat.add_sub_cancel_left,Ring.choose_one_right,nsmul_eq_mul,
    mul_comm] at h
  push_cast at h
  exact h

theorem rcX_zero (x : ℝ) : rcX x 0 = 1 := Ring.choose_zero_right _

theorem rcX_cont (k : ℕ) : Continuous (fun x => rcX x k) := by
  induction k with
  | zero => simp only [rcX_zero]; exact continuous_const
  | succ k ih =>
    have he (x : ℝ) : rcX x (k+1) = rcX x k * (x-k) / (k+1:ℝ) :=
      (eq_div_iff (by positivity)).mpr (rcX_step x k)
    simp_rw [he]
    exact (ih.mul (continuous_id.sub continuous_const)).div_const _

theorem rcX_nonneg {k : ℕ} {x : ℝ} (hx : (k:ℝ) ≤ x+1) : 0 ≤ rcX x k := by
  induction k with
  | zero => rw [rcX_zero];norm_num
  | succ k ih =>
    push_cast at hx
    have hp : (0:ℝ) < k+1 := by positivity
    apply nonneg_of_mul_nonneg_left _ hp
    rw [rcX_step]
    exact mul_nonneg (ih (by linarith)) (by linarith)

theorem rcX_pos {k : ℕ} {x : ℝ} (hx : (k:ℝ) < x+1) : 0 < rcX x k := by
  induction k with
  | zero => rw [rcX_zero];norm_num
  | succ k ih =>
    push_cast at hx
    have hp : (0:ℝ) < k+1 := by positivity
    apply pos_of_mul_pos_left _ hp.le
    rw [rcX_step]
    exact mul_pos (ih (by linarith)) (by linarith)

theorem rcX_strict {k : ℕ} {x y : ℝ} (hk : 0 < k) (hx : (k:ℝ) ≤ x+1) (he : x < y) :
    rcX x k < rcX y k := by
  induction k with
  | zero => omega
  | succ k ih =>
    push_cast at hx
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ k+1 by positivity)
    rw [rcX_step,rcX_step]
    have e : rcX x k ≤ rcX y k := by
      by_cases h : 0 < k
      · exact (ih h (by linarith)).le
      · rw [Nat.eq_zero_of_not_pos h,rcX_zero,rcX_zero]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos e (by linarith) (by linarith)
      (rcX_pos (by linarith))

theorem rcX_mono {k : ℕ} {x y : ℝ} (hx : (k:ℝ) ≤ x+1) (he : x ≤ y) :
    rcX x k ≤ rcX y k := by
  by_cases h : 0 < k
  · rcases he.eq_or_lt with e|e
    · rw [e]
    exact (rcX_strict h hx e).le
  rw [Nat.eq_zero_of_not_pos h,rcX_zero,rcX_zero]

theorem rcX_pascal (x : ℝ) (k : ℕ) :
    rcX (x+1) (k+1) = rcX x (k+1)+rcX x k := by
  unfold rcX
  rw [Ring.choose_succ_succ,add_comm]

theorem rcX_convex {x y : ℝ} (k : ℕ) (hx : (k:ℝ) ≤ x) (he : x ≤ y) (hy : y ≤ x+1) :
    rcX y (k+1) - rcX x (k+1) ≤ (y-x)*rcX x k := by
  induction k with
  | zero => simp [rcX]
  | succ k ih =>
    push_cast at hx
    have h := ih (by linarith)
    have hp : 0 ≤ rcX x k := rcX_nonneg (by linarith)
    have e := rcX_step x k
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((k+1:ℕ):ℝ)+1 by positivity)
    rw [sub_mul,rcX_step,rcX_step]
    push_cast
    have hi := mul_le_mul_of_nonneg_right h (show 0 ≤ y-((k:ℝ)+1) by linarith)
    have hu := mul_le_mul_of_nonneg_left (show y-((k:ℝ)+1) ≤ x-k by linarith)
      (mul_nonneg (sub_nonneg.mpr he) hp)
    linarith [congrArg (fun q => (y-x)*q) e]

theorem rcX_repr {k M N : ℕ} (hk : k ≤ N) (hm : 1 ≤ M)
    (hM : M ≤ N.choose k) :
    ∃ x : ℝ, (k:ℝ) ≤ x ∧ x ≤ N ∧ rcX x k = M := by
  have lo : rcX k k ≤ (M:ℝ) := by
    rw [rcX_nat,Nat.choose_self]; exact_mod_cast hm
  have hi : (M:ℝ) ≤ rcX N k := by rw [rcX_nat];exact_mod_cast hM
  obtain ⟨x,hx,hc⟩ := intermediate_value_Icc (show (k:ℝ) ≤ N by exact_mod_cast hk)
    (rcX_cont k).continuousOn (show (M:ℝ) ∈ Set.Icc (rcX k k) (rcX N k) from ⟨lo,hi⟩)
  exact ⟨x,hx.1,hx.2,hc⟩

theorem rcX_cancel {k : ℕ} {x y : ℝ} (hk : 0 < k) (hy : (k:ℝ) ≤ y+1)
    (h : rcX x k ≤ rcX y k) : x ≤ y :=
  le_of_not_gt fun e => (rcX_strict hk hy e).not_ge h

theorem rcX_link_gain {x y z : ℝ} {k : ℕ} (hk : 0 < k) (hx : (k:ℝ)+1 ≤ x)
    (hy : (k:ℝ) ≤ y) (hz : (k:ℝ)+1 ≤ z) (hxy : y ≤ x-1)
    (he : rcX x (k+1) = rcX z (k+1) + rcX y k) :
    rcX x k ≤ rcX z k + rcX y (k-1) := by
  have hpos := rcX_nonneg (k := k) (x := y) (by linarith)
  have hup : z ≤ x := rcX_cancel (Nat.succ_pos _) (by push_cast; linarith) (by linarith)
  have hlow : x-1 ≤ z := by
    apply rcX_cancel (Nat.succ_pos k) (by push_cast;linarith)
    have hm := rcX_mono (k := k) (by linarith : (k:ℝ) ≤ y+1) hxy
    have hc := rcX_pascal (x-1) k
    rw [sub_add_cancel] at hc
    linarith
  have he' := rcX_convex k (show (k:ℝ) ≤ z by linarith) hup (by linarith)
  have h1 := rcX_step x k
  have h2 := rcX_step z k
  have h3 := rcX_step y (k-1)
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one] at h3
  have h4 := mul_le_mul_of_nonneg_right (show y-((k:ℝ)-1) ≤ x-k by linarith)
    (rcX_nonneg (k := k-1) (x := y) (by rw [Nat.cast_sub hk];push_cast;linarith))
  apply le_of_mul_le_mul_right _ (show 0 < x-k by linarith)
  have h5 := congrArg (fun w : ℝ => w*((k:ℝ)+1)) he
  linarith

def haveX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  F.filter fun A => x ∈ A

def omitX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  F.filter fun A => x ∉ A

def linkX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :=
  (haveX F x).image fun A => A.erase x

theorem linkX_iff {α : Type} [DecidableEq α] {F : Finset (Finset α)} {x : α}
    {A : Finset α} : A ∈ linkX F x ↔ x ∉ A ∧ insert x A ∈ F := by
  constructor
  · intro h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hx⟩ := mem_filter.mp hB
    exact ⟨notMem_erase _ _,by rwa [insert_erase hx]⟩
  · rintro ⟨hx,h⟩
    exact mem_image.mpr ⟨insert x A,mem_filter.mpr ⟨h,mem_insert_self _ _⟩,erase_insert hx⟩

theorem linkX_card {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    (linkX F x).card = (haveX F x).card := by
  apply card_image_of_injOn
  intro A ha B hb e
  have h := congrArg (insert x) e
  rwa [insert_erase (mem_filter.mp ha).2,insert_erase (mem_filter.mp hb).2] at h

theorem uniform_partsX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (x : α) :
    Set.Sized k (omitX F x : Set (Finset α)) ∧ Set.Sized (k-1) (linkX F x : Set (Finset α)) := by
  refine ⟨fun _ h => hs (mem_filter.mp h).1,?_⟩
  intro A ha
  obtain ⟨hx,h⟩ := linkX_iff.mp ha
  have := hs h
  rw [card_insert_of_notMem hx] at this
  omega

theorem shadow_splitX {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    (shadow (omitX F x)).card + (shadow (linkX F x)).card ≤ (shadow F).card := by
  let T := shadow (linkX F x)
  have nox (B : Finset α) (hb : B ∈ T) : x ∉ B := by
    obtain ⟨A,ha,hsub⟩ := exists_subset_of_mem_shadow hb
    exact fun hx => (linkX_iff.mp ha).1 (hsub hx)
  have ci : (T.image (insert x)).card = T.card := by
    apply card_image_of_injOn
    intro A ha B hb he
    simpa only [erase_insert (nox A ha),erase_insert (nox B hb)] using
      congrArg (fun S : Finset α => S.erase x) he
  have hd : Disjoint (shadow (omitX F x)) (T.image (insert x)) := by
    apply disjoint_left.mpr
    intro B hb hi
    obtain ⟨A,ha,hsub⟩ := exists_subset_of_mem_shadow hb
    obtain ⟨C,_,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp ha).2 (hsub (mem_insert_self _ _))
  have sub : shadow (omitX F x) ∪ T.image (insert x) ⊆ shadow F := by
    refine union_subset (shadow_mono (filter_subset _ _)) ?_
    intro B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨A,ha,he,hs⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hc
    refine mem_shadow_iff_exists_mem_card_add_one.mpr ⟨insert x A,(linkX_iff.mp ha).2,
      insert_subset_insert x he,?_⟩
    rw [card_insert_of_notMem (nox C hc),card_insert_of_notMem (linkX_iff.mp ha).1,hs]
  have h := card_le_card sub
  rw [card_union_of_disjoint hd,ci] at h
  exact h

theorem union_parametersX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (hp : F.Nonempty) :
    k ≤ (F.biUnion id).card ∧ F.card ≤ (F.biUnion id).card.choose k := by
  have sub (A : Finset α) (ha : A ∈ F) : A ⊆ F.biUnion id :=
    fun _ h => mem_biUnion.mpr ⟨A,ha,h⟩
  obtain ⟨A,ha⟩ := hp
  refine ⟨by rw [← hs ha]; exact card_le_card (sub A ha),?_⟩
  rw [← card_powersetCard]
  exact card_le_card (fun B hb => mem_powersetCard.mpr ⟨sub B hb,hs hb⟩)

theorem union_reprX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (hp : F.Nonempty) :
    ∃ x : ℝ, (k:ℝ) ≤ x ∧ x ≤ (F.biUnion id).card ∧ rcX x k = F.card := by
  obtain ⟨h1,h2⟩ := union_parametersX hs hp
  exact rcX_repr h1 (card_pos.mpr hp) h2

theorem degree_sumX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (S : Finset α)
    (hS : ∀ A ∈ F, A ⊆ S) :
    ∑ x ∈ S, (haveX F x).card = F.card * k := by
  unfold haveX
  simp_rw [card_filter]
  rw [sum_comm]
  have inner (A : Finset α) (ha : A ∈ F) : ∑ x ∈ S, (if x ∈ A then 1 else 0) = k := by
    rw [← card_filter,show S.filter (· ∈ A) = A by
      ext x
      rw [mem_filter]
      exact and_iff_right_of_imp (fun z => hS A ha z),hs ha]
  rw [sum_congr rfl inner,sum_const]; simp

theorem least_linkX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized k (F : Set (Finset α))) (hk : 1 ≤ k)
    (_hx : (k:ℝ) ≤ x) (he : rcX x k = F.card) (hp : F.Nonempty) :
    ∃ i, 0 < (linkX F i).card ∧ ((linkX F i).card : ℝ) * x ≤ F.card * (k:ℝ) := by
  let S := F.biUnion id
  obtain ⟨hS,hm⟩ := union_parametersX hs hp
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => (haveX F j).card)
    (card_pos.mp (by exact lt_of_lt_of_le hk hS))
  have hc : S.card * (haveX F i).card ≤ F.card * k := by
    rw [← degree_sumX hs S (fun A ha _ h => mem_biUnion.mpr ⟨A,ha,h⟩)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum hmin : ∑ _j ∈ S, (haveX F i).card ≤ ∑ j ∈ S, (haveX F j).card)
  refine ⟨i,?_,?_⟩
  · obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
    rw [linkX_card]
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
  · have hSn : (k:ℝ) ≤ S.card := by exact_mod_cast hS
    have hxS : x ≤ S.card := rcX_cancel hk (by linarith)
      (by rw [he,rcX_nat];exact_mod_cast hm)
    rw [linkX_card,mul_comm]
    exact (mul_le_mul_of_nonneg_right hxS (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)

theorem singleton_shadowX {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    (hs : Set.Sized k (F : Set (Finset α))) (hp : F.Nonempty) : k ≤ (shadow F).card := by
  obtain ⟨A,ha⟩ := hp
  rw [← hs ha]
  refine card_le_card_of_injOn (fun i => A.erase i) (fun i hi => erase_mem_shadow ha hi) ?_
  intro i hi j hj h
  by_contra e
  have : i ∈ A.erase j := mem_erase.mpr ⟨e,hi⟩
  change A.erase i = A.erase j at h
  rw [← h] at this
  exact notMem_erase _ _ this

theorem rcX_below (x : ℝ) (k : ℕ) :
    rcX (x-1) k * x = rcX x (k+1) * (k+1:ℝ) := by
  have h := rcX_pascal (x-1) k
  rw [sub_add_cancel] at h
  rw [h,add_mul,rcX_step]
  ring

theorem rcX_lovasz_eq {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized (k+1) (F : Set (Finset α))) (hx : (k:ℝ)+1 ≤ x)
    (he : rcX x (k+1) = F.card) : rcX x k ≤ (shadow F).card := by
  have hkx : ((k+1:ℕ):ℝ) ≤ x := by push_cast;exact hx
  have hpos : 0 < rcX x (k+1) := rcX_pos (by linarith)
  have hp : F.Nonempty := card_pos.mp (by rw [he] at hpos;exact_mod_cast hpos)
  have hc := singleton_shadowX hs hp
  by_cases hk : k = 0
  · rw [hk,rcX_zero]
    exact_mod_cast (show 1 ≤ (shadow F).card by omega)
  by_cases hx' : (k:ℝ)+1 = x
  · rw [← hx',← Nat.cast_add_one,rcX_nat,Nat.choose_succ_self_right]
    exact_mod_cast hc
  obtain ⟨i,hi,hcap⟩ := least_linkX hs (Nat.succ_pos k) hkx he hp
  have split : (omitX F i).card + (linkX F i).card = F.card := by
    rw [linkX_card,add_comm]
    exact card_filter_add_card_filter_not (fun A : Finset α => i ∈ A)
  have lt : (linkX F i).card < F.card := by
    by_contra! h
    have e : (linkX F i).card = F.card := by omega
    rw [e,Nat.cast_add_one] at hcap
    have ht : x ≤ (k:ℝ)+1 := le_of_mul_le_mul_left hcap (by exact_mod_cast card_pos.mpr hp)
    exact hx' (hx.antisymm ht)
  have lt' : (omitX F i).card < F.card := by omega
  obtain ⟨h₁,h₂⟩ := uniform_partsX hs i
  rw [Nat.add_sub_cancel] at h₂
  obtain ⟨z,hz,_,ez⟩ := union_reprX h₁ (card_pos.mp (by omega))
  obtain ⟨y,hy,_,ey⟩ := union_reprX h₂ (card_pos.mp hi)
  have cy : y ≤ x-1 := by
    apply rcX_cancel (Nat.pos_of_ne_zero hk) (by linarith)
    apply le_of_mul_le_mul_right _ (by linarith : (0:ℝ) < x)
    rw [rcX_below,he,ey]
    simpa using hcap
  have e : rcX x (k+1) = rcX z (k+1) + rcX y k := by
    rw [he,ez,ey]; exact_mod_cast split.symm
  push_cast at hz
  have hz' := rcX_lovasz_eq h₁ hz ez
  have hy' : rcX y (k-1) ≤ (shadow (linkX F i)).card := by
    have h₂' : Set.Sized (k-1+1) (linkX F i : Set (Finset α)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)];exact h₂
    apply rcX_lovasz_eq h₂'
    · rw [Nat.cast_sub (by omega : 1 ≤ k)];push_cast;linarith
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  refine (rcX_link_gain (by omega) hx hy hz cy e).trans ((add_le_add hz' hy').trans ?_)
  exact_mod_cast shadow_splitX F i
termination_by F.card

theorem rcX_lovasz {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized (k+1) (F : Set (Finset α))) (hx : (k:ℝ)+1 ≤ x)
    (he : rcX x (k+1) ≤ F.card) : rcX x k ≤ (shadow F).card := by
  have hp : F.Nonempty := by
    have h : (0:ℝ) < F.card := lt_of_lt_of_le (rcX_pos (by push_cast; linarith)) he
    exact card_pos.mp (by exact_mod_cast h)
  obtain ⟨y,hy,_,ey⟩ := union_reprX hs hp
  have hxy : x ≤ y := rcX_cancel (Nat.succ_pos k) (by linarith) (he.trans ey.ge)
  push_cast at hy
  exact (rcX_mono (by linarith) hxy).trans (rcX_lovasz_eq hs hy ey)

theorem rcX_kk {α : Type} [DecidableEq α] {F : Finset (Finset α)} {b : ℕ}
    {x : ℝ} (d : ℕ) (hs : Set.Sized (b+d) (F : Set (Finset α)))
    (hx : (b:ℝ)+d ≤ x) (he : rcX x (b+d) ≤ F.card) :
    rcX x b ≤ (shadow^[d] F).card := by
  induction d generalizing F with
  | zero => exact he
  | succ d ih =>
    rw [← Nat.add_assoc] at hs he
    rw [Function.iterate_succ_apply]
    push_cast at hx
    have ht := hs.shadow
    rw [Nat.add_sub_cancel] at ht
    exact ih ht (by linarith) (rcX_lovasz hs (by push_cast; linarith) he)

theorem interval_layerX {U T : Finset ℕ} {k : ℕ} (ht : T.card ≤ k) (hu : T ⊆ U) :
    ((layer U k).filter fun A => T ⊆ A).card = (U.card - T.card).choose (k-T.card) := by
  rw [← card_sdiff_of_subset hu,← card_powersetCard]
  apply card_bij' (fun A _ => A \ T) (fun A _ => A ∪ T)
  · intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    obtain ⟨hs,hc⟩ := in_layer.mp ha
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs Subset.rfl,by rw [card_sdiff_of_subset h,hc]⟩
  · intro A ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    have hd : Disjoint A T := disjoint_left.mpr fun _ ha ht => (mem_sdiff.mp (hs ha)).2 ht
    exact mem_filter.mpr ⟨in_layer.mpr ⟨union_subset (hs.trans sdiff_subset) hu, by
      rw [card_union_of_disjoint hd,hc,Nat.sub_add_cancel ht]⟩,subset_union_right⟩
  · exact fun _ ha => sdiff_union_of_subset (mem_filter.mp ha).2
  · intro A ha
    have hd : Disjoint A T := disjoint_left.mpr fun _ h ht =>
      (mem_sdiff.mp ((mem_powersetCard.mp ha).1 h)).2 ht
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨h,g⟩ => h.resolve_right g,fun h => ⟨Or.inl h,disjoint_left.mp hd h⟩⟩

def head5 (n k j : ℕ) := (hitX n k j).card

def tail5 (n l j : ℕ) := (coreX n l j).card

theorem head_eq5 {n j : ℕ} (k : ℕ) (hj : j ≤ n) :
    head5 n k j = n.choose k - (n-j).choose k :=
  Nat.eq_sub_of_add_eq (hit_cardX k hj)

theorem tail_eq5 {n l j : ℕ} (hj : j ≤ l) (hn : l ≤ n) :
    tail5 n l j = (n-j).choose (l-j) := core_cardX hj hn

theorem layer_size5 (n k : ℕ) : (layer (initialN n) k).card = n.choose k := by
  rw [layer,card_powersetCard,initial_card]

def multi5 {ι : Type} (n : ℕ) (k : ι → ℕ) (A : ι → Finset (Finset ℕ)) : Prop :=
  (∀ i, uniformFam n (k i) (A i)) ∧ ∀ i j, i ≠ j → crossX (A i) (A j)

def manyStar5 {ι : Type} [Fintype ι] (n : ℕ) (k : ι → ℕ) :=
  ∑ i, (n-1).choose (k i-1)

def low5 {t : ℕ} (k : Fin (t+2) → ℕ) := k (Fin.last (t+1))

def firstBound5 {t : ℕ} (n : ℕ) (k : Fin (t+2) → ℕ) :=
  n.choose (k 0) - (n-low5 k).choose (k 0) +
    ∑ i ∈ univ.erase (0 : Fin (t+2)), (n-low5 k).choose (k i-low5 k)

def qOne5 (n t : ℕ) (k : Fin (t+2) → ℕ) : Prop :=
  ∀ A, multi5 n k A → (∀ i, (A i).Nonempty) →
    (∑ i, (A i).card) ≤ max (firstBound5 n k) (manyStar5 n k)

def problem43 : Prop :=
  ∀ n t : ℕ, ∀ k : Fin (t+2) → ℕ, Antitone k → (∀ i, 0 < k i) →
    k 0 + k 1 ≤ n → qOne5 n t k

theorem strict_gain5 {x y z : ℝ} {k : ℕ} (hk : 0 < k)
    (hy : (k:ℝ) ≤ y) (hz : (k:ℝ)+1 ≤ z) (hxy : y < x-1)
    (he : rcX x (k+1) = rcX z (k+1) + rcX y k) :
    rcX x k < rcX z k + rcX y (k-1) := by
  have hpos := rcX_nonneg (k := k) (x := y) (by linarith)
  have hup : z ≤ x := rcX_cancel (Nat.succ_pos _) (by push_cast; linarith) (by linarith)
  have hlow : x-1 ≤ z := by
    apply rcX_cancel (Nat.succ_pos k) (by push_cast;linarith)
    have hm := rcX_mono (k := k) (by linarith : (k:ℝ) ≤ y+1) hxy.le
    have hc := rcX_pascal (x-1) k
    rw [sub_add_cancel] at hc
    linarith
  have he' := rcX_convex k (show (k:ℝ) ≤ z by linarith) hup (by linarith)
  have h1 := rcX_step x k
  have h2 := rcX_step z k
  have h3 := rcX_step y (k-1)
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one] at h3
  have h4 := mul_lt_mul_of_pos_right (show y-((k:ℝ)-1) < x-k by linarith)
    (rcX_pos (k := k-1) (x := y) (by rw [Nat.cast_sub hk];push_cast;linarith))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ x-k by linarith)
  have h5 := congrArg (fun w : ℝ => w*((k:ℝ)+1)) he
  linarith

theorem strict_link5 {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized k (F : Set (Finset α))) (hk : 1 ≤ k)
    (hx : x < ((F.biUnion id).card : ℝ)) (hp : F.Nonempty) :
    ∃ i, 0 < (linkX F i).card ∧ ((linkX F i).card : ℝ) * x < F.card * (k:ℝ) := by
  let S := F.biUnion id
  obtain ⟨hS,hm⟩ := union_parametersX hs hp
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => (haveX F j).card)
    (card_pos.mp (by exact lt_of_lt_of_le hk hS))
  have hc : S.card * (haveX F i).card ≤ F.card * k := by
    rw [← degree_sumX hs S (fun A ha _ h => mem_biUnion.mpr ⟨A,ha,h⟩)]
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum hmin : ∑ _j ∈ S, (haveX F i).card ≤ ∑ j ∈ S, (haveX F j).card)
  refine ⟨i,?_,?_⟩
  · obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
    rw [linkX_card]
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
  · obtain ⟨A,ha,h⟩ := mem_biUnion.mp hi
    have hi' : 0 < (haveX F i).card := card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩⟩
    rw [linkX_card,mul_comm]
    exact (mul_lt_mul_of_pos_right hx (by exact_mod_cast hi' : (0:ℝ) < (haveX F i).card)).trans_le
      (by exact_mod_cast hc)

theorem strict_one5 {α : Type} [DecidableEq α] {F : Finset (Finset α)} {k : ℕ}
    {x : ℝ} (hs : Set.Sized (k+1) (F : Set (Finset α))) (hx : (k:ℝ)+1 ≤ x)
    (he : rcX x (k+1) = F.card) (hk : 0 < k)
    (hu : x < ((F.biUnion id).card:ℝ)) : rcX x k < (shadow F).card := by
  have hpos : 0 < rcX x (k+1) := rcX_pos (by push_cast;linarith)
  have hp : F.Nonempty := card_pos.mp (by rw [he] at hpos;exact_mod_cast hpos)
  obtain ⟨i,hi,hcap⟩ := strict_link5 hs (Nat.succ_pos k) hu hp
  have split : (omitX F i).card + (linkX F i).card = F.card := by
    rw [linkX_card,add_comm]
    exact card_filter_add_card_filter_not (fun A : Finset α => i ∈ A)
  have lt : (linkX F i).card < F.card := by
    by_contra! h
    have e : (linkX F i).card = F.card := by omega
    rw [e,Nat.cast_add_one] at hcap
    have ht : x < (k:ℝ)+1 := lt_of_mul_lt_mul_left hcap (by positivity)
    exact ht.not_ge hx
  obtain ⟨h₁,h₂⟩ := uniform_partsX hs i
  rw [Nat.add_sub_cancel] at h₂
  obtain ⟨z,hz,_,ez⟩ := union_reprX h₁ (card_pos.mp (by omega))
  obtain ⟨y,hy,_,ey⟩ := union_reprX h₂ (card_pos.mp hi)
  have cy : y < x-1 := by
    by_contra! hy'
    have h' := rcX_mono (k:=k) (show (k:ℝ) ≤ x-1+1 by linarith) hy'
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ x by linarith)
    rw [rcX_below,he,ey] at h''
    rw [Nat.cast_add_one] at hcap
    exact hcap.not_ge h''
  have e : rcX x (k+1) = rcX z (k+1) + rcX y k := by
    rw [he,ez,ey]; exact_mod_cast split.symm
  push_cast at hz
  have hz' := rcX_lovasz_eq h₁ hz ez
  have hy' : rcX y (k-1) ≤ (shadow (linkX F i)).card := by
    have h₂' : Set.Sized (k-1+1) (linkX F i : Set (Finset α)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)];exact h₂
    apply rcX_lovasz_eq h₂'
    · rw [Nat.cast_sub (by omega : 1 ≤ k)];push_cast;linarith
    · rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  refine (strict_gain5 hk hy hz cy e).trans_le ((add_le_add hz' hy').trans ?_)
  exact_mod_cast shadow_splitX F i

theorem strict_iter5 {α : Type} [DecidableEq α] {F : Finset (Finset α)}
    {k d : ℕ} {x : ℝ} (hs : Set.Sized (k+d+1) (F : Set (Finset α)))
    (hk : 0 < k) (hx : (k:ℝ)+d+1 ≤ x) (he : rcX x (k+d+1) = F.card)
    (hu : x < ((F.biUnion id).card:ℝ)) :
    rcX x k < (shadow^[d+1] F).card := by
  have h₁ := strict_one5 hs (by push_cast;linarith) he (by omega) hu
  have h₂ := hs.shadow
  rw [Nat.add_sub_cancel] at h₂
  have hp : (shadow F).Nonempty := by
    have hv : 0 < rcX x (k+d) := rcX_pos (by push_cast;linarith)
    exact card_pos.mp (by exact_mod_cast hv.trans h₁)
  obtain ⟨y,hy,_,ey⟩ := union_reprX h₂ hp
  have hxy : x < y := by
    by_contra! h
    have h' := rcX_mono (k:=k+d) (by linarith : ((k+d:ℕ):ℝ) ≤ y+1) h
    rw [ey] at h'
    exact h₁.not_ge h'
  rw [Function.iterate_succ_apply]
  exact (rcX_strict hk (by linarith) hxy).trans_le
    (rcX_kk d h₂ (by push_cast at hy;exact hy) ey.le)

def disjointFamily5 (n k : ℕ) (G : Finset (Finset ℕ)) :=
  (layer (initialN n) k).filter fun A => ∃ B ∈ G, Disjoint A B

def complement5 (n : ℕ) (G : Finset (Finset ℕ)) := G.image (fun A => initialN n \ A)

theorem complement_info5 {n l : ℕ} {G : Finset (Finset ℕ)} (hg : uniformFam n l G) :
    uniformFam n (n-l) (complement5 n G) ∧ (complement5 n G).card = G.card := by
  constructor
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,he⟩ := in_layer.mp (hg hb)
    exact in_layer.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,initial_card,he]⟩
  apply card_image_iff.mpr
  intro A ha B hb he
  change initialN n \ A = initialN n \ B at he
  have h := congrArg (fun W => initialN n \ W) he
  simpa only [Finset.sdiff_sdiff_eq_self (in_layer.mp (hg ha)).1,
    Finset.sdiff_sdiff_eq_self (in_layer.mp (hg hb)).1] using h

theorem iter_disjoint5 {n k l d : ℕ} {G : Finset (Finset ℕ)} (hn : n-l = k+d)
    (hg : uniformFam n l G) :
    disjointFamily5 n k G = shadow^[d] (complement5 n G) := by
  have h := (complement_info5 hg).1
  ext A
  rw [disjointFamily5,mem_filter,mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨ha,B,hb,hd⟩
    have hm : initialN n \ B ∈ complement5 n G := mem_image_of_mem _ hb
    refine ⟨_,hm,subset_sdiff.mpr ⟨(in_layer.mp ha).1,hd⟩,?_⟩
    rw [(in_layer.mp (h hm)).2,hn,(in_layer.mp ha).2]
  rintro ⟨C,hc,hac,he⟩
  obtain ⟨hs,ht⟩ := in_layer.mp (h hc)
  refine ⟨in_layer.mpr ⟨hac.trans hs,by omega⟩,?_⟩
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hc
  exact ⟨B,hb,(subset_sdiff.mp hac).2⟩

theorem support_full5 {n k r : ℕ} {F : Finset (Finset ℕ)}
    (hf : uniformFam n k F) (hr : r ≤ n) (hc : F.card = (n-r).choose k)
    (hu : (F.biUnion id).card ≤ n-r) :
    ∃ T ∈ layer (initialN n) r, F = layer (initialN n \ T) k := by
  let S := F.biUnion id
  have hs : S ⊆ initialN n := by
    intro x hx
    obtain ⟨A,ha,h⟩ := mem_biUnion.mp hx
    exact (in_layer.mp (hf ha)).1 h
  have he : r ≤ (initialN n \ S).card := by
    rw [card_sdiff_of_subset hs,initial_card]
    change S.card ≤ n-r at hu
    omega
  obtain ⟨T,hT,hcT⟩ := exists_subset_card_eq he
  have ht := hT.trans sdiff_subset
  refine ⟨T,in_layer.mpr ⟨ht,hcT⟩,eq_of_subset_of_card_le ?_ ?_⟩
  · intro A ha
    refine in_layer.mpr ⟨subset_sdiff.mpr ⟨(in_layer.mp (hf ha)).1,?_⟩,(in_layer.mp (hf ha)).2⟩
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hT h')).2 (mem_biUnion.mpr ⟨A,ha,h⟩)
  rw [layer, card_powersetCard,card_sdiff_of_subset ht, initial_card,hcT,hc]

def shadowEstimate : Prop :=
  ∀ n k l r : ℕ, 0 < k → k+l < n → 1 ≤ r → r ≤ l →
  ∀ G, uniformFam n l G → G.card = (n-r).choose (l-r) →
    (n-r).choose k ≤ (disjointFamily5 n k G).card ∧
    ((disjointFamily5 n k G).card ≤ (n-r).choose k →
      ∃ R ∈ layer (initialN n) r, G = (layer (initialN n) l).filter (R ⊆ ·))

theorem prove_shadowEstimate : shadowEstimate := by
  intro n k l r hk hn _ hr G hg hgc
  obtain ⟨d,he⟩ : ∃ d, n-l = k+d+1 := ⟨n-l-k-1,by omega⟩
  let F := complement5 n G
  obtain ⟨hf,hc⟩ := complement_info5 hg
  have hq : F.card = (n-r).choose (n-l) := by
    rw [show F.card = G.card from hc,hgc]
    exact Nat.choose_symm_of_eq_add (by omega)
  have hs : Set.Sized (k+d+1) (F : Set (Finset ℕ)) := by
    intro A ha
    exact (in_layer.mp (hf ha)).2.trans he
  have hy : rcX (n-r:ℕ) (k+d+1) = F.card := by rw [rcX_nat,hq,he]
  have hxy : (k:ℝ)+d+1 ≤ ((n-r:ℕ):ℝ) := by exact_mod_cast (by omega : k+d+1 ≤ n-r)
  rw [iter_disjoint5 (show n-l = k+(d+1) by omega) hg]
  constructor
  · have h := rcX_kk (b:=k) (d+1) (by rw [← add_assoc]; exact hs) (by push_cast;linarith : (k:ℝ)+((d+1:ℕ):ℝ) ≤ ((n-r:ℕ):ℝ))
      (by rw [← add_assoc];exact hy.le)
    rw [rcX_nat] at h
    exact_mod_cast h
  intro hne
  have hu : (F.biUnion id).card ≤ n-r := by
    by_contra! hu
    have h' := strict_iter5 hs hk hxy hy (by exact_mod_cast hu)
    rw [rcX_nat] at h'
    exact (not_lt.mpr hne) (by exact_mod_cast h')
  obtain ⟨R,hR,hf'⟩ := support_full5 hf (by omega : r ≤ n) hq hu
  refine ⟨R,hR,eq_of_subset_of_card_le ?_ ?_⟩
  · intro B hb
    have ht : initialN n \ B ∈ layer (initialN n \ R) (n-l) := by
      rw [← hf']
      exact mem_image_of_mem _ hb
    refine mem_filter.mpr ⟨hg hb,fun x hx => ?_⟩
    by_contra hnB
    have h₀ := (in_layer.mp hR).1 hx
    exact (mem_sdiff.mp ((in_layer.mp ht).1 (mem_sdiff.mpr ⟨h₀,hnB⟩))).2 hx
  obtain ⟨hrt,heq⟩ := in_layer.mp hR
  rw [interval_layerX (by omega) hrt,initial_card,heq,hgc]

def qCross5 (q : ℕ) (F G : Finset (Finset ℕ)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ G, q ≤ (X ∩ Y).card

def qForbid5 (n m l q : ℕ) := ∑ i ∈ range q, m.choose i * (n-m).choose (l-i)

def qMulti5 {ι : Type} (n q : ℕ) (k : ι → ℕ) (A : ι → Finset (Finset ℕ)) : Prop :=
  (∀ i, uniformFam n (k i) (A i)) ∧ (∀ i, (A i).Nonempty) ∧
    ∀ i j, i ≠ j → qCross5 q (A i) (A j)

def qFirst5 {t : ℕ} (n q : ℕ) (k : Fin (t+2) → ℕ) :=
  n.choose (k 0) - qForbid5 n (low5 k) (k 0) q +
    ∑ i ∈ univ.erase (0 : Fin (t+2)), (n-low5 k).choose (k i-low5 k)

def qStars5 {t : ℕ} (n q : ℕ) (k : Fin (t+2) → ℕ) :=
  ∑ i, (n-q).choose (k i-q)

def problem44 : Prop :=
  ∀ n k q t : ℕ, 0 < q → q < k → 2*k < n+q → 2 ≤ t →
  ∀ A : Fin t → Finset (Finset ℕ), qMulti5 n q (fun _ => k) A →
    (∑ i, (A i).card) ≤ max (n.choose k - qForbid5 n k k q + (t-1)) (t*(n-q).choose (k-q))

def problem45 : Prop :=
  ∀ n t q : ℕ, ∀ k : Fin (t+2) → ℕ, Antitone k → 0 < q → q < low5 k → k 0+k 1 < n+q →
  ∀ A, qMulti5 n q k A → (∑ i, (A i).card) ≤ max (qFirst5 n q k) (qStars5 n q k)

theorem constant_q5 (n t k q : ℕ) :
    qFirst5 n q (fun _ : Fin (t+2) => k) = n.choose k - qForbid5 n k k q + (t+2-1) ∧
    qStars5 n q (fun _ : Fin (t+2) => k) = (t+2)*(n-q).choose (k-q) := by
  simp [qFirst5,qStars5,low5,card_erase_of_mem]

theorem specialize_q5 (h : problem45) : problem44 := by
  intro n k q t hq hk hn ht A ha
  obtain ⟨s,rfl⟩ : ∃ s, t=s+2 := ⟨t-2,by omega⟩
  have he := h n s q (fun _ => k) (fun _ _ _ => le_rfl) hq hk (by omega) A ha
  rwa [(constant_q5 n s k q).1,(constant_q5 n s k q).2] at he

def meetsBlock5 (n k : ℕ) (R : Finset ℕ) :=
  (layer (initialN n) k).filter fun X => ¬Disjoint X R

theorem block_card5 {n k i : ℕ} {R : Finset ℕ} (hR : R ∈ layer (initialN n) i) :
    (meetsBlock5 n k R).card = head5 n k i := by
  obtain ⟨hr,hi⟩ := in_layer.mp hR
  have hn : i ≤ n := by simpa only [initial_card,hi] using card_le_card hr
  have e : layer (initialN n) k \ meetsBlock5 n k R = layer (initialN n \ R) k := by
    ext B
    simp only [mem_sdiff,meetsBlock5,mem_filter,in_layer,subset_sdiff]
    tauto
  have ht := card_sdiff_add_card_eq_card (show meetsBlock5 n k R ⊆ layer (initialN n) k
    from filter_subset _ _)
  rw [e,layer_size5,layer,card_powersetCard,card_sdiff_of_subset hr,initial_card,hi] at ht
  rw [head_eq5 _ hn];omega

theorem classify_shape5 {n k l i : ℕ} {F G : Finset (Finset ℕ)}
    (hk : 0 < k) (hn : k+l < n) (hi : 1 ≤ i) (hl : i ≤ l)
    (hf : uniformFam n k F) (hg : uniformFam n l G) (hx : crossX F G)
    (h₁ : F.card = head5 n k i) (h₂ : G.card = tail5 n l i) :
    ∃ R ∈ layer (initialN n) i, F = meetsBlock5 n k R ∧
      G = (layer (initialN n) l).filter (R ⊆ ·) := by
  have hd : Disjoint F (disjointFamily5 n k G) := by
    apply disjoint_left.mpr
    intro X hx' hG
    obtain ⟨Y,hy,hdis⟩ := (mem_filter.mp hG).2
    exact hx _ hx' Y hy hdis
  have hu := card_le_card (union_subset hf
    (show disjointFamily5 n k G ⊆ layer (initialN n) k from filter_subset _ _))
  rw [card_union_of_disjoint hd,layer_size5] at hu
  have he : head5 n k i + (n-i).choose k = n.choose k := hit_cardX k (by omega)
  rw [tail_eq5 hl (by omega)] at h₂
  obtain ⟨R,hR,hg'⟩ := (prove_shadowEstimate n k l i hk hn hi hl G hg h₂).2 (by omega)
  refine ⟨R,hR,eq_of_subset_of_card_le ?_ (by rw [block_card5 hR,h₁]),hg'⟩
  intro X ha
  refine mem_filter.mpr ⟨hf ha,?_⟩
  intro h
  obtain ⟨hs,hc⟩ := in_layer.mp hR
  obtain ⟨Y,hy,hr,hd'⟩ := avoid_extendX (by omega : l+k ≤ n) (hf ha) hs h.symm (by omega)
  exact hx X ha Y (by rw [hg'];exact mem_filter.mpr ⟨hy,hr⟩) hd'.symm

-- The minimum layer 1 is outside the strict condition k_t > q of Problem 4.5.
-- For a chosen point x, erasure injects the sets that contain it into
-- the (k-1)-level on the remaining n-1 points.
theorem star_count {n k x : ℕ} {F : Finset (Finset ℕ)} (hu : uniformFam n k F)
    (hx : x ∈ initialN n) (h : ∀ A ∈ F, x ∈ A) :
    F.card ≤ (n-1).choose (k-1) := by
  have sub : linkX F x ⊆ layer ((initialN n).erase x) (k-1) := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨b,c⟩ := mem_filter.mp hb
    obtain ⟨i,j⟩ := in_layer.mp (hu b)
    exact in_layer.mpr ⟨erase_subset_erase x i, by rw [card_erase_of_mem c,j]⟩
  have le := card_le_card sub
  have he : haveX F x = F := filter_true_of_mem h
  rw [linkX_card,he,layer,card_powersetCard,card_erase_of_mem hx,initial_card] at le
  exact le

-- Write R for all points whose singletons belong to the last family.
-- Every other member contains R. Each extra y in R contributes a
-- distinct unused member of the x-star, obtained by exchanging y for z.
theorem singleton_gap {n k : ℕ} {F : Finset (Finset ℕ)} {R : Finset ℕ}
    (hf : uniformFam n k F) (he : F.Nonempty) (hr : R.Nonempty)
    (hk : k < n) (hc : ∀ A ∈ F, R ⊆ A) :
    F.card + R.card ≤ (n-1).choose (k-1) + 1 := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨X,hX⟩ := he
  obtain ⟨a,b⟩ := in_layer.mp (hf hX)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < (initialN n).card by rw [b,initial_card]; exact hk)
  let swap (y : ℕ) := insert z (X.erase y)
  let extra := (R.erase x).image swap
  have avoids (y : ℕ) (hy : y ∈ R.erase x) : y ∉ swap y := by
    have e : y ≠ z := by
      intro eq
      exact hz' (eq ▸ hc X hX (mem_erase.mp hy).2)
    simp [swap,e]
  have many : extra.card = R.card - 1 := by
    show ((R.erase x).image swap).card = _
    rw [card_image_of_injOn,card_erase_of_mem hx]
    intro y hy v hv e
    by_contra ne
    apply avoids y hy
    rw [e]
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hc X hX (mem_erase.mp hy).2⟩)
  have dis : Disjoint F extra := by
    apply disjoint_left.mpr
    intro A h g
    obtain ⟨y,hy,rfl⟩ := mem_image.mp g
    exact avoids y hy (hc _ h (mem_erase.mp hy).2)
  have hu : uniformFam n k (F ∪ extra) := by
    refine union_subset hf ?_
    intro A ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have hy' := hc X hX (mem_erase.mp hy).2
    refine in_layer.mpr ⟨insert_subset hz (Subset.trans (erase_subset _ _) a),?_⟩
    have hn : z ∉ X.erase y := fun e => hz' (mem_of_mem_erase e)
    change (insert z (X.erase y)).card = k
    rw [card_insert_of_notMem hn,card_erase_of_mem hy']
    have := card_pos.mpr (show X.Nonempty from ⟨y,hy'⟩)
    omega
  have all : ∀ A ∈ F ∪ extra, x ∈ A := by
    intro A ha
    rcases mem_union.mp ha with f|g
    · exact hc A f hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp g
    exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,hc _ hX hx⟩)
  have st := star_count hu (a (hc _ hX hx)) all
  rw [card_union_of_disjoint dis,many] at st
  omega

theorem least_is_one {n t : ℕ} {k : Fin (t+2) → ℕ}
    (hp : ∀ i, 0 < k i) (hn : k 0 + k 1 ≤ n) (hl : low5 k ≤ 1)
    (A : Fin (t+2) → Finset (Finset ℕ)) (ha : multi5 n k A) (he : ∀ i, (A i).Nonempty) :
    (∑ i, (A i).card) ≤ manyStar5 n k := by
  let j := Fin.last (t+1)
  have hj : k j = 1 := le_antisymm hl (hp j)
  have nj : (0 : Fin (t+2)) ≠ j := by simp [j,Fin.ext_iff]
  let R := (initialN n).filter (fun x => ({x} : Finset ℕ) ∈ A j)
  have eq : R.image (fun x => ({x} : Finset ℕ)) = A j := by
    ext S
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hx).2
    intro h
    obtain ⟨a,b⟩ := in_layer.mp (ha.1 j h)
    obtain ⟨x,rfl⟩ := card_eq_one.mp (b.trans hj)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨a (mem_singleton_self _),h⟩,rfl⟩
  have card : (A j).card = R.card := by
    rw [← eq]
    apply card_image_of_injOn
    intro x _ y _ e
    simpa using e
  have hr : R.Nonempty := card_pos.mp (card ▸ card_pos.mpr (he j))
  have hits (i) (hi : i ≠ j) : ∀ B ∈ A i, R ⊆ B := by
    intro B hb x hx
    have h := ha.2 i j hi B hb {x} (mem_filter.mp hx).2
    simpa using h
  have gap := singleton_gap (ha.1 0) (he 0) hr (by have := hp 1; omega) (hits 0 nj)
  rw [← card] at gap
  obtain ⟨x,hx⟩ := hr
  let I := (univ.erase j).erase (0 : Fin (t+2))
  have other : (∑ i ∈ I, (A i).card) ≤ ∑ i ∈ I, (n-1).choose (k i-1) := by
    refine sum_le_sum fun i hi => star_count (ha.1 i) (mem_filter.mp hx).1 ?_
    exact fun B h => hits i (mem_erase.mp (mem_of_mem_erase hi)).1 B h hx
  have split (f : Fin (t+2) → ℕ) : ∑ i, f i = f j + (f 0 + ∑ i ∈ I, f i) := by
    rw [← add_sum_erase univ f (mem_univ j),
        ← add_sum_erase (univ.erase j) f (mem_erase.mpr ⟨nj,mem_univ _⟩)]
  unfold manyStar5
  rw [split,split (fun i => (n-1).choose (k i-1)),hj,Nat.sub_self,Nat.choose_zero_right]
  omega

theorem specialize_one (h : problem45) : problem43 := by
  intro n t k ho hp hn A ha he
  by_cases hl : 1 < low5 k
  · have hm : qMulti5 n 1 k A := by
      refine ⟨ha.1,he,?_⟩
      intro i j hij X hx Y hy
      obtain ⟨a,hx',hy'⟩ := not_disjoint_iff.mp (ha.2 i j hij X hx Y hy)
      exact card_pos.mpr ⟨a,mem_inter.mpr ⟨hx',hy'⟩⟩
    have hb := h n t 1 k ho (by decide) hl (by omega) A hm
    simpa only [qFirst5,qForbid5,sum_range_one,Nat.choose_zero_right,
      one_mul,Nat.sub_zero,qStars5,firstBound5,manyStar5] using hb
  exact le_max_of_le_right (least_is_one hp hn (not_lt.mp hl) A ha he)

-- Set all k_i equal for Problem 4.4. For Problem 4.3 take q=1 if
-- k_t > 1. The remaining k_t=1 case is proved by the injection above.
def claim_1 : Prop := problem45 → problem44 ∧ problem43

theorem prove_claim_1 : claim_1 := fun h => ⟨specialize_q5 h,specialize_one h⟩

-- Fixed cardinalities and n > k+l as in L205. Positive layer sizes
-- are the stated convention L49. This is the forward implication.
def claim_2 : Prop :=
  ∀ n k l r : ℕ, 0 < k → k+l < n → 1 ≤ r → r ≤ l →
    ∀ F G, uniformFam n k F → uniformFam n l G → crossX F G →
    F.card = n.choose k - (n-r).choose k → G.card = (n-r).choose (l-r) →
    (disjointFamily5 n k G).card = (n-r).choose k ∧
    F = layer (initialN n) k \ disjointFamily5 n k G ∧
    ∃ R ∈ layer (initialN n) r, F = meetsBlock5 n k R ∧
      G = (layer (initialN n) l).filter (R ⊆ ·)

theorem prove_claim_2 : claim_2 := by
  intro n k l r hk hn hr hl F G hf hg hx hF hG
  have d : Disjoint F (disjointFamily5 n k G) := by
    apply disjoint_left.mpr
    intro X e h
    obtain ⟨Y,b,i⟩ := (mem_filter.mp h).2
    exact hx X e Y b i
  have sub : disjointFamily5 n k G ⊆ layer (initialN n) k := filter_subset _ _
  have q := card_le_card (union_subset hf sub)
  rw [card_union_of_disjoint d,layer_size5] at q
  have r0 := (prove_shadowEstimate n k l r hk hn hr hl G hg hG).1
  have eq : (disjointFamily5 n k G).card = (n-r).choose k := by omega
  refine ⟨eq,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · exact fun _ h => mem_sdiff.mpr ⟨hf h,disjoint_left.mp d h⟩
  · rw [card_sdiff_of_subset sub,layer_size5,eq,hF]
  exact classify_shape5 hk hn hr hl hf hg hx
    (by rw [head_eq5 _ (by omega),hF])
    (by rw [tail_eq5 hl (by omega),hG])

end Audit.A9810
