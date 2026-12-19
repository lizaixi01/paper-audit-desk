import Mathlib
import Audit.A3526

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8384

open Audit.A3526

open Finset
open scoped Classical

private noncomputable def rms (a b : ℝ) := Real.sqrt ((a^2+b^2)/2)

private lemma rms_sq (a b : ℝ) : rms a b ^ 2 = (a^2+b^2)/2 :=
  Real.sq_sqrt (by positivity)

private lemma rms_self {a : ℝ} (h : 0 ≤ a) : rms a a = a := by
  unfold rms
  rw [add_self_div_two,Real.sqrt_sq h]

private lemma rms_add (a b : ℝ) : a+b ≤ 2*rms a b := by
  apply le_of_sq_le_sq _ (show 0 ≤ 2*rms a b by unfold rms; positivity)
  nlinarith [rms_sq a b,sq_nonneg (a-b)]

private lemma rms_products (a b c d : ℝ) : a*c+b*d ≤ 2*(rms a b*rms c d) := by
  apply le_of_sq_le_sq _ (show 0 ≤ 2*(rms a b*rms c d) by unfold rms; positivity)
  rw [mul_pow,mul_pow,rms_sq,rms_sq]
  linarith [sq_nonneg (a*d-b*c)]

-- A transposition affects at most two blocks of any matching. Hence
-- averaging squares, then taking roots, can only increase the product sum.
private lemma prod_rms {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (i j : ι) (h : ∀ k, k ≠ i → k ≠ j → a k = b k) :
    (∏ k, a k) + (∏ k, b k) ≤ 2 * ∏ k, rms (a k) (b k) := by
  let S : Finset ι := {i,j}
  let g := fun k => rms (a k) (b k)
  have hh (k : ι) (hk : k ∈ univ \ S) : a k = b k := by
    have hn := (mem_sdiff.mp hk).2
    simp only [S,mem_insert,mem_singleton,not_or] at hn
    exact h k hn.1 hn.2
  have he : (∏ k ∈ univ \ S, b k) = ∏ k ∈ univ \ S, a k :=
    prod_congr rfl (fun k hk => (hh k hk).symm)
  have hf : (∏ k ∈ univ \ S, g k) = ∏ k ∈ univ \ S, a k :=
    prod_congr rfl (fun k hk => by unfold g; rw [← hh k hk,rms_self (ha k)])
  have hS : (∏ k ∈ S, a k) + (∏ k ∈ S, b k) ≤ 2*∏ k ∈ S, g k := by
    by_cases hij : i = j
    · subst j
      simpa [S,g] using rms_add (a i) (b i)
    simpa [S,g,hij] using rms_products (a i) (b i) (a j) (b j)
  change _ ≤ 2 * ∏ k, g k
  rw [← prod_sdiff (subset_univ S) (f := a),← prod_sdiff (subset_univ S) (f := b),
    ← prod_sdiff (subset_univ S) (f := g),he,hf,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hS (prod_nonneg fun k _ => ha k)

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

private def localFactor (B : Ω → ι → Finset ℕ) (f : ι → Ω → ℝ) : Prop :=
  ∀ i b c, B b i = B c i → f i b = f i c

private noncomputable def gain (f : ι → Ω → ℝ) := ∑ b, ∏ i, f i b

private noncomputable def mass (f : ι → Ω → ℝ) := ∑ b, ∑ i, f i b

private def twoBlock (B : Ω → ι → Finset ℕ) (σ : Equiv.Perm Ω) : Prop :=
  (∀ i b c, B b i = B c i → B (σ b) i = B (σ c) i) ∧
  (∀ b, ∃ i j, ∀ k, k ≠ i → k ≠ j → B b k = B (σ b) k)

private noncomputable def averagePair (σ : Equiv.Perm Ω) (f : ι → Ω → ℝ) :=
  fun i b => rms (f i b) (f i (σ b))

private lemma averaging {B : Ω → ι → Finset ℕ} {f : ι → Ω → ℝ}
    (h : localFactor B f) (hp : ∀ i b, 0 ≤ f i b)
    {σ : Equiv.Perm Ω} (hs : twoBlock B σ) :
    let g := averagePair σ f
    localFactor B g ∧ (∀ i b, 0 ≤ g i b) ∧
    (∀ i, ∑ b, g i b ^ 2 = ∑ b, f i b ^ 2) ∧ gain f ≤ gain g ∧
    (mass g ≤ mass f → ∀ i b, f i b = f i (σ b)) := by
  intro g
  refine ⟨?_,fun i b => Real.sqrt_nonneg _,?_,?_,?_⟩
  · intro i b c hbc
    unfold g averagePair
    rw [h i b c hbc,h i _ _ (hs.1 i b c hbc)]
  · intro i
    simp only [g,averagePair,rms_sq,← sum_div,sum_add_distrib]
    rw [Equiv.sum_comp σ (fun b => f i b ^ 2),add_self_div_two]
  · have hprod (b : Ω) : (∏ i, f i b) + (∏ i, f i (σ b)) ≤ 2*∏ i, g i b := by
      obtain ⟨i,j,hij⟩ := hs.2 b
      exact prod_rms _ _ (fun k => hp k b) i j (fun k hi hj => h k _ _ (hij k hi hj))
    have he := sum_le_sum (s := univ) (fun b _ => hprod b)
    rw [sum_add_distrib,Equiv.sum_comp σ (fun b => ∏ i, f i b),← mul_sum] at he
    unfold gain
    linarith
  intro hm
  have hterm (b : Ω) (i : ι) : f i b + f i (σ b) ≤ 2*g i b := rms_add _ _
  have hrow (b : Ω) : (∑ i, (f i b+f i (σ b))) ≤ ∑ i, 2*g i b :=
    sum_le_sum fun i _ => hterm b i
  have hsum : (∑ b, ∑ i, (f i b+f i (σ b))) = ∑ b, ∑ i, 2*g i b := by
    apply le_antisymm (sum_le_sum fun b _ => hrow b)
    simp only [sum_add_distrib,← mul_sum]
    rw [Equiv.sum_comp σ (fun b => ∑ i, f i b)]
    unfold mass at hm
    linarith
  intro i b
  have h1 := (sum_eq_sum_iff_of_le (fun b _ => hrow b)).mp hsum b (mem_univ b)
  have h2 := (sum_eq_sum_iff_of_le (fun i _ => hterm b i)).mp h1 i (mem_univ i)
  have hsq := rms_sq (f i b) (f i (σ b))
  change g i b ^ 2 = _ at hsq
  nlinarith [congrArg (fun z : ℝ => z^2) h2]

private lemma closed_all {X K : Type} [TopologicalSpace X] {P : X → K → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private lemma maximize_factors (B : Ω → ι → Finset ℕ) (f : ι → Ω → ℝ)
    (hlocal : localFactor B f) (hf : ∀ i b, 0 ≤ f i b) :
    ∃ g, localFactor B g ∧ (∀ i b, 0 ≤ g i b) ∧
      (∀ i, ∑ b, g i b ^ 2 = ∑ b, f i b ^ 2) ∧ gain f ≤ gain g ∧
      ∀ σ, twoBlock B σ → ∀ i b, g i b = g i (σ b) := by
  let S : Set (ι → Ω → ℝ) := {g | localFactor B g ∧ (∀ i b, 0 ≤ g i b) ∧
    (∀ i, ∑ b, g i b ^ 2 = ∑ b, f i b ^ 2) ∧ gain f ≤ gain g}
  have hne : S.Nonempty := ⟨f,hlocal,hf,fun _ => rfl,le_rfl⟩
  have hc : IsClosed S := by
    simp only [S,localFactor,Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · apply closed_all; intro i
      apply closed_all; intro b
      apply closed_all; intro c
      by_cases he : B b i = B c i
      · simp only [he,true_implies]
        exact isClosed_eq (by fun_prop) (by fun_prop)
      · simp [he]
    · apply closed_all; intro i
      apply closed_all; intro b
      exact isClosed_le continuous_const (by fun_prop)
    · apply closed_all; intro i
      exact isClosed_eq (by fun_prop) continuous_const
    exact isClosed_le continuous_const (by unfold gain; fun_prop)
  let u : ι → Ω → ℝ := fun i _ => Real.sqrt (∑ b, f i b ^ 2)
  have hs : S ⊆ Set.Icc 0 u := by
    intro g hg
    refine ⟨fun i b => hg.2.1 i b,?_⟩
    intro i b
    apply Real.le_sqrt_of_sq_le
    rw [← hg.2.2.1 i]
    exact single_le_sum (f := fun c => g i c ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)
  have hk := isCompact_Icc.of_isClosed_subset hc hs
  obtain ⟨g,hg,hmax⟩ := hk.exists_isMaxOn hne (f := mass) (by unfold mass; fun_prop)
  refine ⟨g,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  intro σ hσ
  obtain ⟨hl,hp,he,hu,hinv⟩ := averaging hg.1 hg.2.1 hσ
  exact hinv (hmax (show averagePair σ g ∈ S from
    ⟨hl,hp,fun i => (he i).trans (hg.2.2.1 i),hg.2.2.2.trans hu⟩))

private lemma factor_bound (B : Ω → ι → Finset ℕ) (f : ι → Ω → ℝ)
    (hΩ : 0 < Fintype.card Ω) (hlocal : localFactor B f) (hf : ∀ i b, 0 ≤ f i b)
    (htrans : ∀ g, localFactor B g → (∀ σ, twoBlock B σ → ∀ i b, g i b = g i (σ b)) →
      ∀ i b c, g i b = g i c) (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ i, ∑ b, f i b ^ 2 ≤ Fintype.card Ω * r^2) :
    (∑ b, ∏ i, f i b) ≤ Fintype.card Ω * r^(Fintype.card ι) := by
  obtain ⟨g,hl,hp,he,hg,hi⟩ := maximize_factors B f hlocal hf
  have hle (i : ι) (b : Ω) : g i b ≤ r := by
    have h := (he i).le.trans (hs i)
    have hass : (∑ c, g i c ^ 2) = ∑ _c : Ω, g i b ^ 2 :=
      sum_congr rfl fun c _ => congrArg (fun x : ℝ => x^2) (htrans g hl hi i c b)
    rw [hass,sum_const,nsmul_eq_mul,card_univ] at h
    exact le_of_sq_le_sq (le_of_mul_le_mul_left h (by exact_mod_cast hΩ)) hr
  apply hg.trans
  have ht : gain g ≤ ∑ _b : Ω, ∏ _i : ι, r :=
    sum_le_sum fun b _ => prod_le_prod₀ (fun i _ => hp i b) (fun i _ => hle i b)
  simpa only [prod_const,card_univ,sum_const,nsmul_eq_mul] using ht

private abbrev Assignment (t : ℕ) := Fin t → Finset ℕ

variable {t : ℕ} {U : Finset ℕ} {F : Finset (Assignment t)}

private def turn (x y : ℕ) (B : Assignment t) : Assignment t :=
  fun i => (B i).image (Equiv.swap x y)

private lemma turn_mem (x y z : ℕ) (B : Assignment t) (i : Fin t) :
    z ∈ turn x y B i ↔ Equiv.swap x y z ∈ B i := by
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    simpa using hw
  intro h
  exact mem_image.mpr ⟨_,h,by simp⟩

private lemma turn_twice (x y : ℕ) (B : Assignment t) : turn x y (turn x y B) = B := by
  ext i z
  simp [turn_mem]

-- U consists of labels that have not been exposed. All coordinates off U
-- are fixed, the block sizes agree, and the family is closed under swaps in U.
private def regularF (U : Finset ℕ) (F : Finset (Assignment t)) : Prop :=
  (∀ B ∈ F, (∀ i, (B i).Nonempty) ∧ ∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  (∀ B ∈ F, ∀ C ∈ F, ∀ i, (B i).card = (C i).card ∧
    ∀ z ∉ U, (z ∈ B i ↔ z ∈ C i)) ∧
  (∀ x ∈ U, ∀ y ∈ U, ∀ B ∈ F, turn x y B ∈ F)

private lemma initial_region {m l : ℕ} (hl : 1 ≤ l) :
    regularF (Icc 1 m) (tMatchingSpace m l t) := by
  have block (B : Assignment t) (hb : B ∈ tMatchingSpace m l t) (i : Fin t) :
      B i ⊆ Icc 1 m ∧ (B i).card = l :=
    mem_powersetCard.mp ((Fintype.mem_piFinset.mp (mem_filter.mp hb).1) i)
  refine ⟨?_,?_,?_⟩
  · intro B hb
    exact ⟨fun i => card_pos.mp ((block B hb i).2.symm ▸ hl : 1 ≤ (B i).card),
      (mem_filter.mp hb).2⟩
  · intro B hb C hc i
    refine ⟨(block B hb i).2.trans (block C hc i).2.symm,?_⟩
    intro z hz
    exact iff_of_false (fun h => hz ((block B hb i).1 h)) (fun h => hz ((block C hc i).1 h))
  intro x hx y hy B hb
  apply mem_filter.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_powersetCard.mpr
    refine ⟨?_,(card_image_of_injective _ (Equiv.swap x y).injective).trans (block B hb i).2⟩
    intro z hz
    by_cases hzx : z = x
    · exact hzx.symm ▸ hx
    by_cases hzy : z = y
    · exact hzy.symm ▸ hy
    rw [turn_mem,Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz
    exact (block B hb i).1 hz
  intro i j hij
  exact disjoint_left.mpr fun z hz hz' =>
    disjoint_left.mp ((mem_filter.mp hb).2 i j hij)
      ((turn_mem x y z B i).mp hz) ((turn_mem x y z B j).mp hz')

private def turnPerm (hF : regularF U F) {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) : Equiv.Perm F where
  toFun B := ⟨turn x y B.val,hF.2.2 x hx y hy _ B.property⟩
  invFun B := ⟨turn x y B.val,hF.2.2 x hx y hy _ B.property⟩
  left_inv B := Subtype.ext (turn_twice x y B.val)
  right_inv B := Subtype.ext (turn_twice x y B.val)

private lemma two_indices (ht : 1 ≤ t) (hF : regularF U F)
    (B : Assignment t) (hb : B ∈ F) (x y : ℕ) :
    ∃ i j, ∀ k, k ≠ i → k ≠ j → B k = turn x y B k := by
  have one (z : ℕ) : ∃ i, ∀ k, k ≠ i → z ∉ B k := by
    by_cases h : ∃ i, z ∈ B i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun k hk hz => disjoint_left.mp ((hF.1 B hb).2 k i hk) hz hi⟩
    exact ⟨⟨0,ht⟩,fun k _ hz => h ⟨k,hz⟩⟩
  obtain ⟨i,hi⟩ := one x
  obtain ⟨j,hj⟩ := one y
  refine ⟨i,j,?_⟩
  intro k hki hkj
  ext z
  rw [turn_mem]
  by_cases hzx : z = x
  · simp [hzx,hi k hki,hj k hkj]
  by_cases hzy : z = y
  · simp [hzy,hi k hki,hj k hkj]
  rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private lemma turn_two (ht : 1 ≤ t) (hF : regularF U F)
    {x y : ℕ} (hx : x ∈ U) (hy : y ∈ U) :
    twoBlock (fun B : F => B.val) (turnPerm hF hx hy) := by
  constructor
  · intro i B C h
    exact congrArg (fun s : Finset ℕ => s.image (Equiv.swap x y)) h
  exact fun B => two_indices ht hF _ B.property x y

private lemma turns_transitive (ht : 1 ≤ t) (hF : regularF U F)
    (g : Fin t → F → ℝ) (hg : localFactor (fun B : F => B.val) g)
    (hi : ∀ σ, twoBlock (fun B : F => B.val) σ → ∀ i b, g i b = g i (σ b))
    (i : Fin t) (B C : F) : g i B = g i C := by
  let S := univ.filter fun D : F => g i B = g i D
  have hB : B ∈ S := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨D,hD,hmax⟩ := S.exists_max_image (fun D => (D.val i ∩ C.val i).card) ⟨_,hB⟩
  have hBD := (mem_filter.mp hD).2
  apply hBD.trans
  apply hg
  have h := hF.2.1 D.val D.property C.val C.property i
  by_contra hne
  obtain ⟨x,hx,hx'⟩ := not_subset.mp
    (show ¬ D.val i ⊆ C.val i from fun s => hne (eq_of_subset_of_card_le s h.1.ge))
  obtain ⟨y,hy,hy'⟩ := not_subset.mp
    (show ¬ C.val i ⊆ D.val i from fun s => hne (eq_of_subset_of_card_le s h.1.le).symm)
  have hxu : x ∈ U := by by_contra h'; exact hx' ((h.2 x h').mp hx)
  have hyu : y ∈ U := by by_contra h'; exact hy' ((h.2 y h').mpr hy)
  let A := turnPerm hF hxu hyu D
  have hA : A ∈ S := mem_filter.mpr
    ⟨mem_univ _,hBD.trans (hi _ (turn_two ht hF hxu hyu) i D)⟩
  have hs : insert y (D.val i ∩ C.val i) ⊆ A.val i ∩ C.val i := by
    intro z hz
    change z ∈ turn x y D.val i ∩ C.val i
    rw [mem_inter,turn_mem]
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨by simpa using hx,hy⟩
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    have hn : z ≠ x := fun h => hx' (h ▸ hz')
    have hn' : z ≠ y := fun h => hy' (h ▸ hz)
    rwa [Equiv.swap_apply_of_ne_of_ne hn hn',and_iff_right hz]
  have hcard := (card_le_card hs).trans (hmax A hA)
  rw [card_insert_of_notMem (fun h => hy' (mem_inter.mp h).1)] at hcard
  omega

private lemma bernoulli_sq (X : Ω → ℝ) (hx : ∀ b, X b = 0 ∨ X b = 1)
    (hΩ : 0 < Fintype.card Ω) {s : ℝ} (hs : |s| ≤ 1/2) :
    let p := (∑ b, X b)/(Fintype.card Ω:ℝ)
    (∑ b, Real.exp (s*(X b-p))^2) ≤ Fintype.card Ω * (Real.exp (s^2/2))^2 := by
  intro p
  let N : ℝ := Fintype.card Ω
  have hn : 0 < N := by unfold N; exact_mod_cast hΩ
  have he : (∑ b, X b) = N*p := (mul_div_cancel₀ _ hn.ne').symm
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    constructor
    · exact div_nonneg (sum_nonneg fun b _ => by rcases hx b with h|h <;> simp [h]) hn.le
    apply (div_le_iff₀ hn).mpr
    have hu : ∑ b, X b ≤ ∑ _b : Ω, (1:ℝ) :=
      sum_le_sum fun b _ => by rcases hx b with h|h <;> simp [h]
    simpa [N] using hu
  have hi (b : Ω) : Real.exp (s*(X b-p))^2 ≤
      1 + 2*s*(X b-p) + 4*s^2*((1-2*p)*X b+p^2) := by
    have h1 : |X b-p| ≤ 1 := by
      rw [abs_le]
      rcases hx b with h|h <;> constructor <;> linarith [hp.1,hp.2]
    have h2 : |2*s*(X b-p)| ≤ 1 := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (mul_le_mul (by linarith : 2*|s| ≤ 1) h1 (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have hu := le_trans (le_abs_self _) (Real.abs_exp_sub_one_sub_id_le h2)
    have hs' : (X b-p)^2 = (1-2*p)*X b+p^2 := by rcases hx b with h|h <;> rw [h] <;> ring
    rw [sq,← Real.exp_add,← two_mul,← mul_assoc]
    linarith [congrArg (fun z : ℝ => 4*s^2*z) hs']
  apply (sum_le_sum (s := univ) (fun b _ => hi b)).trans
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_univ,mul_one,he]
  rw [show Real.exp (s^2/2)^2 = Real.exp (s^2) by rw [sq,← Real.exp_add]; congr 1; ring]
  change N + 2*s*(N*p-N*p) + 4*s^2*((1-2*p)*(N*p)+N*p^2) ≤ N * Real.exp (s^2)
  linarith [mul_nonneg (mul_nonneg hn.le (sq_nonneg s)) (sq_nonneg (2*p-1)),
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s^2)) hn.le]

private lemma count_hits (hF : regularF U F) {B : Assignment t} (hb : B ∈ F)
    (G : Finset (Finset ℕ)) : etaRV G B = ∑ i, etaInd G i B := by
  have hinj : Function.Injective B := by
    intro i j he
    by_contra hne
    obtain ⟨x,hx⟩ := (hF.1 B hb).1 i
    exact disjoint_left.mp ((hF.1 B hb).2 i j hne) hx (he ▸ hx)
  have hh : G ∩ univ.image B = (univ.filter (fun i => B i ∈ G)).image B := by
    ext e
    simp only [mem_inter,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨h,⟨i,rfl⟩⟩
      exact ⟨i,h,rfl⟩
    rintro ⟨i,h,rfl⟩
    exact ⟨h,i,rfl⟩
  unfold etaRV etaInd
  rw [hh,card_image_of_injective _ hinj,sum_boole]

private lemma hit_range (G : Finset (Finset ℕ)) (B : Assignment t) :
    0 ≤ etaRV G B ∧ etaRV G B ≤ t := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  have h := (card_le_card (show G ∩ univ.image B ⊆ univ.image B from inter_subset_right)).trans card_image_le
  rw [card_univ,Fintype.card_fin] at h
  unfold etaRV
  exact_mod_cast h

private lemma match_moment (ht : 1 ≤ t) (hF : regularF U F) (hne : F.Nonempty)
    (G : Finset (Finset ℕ)) {s : ℝ} (hs : |s| ≤ 1/2) :
    (∑ B ∈ F, Real.exp (s*(etaRV G B - unifExp F (etaRV G)))) ≤
      F.card * Real.exp (s^2/2*t) := by
  have hΩ : 0 < Fintype.card F := by simpa using card_pos.mpr hne
  let X := fun i (B : F) => etaInd G i B.val
  let p := fun i => (∑ B, X i B)/(Fintype.card F:ℝ)
  let f := fun i B => Real.exp (s*(X i B - p i))
  have hloc : localFactor (fun B : F => B.val) f := by
    intro i B C he
    simp only [f,X,etaInd,he]
  have h2 (i : Fin t) : (∑ B, f i B ^ 2) ≤ Fintype.card F * Real.exp (s^2/2)^2 := by
    apply bernoulli_sq (X i) _ hΩ hs
    intro B
    unfold X etaInd
    split <;> simp
  have hprod := factor_bound _ f hΩ hloc (fun i B => (Real.exp_pos _).le)
    (turns_transitive ht hF) _ (Real.exp_pos _).le h2
  have hp : ∑ i, p i = unifExp F (etaRV G) := by
    unfold p unifExp
    rw [← sum_div,sum_comm,Fintype.card_coe,← sum_attach F (etaRV G)]
    congr 1
    exact sum_congr rfl fun B _ => (count_hits hF B.property G).symm
  rw [Fintype.card_fin,Fintype.card_coe,← Real.exp_nat_mul,mul_comm (t:ℝ)] at hprod
  apply le_trans _ hprod
  rw [← sum_attach]
  apply sum_le_sum
  intro B _
  unfold f
  rw [← Real.exp_sum,← mul_sum,sum_sub_distrib,hp,count_hits hF B.property]

private lemma mean_range (hne : F.Nonempty) (G : Finset (Finset ℕ)) :
    0 ≤ unifExp F (etaRV G) ∧ unifExp F (etaRV G) ≤ t := by
  have hn : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hne
  unfold unifExp
  refine ⟨div_nonneg (sum_nonneg fun B _ => (hit_range G B).1) hn.le,?_⟩
  rw [div_le_iff₀ hn,mul_comm]
  have h : ∑ B ∈ F, etaRV G B ≤ ∑ _B ∈ F, (t:ℝ) := sum_le_sum fun B _ => (hit_range G B).2
  simpa only [sum_const,nsmul_eq_mul] using h

private lemma one_tail (ht : 1 ≤ t) (hF : regularF U F) (hne : F.Nonempty)
    (G : Finset (Finset ℕ)) {k : ℝ} (hk : 0 < k)
    (s : ℝ) (hs : s = 1 ∨ s = -1) (P : Assignment t → Prop) [DecidablePred P]
    (hP : ∀ B ∈ F, P B → k*t ≤ s*(etaRV G B - unifExp F (etaRV G))) :
    ((F.filter P).card:ℝ) ≤ Real.exp (-(3*k^2*t/8)) * F.card := by
  have htp : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
  by_cases h : k ≤ 1
  · let θ := s*k/2
    let a := k^2*t/2
    have hθ : |θ| ≤ 1/2 := by
      unfold θ
      rw [abs_le]
      rcases hs with rfl|rfl <;> constructor <;> linarith
    have hu := match_moment ht hF hne G hθ
    have hl : (∑ _B ∈ F.filter P, Real.exp a) ≤
        ∑ B ∈ F.filter P, Real.exp (θ*(etaRV G B-unifExp F (etaRV G))) := by
      apply sum_le_sum
      intro B hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      apply Real.exp_le_exp.mpr
      unfold a θ
      linarith [mul_le_mul_of_nonneg_left (hP B hb hb') hk.le]
    rw [sum_const,nsmul_eq_mul] at hl
    have hint := hl.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ F)
      (fun _ _ _ => (Real.exp_pos _).le)).trans hu)
    apply le_of_mul_le_mul_right _ (Real.exp_pos a)
    apply hint.trans
    rw [mul_right_comm,← Real.exp_add,mul_comm]
    have heq : θ^2/2*t = -(3*k^2*t/8)+a := by
      unfold θ a
      rcases hs with rfl|rfl <;> ring
    rw [heq]
  have hempty : F.filter P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have hh := hP B hb hb'
    obtain ⟨h1,h2⟩ := mean_range hne G
    obtain ⟨h3,h4⟩ := hit_range G B
    have h5 := mul_lt_mul_of_pos_right (lt_of_not_ge h) htp
    rcases hs with rfl|rfl <;> linarith
  rw [hempty,card_empty,Nat.cast_zero]
  positivity

private lemma two_tails (ht : 1 ≤ t) (hF : regularF U F) (hne : F.Nonempty)
    (G : Finset (Finset ℕ)) {k : ℝ} (hk : 0 < k) (P : Assignment t → Prop) [DecidablePred P]
    (hP : ∀ B ∈ F, P B → k*t ≤ |etaRV G B - unifExp F (etaRV G)|) :
    ((F.filter P).card:ℝ) ≤ 2*Real.exp (-(3*k^2*t/8)) * F.card := by
  let Q := fun (s : ℝ) (B : Assignment t) => k*t ≤ s*(etaRV G B - unifExp F (etaRV G))
  have hs : F.filter P ⊆ F.filter (Q 1) ∪ F.filter (Q (-1)) := by
    intro B hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    have h := hP B hb hb'
    simp only [mem_union,mem_filter,hb,true_and,Q,one_mul,neg_one_mul]
    rw [abs_eq_max_neg] at h
    exact le_max_iff.mp h
  have hc : ((F.filter P).card:ℝ) ≤ (F.filter (Q 1)).card + ((F.filter (Q (-1))).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have h1 := one_tail ht hF hne G hk 1 (.inl rfl) (Q 1) (fun _ _ h => h)
  have h2 := one_tail ht hF hne G hk (-1) (.inr rfl) (Q (-1)) (fun _ _ h => h)
  linarith

private lemma uniform_bound (F : Finset (Assignment t)) (P : Assignment t → Prop)
    [h : DecidablePred P] :
    unifProb F P = ((F.filter P).card:ℝ)/F.card := by
  unfold unifProb
  rw [Subsingleton.elim (Classical.decPred P) h]

private lemma matching_concentration (mean : claim_10) : claim_12 := by
  intro m l t hl ht hm G hG F α β hb
  let hF : regularF (Icc 1 m) F := initial_region hl
  let P := fun B : Assignment t => 2*β*Real.sqrt t ≤ |etaRV G B - α*t|
  rw [uniform_bound]
  by_cases hn : F.Nonempty
  · have hp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hn
    have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
    have he : unifExp F (etaRV G) = α*t := (mean m l t hl ht hm G hG).1
    let k := 2*β/Real.sqrt t
    have hk : 0 < k := by unfold k; positivity
    have heq : k*t = 2*β*Real.sqrt t := by
      unfold k
      rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
      linarith [congrArg (fun z : ℝ => 2*β*z) (Real.sq_sqrt ht'.le)]
    apply (div_le_iff₀ hp).mpr
    apply (two_tails ht hF hn G hk P (fun B _ h => by rw [he,heq]; exact h)).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hsq : k^2*t = 4*β^2 := by
      unfold k
      rw [div_pow,Real.sq_sqrt ht'.le,div_mul_cancel₀ _ ht'.ne']
      ring
    linarith [sq_nonneg β]
  rw [not_nonempty_iff_eq_empty.mp hn]
  simp
  positivity

-- Expose the location of one ground label at a time. The empty profile
-- records an unused label. Any other profile is a singleton.
private def profile (B : Assignment t) (x : ℕ) : Finset (Fin t) :=
  univ.filter fun i => x ∈ B i

private def child (F : Finset (Assignment t)) (x : ℕ) (R : Finset (Fin t)) :=
  F.filter fun B => profile B x = R

private lemma profile_mem (B : Assignment t) (x : ℕ) (i : Fin t) :
    i ∈ profile B x ↔ x ∈ B i := by simp [profile]

private lemma profile_turn (B : Assignment t) (x y z : ℕ) :
    profile (turn x y B) z = profile B (Equiv.swap x y z) := by
  ext
  rw [profile_mem,profile_mem,turn_mem]

private lemma child_regular (hF : regularF U F) (x : ℕ) (R : Finset (Fin t)) :
    regularF (U.erase x) (child F x R) := by
  refine ⟨fun B hb => hF.1 _ (mem_filter.mp hb).1,?_,?_⟩
  · intro B hb C hc i
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    obtain ⟨he,ho⟩ := hF.2.1 B hb C hc i
    refine ⟨he,?_⟩
    intro z hz
    by_cases h : z = x
    · subst z
      rw [← profile_mem,← profile_mem,hb',hc']
    exact ho z (fun hu => hz (mem_erase.mpr ⟨h,hu⟩))
  intro y hy z hz B hb
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  obtain ⟨hz',hz⟩ := mem_erase.mp hz
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  exact ⟨hF.2.2 y hy z hz B hb,by rw [profile_turn,Equiv.swap_apply_of_ne_of_ne hy'.symm hz'.symm,hb']⟩

private lemma block_room (hF : regularF U F) {B C : Assignment t} (hb : B ∈ F) (hc : C ∈ F)
    (i : Fin t) : (U ∩ B i).card = (U ∩ C i).card := by
  obtain ⟨he,ho⟩ := hF.2.1 B hb C hc i
  have ha : B i \ U = C i \ U := by
    ext z
    simp only [mem_sdiff]
    by_cases h : z ∈ U
    · simp [h]
    rw [ho z h]
  have h1 := card_sdiff_add_card_inter (B i) U
  have h2 := card_sdiff_add_card_inter (C i) U
  rw [ha,he,inter_comm (B i)] at h1
  rw [inter_comm (C i)] at h2
  omega

private lemma unused_room (hF : regularF U F) {B : Assignment t} (hb : B ∈ F) :
    (U.filter (fun z => profile B z = ∅)).card + (∑ i, (U ∩ B i).card) = U.card := by
  let f := fun i => U ∩ B i
  have hd : ((univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint f := by
    intro i _ j _ hij
    exact Disjoint.mono inter_subset_right inter_subset_right ((hF.1 B hb).2 i j hij)
  have he : U.filter (fun z => profile B z = ∅) = U \ (univ.biUnion f) := by
    ext z
    simp only [mem_filter,mem_sdiff,eq_empty_iff_forall_notMem,profile_mem,
      mem_biUnion,mem_univ,true_and,f,mem_inter]
    by_cases hz : z ∈ U <;> simp [hz]
  have hs : univ.biUnion f ⊆ U := by
    intro z hz
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hz
    exact (mem_inter.mp h).1
  rw [he,← card_biUnion hd,card_sdiff_add_card_eq_card hs]

private lemma same_room (hF : regularF U F) {B C : Assignment t} (hb : B ∈ F) (hc : C ∈ F)
    {x : ℕ} {R : Finset (Fin t)} (hr : profile C x = R) :
    (U.filter (fun y => profile B y = R)).card = (U.filter (fun y => profile C y = R)).card := by
  by_cases h : R.Nonempty
  · obtain ⟨i,hi⟩ := h
    have room (D : Assignment t) (hd : D ∈ F) (y : ℕ) (hy : i ∈ profile D y) :
        profile D y = {i} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hy)
      rw [card_singleton]
      apply card_le_one.mpr
      intro j hj k hk
      by_contra hn
      exact disjoint_left.mp ((hF.1 D hd).2 j k hn)
        ((profile_mem _ _ _).mp hj) ((profile_mem _ _ _).mp hk)
    have hri : R = {i} := hr.symm.trans (room C hc x (by rwa [hr]))
    have ff (D : Assignment t) (hd : D ∈ F) : U.filter (fun y => profile D y = R) = U ∩ D i := by
      ext y
      rw [mem_filter,mem_inter,← profile_mem]
      exact and_congr_right fun _ => ⟨fun h => h.symm ▸ hi,fun h => (room D hd y h).trans hri.symm⟩
    rw [ff B hb,ff C hc]
    exact block_room hF hb hc i
  rw [not_nonempty_iff_eq_empty.mp h]
  have hsum : ∑ i, (U ∩ B i).card = ∑ i, (U ∩ C i).card :=
    sum_congr rfl fun i _ => block_room hF hb hc i
  have h1 := unused_room hF hb
  have h2 := unused_room hF hc
  rw [hsum] at h1
  omega

private lemma turn_cost (ht : 1 ≤ t) (hF : regularF U F) (G : Finset (Finset ℕ))
    {B : Assignment t} (hb : B ∈ F) (x y : ℕ) :
    etaRV G (turn x y B) ≤ etaRV G B + 2 := by
  obtain ⟨i,j,h⟩ := two_indices ht hF B hb x y
  let D := turn x y B
  have hs : G ∩ univ.image D ⊆ (G ∩ univ.image B) ∪ {D i,D j} := by
    intro e he
    obtain ⟨he,he'⟩ := mem_inter.mp he
    obtain ⟨k,_,rfl⟩ := mem_image.mp he'
    apply mem_union.mpr
    by_cases hki : k = i
    · exact .inr (by simp [hki])
    by_cases hkj : k = j
    · exact .inr (by simp [hkj])
    exact .inl (mem_inter.mpr ⟨he,mem_image.mpr ⟨k,mem_univ _,h k hki hkj⟩⟩)
  have hh := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
  unfold etaRV
  exact_mod_cast hh

-- With y running over the free labels, swap x and y. Counting the
-- preimages in each row gives the same multiplicity, even for unused labels.
private lemma child_sum (hF : regularF U F) {x : ℕ} (hx : x ∈ U)
    (R : Finset (Fin t)) (X : Assignment t → ℝ) :
    U.card * (∑ B ∈ child F x R, X B) =
      ∑ B ∈ F, ∑ y ∈ U.filter (fun y => profile B y = R), X (turn x y B) := by
  simp only [sum_filter]
  rw [sum_comm]
  have heq : (U.card:ℝ) * (∑ B ∈ child F x R, X B) =
      ∑ _y ∈ U, ∑ B ∈ child F x R, X B := by rw [sum_const,nsmul_eq_mul]
  rw [heq]
  apply sum_congr rfl
  intro y hy
  rw [← sum_filter]
  apply sum_bij (fun B _ => turn x y B)
  · intro B hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hF.2.2 x hx y hy B hb,by rw [profile_turn,Equiv.swap_apply_right,hb']⟩
  · intro B _ C _ he
    simpa only [turn_twice] using congrArg (turn x y) he
  · intro B hb
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    exact ⟨turn x y B,mem_filter.mpr ⟨hF.2.2 x hx y hy B hb,
      by rw [profile_turn,Equiv.swap_apply_left,hb']⟩,turn_twice x y B⟩
  · intro B _
    rw [turn_twice]

private lemma child_mean (ht : 1 ≤ t) (hF : regularF U F) (G : Finset (Finset ℕ))
    {x : ℕ} (hx : x ∈ U) {R : Finset (Fin t)} (hn : (child F x R).Nonempty) :
    unifExp (child F x R) (etaRV G) ≤ unifExp F (etaRV G) + 2 := by
  obtain ⟨C,hC⟩ := hn
  have hn' : (0:ℝ) < (child F x R).card := by exact_mod_cast card_pos.mpr ⟨C,hC⟩
  obtain ⟨hc,hcr⟩ := mem_filter.mp hC
  let k : ℝ := (U.filter fun y => profile C y = R).card
  have hr (B : Assignment t) (hb : B ∈ F) :
      ((U.filter fun y => profile B y = R).card:ℝ) = k :=
    congrArg (Nat.cast : ℕ → ℝ) (same_room hF hb hc hcr)
  have hcard : (U.card:ℝ)*(child F x R).card = k*F.card := by
    have he := child_sum hF hx R (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at he
    rw [he]
    calc
      _ = ∑ _B ∈ F, k := sum_congr rfl hr
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have hub : (U.card:ℝ)*(∑ B ∈ child F x R, etaRV G B) ≤
      k*((∑ B ∈ F, etaRV G B) + F.card*2) := by
    rw [child_sum hF hx]
    calc
      _ ≤ ∑ B ∈ F, ∑ _y ∈ U.filter (fun y => profile B y = R), (etaRV G B+2) :=
        sum_le_sum fun B hb => sum_le_sum fun y _ => turn_cost ht hF G hb x y
      _ = ∑ B ∈ F, k*(etaRV G B+2) := by
        apply sum_congr rfl
        intro B hb
        rw [sum_const,nsmul_eq_mul,hr B hb]
      _ = _ := by rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hu : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  have hf : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr ⟨C,hc⟩
  unfold unifExp
  apply (div_le_iff₀ hn').mpr
  apply le_of_mul_le_mul_left _ hu
  apply hub.trans
  apply le_of_eq
  rw [mul_left_comm,hcard]
  field_simp

private def tall (G : Finset (Finset ℕ)) (C : ℝ) (B : Assignment t) :=
  4*C*t ≤ etaRV G B

private def middleBand (G : Finset (Finset ℕ)) (C : ℝ) (B : Assignment t) :=
  |etaRV G B-2*C*t| ≤ C*t

private lemma middle_enough (ht : 1 ≤ t) (hF : regularF U F) (hne : F.Nonempty)
    (G : Finset (Finset ℕ)) {C : ℝ} (hc : 0 < C) (hc' : C ≤ 1/2)
    (hbig : 16 ≤ C^2*t)
    (hl : 2*C*t-2 ≤ unifExp F (etaRV G)) (hu : unifExp F (etaRV G) ≤ 2*C*t) :
    (F.card:ℝ) ≤ 2*((F.filter (middleBand G C)).card:ℝ) := by
  have hct : 32 ≤ C*t := by
    linarith [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ C*t)]
  let k := 3*C/4
  have hbad (B : Assignment t) (_ : B ∈ F) (h : ¬middleBand G C B) :
      k*t ≤ |etaRV G B - unifExp F (etaRV G)| := by
    unfold middleBand at h
    unfold k
    rw [abs_le] at h
    rw [abs_eq_max_neg,le_max_iff]
    by_cases h' : -(C*t) ≤ etaRV G B-2*C*t
    · left
      linarith [lt_of_not_ge (fun h'' => h ⟨h',h''⟩)]
    · right; linarith
  have h := two_tails ht hF hne G (by unfold k; positivity : 0 < k)
    (fun B => ¬middleBand G C B) hbad
  have hexp : Real.exp (-(3*k^2*t/8)) ≤ 1/4 := by
    rw [Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    unfold k
    linarith [Real.add_one_le_exp (3*(3*C/4)^2*t/8)]
  have eq : ((F.filter (middleBand G C)).card:ℝ) +
      ((F.filter fun B => ¬middleBand G C B).card:ℝ) = F.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := F) (middleBand G C)
  linarith [mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg F.card)]

private lemma at_crossing (ht : 1 ≤ t) (hF : regularF U F) (hne : F.Nonempty)
    (G : Finset (Finset ℕ)) {C : ℝ} (hc : 0 < C) (hc' : C ≤ 1/2)
    (hbig : 16 ≤ C^2*t)
    (hl : 2*C*t-2 ≤ unifExp F (etaRV G)) (hu : unifExp F (etaRV G) ≤ 2*C*t) :
    ((F.filter (tall G C)).card:ℝ) ≤ 2 * Real.exp (-(C^2*t)/2) *
      ((F.filter (middleBand G C)).card:ℝ) := by
  have hm := middle_enough ht hF hne G hc hc' hbig hl hu
  have hh := one_tail ht hF hne G (by positivity : 0 < 2*C) 1 (.inl rfl) (tall G C)
    (fun B _ h => by unfold tall at h; linarith)
  have he : Real.exp (-(3*(2*C)^2*t/8)) ≤ Real.exp (-(C^2*t)/2) :=
    Real.exp_le_exp.mpr (by linarith)
  apply hh.trans
  apply (mul_le_mul he hm (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
  exact le_of_eq (by ring)

private lemma split_counts (F : Finset (Assignment t)) (x : ℕ) (P : Assignment t → Prop)
    [DecidablePred P] :
    ((F.filter P).card:ℝ) = ∑ R : Finset (Fin t), (((child F x R).filter P).card:ℝ) := by
  simp only [← sum_boole]
  exact (sum_fiberwise F (fun B => profile B x) (fun B => if P B then (1:ℝ) else 0)).symm

-- Stop splitting a cell as soon as its conditional mean crosses 2Ct-2.
-- The swap coupling bounds its overshoot by two. Every remaining cell
-- with no free labels has a deterministic count.
private lemma compare_counts (ht : 1 ≤ t) (hF : regularF U F)
    (G : Finset (Finset ℕ)) {C : ℝ} (hc : 0 < C) (hc' : C ≤ 1/2)
    (hbig : 16 ≤ C^2*t) (hu : unifExp F (etaRV G) ≤ 2*C*t) :
    ((F.filter (tall G C)).card:ℝ) ≤ 2 * Real.exp (-(C^2*t)/2) *
      ((F.filter (middleBand G C)).card:ℝ) := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    by_cases hne : F.Nonempty
    · by_cases hl : 2*C*t-2 ≤ unifExp F (etaRV G)
      · exact at_crossing ht hF hne G hc hc' hbig hl hu
      by_cases hU : U.Nonempty
      · obtain ⟨x,hx⟩ := hU
        rw [split_counts F x (tall G C),split_counts F x (middleBand G C),mul_sum]
        apply sum_le_sum
        intro R _
        by_cases hR : (child F x R).Nonempty
        · apply ih (U.erase x) (erase_ssubset hx) (child_regular hF x R)
          linarith [child_mean ht hF G hx hR]
        rw [not_nonempty_iff_eq_empty.mp hR]
        simp
      have he : F.filter (tall G C) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro B hb
        obtain ⟨hb,hhigh⟩ := mem_filter.mp hb
        have hall (A : Assignment t) (ha : A ∈ F) : A = B := by
          ext i z
          exact (hF.2.1 A ha B hb i).2 z (fun h => hU ⟨z,h⟩)
        have hsum : (∑ A ∈ F, etaRV G A) = ∑ _A ∈ F, etaRV G B :=
          sum_congr rfl fun A ha => congrArg (etaRV G) (hall A ha)
        have hmean : unifExp F (etaRV G) = etaRV G B := by
          have hp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hne
          unfold unifExp
          rw [hsum,sum_const,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hp.ne']
        unfold tall at hhigh
        linarith [show 0 ≤ C*t by positivity]
      rw [he,card_empty,Nat.cast_zero]
      positivity
    rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma matching_comparison (mean : claim_10) : claim_13 := by
  intro m l t hl ht hm G hG F α C hc hc' hα hbig
  have hF : regularF (Icc 1 m) F := initial_region hl
  have hu : unifExp F (etaRV G) ≤ 2*C*t := by
    have he : unifExp F (etaRV G) = α*t := (mean m l t hl ht hm G hG).1
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith : α ≤ 2*C) (Nat.cast_nonneg _)
  change unifProb F (tall G C) ≤ 2 * Real.exp (-(C^2*t)/2) * unifProb F (middleBand G C)
  rw [uniform_bound,uniform_bound,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (compare_counts ht hF G hc hc' hbig hu) (Nat.cast_nonneg _)

theorem prove_claim_12 : Audit.A3526.claim_12 :=
  matching_concentration Audit.A3526.prove_claim_10

theorem prove_claim_13 : Audit.A3526.claim_13 :=
  matching_comparison Audit.A3526.prove_claim_10

end Sub.S8384
