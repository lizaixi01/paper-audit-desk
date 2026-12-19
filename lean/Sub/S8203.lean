import Mathlib
import Audit.A3506

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8203

open Audit.A3506

open Real Finset

-- A Hall obstruction has a left set of size j+1, and a disjoint right
-- non-neighbour set of size n-j.  The two sizes sum to n+1.
private noncomputable def gap (n j : ℕ) : ℝ :=
  exp (-(2*log n/n) * (j+1 : ℕ) * (n-j : ℕ))

private noncomputable def unionTerm (n j : ℕ) : ℝ :=
  (n.choose (j+1) : ℝ) * n.choose j * gap n j

private noncomputable def majorant (n j : ℕ) : ℝ :=
  (exp 2 / n) * ((exp 2)^j / j.factorial)

private lemma chord {n j : ℕ} (hn : 0 < n) (hj : 2*j ≤ n) :
    exp (2*j/n * log n) ≤ 2*((j+1 : ℕ) : ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 2*(j:ℝ) ≤ n := by exact_mod_cast hj
  let t : ℝ := 2*j/n
  have h1 : t ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using h2)
  have h0 : 0 ≤ t := by unfold t; positivity
  have h := convexOn_exp.2 (Set.mem_univ (log n)) (Set.mem_univ 0)
    h0 (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_log hp,exp_zero,mul_one] at h
  have ht : t*n = (2:ℝ)*j := div_mul_cancel₀ _ hp.ne'
  push_cast
  change exp (t * log n) ≤ _
  linarith

private lemma gap_identity {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    gap n j = (exp (2*j/n * log n))^(j+1) / ((n:ℝ)^(j+1))^2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ)^(j+1) = exp (((j+1:ℕ):ℝ) * log n) := by
    rw [exp_nat_mul,exp_log hp]
  rw [gap,← exp_nat_mul,he,←exp_nat_mul,←exp_sub,Nat.cast_sub hj]
  congr 1
  push_cast
  field_simp
  ring

private lemma small_term {n j : ℕ} (hn : 0 < n) (hj : 2*j ≤ n) :
    unionTerm n j ≤ majorant n j := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hfac : 0 < ((j+1).factorial:ℝ) := by positivity
  have hfac' : 0 < (j.factorial:ℝ) := by positivity
  have hb := Real.pow_div_factorial_le_exp (2*((j+1 : ℕ):ℝ)) (by positivity) (j+1)
  rw [mul_comm 2,exp_nat_mul,pow_succ (exp 2) j] at hb
  unfold unionTerm
  rw [gap_identity hn (by omega)]
  calc
    _ ≤ ((n:ℝ)^(j+1) / (j+1).factorial) * ((n:ℝ)^j / j.factorial) *
        ((2*((j+1 : ℕ):ℝ))^(j+1) / ((n:ℝ)^(j+1))^2) := by
      gcongr
      · exact Nat.choose_le_pow_div _ _
      · exact Nat.choose_le_pow_div _ _
      · exact chord hn hj
    _ = ((2*((j+1 : ℕ):ℝ))^(j+1) / (j+1).factorial) / ((n:ℝ)*j.factorial) := by
      rw [pow_succ (n:ℝ)]
      field_simp
    _ ≤ ((exp 2)^j * exp 2) / ((n:ℝ)*j.factorial) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rwa [mul_comm 2]
    _ = majorant n j := by unfold majorant; ring

private lemma term_symm {n j : ℕ} (hj : j < n) :
    unionTerm n (n-1-j) = unionTerm n j := by
  have h₁ : n-1-j+1 = n-j := by omega
  have h₂ : n-1-j = n-(j+1) := by omega
  have h₃ : n-(n-1-j) = j+1 := by omega
  unfold unionTerm gap
  rw [h₃,h₁,h₂,Nat.choose_symm hj.le,Nat.choose_symm hj]
  rw [mul_comm (n.choose j : ℝ),mul_right_comm (-(2*log n/n))]

private lemma major_nonneg (n j : ℕ) : 0 ≤ majorant n j := by
  unfold majorant
  positivity

private noncomputable def errorCoeff : ℝ := 2 * exp 2 * exp (exp 2)

private lemma sum_bound {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, unionTerm n j) ≤ errorCoeff / n := by
  have hsum : (∑ j ∈ range n, majorant n j) ≤ (exp 2 / n) * exp (exp 2) := by
    unfold majorant
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (exp_pos _).le _) (by positivity)
  calc
    _ ≤ ∑ j ∈ range n, (majorant n j + majorant n (n-1-j)) := by
      refine sum_le_sum fun j hj => ?_
      have hjn := mem_range.mp hj
      by_cases h : 2*j ≤ n
      · exact le_add_of_le_of_nonneg (small_term hn h) (major_nonneg _ _)
      rw [←term_symm hjn]
      exact le_add_of_nonneg_of_le (major_nonneg _ _) (small_term hn (by omega))
    _ = (∑ j ∈ range n, majorant n j) + (∑ j ∈ range n, majorant n j) := by
      rw [sum_add_distrib,sum_range_reflect]
    _ ≤ (exp 2 / n) * exp (exp 2) + (exp 2 / n) * exp (exp 2) := add_le_add hsum hsum
    _ = _ := by unfold errorCoeff; ring

private abbrev Sample (k n : ℕ) := Fin k → Fin n → Bool

private def emptyBlock {k n : ℕ} (A : Finset (Fin k)) (T : Finset (Fin n))
    (B : Sample k n) : Prop := ∀ a ∈ A, ∀ b ∈ T, B a b ≠ true

private noncomputable def trial (p : ℝ) (x : Bool) := if x then p else 1-p

private lemma product_sum {k n : ℕ} (w : Fin k → Fin n → Bool → ℝ) :
    (∑ B : Sample k n, ∏ a, ∏ b, w a b (B a b)) =
      ∏ a, ∏ b, (w a b true + w a b false) := by
  rw [← Fintype.prod_sum (fun a (v : Fin n → Bool) => ∏ b, w a b (v b))]
  exact prod_congr rfl fun a _ => by rw [← Fintype.prod_sum (w a)]; simp

private lemma rect_prob {k n : ℕ} (A : Finset (Fin k)) (T : Finset (Fin n)) (p : ℝ) :
    bipProb (emptyBlock A T) p = (1-p)^(A.card*T.card) := by
  classical
  let w (a : Fin k) (b : Fin n) (z : Bool) :=
    if a ∈ A ∧ b ∈ T ∧ z = true then 0 else trial p z
  have hw (B : Sample k n) :
      (if emptyBlock A T B then ∏ a, ∏ b, trial p (B a b) else 0) =
        ∏ a, ∏ b, w a b (B a b) := by
    split
    next h =>
      refine prod_congr rfl fun a _ => prod_congr rfl fun b _ => ?_
      exact (ite_eq_right (show ¬ (a ∈ A ∧ b ∈ T ∧ B a b = true) from
        fun e => h a e.1 b e.2.1 e.2.2)).symm
    next h =>
      unfold emptyBlock at h
      push Not at h
      obtain ⟨a,ha,b,hb,he⟩ := h
      symm
      apply prod_eq_zero (mem_univ a)
      apply prod_eq_zero (mem_univ b)
      exact ite_eq_left ⟨ha,hb,he⟩
  have hsum (a : Fin k) :
      (∏ b, (w a b true + w a b false)) = if a ∈ A then (1-p)^T.card else 1 := by
    by_cases h : a ∈ A
    · rw [ite_eq_left h]
      calc
        _ = ∏ b, (if b ∈ T then 1-p else 1) := by
          exact prod_congr rfl fun b _ => by by_cases hb : b ∈ T <;> simp [w,h,hb,trial]
        _ = _ := by rw [prod_ite_mem]; simp
    · simp [w,h,trial]
  unfold bipProb
  rw [sum_filter]
  change (∑ B : Sample k n, if emptyBlock A T B then ∏ a, ∏ b, trial p (B a b) else 0) = _
  rw [sum_congr rfl (fun B _ => hw B),product_sum,prod_congr rfl (fun a _ => hsum a),
    prod_ite_mem,univ_inter,prod_const,← pow_mul,mul_comm T.card]

private lemma partition_prob {k n : ℕ} (P : Sample k n → Prop) (p : ℝ) :
    bipProb P p + bipProb (fun B => ¬ P B) p = 1 := by
  classical
  unfold bipProb
  rw [sum_filter_add_sum_filter_not]
  change (∑ B : Sample k n, ∏ a, ∏ b, trial p (B a b)) = _
  rw [product_sum (fun _ _ => trial p)]
  simp [trial]

private lemma weight_pos {k n : ℕ} (B : Sample k n) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ ∏ a, ∏ b, trial p (B a b) := by
  apply prod_nonneg
  intro a _
  apply prod_nonneg
  intro b _
  exact ite_nonneg hp (sub_nonneg.mpr hp')

private lemma prob_union {k n : ℕ} {ι : Type} (I : Finset ι)
    (P : Sample k n → Prop) (F : ι → Sample k n → Prop)
    (h : ∀ B, P B → ∃ i ∈ I, F i B)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    bipProb P p ≤ ∑ i ∈ I, bipProb (F i) p := by
  classical
  simp only [bipProb,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro B _
  have hn (i : ι) (_ : i ∈ I) :
      0 ≤ if F i B then ∏ a, ∏ b, trial p (B a b) else 0 :=
    ite_nonneg (weight_pos B hp hp') le_rfl
  split
  next hb =>
    obtain ⟨i,hi,he⟩ := h B hb
    have hh := single_le_sum hn hi
    rw [ite_eq_left he] at hh
    exact hh
  next => exact sum_nonneg hn

-- Clones sharing a centre have identical neighbourhoods. We use Hall
-- directly and charge every empty block only for its distinct centres.
private abbrev Slot {k : ℕ} (d : Fin k → ℕ) := Σ a, Fin (d a)

private def stars {k n : ℕ} (d : Fin k → ℕ) (B : Sample k n) : Prop :=
  ∃ w : ∀ i, Fin (d i) → Fin n, (∀ i j, B i (w i j) = true) ∧
    ∀ (i i' : Fin k) (j : Fin (d i)) (j' : Fin (d i')),
      w i j = w i' j' → i = i' ∧ j.val = j'.val

private def blocksAt {k : ℕ} (d : Fin k → ℕ) (n j : ℕ) :
    Finset (Finset (Slot d) × Finset (Fin n)) :=
  powersetCard (j+1) univ ×ˢ powersetCard (n-j) univ

private lemma hall_miss {k n : ℕ} {d : Fin k → ℕ} (hd : ∑ i, d i = n)
    (B : Sample k n) (hb : ¬ stars d B) :
    ∃ j ∈ range n, ∃ W ∈ blocksAt d n j, emptyBlock (W.1.image Sigma.fst) W.2 B := by
  classical
  let adj (x : Slot d) := univ.filter (fun b => B x.1 b = true)
  have hhall : ¬ (∀ S : Finset (Slot d), S.card ≤ (S.biUnion adj).card) := by
    intro h
    obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective adj).mp h
    apply hb
    refine ⟨fun i j => f ⟨i,j⟩, fun i j => (mem_filter.mp (hf' ⟨i,j⟩)).2, ?_⟩
    intro i i' j j' he
    have eq := hf he
    exact ⟨congrArg Sigma.fst eq,congrArg (fun x : Slot d => x.2.val) eq⟩
  push Not at hhall
  obtain ⟨S,hS⟩ := hhall
  have hsize : Fintype.card (Slot d) = n := by simp [Slot,Fintype.card_sigma,hd]
  have hs : S.card ≤ n := (card_le_univ S).trans hsize.le
  let j := S.card-1
  have h1 : j < n := by unfold j; omega
  have h2 : (S.biUnion adj).card ≤ j := by unfold j; omega
  have h3 : S.card = j+1 := by unfold j; omega
  have hsub : n-j ≤ ((S.biUnion adj)ᶜ).card := by
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq hsub
  refine ⟨j,mem_range.mpr h1,(S,T),mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,h3⟩,mem_powersetCard.mpr ⟨subset_univ _,ht'⟩⟩,?_⟩
  intro a ha b hbt he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact mem_compl.mp (ht hbt)
    (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩)

private lemma distinct_centres {k Δ : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, d i ≤ Δ) (S : Finset (Slot d)) :
    S.card ≤ Δ * (S.image Sigma.fst).card := by
  apply card_le_mul_card_image
  intro i _
  let v (x : Slot d) := x.2.val
  have hinj : Set.InjOn v ↑(S.filter (fun x => x.1 = i)) := by
    rintro ⟨a,x⟩ ha ⟨b,y⟩ hb he
    have ha' : a = i := (mem_filter.mp ha).2
    have hb' : b = i := (mem_filter.mp hb).2
    subst a
    subst b
    exact congrArg (Sigma.mk i) (Fin.ext he)
  rw [← card_image_of_injOn hinj]
  apply le_trans _ (card_range Δ).le
  apply card_le_card
  intro r hr
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  exact mem_range.mpr (lt_of_lt_of_le x.2.isLt (hd x.1))

private lemma block_bound {k n j Δ : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, d i ≤ Δ) (hn : 2 ≤ n) {p : ℝ}
    (hl : 2*Δ*log n/n ≤ p) (hp' : p ≤ 1)
    (W : Finset (Slot d) × Finset (Fin n)) (hw : W ∈ blocksAt d n j) :
    bipProb (emptyBlock (W.1.image Sigma.fst) W.2) p ≤ gap n j := by
  have hs := (mem_powersetCard.mp (mem_product.mp hw).1).2
  have ht := (mem_powersetCard.mp (mem_product.mp hw).2).2
  have hc := distinct_centres hd W.1
  rw [hs] at hc
  let m := (W.1.image Sigma.fst).card
  have hm : ((j+1:ℕ):ℝ) ≤ (Δ:ℝ)*m := by exact_mod_cast hc
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 ≤ 2*log (n:ℝ)/n := div_nonneg (mul_nonneg (by norm_num)
    (log_nonneg hn')) (by positivity)
  have hh : (2*log n/n) * ((j+1:ℕ):ℝ) ≤ m*p := by
    calc
      _ ≤ (2*log n/n) * ((Δ:ℝ)*m) := mul_le_mul_of_nonneg_left hm hr
      _ = m*(2*Δ*log n/n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  rw [rect_prob,ht]
  apply le_trans (exp_pow_aux p _ (sub_nonneg.mpr hp'))
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul]
  change -(((m:ℝ)*((n-j:ℕ):ℝ))*p) ≤ _
  linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (n-j))]

private lemma fail_bound {k n Δ : ℕ} {d : Fin k → ℕ}
    (hd : ∀ i, d i ≤ Δ) (hsize : ∑ i, d i = n) (hn : 2 ≤ n) {p : ℝ}
    (hl : 2*Δ*log n/n ≤ p) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    bipProb (fun B : Sample k n => ¬ stars d B) p ≤ errorCoeff / n := by
  let ob (j : ℕ) (B : Sample k n) :=
    ∃ W ∈ blocksAt d n j, emptyBlock (W.1.image Sigma.fst) W.2 B
  apply le_trans (prob_union (range n) _ ob (hall_miss hsize) hp hp')
  apply le_trans _ (sum_bound (by omega))
  refine sum_le_sum fun j hj => ?_
  refine le_trans (prob_union (blocksAt d n j) (ob j)
    (fun W => emptyBlock (W.1.image Sigma.fst) W.2) (fun _ h => h) hp hp') ?_
  calc
    _ ≤ ∑ _ ∈ blocksAt d n j, gap n j := sum_le_sum (block_bound hd hn hl hp')
    _ = unionTerm n j := by
      have hs : Fintype.card (Slot d) = n := by simp [Slot,Fintype.card_sigma,hsize]
      rw [sum_const,nsmul_eq_mul,blocksAt,card_product,card_powersetCard,card_powersetCard,
        card_univ,card_univ,hs,Fintype.card_fin,Nat.choose_symm (mem_range.mp hj).le,Nat.cast_mul]
      rfl

theorem prove_claim_5 : Audit.A3506.claim_5 := by
  intro Δ l k d p h
  obtain ⟨he,hl⟩ := h
  have ht : Filter.Tendsto (fun n => (l n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hl
  have hlim : Filter.Tendsto (fun n => 1-errorCoeff/(l n:ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_div_atTop errorCoeff)
  change Filter.Tendsto
    (fun n => bipProb (stars (n := l n) (d n)) (p n)) Filter.atTop (nhds 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [he] with n hn
    obtain ⟨hd,hs,h2,hL,hp,hp'⟩ := hn
    have hf := fail_bound (fun i => (hd i).2) hs h2 hL hp hp'
    have hu := partition_prob (stars (n := l n) (d n)) (p n)
    linarith
  · filter_upwards [he] with n hn
    obtain ⟨_,_,_,_,hp,hp'⟩ := hn
    have hu := partition_prob (stars (n := l n) (d n)) (p n)
    have hz : 0 ≤ bipProb (fun B : Sample (k n) (l n) => ¬ stars (d n) B) (p n) :=
      sum_nonneg fun B _ => weight_pos B hp hp'
    linarith

private abbrev Position (n : ℕ) := Fin n × Fin n
private abbrev Toss (n : ℕ) := Position n → Bool

private def cellKey {n : ℕ} (a b : Fin n) : Position n := (min a b, max a b)

private def picture {n : ℕ} (ω : Toss n) : Sample n n :=
  fun a b => if a = b then false else ω (cellKey a b)

private lemma picture_form {n : ℕ} (ω : Toss n) : isGraphForm (picture ω) := by
  refine ⟨fun a b => ?_,fun a => by simp [picture]⟩
  simp only [picture,cellKey,min_comm a b,max_comm a b,eq_comm (a := a)]

private noncomputable def mass {n : ℕ} (p : ℝ) (P : Toss n → Prop) := by
  classical
  exact ∑ ω ∈ univ.filter P, ∏ e, trial p (ω e)

private lemma mass_if {n : ℕ} (p : ℝ) (P : Toss n → Prop) [DecidablePred P] :
    mass p P = ∑ ω, if P ω then ∏ e, trial p (ω e) else 0 := by
  classical
  unfold mass
  rw [sum_filter]
  exact sum_congr rfl fun ω _ => by by_cases h : P ω <;> simp [h]

private lemma mass_all (n : ℕ) (p : ℝ) : mass p (fun _ : Toss n => True) = 1 := by
  classical
  rw [mass_if]
  simp only [ite_true]
  rw [←Fintype.prod_sum (fun _ : Position n => trial p)]
  simp [trial]

private lemma mass_mono {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {P Q : Toss n → Prop} (h : ∀ ω, P ω → Q ω) : mass p P ≤ mass p Q := by
  classical
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun ω hω => mem_filter.mpr ⟨mem_univ _,h ω (mem_filter.mp hω).2⟩
  · exact fun _ _ _ => prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp')

-- A symmetric graph is recovered from the coordinates above the diagonal;
-- unrestricted entries integrate to one.
private lemma law_point {n : ℕ} (p : ℝ) (B : Sample n n) (h : isGraphForm B) :
    mass p (fun ω => picture ω = B) = graphProb n p B := by
  classical
  let w (e : Position n) (z : Bool) :=
    if e ∈ edgePairs n ∧ z ≠ B e.1 e.2 then 0 else trial p z
  have eq (ω : Toss n) : picture ω = B ↔ ∀ e ∈ edgePairs n, ω e = B e.1 e.2 := by
    constructor
    · rintro rfl ⟨a,b⟩ he
      have hl : a < b := (mem_filter.mp he).2
      simp [picture,cellKey,hl.ne,min_eq_left hl.le,max_eq_right hl.le]
    · intro hs
      funext a b
      rcases lt_trichotomy a b with hl | rfl | hl
      · simpa [picture,cellKey,hl.ne,min_eq_left hl.le,max_eq_right hl.le] using
          hs (a,b) (by simp [edgePairs,hl])
      · simp [picture,h.2]
      · simp only [picture,ite_eq_right hl.ne.symm,cellKey,min_eq_right hl.le,max_eq_left hl.le]
        exact (hs (b,a) (by simp [edgePairs,hl])).trans (h.1 b a)
  have hpoint (ω : Toss n) :
      (if picture ω = B then ∏ e, trial p (ω e) else 0) = ∏ e, w e (ω e) := by
    split
    next he =>
      exact prod_congr rfl fun e _ => (ite_eq_right
        (show ¬ (e ∈ edgePairs n ∧ ω e ≠ B e.1 e.2) from
          fun h' => h'.2 ((eq ω).mp he e h'.1))).symm
    next he =>
      rw [eq] at he
      push Not at he
      obtain ⟨e,he,ht⟩ := he
      exact (prod_eq_zero (mem_univ e) (show w e (ω e) = 0 from ite_eq_left ⟨he,ht⟩)).symm
  have hcell (e : Position n) :
      (∑ z, w e z) = if e ∈ edgePairs n then trial p (B e.1 e.2) else 1 := by
    by_cases he : e ∈ edgePairs n <;> cases hb : B e.1 e.2 <;> simp [w,hb,he,trial]
  rw [mass_if,sum_congr rfl (fun ω _ => hpoint ω),← Fintype.prod_sum w,
    prod_congr rfl (fun e _ => hcell e),prod_ite_mem,univ_inter]
  rfl

private lemma graph_law {n : ℕ} (p : ℝ) (P : Sample n n → Prop) :
    gnProb P p = mass p (fun ω => P (picture ω)) := by
  classical
  unfold gnProb
  symm
  unfold mass
  rw [←sum_fiberwise_of_maps_to (t := univ.filter fun B => isGraphForm B ∧ P B)
    (g := @picture n) (fun ω hω =>
      mem_filter.mpr ⟨mem_univ _,picture_form ω,(mem_filter.mp hω).2⟩)]
  refine sum_congr rfl fun B hb => ?_
  obtain ⟨_,hf,hp⟩ := mem_filter.mp hb
  rw [←law_point p B hf]
  apply sum_congr _ fun _ _ => rfl
  ext ω
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun h => h.2,fun h => ⟨h.symm ▸ hp,h⟩⟩

private def toggle {n : ℕ} (e : Position n) : Toss n ≃ Toss n where
  toFun ω x := if x = e then !ω x else ω x
  invFun ω x := if x = e then !ω x else ω x
  left_inv ω := by funext x; by_cases h : x = e <;> simp [h]
  right_inv ω := by funext x; by_cases h : x = e <;> simp [h]

private lemma toggled {n : ℕ} {e x : Position n} (h : x ≠ e) (ω : Toss n) :
    toggle e ω x = ω x := ite_eq_right h

private noncomputable def coinWeight {n : ℕ} (p : ℝ) (ω : Toss n) : ℝ :=
  ∏ e, trial p (ω e)

private lemma coin_pos {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ω : Toss n) :
    0 ≤ coinWeight p ω :=
  prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp')

private noncomputable def loss (x : Bool) : ℝ := if x then 1/2 else 1

-- Revealing one fresh bit multiplies the conditional moment by its one-bit expectation.
-- Pairing outcomes that differ only at that coordinate avoids division by
-- the probability of a history (which may be zero).
private lemma fresh_coin {n : ℕ} (c : Bool → ℝ) (p : ℝ) (e : Position n) (f : Toss n → ℝ)
    (hf : ∀ ω, f (toggle e ω) = f ω) :
    (∑ ω, coinWeight p ω * f ω * c (ω e)) =
      (p*c true + (1-p)*c false) * ∑ ω, coinWeight p ω * f ω := by
  let L (ω : Toss n) := coinWeight p ω * f ω * c (ω e)
  let R (ω : Toss n) := coinWeight p ω * f ω
  have pair (ω : Toss n) :
      L ω + L (toggle e ω) = (p*c true + (1-p)*c false) * (R ω + R (toggle e ω)) := by
    have hprod : (∏ x ∈ univ.erase e, trial p (toggle e ω x)) =
        ∏ x ∈ univ.erase e, trial p (ω x) :=
      prod_congr rfl fun x hx => by rw [toggled (mem_erase.mp hx).1]
    have ht : toggle e ω e = !ω e := by simp [toggle]
    unfold L R coinWeight
    rw [hf,←mul_prod_erase _ (fun x => trial p (ω x)) (mem_univ e),
      ←mul_prod_erase _ (fun x => trial p (toggle e ω x)) (mem_univ e),hprod,ht]
    cases ω e <;> simp [trial] <;> ring
  have he := sum_congr (s₁ := univ) rfl (fun ω _ => pair ω)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,(toggle e).sum_comp L,(toggle e).sum_comp R] at he
  change (∑ ω, L ω) = (p*c true + (1-p)*c false) * ∑ ω, R ω
  linarith

open scoped Classical

private lemma coin_moment {n : ℕ} (c : Bool → ℝ) (p : ℝ) (P : Toss n → Prop) (D : Finset (Position n))
    (hf : ∀ e ∈ D, ∀ ω, P (toggle e ω) ↔ P ω) :
    (∑ ω ∈ univ.filter P, coinWeight p ω * ∏ e ∈ D, c (ω e)) =
      (p*c true + (1-p)*c false)^D.card * mass p P := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [mass,coinWeight]
  | @insert e D h ih =>
    let f (ω : Toss n) := if P ω then ∏ x ∈ D, c (ω x) else 0
    have he (ω : Toss n) : f (toggle e ω) = f ω := by
      have eq : (∏ x ∈ D, c (toggle e ω x)) = ∏ x ∈ D, c (ω x) := by
        apply prod_congr rfl
        intro x hx
        rw [toggled (show x ≠ e by rintro rfl; contradiction)]
      simp only [f,eq,hf e (mem_insert_self _ _)]
    have hih := ih fun i hi => hf i (mem_insert_of_mem hi)
    rw [card_insert_of_notMem h,pow_succ',mul_assoc,←hih]
    refine Eq.trans ?_ ((fresh_coin c p e f he).trans ?_)
    · rw [sum_filter]
      exact sum_congr rfl fun ω _ => by
        by_cases hh : P ω <;> simp [hh,f,prod_insert h]
        ring
    congr 1
    rw [sum_filter]
    exact sum_congr rfl fun ω _ => by by_cases hh : P ω <;> simp [hh,f]

private lemma fresh_moment {n : ℕ} (p : ℝ) (P : Toss n → Prop) (D : Finset (Position n))
    (hf : ∀ e ∈ D, ∀ ω, P (toggle e ω) ↔ P ω) :
    (∑ ω ∈ univ.filter P, coinWeight p ω * ∏ e ∈ D, loss (ω e)) =
      (1-p/2)^D.card * mass p P := by
  have h := coin_moment loss p P D hf
  rw [show p*loss true + (1-p)*loss false = 1-p/2 by simp [loss]; ring] at h
  exact h

private def hits {n : ℕ} (D : Finset (Position n)) (ω : Toss n) : ℕ :=
  (D.filter (fun e => ω e)).card

private lemma large_loss {n Δ : ℕ} {D : Finset (Position n)} {ω : Toss n}
    (h : hits D ω < Δ) :
    1 ≤ exp Δ * ∏ e ∈ D, loss (ω e) := by
  have he : (∏ e ∈ D, loss (ω e)) = (1/2 : ℝ)^(hits D ω) := by
    unfold hits loss
    rw [←prod_filter,prod_const]
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [he,one_div,inv_pow,← div_eq_mul_inv]
  apply (one_le_div (by positivity)).mpr
  calc
    _ ≤ exp 1 ^ (hits D ω) := pow_le_pow_left₀ (by norm_num) h2 _
    _ = exp (hits D ω) := by rw [← exp_nat_mul,mul_one]
    _ ≤ exp Δ := exp_le_exp.mpr (by exact_mod_cast h.le)

private lemma tail_moment {n Δ : ℕ} (P : Toss n → Prop) (D : Finset (Position n))
    (hf : ∀ e ∈ D, ∀ ω, P (toggle e ω) ↔ P ω)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mass p (fun ω => P ω ∧ hits D ω < Δ) ≤ exp Δ * (1-p/2)^D.card * mass p P := by
  rw [mul_assoc,←fresh_moment p P D hf,mul_sum]
  rw [mass_if,←mul_sum,sum_filter,mul_sum]
  apply sum_le_sum
  intro ω _
  by_cases hω : P ω
  · simp only [hω,true_and,ite_true]
    split
    next hh =>
      have hv := large_loss hh
      apply le_trans (le_mul_of_one_le_right (coin_pos hp hp' ω) hv)
      exact le_of_eq (by ring)
    next =>
      refine mul_nonneg (exp_pos _).le (mul_nonneg (coin_pos hp hp' ω)
        (prod_nonneg fun e _ => ?_))
      unfold loss
      split <;> norm_num
  · simp [hω]

private noncomputable def stepErr (n : ℕ) := exp 1 / (n:ℝ)^2

private lemma step_ineq {n Δ s : ℕ} {p : ℝ} (hn : 0 < n) (hp' : p ≤ 1)
    (hl : 3*Δ+5*log n ≤ s*p+1) :
    exp Δ * (1-p/2)^s ≤ stepErr n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog := log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  apply le_trans (mul_le_mul_of_nonneg_left
    (exp_pow_aux (p/2) s (by linarith)) (exp_pos Δ).le)
  rw [←exp_add,stepErr,show (n:ℝ)^2 = exp (2*log n) by rw [two_mul,exp_add,exp_log hn',sq],
    ←exp_sub]
  apply exp_le_exp.mpr
  linarith [Nat.cast_nonneg (α := ℝ) Δ]

private lemma mass_nonneg {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Toss n → Prop) : 0 ≤ mass p P :=
  sum_nonneg fun ω _ => coin_pos hp hp' ω

private lemma by_outcome {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (p : ℝ) (P : Toss n → Prop) (N : Toss n → α) :
    (∑ T, mass p (fun ω => P ω ∧ N ω = T)) = mass p P := by
  apply Eq.trans _ (sum_fiberwise (univ.filter P) N (coinWeight p))
  apply sum_congr rfl
  intro T _
  unfold mass
  apply sum_congr _ fun _ _ => rfl
  ext ω
  simp

private lemma split_outcome {n Δ : ℕ} {p r δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (P F : Toss n → Prop) (N : Toss n → Finset (Fin n))
    (hb : mass p (fun ω => P ω ∧ (N ω).card < Δ) ≤ δ * mass p P)
    (hg : ∀ T : Finset (Fin n), Δ ≤ T.card →
      mass p (fun ω => (P ω ∧ N ω = T) ∧ F ω) ≤ r * mass p (fun ω => P ω ∧ N ω = T)) :
    mass p (fun ω => P ω ∧ F ω) ≤ (δ+r) * mass p P := by
  rw [add_mul]
  apply le_trans _ (add_le_add_left hb _)
  rw [←by_outcome p (fun ω => P ω ∧ F ω) N,
      ←by_outcome p (fun ω => P ω ∧ (N ω).card < Δ) N,←by_outcome p P N,
      mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro T _
  by_cases h : Δ ≤ T.card
  · refine le_add_of_nonneg_of_le (mass_nonneg hp hp' _) ?_
    exact le_trans (mass_mono hp hp' (fun ω hω => ⟨⟨hω.1.1,hω.2⟩,hω.1.2⟩)) (hg T h)
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg hr (mass_nonneg hp hp' _))
    apply mass_mono hp hp'
    rintro ω ⟨⟨he,_⟩,hn⟩
    exact ⟨⟨he,by rw [hn]; omega⟩,hn⟩

private def fresh {n : ℕ} (P : Toss n → Prop) (Y : Finset (Fin n)) : Prop :=
  ∀ e : Position n, e.1 ∉ Y → e.2 ∉ Y → ∀ ω, P (toggle e ω) ↔ P ω

private def outcome {n : ℕ} (x : Fin n) (W : Finset (Fin n)) (ω : Toss n) :=
  W.filter (fun y => ω (cellKey x y))

private lemma key_injective {n : ℕ} (x : Fin n) : Function.Injective (cellKey x) := by
  intro y z he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp only [cellKey] at h1 h2
  rcases le_total x y with h | h <;> rcases le_total x z with g | g <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, g] at h1 h2 <;> grind

private lemma exposure_tail {n Δ : ℕ} {p : ℝ} (hn : 0 < n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) {P : Toss n → Prop} {Y W : Finset (Fin n)}
    (hf : fresh P Y) (x : Fin n) (hx : x ∉ Y) (hw : ∀ y ∈ W, y ∉ Y)
    (hsize : 3*Δ+5*log n ≤ W.card*p+1) :
    mass p (fun ω => P ω ∧ (outcome x W ω).card < Δ) ≤ stepErr n * mass p P := by
  let D := W.image (cellKey x)
  have he : D.card = W.card := card_image_of_injective _ (key_injective x)
  have hq (ω : Toss n) : (outcome x W ω).card = hits D ω := by
    unfold hits D outcome
    rw [filter_image,card_image_of_injective _ (key_injective x)]
  have hf' : ∀ e ∈ D, ∀ ω, P (toggle e ω) ↔ P ω := by
    intro e he'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he'
    rcases le_total x y with h | h
    · simpa [cellKey,min_eq_left h,max_eq_right h] using hf (x,y) hx (hw y hy)
    · simpa [cellKey,min_eq_right h,max_eq_left h] using hf (y,x) (hw y hy) hx
  simp only [hq]
  apply le_trans (tail_moment P D hf' hp hp')
  rw [he]
  exact mul_le_mul_of_nonneg_right (step_ineq hn hp' hsize) (mass_nonneg hp hp' _)

private lemma exposed {n : ℕ} {P : Toss n → Prop} {Y W : Finset (Fin n)}
    (hf : fresh P Y) (x : Fin n) (T : Finset (Fin n)) :
    fresh (fun ω => P ω ∧ outcome x W ω = T) (insert x Y) := by
  intro e h1 h2 ω
  rw [mem_insert,not_or] at h1 h2
  have hs : outcome x W (toggle e ω) = outcome x W ω := by
    apply filter_congr
    intro y _
    have hne : cellKey x y ≠ e := by
      intro he
      rcases le_total x y with h | h
      · exact h1.1 (by rw [←he]; exact min_eq_left h)
      · exact h2.1 (by rw [←he]; exact max_eq_left h)
    rw [toggled hne]
  simp only [hs,hf e h1.2 h2.2]

private structure RootData {m : ℕ} (F : SimpleGraph (Fin m)) where
  root : Fin m
  par : Fin m → Fin m
  edge : ∀ v, v ≠ root → F.Adj v (par v)
  down : ∀ v, v ≠ root → F.dist (par v) root < F.dist v root
  all_edges : ∀ a b, F.Adj a b →
    (a ≠ root ∧ par a = b) ∨ (b ≠ root ∧ par b = a)

private lemma root_exists {m : ℕ} (F : SimpleGraph (Fin m)) (ht : F.IsTree) :
    Nonempty (RootData F) := by
  classical
  obtain ⟨r⟩ := ht.connected.nonempty
  have prev (v : Fin m) : ∃ y, v ≠ r → F.Adj v y ∧ F.dist y r < F.dist v r := by
    by_cases h : v = r
    · exact ⟨v,fun he => (he h).elim⟩
    obtain ⟨p,hp⟩ := (ht.connected.preconnected v r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (h rfl).elim
    | @cons _ y _ a q =>
      exact ⟨y,fun _ => ⟨a,by
        rw [←hp,SimpleGraph.Walk.length_cons]
        exact Nat.lt_succ_of_le (SimpleGraph.dist_le q)⟩⟩
  choose par hp using prev
  let S : Finset (Fin m) := univ.erase r
  let f (v : Fin m) := s(v,par v)
  have hsub : S.image f ⊆ F.edgeFinset := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact SimpleGraph.mem_edgeFinset.mpr ((F.mem_edgeSet).mpr (hp v (mem_erase.mp hv).1).1)
  have hfi : Set.InjOn f ↑S := by
    intro v hv w hw he
    rcases Sym2.eq_iff.mp he with h | ⟨h1,h2⟩
    · exact h.1
    have h3 := (hp v (mem_erase.mp hv).1).2
    have h4 := (hp w (mem_erase.mp hw).1).2
    rw [h2] at h3
    rw [←h1] at h4
    exact False.elim (lt_asymm h3 h4)
  have heq : S.image f = F.edgeFinset := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hfi,show S = univ.erase r from rfl,card_erase_of_mem (mem_univ r),
      card_univ]
    have := ht.card_edgeFinset
    omega
  refine ⟨⟨r,par,fun v hv => (hp v hv).1,fun v hv => (hp v hv).2,?_⟩⟩
  intro a b hab
  have hem : s(a,b) ∈ S.image f := by rw [heq,SimpleGraph.mem_edgeFinset,F.mem_edgeSet]; exact hab
  obtain ⟨v,hv,he⟩ := mem_image.mp hem
  have hv' := (mem_erase.mp hv).1
  rcases Sym2.eq_iff.mp he with ⟨rfl,hpar⟩ | ⟨rfl,hpar⟩
  · exact Or.inl ⟨hv',hpar⟩
  · exact Or.inr ⟨hv',hpar⟩

private def placed {m : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (S : Finset (Fin m)) :=
  univ.filter fun v => v = R.root ∨ R.par v ∈ S

private lemma placed_iff {m : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (S : Finset (Fin m)) (v : Fin m) :
    v ∈ placed R S ↔ v = R.root ∨ R.par v ∈ S := by simp [placed]

private lemma next_vertex {m : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (S : Finset (Fin m)) (hs : S ≠ univ) :
    ∃ u ∈ placed R S, u ∉ S := by
  have hn : Sᶜ.Nonempty := by
    by_contra! he
    exact hs (eq_univ_of_forall fun x => by
      by_contra hx
      have hm : x ∈ Sᶜ := mem_compl.mpr hx
      rw [he] at hm
      exact notMem_empty x hm)
  obtain ⟨u,hu,hm⟩ := exists_min_image Sᶜ (fun v => F.dist v R.root) hn
  refine ⟨u,(placed_iff R S u).mpr ?_,mem_compl.mp hu⟩
  by_cases he : u = R.root
  · exact Or.inl he
  · exact Or.inr (by
      by_contra h
      exact (R.down u he).not_ge (hm _ (mem_compl.mpr h)))

private def fitted {m n : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (S : Finset (Fin m)) (f : Fin m → Fin n) (P : Toss n → Prop) : Prop :=
  ∀ ω, P ω → ∀ v ∈ placed R S, v ≠ R.root → picture ω (f (R.par v)) (f v) = true

private lemma placed_mono {m : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (S : Finset (Fin m)) (u : Fin m) :
    placed R S ⊆ placed R (insert u S) := by
  intro v hv
  exact (placed_iff _ _ _).mpr (((placed_iff _ _ _).mp hv).imp_right mem_insert_of_mem)

private lemma new_child {m : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    {S : Finset (Fin m)} {u v : Fin m}
    (hv : v ∈ placed R (insert u S) \ placed R S) : v ≠ R.root ∧ R.par v = u := by
  simp only [mem_sdiff,placed_iff,mem_insert] at hv
  tauto

private lemma grow {m n : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (S : Finset (Fin m)) (f : Fin m → Fin n) (P : Toss n → Prop)
    (hs : S ⊆ placed R S) (hinj : Set.InjOn f ↑(placed R S)) (hfit : fitted R S f P)
    (u : Fin m) (hu : u ∈ placed R S) (T : Finset (Fin n)) (ht : maxDeg F ≤ T.card)
    (hsub : T ⊆ ((placed R S).image f)ᶜ) :
    ∃ g : Fin m → Fin n, (∀ v ∈ placed R S, g v = f v) ∧
      Set.InjOn g ↑(placed R (insert u S)) ∧
      fitted R (insert u S) g (fun ω => P ω ∧
        outcome (f u) ((placed R S).image f)ᶜ ω = T) := by
  let X := placed R S
  let C := placed R (insert u S) \ X
  have hc : C.card ≤ degOf F u := by
    unfold degOf
    apply card_le_card
    intro v hv
    obtain ⟨hne,hpar⟩ := new_child R hv
    exact mem_filter.mpr ⟨mem_univ _,hpar ▸ (R.edge _ hne).symm⟩
  have hct : Fintype.card C ≤ Fintype.card T := by
    rw [Fintype.card_coe,Fintype.card_coe]
    exact hc.trans ((le_sup (f := degOf F) (mem_univ u)).trans ht)
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hct
  let g (v : Fin m) := if h : v ∈ C then (i ⟨v,h⟩).val else f v
  have old (v : Fin m) (hv : v ∈ X) : g v = f v :=
    dite_eq_right (fun he : v ∈ C => (mem_sdiff.mp he).2 hv)
  have new (v : Fin m) (hv : v ∈ C) : g v ∈ T := by
    simp only [g,dite_eq_left hv]
    exact (i ⟨v,hv⟩).2
  have sep (v w : Fin m) (hv : v ∈ X) (hw : w ∈ C) : g v ≠ g w := by
    intro he
    exact mem_compl.mp (hsub (new w hw))
      (mem_image.mpr ⟨v,hv,(old v hv).symm.trans he⟩)
  refine ⟨g,old,?_,?_⟩
  · intro v hv w hw he
    by_cases hvx : v ∈ X
    · by_cases hwx : w ∈ X
      · rw [old v hvx,old w hwx] at he
        exact hinj hvx hwx he
      exact (sep v w hvx (mem_sdiff.mpr ⟨hw,hwx⟩) he).elim
    have hvc : v ∈ C := mem_sdiff.mpr ⟨hv,hvx⟩
    by_cases hwx : w ∈ X
    · exact (sep w v hwx hvc he.symm).elim
    have hwc : w ∈ C := mem_sdiff.mpr ⟨hw,hwx⟩
    simp only [g,dite_eq_left hvc,dite_eq_left hwc] at he
    exact congrArg Subtype.val (i.injective (Subtype.ext he))
  · rintro ω ⟨hω,htω⟩ v hv hne
    by_cases hvo : v ∈ X
    · have hm := ((placed_iff R S v).mp hvo).resolve_left hne
      rw [old _ (hs hm),old _ hvo]
      exact hfit ω hω v hvo hne
    have hvc : v ∈ C := mem_sdiff.mpr ⟨hv,hvo⟩
    have hvT := new v hvc
    rw [←htω] at hvT
    rw [(new_child R hvc).2, picture,ite_eq_right (sep u v hu hvc),old _ hu]
    exact (mem_filter.mp hvT).2

private lemma finished {m n : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    (f : Fin m → Fin n) (P : Toss n → Prop) (hf : fitted R univ f P)
    (hinj : Set.InjOn f ↑(placed R univ)) (ω : Toss n) (hω : P ω) :
    containsCopy F (picture ω) := by
  have he (v : Fin m) : v ∈ placed R univ := (placed_iff _ _ _).mpr (.inr (mem_univ _))
  refine ⟨f,fun {a b} => hinj (he a) (he b),?_⟩
  intro a b hab
  rcases R.all_edges a b hab with ⟨ha,h⟩ | ⟨hb,h⟩
  · rw [(picture_form ω).1,←h]
    exact hf ω hω a (he _) ha
  · rw [←h]
    exact hf ω hω b (he _) hb

private lemma impossible_mass {n : ℕ} (p : ℝ) (P : Toss n → Prop) (h : ∀ ω, ¬P ω) :
    mass p P = 0 := by
  rw [mass_if]
  exact sum_eq_zero fun ω _ => ite_eq_right (h ω)

-- S records processed tree vertices, while placed R S also includes their
-- children.  On a fixed history P, the map f is injective on this larger
-- set. Bits away from the images of S remain fresh.
private lemma greedy {m n : ℕ} {F : SimpleGraph (Fin m)} (R : RootData F)
    {p : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hsize : 3*maxDeg F+5*log n ≤ (n-m : ℕ)*p+1)
    (r : ℕ) (S : Finset (Fin m)) (f : Fin m → Fin n) (P : Toss n → Prop)
    (hr : S.card + r = m) (hs : S ⊆ placed R S) (hinj : Set.InjOn f ↑(placed R S))
    (hfit : fitted R S f P) (hf : fresh P (S.image f)) :
    mass p (fun ω => P ω ∧ ¬ containsCopy F (picture ω)) ≤
      (r:ℝ) * stepErr n * mass p P := by
  induction r generalizing S f P with
  | zero =>
    have hu : S = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ,Fintype.card_fin]
      omega)
    subst S
    rw [impossible_mass _ _ (fun ω h => h.2 (finished R f P hfit hinj ω h.1))]
    simp
  | succ r ih =>
    have hnS : S ≠ univ := by
      rintro h
      rw [h,card_univ,Fintype.card_fin] at hr
      omega
    obtain ⟨u,hu,hu'⟩ := next_vertex R S hnS
    let W := ((placed R S).image f)ᶜ
    let N := outcome (f u) W
    have hx : f u ∉ S.image f := by
      intro h
      obtain ⟨v,hv,he⟩ := mem_image.mp h
      exact hu' ((hinj (hs hv) hu he) ▸ hv)
    have hw : ∀ y ∈ W, y ∉ S.image f :=
      fun y hy he => mem_compl.mp hy (image_mono f hs he)
    have hcard : n-m ≤ W.card := by
      have hl := card_le_univ (placed R S)
      rw [Fintype.card_fin] at hl
      unfold W
      rw [card_compl,Fintype.card_fin]
      exact Nat.sub_le_sub_left (card_image_le.trans hl) n
    have hb : mass p (fun ω => P ω ∧ (N ω).card < maxDeg F) ≤ stepErr n * mass p P := by
      apply exposure_tail hn hp hp' hf (f u) hx hw
      exact hsize.trans (add_le_add_left (mul_le_mul_of_nonneg_right
        (show ((n-m:ℕ):ℝ) ≤ W.card by exact_mod_cast hcard) hp) _)
    rw [show ((↑(r+1:ℕ) : ℝ)*stepErr n) = stepErr n + (r:ℝ)*stepErr n by push_cast; ring]
    have hr0 : 0 ≤ (r:ℝ)*stepErr n := by unfold stepErr; positivity
    refine split_outcome hp hp' hr0 P _ N hb ?_
    intro T ht
    by_cases he : ∃ ω, P ω ∧ N ω = T
    · obtain ⟨ω₀,_,hT⟩ := he
      have hsub : T ⊆ W := by rw [←hT]; exact filter_subset _ _
      obtain ⟨g,hg,hgi,hgp⟩ := grow R S f P hs hinj hfit u hu T ht hsub
      refine ih (insert u S) g (fun ω => P ω ∧ N ω = T) ?_ ?_ hgi hgp ?_
      · rw [card_insert_of_notMem hu']
        omega
      · exact (insert_subset hu hs).trans (placed_mono R S u)
      · rw [image_insert,hg u hu,image_congr (show ∀ v ∈ S, g v = f v from
          fun v hv => hg v (hs hv))]
        exact exposed hf (f u) T
    · rw [impossible_mass _ _ (fun ω h => he ⟨ω,h.1⟩)]
      exact mul_nonneg hr0 (mass_nonneg hp hp' _)

private lemma mass_partition {n : ℕ} (p : ℝ) (P : Toss n → Prop) :
    mass p P + mass p (fun ω => ¬ P ω) = 1 := by
  rw [←mass_all n p,mass_if,mass_if,mass_if,←sum_add_distrib]
  exact sum_congr rfl fun ω _ => by by_cases h : P ω <;> simp [h]

private lemma greedy_bound {m n : ℕ} {F : SimpleGraph (Fin m)} (ht : F.IsTree)
    {a p : ℝ} (hn : 0 < n) (han : 1 ≤ a*n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : |(m:ℝ) - (1-a)*n| ≤ 1)
    (hl : 3*maxDeg F+5*log n ≤ a*n*p) :
    1-exp 1/n ≤ gnProb (fun B : Sample n n => containsCopy F B) p ∧
      gnProb (fun B : Sample n n => containsCopy F B) p ≤ 1 := by
  have hm' := (abs_le.mp hm).2
  have hmn : (m:ℝ) ≤ n := by linarith
  have hsize : 3*maxDeg F+5*log n ≤ (n-m : ℕ)*p+1 := by
    rw [Nat.cast_sub (by exact_mod_cast hmn : m ≤ n)]
    linarith [mul_le_mul_of_nonneg_right hm' hp]
  obtain ⟨R⟩ := root_exists F ht
  let f (_ : Fin m) : Fin n := ⟨0,hn⟩
  have hfit : fitted R ∅ f (fun _ => True) := by
    intro ω _ v hv hne
    exact (notMem_empty _ (((placed_iff _ _ _).mp hv).resolve_left hne)).elim
  have hinj : Set.InjOn f ↑(placed R ∅) := by
    intro x hx y hy _
    have hx' : x = R.root := by simpa [placed_iff] using (show x ∈ placed R ∅ from hx)
    have hy' : y = R.root := by simpa [placed_iff] using (show y ∈ placed R ∅ from hy)
    exact hx'.trans hy'.symm
  have hfail := greedy R hn hp hp' hsize m ∅ f (fun _ => True) (by simp)
    (empty_subset _) hinj hfit (fun _ _ _ _ => Iff.rfl)
  simp only [true_and,mass_all,mul_one] at hfail
  have hem : (m:ℝ)*stepErr n ≤ exp 1 / n := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    apply le_trans (mul_le_mul_of_nonneg_right hmn (show 0 ≤ stepErr n by unfold stepErr; positivity))
    unfold stepErr
    exact le_of_eq (by field_simp)
  rw [graph_law]
  constructor
  · have he := mass_partition p (fun ω : Toss n => containsCopy F (picture ω))
    linarith
  · exact (mass_mono hp hp' (Q := fun _ => True) (fun _ _ => trivial)).trans (mass_all n p).le

theorem prove_claim_4 : Audit.A3506.claim_4 := by
  intro a ha _ ν F Δ p h
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun n : ℕ => 1-exp 1/(n:ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_div_atTop (exp 1))
  have he : ∀ᶠ (n : ℕ) in Filter.atTop,
      1-exp 1/(n:ℝ) ≤ gnProb (fun B : Sample n n => containsCopy (F n) B) (p n) ∧
      gnProb (fun B : Sample n n => containsCopy (F n) B) (p n) ≤ 1 := by
    filter_upwards [h,Filter.eventually_gt_atTop 0,
      ht.eventually (Filter.eventually_ge_atTop (1/a))] with n hn hn0 hna
    obtain ⟨hf,hd,hm,hl,hp,hp'⟩ := hn
    rw [←hd] at hl
    have han : 1 ≤ a*n := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hna
    exact greedy_bound hf hn0 han hp hp' hm hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (he.mono fun _ hn => hn.1) (he.mono fun _ hn => hn.2)

private def dominates {n : ℕ} (S W : Finset (Fin n)) (ω : Toss n) : Prop :=
  ∀ x ∈ W, outcome x S ω ≠ ∅

private lemma dom_fresh {n : ℕ} (S W : Finset (Fin n)) : fresh (dominates S W) W := by
  intro e h1 h2 ω
  have h (x : Fin n) (hx : x ∈ W) : outcome x S (toggle e ω) = ∅ ↔ outcome x S ω = ∅ := by
    have h0 : fresh (fun _ : Toss n => True) ∅ := fun _ _ _ _ => Iff.rfl
    have he := exposed (W := S) h0 x ∅ e
      (by simp; exact fun h => h1 (h.symm ▸ hx)) (by simp; exact fun h => h2 (h.symm ▸ hx)) ω
    simpa only [true_and] using he
  unfold dominates
  exact forall_congr' fun x => forall_congr' fun hx => not_congr (h x hx)

private lemma dom_prob {n : ℕ} (p : ℝ) (S W : Finset (Fin n)) (hd : ∀ y ∈ S, y ∉ W) :
    mass p (dominates S W) = (1-(1-p)^S.card)^W.card := by
  induction W using Finset.induction_on with
  | empty =>
    rw [show dominates S ∅ = fun _ => True by ext; simp [dominates],mass_all]
    simp
  | @insert x W hx ih =>
    have hd' (y : Fin n) (hy : y ∈ S) : y ∉ W := fun h => hd y hy (mem_insert_of_mem h)
    let D := S.image (cellKey x)
    let c (z : Bool) : ℝ := if z then 0 else 1
    have hf : ∀ e ∈ D, ∀ ω, dominates S W (toggle e ω) ↔ dominates S W ω := by
      intro e he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      rcases le_total x y with h | h
      · simpa [cellKey,min_eq_left h,max_eq_right h] using dom_fresh S W (x,y) hx (hd' y hy)
      · simpa [cellKey,min_eq_right h,max_eq_left h] using dom_fresh S W (y,x) (hd' y hy) hx
    have he (ω : Toss n) :
        (∏ e ∈ D, c (ω e)) = if outcome x S ω = ∅ then 1 else 0 := by
      unfold c D
      rw [←prod_filter,prod_const,filter_image,card_image_of_injective _ (key_injective x)]
      change (0:ℝ)^(outcome x S ω).card = _
      split
      next h => simp [h]
      next h => exact zero_pow (by simpa using h)
    have hcoin := coin_moment c p (dominates S W) D hf
    rw [show p*c true + (1-p)*c false = 1-p by simp [c],
      show D.card = S.card from card_image_of_injective _ (key_injective x)] at hcoin
    have hstep : mass p (dominates S (insert x W)) +
        (1-p)^S.card * mass p (dominates S W) = mass p (dominates S W) := by
      rw [←hcoin,mass_if,mass_if,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro ω _
      have hdom : dominates S (insert x W) ω ↔ outcome x S ω ≠ ∅ ∧ dominates S W ω := by
        simp [dominates]
      rw [he]
      by_cases ha : outcome x S ω = ∅ <;> by_cases hb : dominates S W ω <;>
        simp [ha,hb,hdom,coinWeight]
    rw [ih hd'] at hstep
    rw [card_insert_of_notMem hx,pow_succ']
    linarith

private lemma spine_dom {n Δ : ℕ} (hk : 0 < spineK n Δ) (hk' : spineK n Δ ≤ n)
    (ω : Toss n) (ht : containsCopy (spineTree n Δ) (picture ω)) :
    ∃ S ∈ powersetCard (spineK n Δ) (univ : Finset (Fin n)), dominates S Sᶜ ω := by
  obtain ⟨f,hf,he⟩ := ht
  let g (i : Fin (spineK n Δ)) := f (Fin.castLE hk' i)
  have hgi : Function.Injective g := by
    intro i j hij
    exact Fin.ext (congrArg (@Fin.val n) (hf hij))
  let S := univ.image g
  have hs : S.card = spineK n Δ := by rw [card_image_of_injective _ hgi,card_univ,Fintype.card_fin]
  refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,?_⟩
  intro x hx
  obtain ⟨v,rfl⟩ := Finite.surjective_of_injective hf x
  have hl : spineK n Δ ≤ v.val := by
    by_contra! h
    exact mem_compl.mp hx (mem_image.mpr ⟨⟨v.val,h⟩,mem_univ _,rfl⟩)
  have hb : leafBlock n Δ v.val < spineK n Δ := by
    simp only [leafBlock]
    split
    · omega
    next hd =>
      split
      next h =>
        have hj := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)).mpr h
        omega
      next => omega
  let b : Fin n := ⟨leafBlock n Δ v.val,hb.trans_le hk'⟩
  have had : (spineTree n Δ).Adj v b :=
    Or.inr (Or.inr ⟨by exact hb,hl,v.isLt,rfl⟩)
  have hmem : f b ∈ S := mem_image.mpr ⟨⟨_,hb⟩,mem_univ _,rfl⟩
  have hx' := he _ _ had
  rw [picture,ite_eq_right (hf.ne had.ne)] at hx'
  exact nonempty_iff_ne_empty.mp ⟨f b,mem_filter.mpr ⟨hmem,hx'⟩⟩

private lemma spine_bound {n Δ : ℕ} (hk : 0 < spineK n Δ) (hk' : spineK n Δ ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mass p (fun ω => containsCopy (spineTree n Δ) (picture (n := n) ω)) ≤
      (n:ℝ)^(spineK n Δ) * (1-(1-p)^(spineK n Δ))^(n-spineK n Δ) := by
  let k := spineK n Δ
  let I := powersetCard k (univ : Finset (Fin n))
  have hb : 0 ≤ 1-(1-p)^k :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  calc
    _ ≤ ∑ S ∈ I, mass p (dominates S Sᶜ) := by
      simp only [mass_if]
      rw [sum_comm]
      apply sum_le_sum
      intro ω _
      have hw (S : Finset (Fin n)) (_ : S ∈ I) :
          0 ≤ if dominates S Sᶜ ω then coinWeight p ω else 0 :=
        ite_nonneg (coin_pos hp hp' ω) le_rfl
      split
      next h =>
        obtain ⟨S,hS,he⟩ := spine_dom hk hk' ω h
        have hle := single_le_sum hw hS
        rw [ite_eq_left he] at hle
        exact hle
      next => exact sum_nonneg hw
    _ = ∑ _ ∈ I, (1-(1-p)^k)^(n-k) := by
      refine sum_congr rfl fun S hs => ?_
      have hc := (mem_powersetCard.mp hs).2
      rw [dom_prob p S Sᶜ (fun _ h => fun he => mem_compl.mp he h),
        card_compl,Fintype.card_fin,hc]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show I.card = n.choose k by
        rw [show I = powersetCard k (univ : Finset (Fin n)) from rfl,card_powersetCard,
          card_univ,Fintype.card_fin]]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hb _)
      exact_mod_cast (Nat.choose_le_pow n k)

private lemma spine_size {n Δ : ℕ} (hd : 8 ≤ Δ) (hnd : Δ ≤ n) :
    0 < spineK n Δ ∧ spineK n Δ * Δ ≤ 4*n ∧ 2*spineK n Δ ≤ n := by
  let k := spineK n Δ
  have he : k = (n+(Δ-2))/(Δ-1) := by
    unfold k spineK
    exact ite_eq_right (by omega)
  have hp : 0 < k := he.symm ▸ Nat.div_pos (by omega) (by omega)
  have hu : k*(Δ-1) ≤ n+(Δ-2) := he.symm ▸ Nat.div_mul_le_self _ _
  have hb : k*Δ ≤ 4*n := by
    have h := Nat.mul_le_mul_left k (show Δ ≤ 2*(Δ-1) by omega)
    rw [show k*(2*(Δ-1)) = 2*(k*(Δ-1)) by ring] at h
    omega
  have h8 := Nat.mul_le_mul_left k hd
  exact ⟨hp,hb,show 2*k ≤ n by omega⟩

private lemma avoid_prob {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (k : ℕ) :
    exp (-2*k*p) ≤ (1-p)^k := by
  have he : exp (-(2*p)) ≤ 1-p := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (2*p))
      (show 0 ≤ 1-p by linarith)]
  rw [show -2*(k:ℝ)*p = (k:ℝ)*(-(2*p)) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le he _

private lemma dom_estimate {k n : ℕ} {p : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (h : ((k:ℝ)+1)*log n * exp (2*k*p) ≤ (n:ℝ)-k) :
    (n:ℝ)^k * (1-(1-p)^k)^(n-k) ≤ 1/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 0 ≤ 1-(1-p)^k :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hlo : ((k:ℝ)+1)*log n ≤ ((n:ℝ)-k)*(1-p)^k := by
    have hw : 0 ≤ (n:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast hk)
    apply le_trans _ (mul_le_mul_of_nonneg_left (avoid_prob hp hp' k) hw)
    rw [show -2*(k:ℝ)*p = -(2*k*p) by ring,exp_neg,←div_eq_mul_inv]
    exact (le_div_iff₀ (exp_pos _)).mpr h
  apply le_trans (mul_le_mul_of_nonneg_left (exp_pow_aux _ _ hb) (by positivity))
  rw [show (n:ℝ)^k = exp (k*log n) by rw [exp_nat_mul,exp_log hn'],←exp_add,
    show (1:ℝ)/n = exp (-log n) by rw [exp_neg,exp_log hn',one_div]]
  apply exp_le_exp.mpr
  rw [Nat.cast_sub hk]
  linarith

private lemma exp_scale {x ε : ℝ} (he : 0 < ε) (hx : 1 ≤ x) (hb : 80/ε^2 ≤ x) :
    10*x ≤ exp (x*ε/2) := by
  have hg : 80 ≤ x*ε^2 := (div_le_iff₀ (by positivity)).mp hb
  have hpow := Real.pow_div_factorial_le_exp (x*ε/2) (by positivity) 2
  norm_num [Nat.factorial] at hpow
  nlinarith [mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ x)]

-- We take δ=min(1/2, ε/16). The room in this constant lets us use
-- (1-p)^k ≥ exp(-2kp), uniformly for all p in our range.
private lemma rare_spine {n Δ : ℕ} {ε δ p : ℝ} (hn : 0 < n)
    (hlog : 1 ≤ log n) (hbig : 80/ε^2 ≤ log n) (he : 0 < ε)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hδε : δ ≤ ε/16)
    (hd : (n:ℝ)^ε ≤ Δ) (hu : (Δ:ℝ) ≤ n/log n)
    (hpeq : p = δ*Δ*log n/n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mass p (fun ω : Toss n => containsCopy (spineTree n Δ) (picture ω)) ≤ 1/n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < log n := by linarith
  let M := exp (log n * ε / 2)
  have hM : 10*log n ≤ M := exp_scale he hlog hbig
  have hM' : M^2 ≤ (Δ:ℝ) := by
    unfold M
    rw [sq,←exp_add,show log n*ε/2+log n*ε/2 = log n * ε by ring,←rpow_def_of_pos hn']
    exact hd
  have h8 : 8 ≤ Δ := by
    have hr : (8:ℝ) ≤ Δ := by nlinarith
    exact_mod_cast hr
  have hdl := (le_div_iff₀ hpos).mp hu
  have hdn : (Δ:ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) Δ]
  have hp2 : p ≤ 1/2 := by
    rw [hpeq,div_le_iff₀ hn']
    linarith [mul_le_mul_of_nonneg_left hdl hδ.le,mul_le_mul_of_nonneg_right hδ' hn'.le]
  let k := spineK n Δ
  obtain ⟨hk,hkd,hk2⟩ := spine_size h8 (by exact_mod_cast hdn : Δ ≤ n)
  have hkn : k ≤ n := by unfold k; omega
  have hk' : (k:ℝ) * Δ ≤ 4*n := by exact_mod_cast hkd
  have hk2' : 2*(k:ℝ) ≤ n := by exact_mod_cast hk2
  apply le_trans (spine_bound hk hkn hp hp')
  apply dom_estimate hn hkn hp hp2
  have hkp : 2*(k:ℝ)*p ≤ log n * ε / 2 := by
    calc
      _ = (2*δ*log n)*(k*Δ:ℝ)/n := by rw [hpeq]; ring
      _ ≤ (2*δ*log n)*(4*n)/n := by gcongr
      _ = 8*δ*log n := by field_simp; ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hδε hpos.le]
  calc
    _ ≤ ((k:ℝ)+1)*log n*M := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hkp) (by positivity)
    _ ≤ ((k:ℝ)+1)*(Δ:ℝ)/10 := by
      have h1 : 10*log n*M ≤ Δ := by
        nlinarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ M from (exp_pos _).le)]
      linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (k:ℝ)+1 by positivity)]
    _ ≤ (n:ℝ)-k := by linarith

theorem prove_claim_2 : Audit.A3506.claim_2 := by
  intro ε he
  let δ := min (1/2 : ℝ) (ε/16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro Δ p h
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun n : ℕ => log n) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp ht
  have hlim : Filter.Tendsto (fun n : ℕ => 1-1/(n:ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (ht.const_div_atTop 1)
  let F (n : ℕ) := spineTree n (Δ n)
  have both : ∀ᶠ (n : ℕ) in Filter.atTop,
      1-1/(n:ℝ) ≤ gnProb (fun B : Sample n n => ¬ containsCopy (F n) B) (p n) ∧
      gnProb (fun B : Sample n n => ¬ containsCopy (F n) B) (p n) ≤ 1 := by
    filter_upwards [h,Filter.eventually_gt_atTop 0,hlog.eventually (Filter.eventually_ge_atTop 1),
      hlog.eventually (Filter.eventually_ge_atTop (80/ε^2))] with n h hn hl hb
    obtain ⟨hd,hu,hp0,hp,hp'⟩ := h
    let Q (ω : Toss n) := containsCopy (F n) (picture ω)
    have hr : mass (p n) Q ≤ 1/n :=
      rare_spine hn hl hb he hδ (min_le_left _ _) (min_le_right _ _) hd hu hp0 hp hp'
    rw [graph_law]
    change 1-1/(n:ℝ) ≤ mass (p n) (fun ω => ¬ Q ω) ∧ mass (p n) (fun ω => ¬ Q ω) ≤ 1
    have ht' := mass_partition (p n) Q
    have hq := mass_nonneg hp hp' Q
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

end Sub.S8203
