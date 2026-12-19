import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8522

open Audit.A4248

open Finset Real
open scoped Classical

private abbrev Bits (n : ℕ) := Fin n → Bool
private def chosen {n : ℕ} (b : Bits n) := univ.filter (fun i => b i)
private noncomputable def weight {n : ℕ} (p : ℝ) (b : Bits n) :=
  ∏ i, if b i then p else 1-p
private noncomputable def chance {n : ℕ} (p : ℝ) (P : Finset (Fin n) → Prop) :=
  ∑ b : Bits n, if P (chosen b) then weight p b else 0

variable {n s : ℕ} {p ν t d : ℝ}

private lemma union_estimate {ι : Type} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (P : Finset (Fin n) → Prop) (I : Finset ι) (A : ι → Finset (Fin n) → Prop)
    (h : ∀ X, P X → ∃ i ∈ I, A i X) :
    chance p P ≤ ∑ i ∈ I, chance p (A i) := by
  unfold chance
  rw [sum_comm (s := I)]
  apply sum_le_sum
  intro b _
  have hw : 0 ≤ weight p b := prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp')
  have hn (i : ι) (_ : i ∈ I) : 0 ≤ if A i (chosen b) then weight p b else 0 :=
    ite_nonneg hw le_rfl
  split
  next hb =>
    obtain ⟨i,hi,ha⟩ := h _ hb
    have he := single_le_sum hn hi
    rwa [ite_eq_left ha] at he
  next => exact sum_nonneg hn

private lemma prod_order {T : Finset (Fin n)} {f g : Fin n → ℝ}
    (h : ∀ i, 0 ≤ f i) (h' : ∀ i, f i ≤ g i) : T.prod f ≤ T.prod g := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul (h' _) ih (prod_nonneg fun j _ => h j) ((h i).trans (h' _))

private noncomputable def tilted (J D : Finset (Fin n)) (p r : ℝ)
    (i : Fin n) (b : Bool) : ℝ :=
  if i ∈ J ∧ b ≠ true then 0
  else (if b then p else 1-p) * (if i ∈ D ∧ b = true then exp r else 1)

private lemma tilt_prod {J : Finset (Fin n)} (D : Finset (Fin n)) (r p : ℝ)
    (b : Bits n) (h : J ⊆ chosen b) :
    (∏ i, tilted J D p r i (b i)) =
      weight p b * exp ((↑(D ∩ chosen b).card:ℝ)*r) := by
  have he (i : Fin n) : tilted J D p r i (b i) =
      (if b i then p else 1-p) * (if i ∈ D ∩ chosen b then exp r else 1) := by
    have hi : ¬(i ∈ J ∧ b i ≠ true) := fun h' => h'.2 (mem_filter.mp (h h'.1)).2
    rw [tilted,ite_eq_right hi]
    simp [chosen]
  simp only [he,prod_mul_distrib,weight,exp_nat_mul]
  rw [prod_ite_mem,univ_inter,prod_const]

private lemma tilt_sum (J D : Finset (Fin n)) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∑ b : Bits n, ∏ i, tilted J D p r i (b i)) ≤
      (p*exp r)^J.card * exp ((D.card:ℝ)*(p*(r+r^2))) := by
  let f (i : Fin n) := ∑ b, tilted J D p r i b
  let g (i : Fin n) := (if i ∈ J then p*exp r else 1) *
    (if i ∈ D then exp (p*(r+r^2)) else 1)
  have h0 (i : Fin n) : 0 ≤ f i := by
    apply sum_nonneg
    intro b _
    unfold tilted
    exact ite_nonneg le_rfl (mul_nonneg (ite_nonneg hp (sub_nonneg.mpr hp'))
      (ite_nonneg (exp_pos _).le zero_le_one))
  have h1 (i : Fin n) : f i ≤ g i := by
    have he := Real.one_le_exp hr.le
    have he' := Real.one_le_exp (show 0 ≤ p*(r+r^2) by positivity)
    unfold f g
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ J <;> by_cases hd : i ∈ D <;> simp [tilted,hi,hd]
    · exact le_mul_of_one_le_right (by positivity) he'
    · exact le_mul_of_one_le_right hp he
    · have h := Real.abs_exp_sub_one_sub_id_le (show |r| ≤ 1 by rwa [abs_of_pos hr])
      linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h) hp,
        Real.add_one_le_exp (p*(r+r^2))]
  rw [←Fintype.prod_sum (tilted J D p r)]
  apply le_trans (prod_order h0 h1)
  unfold g
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,univ_inter,univ_inter,prod_const,prod_const,
    exp_nat_mul]

private def miss (J D : Finset (Fin n)) (ν p d : ℝ) (X : Finset (Fin n)) :=
  J ⊆ X ∧ (1+ν)*p*d < ((D ∩ X).card:ℝ)

-- Requiring every point in J to be selected costs a factor p per
-- point. The exponential moment also accounts for the overlap J ∩ D.
private lemma one_fingerprint (J D : Finset (Fin n)) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hν : 0 < ν) (hν' : ν < 1) (hd : (D.card:ℝ) ≤ d) :
    chance p (miss J D ν p d) ≤
      (p*exp (ν/2))^J.card * exp (-(ν^2*p*d/4)) := by
  let r := ν/2
  have hr : 0 < r := by unfold r; positivity
  let c := exp ((1+ν)*p*d*r)
  have hmark : chance p (miss J D ν p d) * c ≤
      ∑ b : Bits n, ∏ i, tilted J D p r i (b i) := by
    rw [chance,sum_mul]
    apply sum_le_sum
    intro b _
    split
    next he =>
      obtain ⟨h1,h2⟩ := he
      rw [tilt_prod _ _ _ _ h1]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2.le hr.le))
        (prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp'))
    next =>
      rw [zero_mul]
      apply prod_nonneg
      intro i _
      unfold tilted
      exact ite_nonneg le_rfl (mul_nonneg (ite_nonneg hp (sub_nonneg.mpr hp'))
        (ite_nonneg (exp_pos _).le zero_le_one))
  apply le_of_mul_le_mul_right _ (show 0 < c from exp_pos _)
  refine hmark.trans ((tilt_sum J D hp hp' hr (by unfold r; linarith)).trans ?_)
  unfold c
  rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  exact le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) (le_of_eq (by unfold r; ring))

private abbrev RecordList (n : ℕ) := List (Finset (Fin n))
private def footprint (L : RecordList n) := L.toFinset.biUnion id

private lemma footprint_size (L : RecordList n) :
    (footprint L).card ≤ (L.map Finset.card).sum := by
  induction L with
  | nil => simp [footprint]
  | cons A L ih =>
    rw [footprint,List.toFinset_cons,biUnion_insert,List.map_cons,List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma list_bound (I : Finset (RecordList n)) (hlen : ∀ L ∈ I, L.length ≤ s)
    (A : Finset (Fin n)) :
    (I.filter fun L => footprint L = A).card ≤ 2^s * (2^s)^A.card := by
  let J := I.filter fun L => footprint L = A
  let P := insert none (A.powerset.image some)
  let f := fun (L : RecordList n) (i : Fin s) => L[i.val]?
  have hmap : Set.MapsTo f ↑J ↑(Fintype.piFinset (fun _ : Fin s => P)) := by
    intro L hL
    rw [mem_coe,Fintype.mem_piFinset]
    intro i
    unfold f
    cases h : L[i.val]? with
    | none => exact mem_insert_self _ _
    | some U =>
      refine mem_insert_of_mem (mem_image.mpr ⟨U,mem_powerset.mpr ?_,rfl⟩)
      rw [←(mem_filter.mp hL).2]
      exact fun x hx => mem_biUnion.mpr ⟨U,List.mem_toFinset.mpr (List.mem_of_getElem? h),hx⟩
  have hinj : Set.InjOn f ↑J := by
    intro L hL M hM h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < s
    · exact congrFun h ⟨i,hi⟩
    have h1 := hlen L (mem_filter.mp hL).1
    have h2 := hlen M (mem_filter.mp hM).1
    rw [List.getElem?_eq_none (by omega : L.length ≤ i),
      List.getElem?_eq_none (by omega : M.length ≤ i)]
  have hP : P.card ≤ 2*2^A.card := by
    have h := (card_insert_le none (A.powerset.image some)).trans
      (Nat.add_le_add_right card_image_le 1)
    rw [card_powerset] at h
    unfold P
    have : 0 < 2^A.card := by positivity
    omega
  apply le_trans (card_le_card_of_injOn f hmap hinj)
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact le_trans (Nat.pow_le_pow_left hP s)
    (by rw [mul_pow,←pow_mul,mul_comm A.card, pow_mul])

private lemma record_cost {q r : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 < q)
    (he : q*exp r = 2^s) (hν : 0 < ν) (hν' : ν < 1)
    (I : Finset (RecordList n)) (hlen : ∀ L ∈ I, L.length ≤ s)
    (ht : ∀ L ∈ I, ((footprint L).card:ℝ) ≤ t) :
    (∑ L ∈ I, (p*exp (ν/2))^(footprint L).card) ≤
      exp (s+(r+1)*t + n*(q*p)) := by
  have hbase : (2:ℝ)^s ≤ exp s := by
    rw [show exp s = exp 1 ^ s by rw [←exp_nat_mul,mul_one]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  have localCost (A : Finset (Fin n)) :
      (∑ L ∈ I with footprint L = A, (p*exp (ν/2))^(footprint L).card) ≤
        exp (s+(r+1)*t) * (q*p)^A.card := by
    by_cases ha : (A.card:ℝ) ≤ t
    · let J := I.filter fun L => footprint L = A
      have hj : (J.card:ℝ) ≤ 2^s * (2^s)^A.card := by
        unfold J
        exact_mod_cast list_bound I hlen A
      calc
        _ = (J.card:ℝ) * (p*exp (ν/2))^A.card := by
          rw [←nsmul_eq_mul,←sum_const]
          exact sum_congr rfl fun L hL => by rw [(mem_filter.mp hL).2]
        _ ≤ (exp s*(2^s)^A.card)*(p*exp (ν/2))^A.card :=
          mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_right hbase (by positivity)))
            (by positivity)
        _ = exp (s+(r+ν/2)*A.card)*(q*p)^A.card := by
          rw [←he,exp_add,mul_comm (r+ν/2),exp_nat_mul,exp_add]
          simp only [mul_pow]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact exp_le_exp.mpr (add_le_add_right
            (mul_le_mul (by linarith) ha (by positivity) (by positivity)) _)
    have hem : (I.filter fun L => footprint L = A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨hm,rfl⟩ := mem_filter.mp hL
      exact ha (ht L hm)
    rw [hem,sum_empty]
    positivity
  have hsum : (∑ A : Finset (Fin n), (q*p)^A.card) = (1+q*p)^n := by
    have h := Finset.prod_one_add (f := fun _ : Fin n => q*p) univ
    simpa only [prod_const,card_univ,Fintype.card_fin,powerset_univ] using h.symm
  rw [←sum_fiberwise I (@footprint n)]
  apply le_trans (sum_le_sum (s := univ) (fun A _ => localCost A))
  rw [←mul_sum,hsum,exp_add _ ((n:ℝ)*(q*p)),exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _

private lemma exponent_cost {q r : ℝ} (hν : 0 < ν) (_hr : 0 ≤ r)
    (ht : 1 ≤ t) (hp : 0 ≤ p) (hd : ν*n/2 ≤ d)
    (he : q = ν^3/64) (hb : ((s:ℝ)+r+1)*t ≤ q*p*n) :
    (s:ℝ)+(r+1)*t + n*(q*p) + -(ν^2*p*d/4) ≤ -(ν^2*p*d/32) := by
  subst q
  have hd' : 0 ≤ d := le_trans (by positivity) hd
  linarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ ν^2*p by positivity),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (s:ℝ) by positivity),
    show 0 ≤ ν^2*p*d by positivity]

private lemma bernoulli : claim_77 := by
  intro ν hν hν' s _
  let q := ν^3/64
  let r := log (2^s/q)
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := by
    have h := pow_le_one₀ hν.le hν'.le (n := 3)
    unfold q
    linarith
  have hr : 0 ≤ r := log_nonneg ((one_le_div hq).mpr
    (hq1.trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))
  have he : q*exp r = 2^s := by
    unfold r
    rw [exp_log (by positivity),mul_div_cancel₀ _ hq.ne']
  let φ := ((s:ℝ)+r+1)/q
  have hφ : 0 < φ := by unfold φ; positivity
  refine ⟨φ,hφ,?_⟩
  intro n hn F t p d ht hl hp' hd _ T D h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht0 : 0 < t := by linarith
  have hp : 0 ≤ p := le_trans (by positivity) hl
  have hb : ((s:ℝ)+r+1)*t ≤ q*p*n := by
    have h1 := (div_le_iff₀ hn').mp hl
    have h2 := mul_le_mul_of_nonneg_left h1 hq.le
    rw [←mul_assoc,show q*φ = s+r+1 from mul_div_cancel₀ _ hq.ne'] at h2
    linarith
  let I := F.image T
  let P (X : Finset (Fin n)) :=
    ∃ A ∈ F, A ⊆ X ∧ (1+ν)*p*d < ((D (T A) ∩ X).card : ℝ)
  let H (L : RecordList n) := miss (footprint L) (D L) ν p d
  have cover (X : Finset (Fin n)) (hx : P X) : ∃ L ∈ I, H L X := by
    obtain ⟨A,hA,hsub,hc⟩ := hx
    refine ⟨T A,mem_image_of_mem _ hA,?_,hc⟩
    intro x hx
    obtain ⟨U,hU,hu⟩ := mem_biUnion.mp hx
    exact hsub ((h A hA).1 U (List.mem_toFinset.mp hU) hu)
  have size (L : RecordList n) (hL : L ∈ I) :
      L.length ≤ s ∧ ((footprint L).card:ℝ) ≤ t ∧ ((D L).card:ℝ) ≤ d := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hL
    obtain ⟨_,h1,h2,h3⟩ := h A hA
    exact ⟨h1,(Nat.cast_le.mpr (footprint_size _)).trans h2,h3⟩
  change chance p P ≤ _
  refine le_trans (union_estimate hp hp' P I H cover) ?_
  calc
    _ ≤ ∑ L ∈ I, (p*exp (ν/2))^(footprint L).card * exp (-(ν^2*p*d/4)) :=
      sum_le_sum fun L hL => one_fingerprint _ _ hp hp' hν hν' (size L hL).2.2
    _ ≤ exp (s+(r+1)*t + n*(q*p)) * exp (-(ν^2*p*d/4)) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (record_cost hr hp hq he hν hν' I
        (fun L hL => (size L hL).1) (fun L hL => (size L hL).2.1)) (exp_pos _).le
    _ ≤ _ := by
      rw [←exp_add]
      apply exp_le_exp.mpr
      linarith [exponent_cost (q := q) hν hr ht hp hd rfl hb]

open Finset Classical

variable {n m l h : ℕ}

private def samples (n m : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard m

private lemma sample_count (n m : ℕ) : (samples n m).card = n.choose m := by
  simp [samples,card_powersetCard]

private lemma sample_around (A : Finset (Fin n)) (ha : A.card = l) (hm : l ≤ m) :
    ((samples n m).filter fun S => A ⊆ S).card = (n-l).choose (m-l) := by
  let W := (univ : Finset (Fin n)) \ A
  have hW : W.card = n-l := by
    rw [show W = _ from rfl, card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,ha]
  have hd {U : Finset (Fin n)} (hu : U ∈ W.powersetCard (m-l)) : Disjoint A U := by
    exact disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp ((mem_powersetCard.mp hu).1 hx')).2 hx
  calc
    _ = (W.powersetCard (m-l)).card := by
      symm
      apply card_bij (fun U _ => A ∪ U)
      · intro U hU
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,subset_union_left⟩
        rw [card_union_of_disjoint (hd hU),ha,(mem_powersetCard.mp hU).2,Nat.add_sub_of_le hm]
      · intro U hU V hV he
        rw [← union_sdiff_cancel_left (hd hU), ← union_sdiff_cancel_left (hd hV), he]
      intro S hS
      obtain ⟨h0,hsub⟩ := mem_filter.mp hS
      refine ⟨S \ A,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hsub⟩
      · exact sdiff_subset_sdiff (subset_univ _) Subset.rfl
      rw [card_sdiff_of_subset hsub,ha,(mem_powersetCard.mp h0).2]
    _ = _ := by rw [card_powersetCard,hW]

private def loadOn {α : Type} (Y : Finset α) (s : α → Finset (Fin n)) (M : Finset (Fin n)) : ℝ :=
  ((Y.filter (fun y => s y ⊆ M)).card : ℝ)

private lemma uniform_load {α : Type} (Y : Finset α) (s : α → Finset (Fin n))
    (hs : ∀ y ∈ Y, (s y).card = l) (m : ℕ) :
    (∑ M ∈ samples n m, loadOn Y s M) * (n.choose l : ℝ) =
      (Y.card : ℝ) * (n.choose m : ℝ) * (m.choose l : ℝ) := by
  rcases le_or_gt l m with hm|hm
  · have htotal : (∑ M ∈ samples n m, loadOn Y s M) = (Y.card:ℝ) * (↑((n-l).choose (m-l)):ℝ) := by
      have hs' (M : Finset (Fin n)) :
          loadOn Y s M = ∑ y ∈ Y, if s y ⊆ M then (1:ℝ) else 0 := by
        rw [←sum_filter]
        simp [loadOn]
      simp_rw [hs']
      rw [sum_comm]
      calc
        _ = ∑ _ ∈ Y, (↑((n-l).choose (m-l)):ℝ) := by
          refine sum_congr rfl fun y hy => ?_
          rw [←sum_filter, sum_const,nsmul_eq_mul,mul_one,sample_around _ (hs y hy) hm]
        _ = _ := by simp
    rw [htotal,mul_assoc,mul_assoc (Y.card:ℝ),mul_comm (↑((n-l).choose (m-l)):ℝ)]
    exact congrArg ((Y.card:ℝ) * ·) (by exact_mod_cast (Nat.choose_mul (n := n) hm).symm)
  have hz (M : Finset (Fin n)) (hM : M ∈ samples n m) : loadOn Y s M = 0 := by
    have h0 : Y.filter (fun y => s y ⊆ M) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy',hsub⟩ := mem_filter.mp hy
      have hh := card_le_card hsub
      rw [hs y hy',(mem_powersetCard.mp hM).2] at hh
      exact hm.not_ge hh
    simp [loadOn,h0]
  rw [sum_eq_zero hz, Nat.choose_eq_zero_of_lt hm]
  simp

private noncomputable def rareRate (m h : ℕ) (δ : ℝ) : ℝ :=
  δ / ((2:ℝ)^h * h.factorial * ((m.choose h:ℝ) + 1))

private lemma rare_pos (m h : ℕ) {δ : ℝ} (hd : 0 < δ) : 0 < rareRate m h δ := by
  have hp : 0 < (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos h
  unfold rareRate
  positivity

private lemma scale_bound (hn : 2*h ≤ n) :
    (n:ℝ)^h ≤ (2:ℝ)^h * h.factorial * (n.choose h:ℝ) := by
  have hh : (n:ℝ) ≤ 2 * ((n+1-h:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n+1-h) by omega)
  calc
    _ ≤ (2 * ((n+1-h:ℕ):ℝ))^h := pow_le_pow_left₀ (Nat.cast_nonneg n) hh _
    _ = (2:ℝ)^h * (((n+1-h:ℕ):ℝ)^h) := mul_pow _ _ _
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm]
      exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos h : 0 < (h.factorial:ℝ))).mp
        (Nat.pow_le_choose h n)

private lemma rare_load {α : Type} (Y : Finset α) (s : α → Finset (Fin n))
    (hs : ∀ y ∈ Y, (s y).card = h) (m : ℕ) (hn : 2*h ≤ n)
    {δ : ℝ} (hd : 0 < δ) (hy : (Y.card:ℝ) ≤ rareRate m h δ * (n:ℝ)^h) :
    (∑ M ∈ samples n m, loadOn Y s M) ≤ δ * (n.choose m:ℝ) := by
  have hp := rare_pos m h hd
  have hh := hy.trans (mul_le_mul_of_nonneg_left (scale_bound hn) hp.le)
  have hx : rareRate m h δ * ((2:ℝ)^h * h.factorial) * (m.choose h:ℝ) ≤ δ := by
    have ht : 0 < (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [mul_assoc]
    unfold rareRate
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
    linarith
  apply le_of_mul_le_mul_right _ (by exact_mod_cast Nat.choose_pos (show h ≤ n by omega) :
    0 < (n.choose h:ℝ))
  rw [uniform_load Y s hs]
  calc
    _ ≤ (rareRate m h δ * ((2:ℝ)^h * h.factorial * (n.choose h:ℝ))) * n.choose m *
        m.choose h := by gcongr
    _ = (rareRate m h δ * ((2:ℝ)^h * h.factorial) * m.choose h) * n.choose m *
        n.choose h := by ring
    _ ≤ _ := by gcongr

private noncomputable def occurrences (H : STEdges h)
    (P : (Fin h ↪ Fin n) → Prop) [DecidablePred P] : Finset (Finset (Fin n) × STEdges n) := by
  classical
  exact (univ.filter P).image (fun f => (univ.map f, stCopyEdges H f))

private lemma occurrence_size (H : STEdges h) (P : (Fin h ↪ Fin n) → Prop) [DecidablePred P] :
    ∀ t ∈ occurrences H P, t.1.card = h := by
  intro t ht
  obtain ⟨f,_,rfl⟩ := mem_image.mp ht
  simp

private lemma occurrence_inside (H : STEdges h) (P : (Fin h ↪ Fin n) → Prop) [DecidablePred P]
    (f : Fin m ↪ Fin n) (g : Fin h ↪ Fin m) (hg : P (g.trans f)) :
    1 ≤ loadOn (occurrences H P) Prod.fst (univ.map f) := by
  have hs : (univ.map (g.trans f)) ⊆ univ.map f := by
    rw [← Finset.map_map]
    exact map_subset_map.mpr (subset_univ _)
  have ht : ((univ.map (g.trans f)), stCopyEdges H (g.trans f)) ∈ occurrences H P :=
    mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hg⟩,rfl⟩
  unfold loadOn
  exact_mod_cast (Nat.succ_le_of_lt (card_pos.mpr ⟨_, mem_filter.mpr ⟨ht,hs⟩⟩))

private lemma get_part {A : Finset (Fin n)} (e : Fin m ↪ Fin n)
    (ha : A ⊆ univ.map e) : ∃ B : Finset (Fin m), B.map e = A := by
  refine ⟨univ.filter (fun a => e a ∈ A), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp ha).2
  intro hx
  obtain ⟨a,_,rfl⟩ := mem_map.mp (ha hx)
  exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩

private def pulledEdges (e : Fin m ↪ Fin n) (C : STEdges n) : STEdges m :=
  univ.filter (fun a => a.map e ∈ C)

private lemma pulled_size (e : Fin m ↪ Fin n) (C : STEdges n) :
    loadOn C id (univ.map e) = ((pulledEdges e C).card : ℝ) := by
  unfold loadOn
  congr 1
  symm
  apply card_bij (fun a _ => a.map e)
  · intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).2, map_subset_map.mpr (subset_univ a)⟩
  · exact fun _ _ _ _ he => map_injective e he
  intro a ha
  obtain ⟨b,hb⟩ := get_part e (A := a) (mem_filter.mp ha).2
  exact ⟨b,mem_filter.mpr ⟨mem_univ _,hb.symm ▸ (mem_filter.mp ha).1⟩,hb⟩

private lemma pulled_uniform (e : Fin m ↪ Fin n) {C : STEdges n} (hc : stℓGraph l C) :
    stℓGraph l (pulledEdges e C) := by
  intro a ha
  simpa using hc _ (mem_filter.mp ha).2

private lemma pulled_copy (e : Fin m ↪ Fin n) {C : STEdges n} (H : STEdges h)
    (g : Fin h ↪ Fin m) (hsub : stCopyEdges H g ⊆ pulledEdges e C) :
    stCopyEdges H (g.trans e) ⊆ C := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
  have ht : b.map g ∈ stCopyEdges H g := mem_map.mpr ⟨b,hb,rfl⟩
  have he : (b.map g).map e ∈ C := (mem_filter.mp (hsub ht)).2
  rw [map_map] at he
  exact he

private noncomputable def extremal (H : STEdges h) (m l : ℕ) : ℕ :=
  (((samples m l).powerset).filter (stHFree H)).sup Finset.card

private noncomputable def density (H : STEdges h) (l : ℕ) : ℝ :=
  sInf (Set.range (fun j : ℕ => (extremal H (j+l) l:ℝ) / (↑((j+l).choose l):ℝ)))

private lemma density_nonneg (H : STEdges h) (l : ℕ) : 0 ≤ density H l := by
  apply Real.sInf_nonneg
  rintro _ ⟨i,rfl⟩
  positivity

private lemma small_sample (H : STEdges h) {C : STEdges n} (hc : stℓGraph l C)
    (S : Finset (Fin n)) (hS : S.card = m) {a : ℝ} (ha : 0 ≤ a)
    (hh : (extremal H m l:ℝ) ≤ a * m.choose l) :
    loadOn C id S ≤ (a + loadOn (occurrences H (fun g => stCopyEdges H g ⊆ C))
      Prod.fst S) * m.choose l := by
  let f := (S.orderEmbOfFin hS).toEmbedding
  have hf : univ.map f = S := map_orderEmbOfFin_univ S hS
  let D := pulledEdges f C
  have he : loadOn C id S = (D.card : ℝ) := hf ▸ pulled_size f C
  rw [he]
  have hd : D ⊆ samples m l := fun b hb =>
    mem_powersetCard.mpr ⟨subset_univ _,pulled_uniform f hc b hb⟩
  by_cases hfree : stHFree H D
  · have hb : D.card ≤ extremal H m l :=
      le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hd,hfree⟩)
    refine le_trans ((show (D.card:ℝ) ≤ extremal H m l by exact_mod_cast hb).trans hh) ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  obtain ⟨g,hg⟩ := not_forall.mp hfree
  have hocc := occurrence_inside H (fun e => stCopyEdges H e ⊆ C) f g
    (pulled_copy f H g (not_not.mp hg))
  rw [hf] at hocc
  have hsize := card_le_card hd
  rw [sample_count] at hsize
  refine le_trans (show (D.card:ℝ) ≤ m.choose l by exact_mod_cast hsize) ?_
  exact le_mul_of_one_le_left (by positivity) (hocc.trans (le_add_of_nonneg_left ha))

private lemma super73 : claim_73 := by
  intro h l H _ _ ε hε
  have he : 0 < ε/2 := by positivity
  let D := density H l
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun j : ℕ => (extremal H (j+l) l:ℝ) / (↑((j+l).choose l):ℝ)))
    (show D < D + ε/2 by linarith)
  let m := j+l
  have hm : 0 < (m.choose l : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  have hh : (extremal H m l:ℝ) ≤ (D+ε/2) * m.choose l := ((div_lt_iff₀ hm).mp hj).le
  refine ⟨max m (2*h), rareRate m h (ε/2), rare_pos m h he, ?_⟩
  intro n hn C hc hsmall
  let Y := occurrences H (fun g => stCopyEdges H g ⊆ C)
  have hw : (Y.card:ℝ) ≤ rareRate m h (ε/2) * (n:ℝ)^h := hsmall
  have hb := rare_load Y Prod.fst (occurrence_size _ _) m (le_of_max_le_right hn) he hw
  have hbound :
      (∑ S ∈ samples n m, loadOn C id S) ≤
        (D+ε) * (n.choose m:ℝ) * m.choose l := by
    calc
      _ ≤ ∑ S ∈ samples n m, ((D+ε/2) + loadOn Y Prod.fst S) * m.choose l := by
        refine sum_le_sum fun S hs => small_sample H hc S (mem_powersetCard.mp hs).2
          (add_nonneg (density_nonneg H l) he.le) hh
      _ = ((n.choose m:ℝ)*(D+ε/2) + ∑ S ∈ samples n m, loadOn Y Prod.fst S) * m.choose l := by
        rw [← Finset.sum_mul, sum_add_distrib,sum_const,nsmul_eq_mul,sample_count]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hb]) hm.le
  have hp : 0 < (n.choose m:ℝ) := by exact_mod_cast Nat.choose_pos (le_of_max_le_left hn)
  have htotal := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg (α := ℝ) (n.choose l))
  rw [uniform_load C id hc] at htotal
  change (C.card:ℝ) ≤ (D+ε) * n.choose l
  apply le_of_mul_le_mul_right _ (mul_pos hp hm)
  linarith only [htotal]

variable {H : STEdges h} {r j : ℕ}

private abbrev Labels (h n : ℕ) := Fin h ↪ Fin n
private abbrev LabelSet (h n : ℕ) := Finset (Labels h n)
private lemma label_count {α β : Type} [Fintype α] [Fintype β] :
    Fintype.card (α ↪ β) ≤ Fintype.card β ^ Fintype.card α := by
  classical
  rw [← Fintype.card_fun]
  exact Fintype.card_le_of_injective (fun f : α ↪ β => (f : α → β))
    (fun _ _ h => Function.Embedding.ext (congrFun h))

private lemma total_labels (X : LabelSet h n) : X.card ≤ n^h := by
  apply (card_le_univ _).trans
  simpa using (label_count (α := Fin h) (β := Fin n))

private def countLabels (H : STEdges h) (X : LabelSet h n) (S : STEdges n) : ℕ :=
  (X.filter fun f => stCopyEdges H f ⊆ S).card

private def verts (S : STEdges n) := S.biUnion id

private lemma support_lt (hu : stℓGraph l H) (hh : 2 ≤ H.card) :
    l < (verts H).card := by
  obtain ⟨a,ha,b,hb,h⟩ := one_lt_card.mp hh
  have h1 : a ⊆ verts H := subset_biUnion_of_mem id ha
  have h2 : b ⊆ verts H := subset_biUnion_of_mem id hb
  by_contra! hle
  exact h ((eq_of_subset_of_card_le h1 (hle.trans (hu _ ha).ge)).trans
    (eq_of_subset_of_card_le h2 (hle.trans (hu _ hb).ge)).symm)

private lemma support_map (H : STEdges h) (f : Labels h n) :
    verts (stCopyEdges H f) = (verts H).map f := by
  ext i
  simp only [verts,mem_biUnion,id_eq,stCopyEdges,mem_map,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,hi⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact ⟨j,⟨a,ha,hj⟩,rfl⟩
  rintro ⟨j,⟨a,ha,hj⟩,rfl⟩
  exact ⟨_,⟨a,ha,rfl⟩,mem_map.mpr ⟨j,hj,rfl⟩⟩

private lemma partial_copy {S : STEdges n} {f : Labels h n} (h : S ⊆ stCopyEdges H f) :
    ∃ P ⊆ H, S = stCopyEdges P f := by
  refine ⟨H.filter (fun U => U.map f ∈ S),filter_subset _ _,?_⟩
  ext U
  constructor
  · intro hu
    obtain ⟨B,hB,rfl⟩ := mem_map.mp (h hu)
    exact mem_map.mpr ⟨B,mem_filter.mpr ⟨hB,hu⟩,rfl⟩
  intro hu
  obtain ⟨B,hB,rfl⟩ := mem_map.mp hu
  exact (mem_filter.mp hB).2

private lemma fixed_positions (U : Finset (Fin n)) (d : U ↪ Fin h) :
    ((univ : LabelSet h n).filter (fun f => ∀ i, f (d i) = i.val)).card ≤
      n^(h-U.card) := by
  let T := (univ : Finset (Fin h)) \ univ.image d
  let S := (univ : LabelSet h n).filter (fun f => ∀ i, f (d i) = i.val)
  let a : S → T → Fin n := fun f i => f.val i.val
  have hi : Function.Injective a := by
    intro f g he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    by_cases hh : i ∈ univ.image d
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hh
      exact ((mem_filter.mp f.property).2 j).trans ((mem_filter.mp g.property).2 j).symm
    exact congrFun he ⟨i,mem_sdiff.mpr ⟨mem_univ _,hh⟩⟩
  have hT : T.card = h-U.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ d.injective,
      card_univ,card_univ,Fintype.card_coe,Fintype.card_fin]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hT] using
    Fintype.card_le_of_injective a hi

private lemma support_count (U : Finset (Fin n)) (hs : U.card ≤ h) (hp : 0 < h)
    (X : LabelSet h n) (hX : ∀ f ∈ X, U ⊆ univ.map f) :
    X.card ≤ h^h * n^(h-U.card) := by
  let D : Finset (U ↪ Fin h) := univ
  let A (d : U ↪ Fin h) := (univ : LabelSet h n).filter fun f => ∀ i, f (d i) = i.val
  have hu : X ⊆ D.biUnion A := by
    intro f hf
    choose g _ hg using fun i : U => mem_map.mp (hX f hf i.property)
    have hi : Function.Injective g := fun i j h => Subtype.ext
      ((hg i).symm.trans ((congrArg f h).trans (hg j)))
    exact mem_biUnion.mpr ⟨⟨g,hi⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  apply ((card_le_card hu).trans card_biUnion_le).trans
  apply (sum_le_sum (fun d _ => fixed_positions U d)).trans
  rw [sum_const,smul_eq_mul]
  have hd : D.card ≤ h^U.card := by
    simpa only [D,card_univ,Fintype.card_fin,Fintype.card_coe] using
      (label_count (α := U) (β := Fin h))
  exact Nat.mul_le_mul_right _ (hd.trans (Nat.pow_le_pow_right hp hs))

private noncomputable def mDens (H : STEdges h) (l : ℕ) : ℝ :=
  sSup ((fun S : STEdges h => (S.card - 1 : ℝ)/((verts S).card - l)) ''
    ((H.powerset.filter fun S => 1 < S.card) : Set (STEdges h)))

private lemma dens_lb {P : STEdges h} (hu : stℓGraph l H) (hp : P ⊆ H)
    (hp2 : 2 ≤ P.card) :
    0 < mDens H l ∧ ((P.card:ℝ)-1)/mDens H l ≤ (verts P).card-l := by
  let D := H.powerset.filter fun S => 1 < S.card
  let R := fun S : STEdges h => (S.card - 1 : ℝ)/((verts S).card-l)
  have h1 : R P ≤ mDens H l :=
    le_csSup (D.finite_toSet.image R).bddAbove
      ⟨P,mem_filter.mpr ⟨mem_powerset.mpr hp,hp2⟩,rfl⟩
  have h2 : 0 < (verts P).card-(l:ℝ) := sub_pos.mpr (by
    exact_mod_cast support_lt (H := P) (fun a ha => hu a (hp ha)) hp2)
  have h3 : 0 < (P.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp2)
  have h4 := (div_pos h3 h2).trans_le h1
  refine ⟨h4,(div_le_iff₀ h4).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ h2).mp h1

private lemma support_cost {q : ℝ} (hn : 1 ≤ n)
    (hu : stℓGraph l H) (hl : 0 < h)
    (hq : (n:ℝ)^(-1/mDens H l) ≤ q)
    (S : STEdges n) (hs : 2 ≤ S.card) :
    (n:ℝ)^l * (((univ : LabelSet h n).filter
      (fun f => S ⊆ stCopyEdges H f)).card:ℝ) ≤
       (h:ℝ)^h * (n:ℝ)^h * q^(S.card-1) := by
  let X := (univ : LabelSet h n).filter fun f => S ⊆ stCopyEdges H f
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hq0 := (Real.rpow_pos_of_pos hn0 _).trans_le hq
  by_cases hx : X.Nonempty
  · obtain ⟨f,hf⟩ := hx
    obtain ⟨P,hP,rfl⟩ := partial_copy (mem_filter.mp hf).2
    have he : (stCopyEdges P f).card = P.card := card_map _
    rw [he] at hs ⊢
    have hsub (g) (hg : g ∈ X) : verts (stCopyEdges P f) ⊆ univ.map g := by
      intro v hv
      obtain ⟨b,hb,hv'⟩ := mem_biUnion.mp hv
      obtain ⟨a,_,rfl⟩ := mem_map.mp ((mem_filter.mp hg).2 hb)
      exact (map_subset_map.mpr (subset_univ a)) hv'
    have hcard := (card_le_univ (verts P)).trans (Fintype.card_fin h).le
    have hv : (verts (stCopyEdges P f)).card = (verts P).card := by rw [support_map,card_map]
    have hbound := support_count _ (hv.trans_le hcard) hl X hsub
    rw [hv] at hbound
    have hb : (X.card:ℝ) ≤ (h:ℝ)^h * (n:ℝ)^(h-(verts P).card) := by exact_mod_cast hbound
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq
      (P.card-1)) (by positivity : (0:ℝ) ≤ (h:ℝ)^h*(n:ℝ)^h))
    rw [mul_left_comm,mul_assoc _ ((n:ℝ)^h)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← pow_add,← Real.rpow_mul_natCast hn0.le,← Real.rpow_natCast (n:ℝ) h,
      ← Real.rpow_add hn0,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    rw [Nat.cast_add,Nat.cast_sub hcard,Nat.cast_sub (by omega : 1 ≤ P.card),Nat.cast_one,
      show -1/mDens H l*((P.card:ℝ)-1) = -(((P.card:ℝ)-1)/mDens H l) by ring]
    linarith [(dens_lb hu hP hs).2]
  change (n:ℝ)^l * (X.card:ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero,mul_zero]
  positivity

private abbrev Indexing (m n l : ℕ) := Fin m ≃ ↥(samples n l)

private def code (b : Indexing m n l) (S : STEdges n) : Finset (Fin m) :=
  univ.filter fun i => (b i).val ∈ S

private def readCode (b : Indexing m n l) (S : Finset (Fin m)) : STEdges n :=
  S.image fun i => (b i).val

private lemma read_size (b : Indexing m n l) (S : Finset (Fin m)) :
    (readCode b S).card = S.card :=
  card_image_of_injective _ (fun _ _ h => b.injective (Subtype.ext h))

private lemma read_uniform (b : Indexing m n l) (S : Finset (Fin m)) :
    stℓGraph l (readCode b S) := by
  intro E he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (mem_powersetCard.mp (b i).property).2

private lemma code_read (b : Indexing m n l) (S : Finset (Fin m)) : code b (readCode b S) = S := by
  ext i
  simp only [code,mem_filter,mem_univ,true_and,readCode,mem_image]
  exact ⟨fun ⟨j,hj,h⟩ => (b.injective (Subtype.ext h)) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩

private lemma read_code (b : Indexing m n l) {S : STEdges n} (hu : stℓGraph l S) :
    readCode b (code b S) = S := by
  ext E
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  intro he
  let x : samples n l := ⟨E,mem_powersetCard.mpr ⟨subset_univ _,hu E he⟩⟩
  exact mem_image.mpr ⟨b.symm x,mem_filter.mpr ⟨mem_univ _,by rwa [b.apply_symm_apply]⟩,
    by rw [b.apply_symm_apply]⟩

private lemma code_sub (b : Indexing m n l) {S T : STEdges n} (h : S ⊆ T) :
    code b S ⊆ code b T :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hx).2⟩

private lemma read_sub (b : Indexing m n l) {S T : Finset (Fin m)} (h : S ⊆ T) :
    readCode b S ⊆ readCode b T := image_mono _ h

private lemma copy_uniform (hu : stℓGraph l H) (f : Labels h n) :
    stℓGraph l (stCopyEdges H f) := by
  intro E he
  obtain ⟨e,hE,rfl⟩ := mem_map.mp he
  exact (card_map _).trans (hu _ hE)

private def imageGraph (b : Indexing m n l) (H : STEdges h) (X : LabelSet h n) :
    STGraph m := X.val.map (fun f => code b (stCopyEdges H f))

private lemma image_uniform (b : Indexing m n l) (hu : stℓGraph l H) (X : LabelSet h n) :
    stUniform H.card (imageGraph b H X) := by
  intro S hs
  obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp hs
  rw [← read_size b,read_code b (copy_uniform hu f)]
  exact card_map _

private lemma image_count (b : Indexing m n l) (hu : stℓGraph l H) (X : LabelSet h n)
    (U : Finset (Fin m)) :
    (stInduced (imageGraph b H X) U).card = countLabels H X (readCode b U) := by
  have he (f : Labels h n) : code b (stCopyEdges H f) ⊆ U ↔ stCopyEdges H f ⊆ readCode b U := by
    constructor
    · intro hs
      simpa only [read_code b (copy_uniform hu f)] using read_sub b hs
    intro hs
    simpa only [code_read] using code_sub b hs
  simp only [imageGraph,stInduced,Multiset.filter_map,Multiset.card_map,
    Function.comp_def,he,countLabels,Finset.filter_val,Finset.card_def]

private lemma image_degree (b : Indexing m n l) (hu : stℓGraph l H) (X : LabelSet h n)
    (S : Finset (Fin m)) :
    stDegree (imageGraph b H X) S ≤ ((univ : LabelSet h n).filter
      (fun f => readCode b S ⊆ stCopyEdges H f)).card := by
  unfold stDegree imageGraph
  rw [Multiset.filter_map,Multiset.card_map]
  apply card_le_card (s := X.filter (fun f => S ⊆ code b (stCopyEdges H f)))
  intro f hf
  exact mem_filter.mpr ⟨mem_univ _,by
    simpa only [read_code b (copy_uniform hu f)] using read_sub b (mem_filter.mp hf).2⟩

variable {G : STGraph n}

private lemma weight_sum (hu : stUniform r G) :
    ∑ i : Fin n, stDegree G {i} = r*G.card := by
  induction G using Multiset.induction_on with
  | empty => simp [stDegree]
  | cons e G ih =>
    have he := hu e (by simp)
    have hs := ih (fun f hf => hu f (by simp [hf]))
    have add (i : Fin n) :
        stDegree (e ::ₘ G) {i} = stDegree G {i} + if i ∈ e then 1 else 0 := by
      simp only [stDegree,Multiset.filter_cons,singleton_subset_iff]
      split <;> simp
    simp only [add,sum_add_distrib,hs,sum_boole,filter_mem_eq_inter,univ_inter,
      he,Multiset.card_cons,mul_add,mul_one,Nat.cast_id]

private lemma mass_iff (hu : stUniform r G) (hn : 0 < n) :
    n*stAverageDegree G = (r:ℝ)*G.card := by
  rw [stAverageDegree,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact_mod_cast weight_sum hu

private noncomputable def codeSum (r : ℕ) :=
  (2:ℝ)^(stTriangular r-1) *
    ∑ j ∈ range (r-1), (2:ℝ)^(-stTriangular (j+1))

private noncomputable def slack (r : ℕ) : ℝ := 1/(12*(r.factorial:ℝ))
private noncomputable def ratio (r : ℕ) : ℝ := 1-1/(2*(r.factorial:ℝ))
private noncomputable def scale (r : ℕ) : ℝ := 2/(slack r)^2
private lemma step_params (r : ℕ) : 0 < slack r ∧ 1 ≤ scale r ∧ 0 ≤ ratio r ∧ ratio r < 1 := by
  have hf : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hs : 0 < slack r := by unfold slack; positivity
  have h1 : slack r ≤ 1 := by unfold slack; rw [div_le_one (by positivity)]; linarith
  refine ⟨hs,?_,?_,?_⟩
  · rw [scale,le_div_iff₀ (by positivity)]
    nlinarith
  · unfold ratio
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  exact sub_lt_self _ (by positivity)

private lemma induced_codegree {β q L : ℝ} (b : Indexing m n l)
    (hu : stℓGraph l H) (hr : 2 ≤ H.card) (hn : 1 ≤ n)
    (hβ : 0 < β) (hq : (n:ℝ)^(-1/mDens H l) ≤ q) (hl : 1 ≤ L)
    (X : LabelSet h n) (U : Finset (Fin m))
    (hU : β*(n:ℝ)^h < ((stInduced (imageGraph b H X) U).card:ℝ)) (hm : 0 < m) :
    stCodegree H.card (stInduced (imageGraph b H X) U) (L*q) ≤
      codeSum H.card * ((h:ℝ)^h / (L*β)) := by
  let J := imageGraph b H X
  let P := stInduced J U
  let r := H.card
  have hu' : stUniform r P := fun S hs => image_uniform b hu X _ (Multiset.mem_filter.mp hs).1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq' := (Real.rpow_pos_of_pos hn' _).trans_le hq
  have hl' : 0 < L := by linarith
  have hp : 0 < h := lt_of_le_of_lt (Nat.zero_le l) (support_lt hu hr) |>.trans_le
    ((card_le_univ _).trans (Fintype.card_fin h).le)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by unfold r; omega)
  have hP : β*(n:ℝ)^h ≤ (r:ℝ)*P.card :=
    hU.le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hr1)
  have hP0 := (show 0 < β*(n:ℝ)^h by positivity).trans_le hP
  have hm' : (m:ℝ) ≤ (n:ℝ)^l := by
    have ha := Fintype.card_congr b
    rw [Fintype.card_fin,Fintype.card_coe,sample_count] at ha
    exact_mod_cast (ha.le.trans (Nat.choose_le_pow n l))
  have hterm (j : ℕ) (hj : 2 ≤ j) :
      stCodegreeTerm P (L*q) j ≤ (h:ℝ)^h/(L*β) := by
    let K := (h:ℝ)^h*(n:ℝ)^h*q^(j-1)
    have hv (v : Fin m) : (m:ℝ)*(stMaximumDegree P v j:ℝ) ≤ K := by
      have h' : (stMaximumDegree P v j:ℝ) ≤ K/m := by
        have hh : 0 ≤ K/m := by unfold K; positivity
        apply (Nat.le_floor_iff hh).mp
        apply Finset.sup_le
        intro S hs
        have he := (mem_powersetCard.mp (mem_filter.mp hs).1).2
        have he' : (readCode b S).card = j := (read_size b S).trans he
        have hcost := support_cost hn hu hp hq (readCode b S) (by omega)
        rw [he'] at hcost
        rw [Nat.le_floor_iff hh,le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm]
        have hdeg : stDegree P S ≤ stDegree J S := by
          unfold stDegree
          exact Multiset.card_le_card (Multiset.filter_le_filter _ (Multiset.filter_le _ _))
        exact (mul_le_mul hm' (Nat.cast_le.mpr (hdeg.trans (image_degree b hu X _)))
          (Nat.cast_nonneg _) (by positivity)).trans hcost
      rw [mul_comm]
      exact (le_div_iff₀ (Nat.cast_pos.mpr hm)).mp h'
    have hsum : ∑ v, (stMaximumDegree P v j:ℝ) ≤ K := by
      have h' := sum_le_sum (s := univ) (fun v _ => hv v)
      rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
      exact le_of_mul_le_mul_left h' (Nat.cast_pos.mpr hm)
    unfold stCodegreeTerm
    rw [mass_iff hu' hm]
    apply (div_le_iff₀ (mul_pos (by positivity) hP0)).mpr
    apply hsum.trans
    have hp' : L ≤ L^(j-1) := (pow_one L).symm.le.trans (pow_le_pow_right₀ hl (by omega))
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_right hp' (pow_pos hq' (j-1)).le) hP
      (by positivity) (by positivity)) (by positivity : (0:ℝ) ≤ (h:ℝ)^h/(L*β)))
    exact le_of_eq (by unfold K;field_simp)
  unfold stCodegree codeSum
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hterm (j+2) (by omega)) (by positivity)

private lemma fingerprints (base : claim_39) (hn : 0 < n) (hr : 2 ≤ r) (hu : stUniform r G)
    {τ M : ℝ} (ht : 0 < τ) (hτ : τ ≤ (slack r)^2/r) (hM : 0 < M)
    (hd : ∀ U, M < (stInduced G U).card → stCodegree r (stInduced G U) τ ≤ slack r)
    (z : ℕ) (U : Finset (Fin n)) (hstep : (ratio r)^z*((stInduced G U).card:ℝ) ≤ M) :
    ∃ C : RecordList n → Finset (Fin n),
      ∀ I ⊆ U, stIndependent G I →
        ∃ T : RecordList n, (∀ S ∈ T, S ⊆ I) ∧ T.length ≤ z*r ∧
          ((T.map Finset.card).sum:ℝ) ≤ z*(r*(scale r*τ)*n) ∧ I ⊆ C T ∧
          ((stInduced G (C T)).card:ℝ) ≤ M := by
  have hs : 0 < scale r := lt_of_lt_of_le zero_lt_one (step_params r).2.1
  induction z generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hstep
    exact ⟨fun _ => U,fun _ hi _ => ⟨[],by simp [hi,hstep]⟩⟩
  | succ z ih =>
    by_cases h : ((stInduced G U).card:ℝ) ≤ M
    · refine ⟨fun _ => U,fun _ hi _ => ⟨[],by simp,by simp,?_,hi,h⟩⟩
      rw [List.map_nil,List.sum_nil,Nat.cast_zero]; positivity
    let H := stInduced G U
    have hh : 0 < H.card := Nat.cast_pos.mp (hM.trans (lt_of_not_ge h))
    have hu' : stUniform r H := fun e he => hu e (Multiset.mem_filter.mp he).1
    have hx := (step_params r).1
    obtain ⟨P,hP,_⟩ := base n r hn hr H hh hu' τ (slack r) ht hx (hd _ (lt_of_not_ge h))
    let A := (univ : Finset (Fin r → Finset (Fin n))).filter
      fun T => stDegreeMeasure H (P T) ≤ ratio r
    have hsmall (a : A) : (ratio r)^z*((stInduced G (U ∩ P a.val)).card:ℝ) ≤ M := by
      rw [pow_succ,mul_assoc] at hstep
      have he : stInduced G (U ∩ P a.val) = stInduced H (P a.val) := by
        simp only [H,stInduced,Multiset.filter_filter,subset_inter_iff,and_comm]
      rw [he]
      obtain ⟨h1,h2,h3⟩ := prove_claim_36 n r hn (by omega) H hh hu' (P a.val)
      have h4 := ((h1.trans h2.le).trans h3.le).trans
        (mul_le_mul_of_nonneg_right (mem_filter.mp a.property).2 (Nat.cast_nonneg _))
      exact (mul_le_mul_of_nonneg_left h4 (pow_nonneg (step_params r).2.2.1 z)).trans hstep
    choose C hC using fun a : A => ih _ (hsmall a)
    let head : RecordList n → Fin r → Finset (Fin n) :=
      fun L => Function.invFun List.ofFn (L.take r)
    let D := fun L : RecordList n =>
      if h : head L ∈ A then C ⟨head L,h⟩ (L.drop r) else ∅
    refine ⟨D,?_⟩
    intro I hi hind
    have hi' : stIndependent H I := fun e he => hind e (Multiset.mem_filter.mp he).1
    obtain ⟨T,hT,hsub,_,hp,hq⟩ := hP I (Or.inl hi')
    have htA : T ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,hq.trans ?_⟩
      have h2 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have h' : 2*r*τ/slack r ≤ 2*slack r := by
        rw [div_le_iff₀ hx]; linarith [(le_div_iff₀ h2).mp hτ]
      have he : 1-1/(r.factorial:ℝ)+4*slack r+2*slack r = ratio r := by
        unfold slack ratio
        ring
      linarith only [h',he]
    let a : A := ⟨T,htA⟩
    obtain ⟨L,hL,hl,hcost,hsu,hmem⟩ := hC a I (subset_inter hi hsub) hind
    have heq : D (List.ofFn T ++ L) = C a L := by
      have he : head (List.ofFn T ++ L) = T := by
        unfold head
        rw [List.take_left' List.length_ofFn]
        exact Function.leftInverse_invFun List.ofFn_injective T
      unfold D
      simp only [he,dite_eq_left htA,List.drop_left' List.length_ofFn]
      rfl
    refine ⟨List.ofFn T ++ L,?_,?_,?_,?_⟩
    · intro S hS'
      rcases List.mem_append.mp hS' with h | h
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact hT i
      exact hL S h
    · rw [List.length_append,List.length_ofFn,Nat.succ_mul]
      omega
    · have ha : (∑ i, ((T i).card:ℝ)) ≤ r*(scale r*τ)*n := by
        apply (sum_le_sum (fun i _ => hp i)).trans
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,scale]
        exact le_of_eq (by ring)
      rw [List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,Nat.cast_add,
        Nat.cast_succ,Nat.cast_sum]
      simp only [Function.comp_apply]
      linarith only [ha,hcost]
    rw [heq]
    exact ⟨hsu,hmem⟩

private lemma chance_complement {P Q : Finset (Fin n) → Prop}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : ∀ X, ¬ P X → Q X) :
    1 ≤ chance p P + chance p Q := by
  have hsum : (∑ w : Bits n, weight p w) = 1 := by
    unfold weight
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1-p)]
    simp
  rw [← hsum]
  unfold chance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hw : 0 ≤ weight p w := prod_nonneg fun _ _ => ite_nonneg hp (sub_nonneg.mpr hp')
  by_cases hh : P (chosen w)
  · rw [ite_eq_left hh]
    exact le_add_of_nonneg_right (ite_nonneg hw le_rfl)
  rw [ite_eq_right hh,ite_eq_left (h _ hh),zero_add]

private def turanEvent (G : STGraph m) (a : ℝ) (X : Finset (Fin m)) :=
  ∀ I ⊆ X, stIndependent G I → (I.card:ℝ) ≤ a

private lemma random_cover {γ : ℝ} (hg : 0 < γ) (hg1 : γ < 1) (s : ℕ) (hS : 1 ≤ s) :
    ∃ φ : ℝ, 0 < φ ∧ ∀ (m : ℕ), 0 < m → ∀ (G : STGraph m) (p t a : ℝ),
    0 < p → p ≤ 1 → 1 ≤ t → φ*t/m ≤ p → 0 ≤ a →
    ∀ C : RecordList m → Finset (Fin m),
    (∀ I, stIndependent G I → ∃ L : RecordList m, (∀ S ∈ L, S ⊆ I) ∧ L.length ≤ s ∧
      ((L.map card).sum:ℝ) ≤ t ∧ I ⊆ C L ∧ ((C L).card:ℝ) ≤ (a+γ/2)*m) →
    1-exp (-γ^3*p*m/512) < chance p (turanEvent G ((a+γ)*p*m)) := by
  obtain ⟨φ,hφ,h⟩ := bernoulli (γ/2) (by positivity) (by linarith) s hS
  refine ⟨φ,hφ,?_⟩
  intro m hm G p t a hp hp' ht hL ha C hC
  let F := univ.filter (stIndependent G)
  choose L hA hB hsize hsub hc using
    fun I : F => hC I.val (mem_filter.mp I.property).2
  let T := fun I => if h : I ∈ F then L ⟨I,h⟩ else []
  let D := min 1 (a+γ/2)
  let d := D*m
  have h1 : γ/2 ≤ D := le_min (by linarith) (by linarith)
  have h2 : D ≤ 1 := min_le_left _ _
  have hm' : (0:ℝ) < m := by positivity
  have hd : γ/2*m ≤ d := mul_le_mul_of_nonneg_right h1 hm'.le
  have him (I) (hi : I ∈ F) : I ⊆ C (T I) := by
    unfold T; rw [dite_eq_left hi];exact hsub ⟨I,hi⟩
  have hfit (I) (hi : I ∈ F) : (∀ S ∈ T I, S ⊆ I) ∧ (T I).length ≤ s ∧
      (((T I).map card).sum:ℝ) ≤ t ∧ ((C (T I)).card:ℝ) ≤ d := by
    unfold T
    rw [dite_eq_left hi]
    refine ⟨hA _,hB _,hsize _,?_⟩
    unfold d D
    rcases le_total 1 (a+γ/2) with h|h
    · rw [min_eq_left h,one_mul]
      exact_mod_cast (card_le_univ _).trans (Fintype.card_fin _).le
    rw [min_eq_right h]
    exact hc ⟨I,hi⟩
  let Q := fun X => ∃ I ∈ F, I ⊆ X ∧
      (1+γ/2)*p*d < ((C (T I) ∩ X).card:ℝ)
  have hb : chance p Q ≤ exp (-(γ/2)^2*p*d/32) :=
    h m hm F t p d ht hL hp' (by linarith [show 0 < γ*m from mul_pos hg hm'])
      (mul_le_of_le_one_left hm'.le h2) T C hfit
  have hcap : (1+γ/2)*p*d ≤ (a+γ)*p*m := by
    have hu : D ≤ a+γ/2 := min_le_right _ _
    have hx : (1+γ/2)*D ≤ a+γ := by nlinarith
    unfold d
    linarith only [mul_le_mul_of_nonneg_right hx (mul_pos hp hm').le]
  have hinc (X) (hX : ¬ turanEvent G ((a+γ)*p*m) X) : Q X := by
    unfold turanEvent at hX
    push Not at hX
    obtain ⟨I,hI,hind,hbad⟩ := hX
    have hi : I ∈ F := mem_filter.mpr ⟨mem_univ _,hind⟩
    exact ⟨I,hi,hI,(hcap.trans_lt hbad).trans_le (Nat.cast_le.mpr
      (card_le_card (subset_inter (him _ hi) hI)))⟩
  have hstrict : exp (-(γ/2)^2*p*d/32) < exp (-γ^3*p*m/512) := by
    apply exp_lt_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ γ^2*p by positivity),
      show 0 < γ^3*p*m by positivity]
  linarith only [chance_complement hp.le hp' hinc,hb,hstrict]

private noncomputable def eventR (n l : ℕ) (p : ℝ) (P : STEdges n → Prop) :=
  ∑ c : STEdgeType n l → Bool, if P ((univ.filter fun e => c e).map
    ⟨Subtype.val,Subtype.val_injective⟩) then (∏ e, if c e then p else 1-p) else 0

private lemma transfer_random (b : Indexing m n l) (hu : stℓGraph l H)
    (hp : 0 < p) (hp' : p ≤ 1) (a : ℝ) :
    chance p (turanEvent (imageGraph b H univ) a) ≤
      eventR n l p (fun G => ∀ I ⊆ G, stHFree H I → (I.card:ℝ) ≤ a) := by
  let e : Fin m ≃ STEdgeType n l := b.trans (Equiv.subtypeEquivRight
    (fun S => by simp [samples,mem_powersetCard]))
  let w := e.arrowCongr (Equiv.refl Bool)
  unfold eventR chance
  rw [← Equiv.sum_comp w]
  apply sum_le_sum
  intro x _
  have hset : (univ.filter fun a => w x a).map
      ⟨Subtype.val,Subtype.val_injective⟩ = readCode b (chosen x) := by
    ext E
    rw [mem_map,readCode,mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨e.symm i,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩,?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply i)
    rintro ⟨i,hi,rfl⟩
    refine ⟨e i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    change x (e.symm (e i)) = true
    rw [e.symm_apply_apply]
    exact (mem_filter.mp hi).2
  have hw : (∏ a, if w x a then p else 1-p) = weight p x := by
    rw [← Equiv.prod_comp e]
    apply prod_congr rfl
    intro i _
    change (if x (e.symm (e i)) then p else 1-p) = _
    rw [e.symm_apply_apply]
  dsimp only
  rw [hset,hw]
  have hweight : 0 ≤ weight p x :=
    prod_nonneg fun _ _ => ite_nonneg hp.le (sub_nonneg.mpr hp')
  split
  · rename_i hGood
    apply le_of_eq
    symm
    apply ite_eq_left
    intro I hI hfree
    have hu' : stℓGraph l I := fun j hj => read_uniform b _ _ (hI hj)
    have hind : stIndependent (imageGraph b H univ) (code b I) := by
      intro A hA hsub
      obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp hA
      exact hfree f (by simpa only [read_code b (copy_uniform hu f),read_code b hu'] using read_sub b hsub)
    have hc := code_sub b hI
    rw [code_read] at hc
    have h := hGood _ hc hind
    rwa [← read_size b,read_code b hu'] at h
  split
  · exact hweight
  exact le_rfl

private lemma scale_floor (hu : stℓGraph l H) (hr : 2 ≤ H.card)
    (hn : 2*l ≤ n) (hn0 : 1 ≤ n) :
    1 ≤ (2:ℝ)^l*l.factorial * (n:ℝ)^(-1/mDens H l) * n.choose l := by
  have hr' : (1:ℝ) < H.card := by exact_mod_cast hr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have hd := (dens_lb hu (Subset.rfl) hr).2
  have hv : (verts H).card ≤ H.card*l := by
    apply card_biUnion_le.trans
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := H) (fun i hi => (show (id i).card ≤ l from (hu _ hi).le)))
  have hv' : ((verts H).card:ℝ) ≤ H.card*l := by exact_mod_cast hv
  have h1 : 1/mDens H l ≤ (l:ℝ) := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
    rw [← mul_div_assoc,mul_one]
    linarith
  have h2 : (n:ℝ)^(1/mDens H l) ≤ (n:ℝ)^l :=
    (rpow_le_rpow_of_exponent_le hn' h1).trans (Real.rpow_natCast _ _).le
  have hp : 0 < (n:ℝ) := by linarith
  rw [neg_div,rpow_neg hp.le,mul_right_comm,← div_eq_mul_inv,one_le_div (by positivity)]
  exact h2.trans (scale_bound hn)

private lemma full_count (b : Indexing m n l) (hu : stℓGraph l H)
    (D : Finset (Fin m)) :
    (occurrences H (fun g => stCopyEdges H g ⊆ readCode b D)).card ≤
      (stInduced (imageGraph b H univ) D).card := by
  rw [image_count b hu]
  exact card_image_le

private lemma sparse_turan (base : claim_39) : claim_26 := by
  intro h l H hu hr γ hg hg'
  let r := H.card
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r from hr)
  have hr0 : (0:ℝ) < r := by linarith
  have hs := (step_params r).1
  obtain ⟨n₀,β,hβ,hforce⟩ := super73 h l H hu (by omega) (γ/2) (by positivity)
  let L := max 1 (codeSum r*(h:ℝ)^h/(slack r*β))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 0 < L := by linarith
  have hcost : codeSum r*((h:ℝ)^h/(L*β)) ≤ slack r := by
    have h : codeSum r*(h:ℝ)^h/(slack r*β) ≤ L := le_max_right _ _
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (by positivity)).mp h]
  obtain ⟨z,hz⟩ := exists_pow_lt_of_lt_one hβ (step_params r).2.2.2
  obtain ⟨φ,hφ,hbound⟩ := random_cover hg hg' (z*r+1) (by omega)
  let A := max ((2:ℝ)^l*l.factorial) (z*(r:ℝ)*scale r*L)
  let c := max (φ*A) (L*r/(slack r)^2)
  have hc : 0 < c := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c,hc,max n₀ (2*l+1),?_⟩
  intro n hn p _ hp' hp
  have hn0 : 1 ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  let q := (n:ℝ)^(-1/mDens H l)
  have hq : 0 < q := by unfold q;positivity
  change c*q ≤ p at hp
  have hp0 := (mul_pos hc hq).trans_le hp
  let m := n.choose l
  let b : Indexing m n l := (Fintype.equivFinOfCardEq
    ((Fintype.card_coe (samples n l)).trans (sample_count n l))).symm
  have hm : 0 < m := Nat.choose_pos (by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let J := imageGraph b H univ
  let M := β*(n:ℝ)^h
  have hτ : L*q ≤ (slack r)^2/r := by
    have h : L*r/(slack r)^2 ≤ c := le_max_right _ _
    have h' := ((mul_le_mul_of_nonneg_right h hq.le).trans hp).trans hp'
    rw [div_mul_eq_mul_div,div_le_one (by positivity)] at h'
    rw [le_div_iff₀ hr0]
    linarith
  have hcode (U : Finset (Fin m)) (hU : M < (stInduced J U).card) :
      stCodegree r (stInduced J U) (L*q) ≤ slack r :=
    (induced_codegree b hu hr hn0 hβ (le_refl q) hL univ U hU hm).trans hcost
  have hstart : ratio r^z*((stInduced J univ).card:ℝ) ≤ M := by
    have hsize : J.card ≤ n^h := by
      unfold J imageGraph
      rw [Multiset.card_map]
      exact total_labels univ
    rw [show stInduced J univ = J by simp [stInduced]]
    exact mul_le_mul hz.le (by exact_mod_cast hsize) (Nat.cast_nonneg _) hβ.le
  obtain ⟨C,hC⟩ := fingerprints base hm hr (image_uniform b hu univ)
    (mul_pos hL' hq) hτ (show 0 < M by unfold M;positivity) hcode z univ hstart
  let t := A*q*m
  have ht : 1 ≤ t :=
    (scale_floor hu hr (by omega : 2*l ≤ n) hn0).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) hq.le) hm'.le)
  have ht' : φ*t/m ≤ p := by
    unfold t
    rw [← mul_assoc,← mul_assoc,mul_div_cancel_right₀ _ hm'.ne']
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le).trans hp
  have result := hbound m hm J p t (density H l) hp0 hp' ht ht' (density_nonneg _ _) C
  apply lt_of_lt_of_le (result ?_) (transfer_random b hu hp0 hp' _)
  intro I hi
  obtain ⟨T,hT,hsize,hlim,hin,hout⟩ := hC I (subset_univ _) hi
  refine ⟨T,hT,hsize.trans (Nat.le_succ _),?_,hin,?_⟩
  · have he : z*(r:ℝ)*scale r*L ≤ A := le_max_right _ _
    apply hlim.trans
    exact le_trans (le_of_eq (by
      show z*(r*(scale r*(L*q))*m : ℝ) = z*r*scale r*L*q*m
      ring)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hq.le) hm'.le)
  have hh := (Nat.cast_le.mpr (full_count b hu (C T))).trans hout
  have h := hforce n (le_of_max_le_left hn) _ (read_uniform b (C T)) hh
  rw [read_size] at h
  exact h

theorem prove_claim_26 : Audit.A4248.claim_26 := sparse_turan Audit.A4248.prove_claim_39

end Sub.S8522
