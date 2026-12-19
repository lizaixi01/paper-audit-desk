import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8332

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

theorem prove_claim_77 : Audit.A4248.claim_77 := by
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

open Finset Real
open scoped Classical

-- Allow a small loss in the fraction of missing colours at a vertex.
private lemma constants (ε c : ℝ) (he : 0 < ε) (he' : ε < 1)
    (hc : 0 < c) (hc' : c < 1) :
    ∃ k₀ : ℕ, ∀ k > k₀,
      let l := ⌊(1-ε)*Real.log k/Real.log (1/c)⌋₊
      let t := ⌊2*(l:ℝ)^2/c⌋₊
      ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ b+2*δ=c ∧ 0 < k ∧
        1 ≤ log k ∧ 1 ≤ l ∧ l ≤ t ∧ (l:ℝ) ≤ δ*t ∧
        (t:ℝ)+3*log k ≤ δ*b^l*k := by
  let D := log (1/c)
  let u := (1-ε)/D
  let b := exp (-(D*(1+ε/2)))
  let δ := (c-b)/2
  let A := 2*u^2/c
  have hD : 0 < D := log_pos ((one_lt_div hc).mpr hc')
  have hu : 0 < u := div_pos (by linarith) hD
  have hb : 0 < b := exp_pos _
  have hbc : b < c := by
    calc
      b < exp (-D) := exp_lt_exp.mpr (by nlinarith)
      _ = c := by rw [exp_neg,show D = log (1/c) from rfl,exp_log (by positivity),one_div,inv_inv]
  have hd : 0 < δ := by unfold δ; linarith
  let K := max 1 (max ((1/δ+1)/u) (48*(A+3)/(δ*ε^3)))
  obtain ⟨k₀,hk₀⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (Filter.eventually_ge_atTop K))
  refine ⟨k₀,?_⟩
  intro k hk
  let x := log k
  let l := ⌊(1-ε)*log k/log (1/c)⌋₊
  let t := ⌊2*(l:ℝ)^2/c⌋₊
  have hx : K ≤ x := hk₀ k hk.le
  obtain ⟨h1,h2,h3⟩ := (show 1 ≤ x ∧ (1/δ+1)/u ≤ x ∧ 48*(A+3)/(δ*ε^3) ≤ x by
    simpa only [K,max_le_iff] using hx)
  have hx' : 0 < x := by linarith
  have hl : l = ⌊u*x⌋₊ := by unfold l u x D; rw [div_mul_eq_mul_div]
  have hl1 : 1/δ < l := by
    rw [hl]
    linarith [Nat.lt_floor_add_one (u*x),(div_le_iff₀ hu).mp h2]
  have hl0 : 1 ≤ l := Nat.cast_pos.mp (lt_trans (by positivity) hl1)
  have hl2 : (l:ℝ) ≤ u*x := by rw [hl]; exact Nat.floor_le (by positivity)
  have ht : l^2 ≤ t := by
    unfold t
    rw [Nat.le_floor_iff (by positivity),Nat.cast_pow]
    apply (le_div_iff₀ hc).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc'.le (sq_nonneg (l:ℝ))]
  have hlt : l ≤ t := le_trans (by nlinarith : l ≤ l^2) ht
  have hδt : (l:ℝ) ≤ δ*t := by
    have hδl := (div_lt_iff₀ hd).mp hl1
    have hs : (l:ℝ)^2 ≤ t := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_left hs hd.le,
      mul_le_mul_of_nonneg_right hδl.le (Nat.cast_nonneg (α := ℝ) l)]
  refine ⟨b,δ,hb,hd,by unfold δ; ring,(Nat.zero_le _).trans_lt hk,h1,
    hl0,hlt,hδt,?_⟩
  have htu : (t:ℝ) ≤ A*x^2 := by
    calc
      _ ≤ 2*(l:ℝ)^2/c := Nat.floor_le (by positivity)
      _ ≤ 2*(u*x)^2/c := by gcongr
      _ = A*x^2 := by unfold A; ring
  have he' : exp (ε*x/2) ≤ b^l*k := by
    have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
    have hB : (l:ℝ)*D ≤ (1-ε)*x := by
      apply (le_div_iff₀ hD).mp
      simpa only [u,div_mul_eq_mul_div] using hl2
    unfold b
    rw [←exp_nat_mul,show (k:ℝ) = exp x by exact (exp_log hk').symm,←exp_add]
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ 1+ε/2 by positivity),
      show 0 ≤ ε^2*x by positivity]
  have hb3 := Real.pow_div_factorial_le_exp (ε*x/2) (by positivity) 3
  norm_num [Nat.factorial] at hb3
  have h4 := (div_le_iff₀ (by positivity : 0 < δ*ε^3)).mp h3
  change (t:ℝ)+3*x ≤ δ*b^l*k
  rw [mul_assoc δ]
  exact le_trans (show (t:ℝ)+3*x ≤ δ*exp (ε*x/2) by
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg x),
      mul_le_mul_of_nonneg_left hb3 hd.le]) (mul_le_mul_of_nonneg_left he' hd.le)

private noncomputable def charge (i : ℕ) : ℝ := 1/(i+1:ℝ) - 1/(i+2:ℝ)

private lemma charge_pos (i : ℕ) : 0 ≤ charge i := by
  rw [charge,sub_nonneg]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma sum_charge (m : ℕ) : (∑ i : Fin m, charge i.val) < 1 := by
  rw [Fin.sum_univ_eq_sum_range charge]
  have hh := Finset.sum_range_sub (fun i => (1:ℝ)/(i+1)) m
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,div_one,
    add_assoc,show (1:ℝ)+1 = 2 by norm_num,sum_sub_distrib] at hh
  unfold charge
  rw [sum_sub_distrib]
  linarith [show 0 < (1:ℝ)/(m+1) by positivity]

private lemma envelope {k t i : ℕ} {b : ℝ} (hk : 0 < k) (hlog : 1 ≤ log k)
    (hi : k ≤ i+1) (hb : (t:ℝ)+3*log k ≤ b*k) :
    exp ((i+1:ℝ)*t/k) * exp (-(b*(i+1:ℝ))) ≤ charge i := by
  let v := (i:ℝ)+1
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk2 : 2 ≤ (k:ℝ) := by
    have := (Real.le_log_iff_exp_le hk0).mp hlog
    linarith [Real.add_one_le_exp 1]
  have hkv : (k:ℝ) ≤ v := by unfold v; exact_mod_cast hi
  have hv : 0 < v := by linarith
  have hlogv : log v ≤ v/k*log k := by
    have h := Real.log_le_sub_one_of_pos (div_pos hv hk0)
    rw [log_div hv.ne' hk0.ne'] at h
    nlinarith [show 1 ≤ v/k by exact (one_le_div hk0).mpr hkv]
  rw [←exp_add]
  calc
    _ ≤ exp (-(3*log v)) := by
      apply exp_le_exp.mpr
      change v*t/k + -(b*v) ≤ _
      have h : v/k*t+3*(v/k*log k) ≤ b*v := by
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←mul_div_assoc,←add_div,div_le_iff₀ hk0]
        linarith [mul_le_mul_of_nonneg_left hb hv.le]
      rw [←div_mul_eq_mul_div]
      linarith
    _ = 1/v^3 := by
      rw [exp_neg,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log hv,one_div]
    _ ≤ charge i := by
      rw [charge,show (i:ℝ)+2 = v+1 by unfold v; ring]
      change 1/v^3 ≤ 1/v-1/(v+1)
      field_simp
      nlinarith

private lemma list_ratio {z t l : ℕ} {b δ : ℝ}
    (hb : 0 < b) (hl : (l:ℝ) ≤ δ*t) (hz : (b+δ)*t ≤ (z:ℝ)) (hlt : l ≤ t) :
    b^l * (t.choose l:ℝ) ≤ z.choose l := by
  have h (j : ℕ) (hj : j ≤ l) :
      b^j*(t.descFactorial j:ℝ) ≤ (z.descFactorial j:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : b*(↑(t-j:ℕ):ℝ) ≤ (↑(z-j:ℕ):ℝ) := by
        have hz' : l ≤ z := by
          exact_mod_cast (show (l:ℝ) ≤ z by nlinarith [Nat.cast_nonneg (α := ℝ) t])
        rw [Nat.cast_sub (by omega : j ≤ t),Nat.cast_sub (by omega : j ≤ z)]
        nlinarith [Nat.cast_nonneg (α := ℝ) j,show (j:ℝ) ≤ l by exact_mod_cast (show j ≤ l by omega)]
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ',Nat.cast_mul,Nat.cast_mul]
      rw [mul_mul_mul_comm]
      exact mul_le_mul hle (ih (by omega)) (by positivity) (by positivity)
  have hw := h l le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_left_comm] at hw
  exact le_of_mul_le_mul_left hw (by positivity)

variable {m l k r : ℕ} {b c δ : ℝ}

private abbrev Pattern (m r : ℕ) := Fin r → Finset (Fin m)
private abbrev Lists (m r : ℕ) := Fin m → Finset (Fin r)

private noncomputable def profiles (F : Finset (Finset (Fin m)))
    (g : (Fin r → ↥F) → Fin m) (v : Fin m) :=
  (univ.filter (fun C : Fin r → ↥F => g C = v)).image
    (fun C i => (C i).val ∩ stPrefix v)

private def absent (R : Pattern m r) (u : Fin m) :=
  univ.filter (fun i => u ∉ R i)

private noncomputable def light (R : Pattern m r) (v : Fin m) (b δ : ℝ) :=
  (stPrefix v).filter (fun u => (b+δ)*r ≤ ((absent R u).card:ℝ))

private lemma pre_size (v : Fin m) : (stPrefix v).card = v.val+1 := by
  rw [show stPrefix v = Iic v by ext i; simp [stPrefix], Fin.card_Iic]

private lemma count_absent (R : Pattern m r) (v : Fin m)
    (hs : ∀ i, R i ⊆ stPrefix v) :
    (∑ u ∈ stPrefix v, ((absent R u).card:ℝ)) + (∑ i, ((R i).card:ℝ)) =
      (v.val+1:ℝ)*r := by
  have he (i : Fin r) :
      ∑ u ∈ stPrefix v, (if u ∉ R i then (1:ℝ) else 0) = (stPrefix v).card - ((R i).card:ℝ) := by
    rw [sum_boole,show (stPrefix v).filter (fun u => u ∉ R i) = stPrefix v \ R i by
      ext u; simp,card_sdiff_of_subset (hs i),Nat.cast_sub (card_le_card (hs i))]
  simp only [absent,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm (s := stPrefix v)]
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    pre_size,Nat.cast_add,Nat.cast_one]
  ring

private lemma many_light (R : Pattern m r) (v : Fin m)
    (hs : ∀ i, R i ⊆ stPrefix v) (ht : 0 < r) (hb : 0 < b) (hd : 0 < δ)
    (ha : (∑ i, ((R i).card:ℝ)) / r ≤ (1-(b+2*δ))*(v.val+1:ℝ)) :
    δ*(v.val+1:ℝ) ≤ (light R v b δ).card := by
  have hr : 0 < (r:ℝ) := by exact_mod_cast ht
  have h := (div_le_iff₀ hr).mp ha
  have he := count_absent R v hs
  have hu :
      (∑ u ∈ stPrefix v, ((absent R u).card:ℝ)) ≤
        (v.val+1:ℝ)*((b+δ)*r) + ((light R v b δ).card:ℝ)*r := by
    calc
      _ ≤ ∑ u ∈ stPrefix v, ((b+δ)*r +
          if (b+δ)*r ≤ ((absent R u).card:ℝ) then (r:ℝ) else 0) := by
        apply sum_le_sum
        intro u _
        split
        next =>
          have hle : ((absent R u).card:ℝ) ≤ (r:ℝ) := by
            exact_mod_cast (card_le_univ (absent R u)).trans (Fintype.card_fin r).le
          exact le_add_of_nonneg_of_le (by positivity) hle
        next hlt => linarith
      _ = _ := by
        rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
          pre_size,Nat.cast_add,Nat.cast_one]
        rfl
  apply le_of_mul_le_mul_right _ hr
  linarith

private def allLists (m r l : ℕ) : Finset (Lists m r) :=
  Fintype.piFinset (fun _ : Fin m => (univ : Finset (Fin r)).powersetCard l)

-- A compatible choice must avoid lists made entirely of missing
-- colours. It suffices to impose this test on the light vertices.
private noncomputable def pool (l : ℕ) (R : Pattern m r) (v : Fin m) (b δ : ℝ) :=
  Fintype.piFinset (fun u =>
    if u ∈ light R v b δ then (univ.powersetCard l) \ (absent R u).powersetCard l
    else (univ : Finset (Fin r)).powersetCard l)

private lemma pool_size (R : Pattern m r) (v : Fin m)
    (hb : 0 < b) (_hδ : 0 < δ) (hl : l ≤ r) (hl' : (l:ℝ) ≤ δ*r)
    (hlight : δ*(v.val+1:ℝ) ≤ (light R v b δ).card) :
    ((pool l R v b δ).card:ℝ) ≤
      ((allLists m r l).card:ℝ)*exp (-(δ*b^l*(v.val+1))) := by
  let P := (univ : Finset (Fin r)).powersetCard l
  let T := light R v b δ
  let f (u : Fin m) := if u ∈ T then P \ (absent R u).powersetCard l else P
  have hP : P.card = r.choose l := by unfold P; rw [card_powersetCard,card_univ,Fintype.card_fin]
  have hu (u : Fin m) : ((f u).card:ℝ) ≤
      (P.card:ℝ) * (if u ∈ T then exp (-(b^l)) else 1) := by
    unfold f
    by_cases h : u ∈ T
    · rw [ite_eq_left h,ite_eq_left h]
      have hs : (absent R u).powersetCard l ⊆ P := powersetCard_mono (subset_univ _)
      rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hP,card_powersetCard]
      have hq := list_ratio hb hl' (mem_filter.mp h).2 hl
      exact le_trans (show _ ≤ (r.choose l:ℝ)*(1-b^l) by linarith)
        (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg _) (by positivity))
    rw [ite_eq_right h,ite_eq_right h,mul_one]
  have he : (pool l R v b δ).card = ∏ u, (f u).card := Fintype.card_piFinset f
  have hs : (allLists m r l).card = ∏ _ : Fin m, P.card := Fintype.card_piFinset _
  rw [he,hs,Nat.cast_prod,Nat.cast_prod]
  apply le_trans (prod_order (fun _ => Nat.cast_nonneg _) hu)
  rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,prod_const,←exp_nat_mul]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have he' : δ*(v.val+1:ℝ) ≤ T.card := hlight
  linarith [mul_le_mul_of_nonneg_right he' (show 0 ≤ b^l by positivity)]

private noncomputable def failure (l : ℕ) (b δ : ℝ) (F : Finset (Finset (Fin m)))
    (g : (Fin r → ↥F) → Fin m) (v : Fin m) :=
  (profiles F g v).biUnion (fun R => pool l R v b δ)

private lemma failure_count {F : Finset (Finset (Fin m))} {g : (Fin r → ↥F) → Fin m}
    (hb : 0 < b) (hd : 0 < δ) (hc : b+2*δ=c)
    (hk : 0 < k) (hlog : 1 ≤ log k) (hl : 1 ≤ l) (hlt : l ≤ r)
    (hl' : (l:ℝ) ≤ δ*r) (hbound : (r:ℝ)+3*log k ≤ δ*b^l*k)
    (hg : ∀ C, k ≤ (g C).val+1)
    (havg : ∀ C, stAveragePrefix (fun i => (C i).val) (g C) ≤ (1-c)*((g C).val+1 : ℝ))
    (hnum : ∀ v, ((profiles F g v).card : ℝ) ≤ exp ((v.val+1 : ℝ)*r/k))
    (v : Fin m) :
    ((failure l b δ F g v).card:ℝ) ≤ charge v.val*(allLists m r l).card := by
  by_cases hv : k ≤ v.val+1
  · let q := exp (-(δ*b^l*(v.val+1)))
    let M : ℝ := (allLists m r l).card
    have hm : 0 ≤ M := Nat.cast_nonneg _
    have hcount (R) (hR : R ∈ profiles F g v) : ((pool l R v b δ).card:ℝ) ≤ M*q := by
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hR
      apply pool_size _ _ hb hd hlt hl'
      apply many_light _ _ (fun _ => inter_subset_right) (by omega) hb hd
      have ha := havg C
      rw [(mem_filter.mp hC).2] at ha
      rw [hc]
      exact ha
    calc
      _ ≤ ∑ R ∈ profiles F g v, ((pool l R v b δ).card:ℝ) := by
        rw [←Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _ ∈ profiles F g v, M*q := sum_le_sum hcount
      _ = ((profiles F g v).card:ℝ)*q*M := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (hnum v) (show 0 ≤ q from (exp_pos _).le)).trans
          (envelope hk hlog hv hbound)) hm
  have he : profiles F g v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro R hr
    obtain ⟨C,hc,_⟩ := mem_image.mp hr
    exact hv (by rw [←(mem_filter.mp hc).2]; exact hg _)
  simp only [failure,he,biUnion_empty,card_empty,Nat.cast_zero]
  exact mul_nonneg (charge_pos _) (by positivity)

private lemma obstruct {F : Finset (Finset (Fin m))} {g : (Fin r → ↥F) → Fin m}
    (C : Fin r → ↥F) {L : Lists m r} (hL : L ∈ allLists m r l)
    (f : Fin m → Fin r) (hf : ∀ u, f u ∈ L u ∧ u ∈ (C (f u)).val) :
    L ∈ failure l b δ F g (g C) := by
  let v := g C
  let R := fun i => (C i).val ∩ stPrefix v
  have hr : R ∈ profiles F g v :=
    mem_image.mpr ⟨C,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine mem_biUnion.mpr ⟨R,hr,Fintype.mem_piFinset.mpr ?_⟩
  intro u
  have h := Fintype.mem_piFinset.mp hL u
  split
  next hu =>
    apply mem_sdiff.mpr
    refine ⟨h,?_⟩
    intro hm
    have hno := (mem_filter.mp ((mem_powersetCard.mp hm).1 (hf u).1)).2
    exact hno (mem_inter.mpr ⟨(hf u).2,(mem_filter.mp hu).1⟩)
  next => exact h

theorem prove_claim_64 : Audit.A4248.claim_64 := by
  intro ε c hε hε' hc hc'
  obtain ⟨k₀,h₀⟩ := constants ε c hε hε' hc hc'
  refine ⟨k₀,?_⟩
  intro k hk l r n _ F g hg havg hnum
  obtain ⟨b,δ,hb,hd,hcδ,hk',hlog,hl,ht,ht',hbound⟩ := h₀ k hk
  let M := allLists n r l
  let bad := failure l b δ F g
  have hpos : 0 < (M.card:ℝ) := by
    have hh : 0 < r.choose l := Nat.choose_pos ht
    unfold M allLists
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      card_powersetCard,card_univ,Fintype.card_fin]
    positivity
  have hv (v : Fin n) : ((bad v).card:ℝ) ≤ charge v.val * M.card :=
    failure_count hb hd hcδ hk' hlog hl ht ht' hbound hg havg hnum v
  have hlt : (univ.biUnion bad).card < M.card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sum]
    refine lt_of_le_of_lt (sum_le_sum (fun v _ => hv v)) ?_
    rw [←sum_mul]
    exact mul_lt_of_lt_one_left hpos (sum_charge _)
  obtain ⟨L,hL,hfree⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨L,fun u => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hL u)).2,?_⟩
  rintro C ⟨f,hf⟩
  exact hfree (mem_biUnion.mpr ⟨g C,mem_univ _,obstruct C hL f hf⟩)

end Sub.S8332
