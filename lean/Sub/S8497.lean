import Mathlib
import Audit.A4248

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8497

open Audit.A4248

open Finset Real
open scoped Classical

lemma mulL {x y z:ℝ} (h:x≤y) (hz:0≤z):z*x≤z*y := mul_le_mul_of_nonneg_left h hz
lemma mulR {x y z:ℝ} (h:x≤y) (hz:0≤z):x*z≤y*z := mul_le_mul_of_nonneg_right h hz


-- Allow a small loss in the fraction of missing colours at a vertex.
lemma constants (ε c:ℝ) (he:0<ε) (he':ε<1)
    (hc:0< c) (hc':c<1) :
    ∃ k₀:ℕ, ∀ k> k₀,
      let l:=⌊(1-ε)*log k/log (1/c)⌋₊
      let t:=⌊2*(l:ℝ)^2/c⌋₊
      ∃ b δ:ℝ, 0< b ∧ 0<δ ∧ b+2*δ=c ∧ 0< k ∧
        1≤ log k ∧ 1≤ l ∧ l≤ t ∧ (l:ℝ)≤δ*t ∧
        (t:ℝ)+3*log k≤δ*b^l*k := by
  let D:=log (1/c)
  let u:=(1-ε)/D
  let b:=exp (-(D*(1+ε/2)))
  let δ:=(c-b)/2
  let A:=2*u^2/c
  have hD:0< D:=log_pos ((one_lt_div hc).mpr hc')
  have hu:0< u:=div_pos (by linarith) hD
  have hb:0< b:=exp_pos _
  have hbc:b< c := by
    calc
      b< exp (-D):=exp_lt_exp.mpr (by nlinarith)
      _ = c := by rw [exp_neg,show D = log (1/c) from rfl,exp_log (by positivity),one_div,inv_inv]
  have hd:0<δ := by unfold δ; linarith
  let K:=max 1 (max ((1/δ+1)/u) (48*(A+3)/(δ*ε^3)))
  obtain ⟨k₀,hk₀⟩:=Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (Filter.eventually_ge_atTop K))
  refine ⟨k₀,?_⟩
  intro k hk
  let x:=log k
  let l:=⌊(1-ε)*log k/log (1/c)⌋₊
  let t:=⌊2*(l:ℝ)^2/c⌋₊
  have hx:K≤ x:=hk₀ k hk.le
  obtain ⟨h1,h2,h3⟩:=(show 1≤ x ∧ (1/δ+1)/u≤ x ∧ 48*(A+3)/(δ*ε^3)≤ x by
    simpa only [K,max_le_iff] using hx)
  have hx':0< x := by linarith
  have hl:l = ⌊u*x⌋₊ := by unfold l u x D; rw [div_mul_eq_mul_div]
  have hl1:1/δ< l := by
    rw [hl]
    linarith [Nat.lt_floor_add_one (u*x),(div_le_iff₀ hu).mp h2]
  have hl0:1≤ l:=Nat.cast_pos.mp (lt_trans (by positivity) hl1)
  have hl2:(l:ℝ)≤ u*x := by rw [hl]; exact Nat.floor_le (by positivity)
  have ht:l^2≤ t := by
    unfold t
    rw [Nat.le_floor_iff (by positivity),Nat.cast_pow]
    apply (le_div_iff₀ hc).mpr
    nlinarith [mulL hc'.le (sq_nonneg (l:ℝ))]
  have hlt:l≤ t:=le_trans (by nlinarith:l≤ l^2) ht
  have hδt:(l:ℝ)≤δ*t := by
    have hδl:=(div_lt_iff₀ hd).mp hl1
    have hs:(l:ℝ)^2≤ t := by exact_mod_cast ht
    nlinarith [mulL hs hd.le,
      mulR hδl.le (Nat.cast_nonneg (α:=ℝ) l)]
  refine ⟨b,δ,hb,hd,by unfold δ; ring,(Nat.zero_le _).trans_lt hk,h1,
    hl0,hlt,hδt,?_⟩
  have htu:(t:ℝ)≤ A*x^2 := by
    calc
      _≤2*(l:ℝ)^2/c:=Nat.floor_le (by positivity)
      _≤2*(u*x)^2/c := by gcongr
      _ = A*x^2 := by unfold A; ring
  have he':exp (ε*x/2)≤ b^l*k := by
    have hk':0<(k:ℝ):=Nat.cast_pos.mpr (by omega)
    have hB:(l:ℝ)*D≤(1-ε)*x := by
      apply (le_div_iff₀ hD).mp
      simpa only [u,div_mul_eq_mul_div] using hl2
    unfold b
    rw [←exp_nat_mul,show (k:ℝ) = exp x by exact (exp_log hk').symm,←exp_add]
    apply exp_le_exp.mpr
    linarith [mulR hB (show 0≤1+ε/2 by positivity),
      show 0≤ε^2*x by positivity]
  have hb3:=Real.pow_div_factorial_le_exp (ε*x/2) (by positivity) 3
  norm_num [Nat.factorial] at hb3
  have h4:=(div_le_iff₀ (by positivity:0<δ*ε^3)).mp h3
  change (t:ℝ)+3*x≤δ*b^l*k
  rw [mul_assoc δ]
  exact le_trans (show (t:ℝ)+3*x≤δ*exp (ε*x/2) by
    nlinarith [mulR h4 (sq_nonneg x),
      mulL hb3 hd.le]) (mulL he' hd.le)

lemma list_ratio {z t l:ℕ} {b δ:ℝ}
    (hb:0< b) (hl:(l:ℝ)≤δ*t) (hz:(b+δ)*t≤(z:ℝ)) (hlt:l≤ t) :
    b^l * (t.choose l:ℝ)≤ z.choose l := by
  have h (j:ℕ) (hj:j≤ l) :
      b^j*(t.descFactorial j:ℝ)≤(z.descFactorial j:ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hle:b*(↑(t-j:ℕ):ℝ)≤(↑(z-j:ℕ):ℝ) := by
        have hz':l≤ z := by
          exact_mod_cast (show (l:ℝ)≤ z by nlinarith [Nat.cast_nonneg (α:=ℝ) t])
        rw [Nat.cast_sub (by omega:j≤ t),Nat.cast_sub (by omega:j≤ z)]
        nlinarith [Nat.cast_nonneg (α:=ℝ) j,show (j:ℝ)≤ l by exact_mod_cast (show j≤ l by omega)]
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ',Nat.cast_mul,Nat.cast_mul]
      rw [mul_mul_mul_comm]
      exact mul_le_mul hle (ih (by omega)) (by positivity) (by positivity)
  have hw:=h l le_rfl
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_left_comm] at hw
  exact le_of_mul_le_mul_left hw (by positivity)

variable {m l k r:ℕ} {b c δ:ℝ}

abbrev Pattern (m r:ℕ):=Fin r → Finset (Fin m)
abbrev Lists (m r:ℕ):=Fin m → Finset (Fin r)

def absent (R:Pattern m r) (u:Fin m) :=
  univ.filter (fun i => u ∉ R i)

noncomputable def light (R:Pattern m r) (v:Fin m) (b δ:ℝ) :=
  (stPrefix v).filter (fun u => (b+δ)*r≤((absent R u).card:ℝ))

lemma pre_size (v:Fin m):(stPrefix v).card = v.val+1 := by
  rw [show stPrefix v = Iic v by ext i; simp [stPrefix], Fin.card_Iic]

lemma count_absent (R:Pattern m r) (v:Fin m)
    (hs:∀ i, R i ⊆ stPrefix v) :
    (∑ u ∈ stPrefix v, ((absent R u).card:ℝ)) + (∑ i, ((R i).card:ℝ)) =
      (v.val+1:ℝ)*r := by
  have he (i:Fin r) :
      ∑ u ∈ stPrefix v, (if u ∉ R i then (1:ℝ) else 0) = (stPrefix v).card - ((R i).card:ℝ) := by
    rw [sum_boole,show (stPrefix v).filter (fun u => u ∉ R i) = stPrefix v \ R i by
      ext u; simp,card_sdiff_of_subset (hs i),Nat.cast_sub (card_le_card (hs i))]
  simp only [absent,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm (s:=stPrefix v)]
  simp only [he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    pre_size,Nat.cast_add,Nat.cast_one]
  ring

lemma many_light (R:Pattern m r) (v:Fin m)
    (hs:∀ i, R i ⊆ stPrefix v) (ht:0< r) (hb:0< b) (hd:0<δ)
    (ha:(∑ i, ((R i).card:ℝ)) / r≤(1-(b+2*δ))*(v.val+1:ℝ)) :
    δ*(v.val+1:ℝ)≤(light R v b δ).card := by
  have hr:0<(r:ℝ) := by exact_mod_cast ht
  have h:=(div_le_iff₀ hr).mp ha
  have he:=count_absent R v hs
  have hu :
      (∑ u ∈ stPrefix v, ((absent R u).card:ℝ)) ≤
        (v.val+1:ℝ)*((b+δ)*r) + ((light R v b δ).card:ℝ)*r := by
    calc
      _≤∑ u ∈ stPrefix v, ((b+δ)*r +
          if (b+δ)*r≤((absent R u).card:ℝ) then (r:ℝ) else 0) := by
        apply sum_le_sum
        intro u _
        split
        next =>
          have hle:((absent R u).card:ℝ)≤(r:ℝ) := by
            exact_mod_cast (card_le_univ (absent R u)).trans (Fintype.card_fin r).le
          exact le_add_of_nonneg_of_le (by positivity) hle
        next hlt => linarith
      _ = _ := by
        rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
          pre_size,Nat.cast_add,Nat.cast_one]
        rfl
  apply le_of_mul_le_mul_right _ hr
  linarith

def allLists (m r l:ℕ):Finset (Lists m r) :=
  Fintype.piFinset (fun _:Fin m => (univ:Finset (Fin r)).powersetCard l)

-- A compatible choice must avoid lists made entirely of missing
-- colours. It suffices to impose this test on the light vertices.
noncomputable def pool (l:ℕ) (R:Pattern m r) (v:Fin m) (b δ:ℝ) :=
  Fintype.piFinset (fun u =>
    if u ∈ light R v b δ then (univ.powersetCard l) \ (absent R u).powersetCard l
    else (univ:Finset (Fin r)).powersetCard l)

lemma prod_order {n:ℕ} {T:Finset (Fin n)} {f g:Fin n → ℝ}
    (h:∀ i, 0≤ f i) (h':∀ i, f i≤ g i):T.prod f≤ T.prod g := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact mul_le_mul (h' _) ih (prod_nonneg fun j _ => h j) ((h i).trans (h' _))

lemma pool_size (R:Pattern m r) (v:Fin m)
    (hb:0< b) (_hδ:0<δ) (hl:l≤ r) (hl':(l:ℝ)≤δ*r)
    (hlight:δ*(v.val+1:ℝ)≤(light R v b δ).card) :
    ((pool l R v b δ).card:ℝ) ≤
      ((allLists m r l).card:ℝ)*exp (-(δ*b^l*(v.val+1))) := by
  let P:=(univ:Finset (Fin r)).powersetCard l
  let T:=light R v b δ
  let f (u:Fin m):=if u ∈ T then P \ (absent R u).powersetCard l else P
  have hP:P.card = r.choose l := by unfold P; rw [card_powersetCard,card_univ,Fintype.card_fin]
  have hu (u:Fin m):((f u).card:ℝ) ≤
      (P.card:ℝ) * (if u ∈ T then exp (-(b^l)) else 1) := by
    unfold f
    by_cases h:u ∈ T
    · rw [ite_eq_left h,ite_eq_left h]
      have hs:(absent R u).powersetCard l ⊆ P:=powersetCard_mono (subset_univ _)
      rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),hP,card_powersetCard]
      have hq:=list_ratio hb hl' (mem_filter.mp h).2 hl
      exact le_trans (show _≤(r.choose l:ℝ)*(1-b^l) by linarith)
        (mulL (one_sub_le_exp_neg _) (by positivity))
    rw [ite_eq_right h,ite_eq_right h,mul_one]
  have he:(pool l R v b δ).card = ∏ u, (f u).card:=Fintype.card_piFinset f
  have hs:(allLists m r l).card = ∏ _:Fin m, P.card:=Fintype.card_piFinset _
  rw [he,hs,Nat.cast_prod,Nat.cast_prod]
  apply le_trans (prod_order (fun _ => Nat.cast_nonneg _) hu)
  rw [prod_mul_distrib,prod_ite_mem,univ_inter,prod_const,prod_const,←exp_nat_mul]
  refine mulL (exp_le_exp.mpr ?_) (by positivity)
  have he':δ*(v.val+1:ℝ)≤ T.card:=hlight
  linarith [mulR he' (show 0≤ b^l by positivity)]

variable {n:ℕ} {G:STGraph n}

def choosable (G:STGraph n) (k:ℕ):Prop :=
  ∀ L:Fin n → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ f:Fin n → ℕ, (∀ v, f v ∈ L v) ∧
      ∀ e ∈ G, ¬ ∃ j:ℕ, ∀ v ∈ e, f v = j

noncomputable def listNum (G:STGraph n):=sInf {k:ℕ | choosable G k}

lemma by_matching (hu:stUniform r G) (hr:2≤ r):choosable G n := by
  intro L hl
  have h (U:Finset (Fin n)):U.card≤(U.biUnion L).card := by
    by_cases h:U.Nonempty
    · obtain ⟨i,hi⟩:=h
      apply le_trans _ (card_le_card (subset_biUnion_of_mem L hi))
      rw [hl]
      exact (card_le_univ _).trans (Fintype.card_fin n).le
    simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨f,hf,hmem⟩:=(Finset.all_card_le_biUnion_card_iff_existsInjective' L).mp h
  refine ⟨f,hmem,?_⟩
  rintro e he ⟨i,hmono⟩
  obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp (show 1< e.card by rw [hu e he];omega)
  exact hxy (hf ((hmono x hx).trans (hmono y hy).symm))

lemma available (hu:stUniform r G) (hr:2≤ r) (hnum:listNum G≤ l)
    (t:ℕ) (L:Lists n t) (hL:L ∈ allLists n t l) :
    ∃ f:Fin n → Fin t, (∀ i, f i ∈ L i) ∧
      ∀ j, stIndependent G (univ.filter fun i => f i = j) := by
  have h:choosable G (listNum G) :=
    Nat.sInf_mem (s:={k | choosable G k}) ⟨n,by_matching hu hr⟩
  have hs (i:Fin n):∃ D ⊆ (L i).image Fin.val, D.card = listNum G := by
    apply exists_subset_card_eq
    rw [card_image_of_injective _ Fin.val_injective,
      (mem_powersetCard.mp (Fintype.mem_piFinset.mp hL i)).2]
    exact hnum
  choose D hd he using hs
  obtain ⟨u,hu',hproper⟩:=h D he
  choose f hf hev using fun i => mem_image.mp (hd i (hu' i))
  refine ⟨f,hf,?_⟩
  intro j e he hsub
  apply hproper e he
  exact ⟨j.val,fun i hi => (hev i).symm.trans (congrArg Fin.val (mem_filter.mp (hsub hi)).2)⟩

def covers (G:STGraph n) (B:Finset (Finset (Fin n))) :=
  ∀ I, stIndependent G I → ∃ S ∈ B, I ⊆ S

lemma all_obstructed (hu:stUniform r G) (hr:2≤ r)
    (hnum:listNum G≤ l) (B:Finset (Finset (Fin n))) (hc:covers G B)
    (t:ℕ) (v:Fin n) :
    allLists n t l ⊆ univ.biUnion (fun cs:Fin t → B =>
      pool l (fun j => (cs j).val) v b δ) := by
  intro L hL
  obtain ⟨f,hf,hind⟩:=available hu hr hnum t L hL
  choose C hc' hsub using fun j => hc _ (hind j)
  let cs:Fin t → B:=fun j => ⟨C j,hc' j⟩
  refine mem_biUnion.mpr ⟨cs,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  have h:=Fintype.mem_piFinset.mp hL i
  split
  · refine mem_sdiff.mpr ⟨h,?_⟩
    intro he
    have hn:=(mem_filter.mp ((mem_powersetCard.mp he).1 (hf i))).2
    exact hn (hsub (f i) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  exact h

lemma list_lower (hn:0< n) (hu:stUniform r G) (hr:2≤ r)
    {t:ℕ} (hb:0< b) (hd:0<δ) (hc:b+2*δ=c)
    (hk:0< k) (hlog:1≤ log k) (hl:1≤ l) (hlt:l≤ t)
    (hl':(l:ℝ)≤δ*t) (hbound:(t:ℝ)+3*log k≤δ*b^l*k)
    (B:Finset (Finset (Fin n))) (hcover:covers G B)
    (hsize:∀ S ∈ B, (S.card:ℝ)≤(1-c)*n)
    (hcount:(B.card:ℝ)≤ exp ((n:ℝ)/k)):l< listNum G := by
  let v:Fin n:=⟨n-1,by omega⟩
  have hv:(v.val+1:ℝ) = n := by exact_mod_cast (show v.val+1=n from Nat.sub_add_cancel hn)
  have hfull:stPrefix v = univ := by
    ext i
    simp only [stPrefix,mem_filter,mem_univ,true_and,iff_true]
    exact show i.val≤ n-1 by omega
  let M:=allLists n t l
  let Q:=fun cs:Fin t → B => pool l (fun i => (cs i).val) v b δ
  have hm:0<(M.card:ℝ) := by
    have hh:0< t.choose l:=Nat.choose_pos hlt
    unfold M allLists
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      card_powersetCard,card_univ,Fintype.card_fin]
    positivity
  have hpool (cs:Fin t → B) :
      ((Q cs).card:ℝ)≤(M.card:ℝ)*exp (-(δ*b^l*n)) := by
    have h:=pool_size (fun i => (cs i).val) v hb hd hlt hl' (by
      apply many_light _ _ (by rw [hfull]; exact fun i => subset_univ _) (by omega) hb hd
      rw [hc,hv,div_le_iff₀ (show (0:ℝ)< t by exact_mod_cast (by omega:0< t))]
      apply (sum_le_sum (fun i _ => hsize _ (cs i).property)).trans
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])
    rw [hv] at h
    exact h
  by_contra! hnum
  have hm':((M.card):ℝ)≤∑ cs:Fin t → B, ((Q cs).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card (all_obstructed (b:=b) (δ:=δ)
      hu hr hnum B hcover t v)).trans card_biUnion_le)
  apply (lt_irrefl (M.card:ℝ))
  apply (hm'.trans (sum_le_sum fun i _ => hpool i)).trans_lt
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,
    Fintype.card_fin,Nat.cast_pow]
  apply lt_of_le_of_lt (mulR
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcount t) (by positivity))
  rw [← exp_nat_mul,mul_left_comm,← exp_add]
  apply mul_lt_of_lt_one_right hm
  apply exp_lt_one_iff.mpr
  have hk':(0:ℝ)< k := by positivity
  have h:(t:ℝ)/k<δ*b^l:=(div_lt_iff₀ hk').mpr (by linarith)
  rw [show (t:ℝ)*(n/k) = ((t:ℝ)/k)*n by ring]
  linarith [mul_lt_mul_of_pos_right h (Nat.cast_pos.mpr hn:(0:ℝ)< n)]

lemma weight_sum (hu:stUniform r G) :
    ∑ i:Fin n, stDegree G {i} = r*G.card := by
  induction G using Multiset.induction_on with
  | empty => simp [stDegree]
  | cons e G ih =>
    have he:=hu e (by simp)
    have hs:=ih (fun f hf => hu f (by simp [hf]))
    have add (i:Fin n) :
        stDegree (e ::ₘ G) {i} = stDegree G {i} + if i ∈ e then 1 else 0 := by
      simp only [stDegree,Multiset.filter_cons,singleton_subset_iff]
      split <;> simp
    simp only [add,sum_add_distrib,hs,sum_boole,filter_mem_eq_inter,univ_inter,
      he,Multiset.card_cons,mul_add,mul_one,Nat.cast_id]

lemma mass_iff (hu:stUniform r G) (hn:0< n) :
    n*stAverageDegree G = (r:ℝ)*G.card := by
  rw [stAverageDegree,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  exact_mod_cast weight_sum hu

lemma codecrease (U:Finset (Fin n)) (i:Fin n) (j:ℕ) :
    stMaximumDegree (stInduced G U) i j≤ stMaximumDegree G i j := by
  apply Finset.sup_le
  intro S hS
  apply le_trans _ (Finset.le_sup (f:=stDegree G) hS)
  unfold stDegree stInduced
  apply Multiset.card_le_card
  exact Multiset.filter_le_filter _ (Multiset.filter_le _ _)

noncomputable def rate (r:ℕ):ℝ:=1/((r:ℝ)-1)

noncomputable def codeSum (r:ℕ) :=
  (2:ℝ)^(stTriangular r-1) *
    ∑ j ∈ range (r-1), (2:ℝ)^(-stTriangular (j+1))

lemma weighted_exp {j:ℕ} {d p η:ℝ}
    (hr:2≤ r) (hd:1< d) (hη:0<η) (hp:p+2*η = rate r)
    (hj:2≤ j) :
    d^(((r:ℝ)-j)/((r:ℝ)-1)+η)≤ d^(-η)*(d^(-p))^(j-1)*d := by
  have hr':(1:ℝ)< r := by exact_mod_cast hr
  have hj':(2:ℝ)≤ j := by exact_mod_cast hj
  have hr0:=sub_pos.mpr hr'
  have h0:0< d := by linarith
  rw [← rpow_mul_natCast h0.le,← rpow_add h0]
  have he:((r:ℝ)-j)/((r:ℝ)-1) = 1-(j-1:ℝ)*rate r := by
    unfold rate
    field_simp; ring
  conv_rhs => rhs; rw [← rpow_one d]
  rw [← rpow_add h0,Nat.cast_sub (by omega:1≤ j),Nat.cast_one,he]
  apply rpow_le_rpow_of_exponent_le hd.le
  rw [← hp]
  nlinarith

def sparseMax (G:STGraph n) (r:ℕ) (η d:ℝ) :=
  ∀ v:Fin n, ∀ j:ℕ, 2≤ j → j≤ r →
    (stMaximumDegree G v j:ℝ)≤ d^(((r:ℝ)-j)/((r:ℝ)-1)+η)

lemma sparse_subgraph {γ p η d:ℝ}
    (hr:2≤ r) (hn:0< n) (hd:1< d) (hγ:0<γ) (hη:0<η)
    (hp:p + 2*η = rate r) (hc:sparseMax G r η d)
    {U:Finset (Fin n)} (hd':γ*d≤ stAverageDegree (stInduced G U)) :
    stCodegree r (stInduced G U) (d^(-p))≤ codeSum r * (d^(-η)/γ) := by
  let H:=stInduced G U
  have hd0:0< d := by linarith
  have hh:0< stAverageDegree H:=(mul_pos hγ hd0).trans_le hd'
  have hterm (j:ℕ) (hj:2≤ j) (hj':j≤ r) :
      stCodegreeTerm H (d^(-p)) j≤ d^(-η)/γ := by
    unfold stCodegreeTerm
    apply (div_le_iff₀ (by positivity)).mpr
    let B:=d^(-η)*(d^(-p))^(j-1)*d
    have h (i:Fin n):(stMaximumDegree H i j:ℝ)≤ B :=
      (Nat.cast_le.mpr (codecrease (G:=G) U i j)).trans
        ((hc i j hj hj').trans (weighted_exp hr hd hη hp hj))
    apply (sum_le_sum fun i _ => h i).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = d^(-η)/γ * ((d^(-p))^(j-1)*(n*(γ*d))) := by
        unfold B
        field_simp
      _≤_ := by gcongr
  unfold stCodegree codeSum
  rw [mul_assoc,sum_mul]
  apply mulL _ (by positivity)
  refine sum_le_sum fun j hj => mulL ?_ (by positivity)
  exact hterm (j+2) (by omega) (by have:=mem_range.mp hj;omega)

noncomputable def slack (r:ℕ):ℝ:=1/(12*(r.factorial:ℝ))
noncomputable def ratio (r:ℕ):ℝ:=1-1/(2*(r.factorial:ℝ))
noncomputable def scale (r:ℕ):ℝ:=2/(slack r)^2
noncomputable def expense (r:ℕ) (τ:ℝ):ℝ :=
  r*(scale r*τ)*(1+log (1/(scale r*τ)))

lemma step_params (r:ℕ):0< slack r ∧ 1≤ scale r ∧ 0≤ ratio r ∧ ratio r<1 := by
  have hf:(1:ℝ)≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hs:0< slack r := by unfold slack; positivity
  have h1:slack r≤1 := by unfold slack; rw [div_le_one (by positivity)]; linarith
  refine ⟨hs,?_,?_,?_⟩
  · rw [scale,le_div_iff₀ (by positivity)]
    nlinarith
  · unfold ratio
    rw [sub_nonneg,div_le_one (by positivity)]
    linarith
  exact sub_lt_self _ (by positivity)

lemma expense_nonneg {τ:ℝ} (ht:0<τ) (hs:scale r*τ≤1) :
    0≤ expense r τ := by
  have h1:=(step_params r).2.1
  have hlog:=log_nonneg ((le_div_iff₀ (by positivity)).mpr (by simpa using hs :
    1*(scale r*τ)≤1))
  unfold expense
  positivity

lemma next_cover (base:claim_39) (hn:0< n) (hr:2≤ r) (hu:stUniform r G)
    {U:Finset (Fin n)} (hh:0<(stInduced G U).card)
    {τ:ℝ} (ht:0<τ) (hτ:τ≤(slack r)^2/r)
    (hd:stCodegree r (stInduced G U) τ≤ slack r) :
    ∃ F:Finset (Finset (Fin n)),
      (∀ I ⊆ U, stIndependent G I → ∃ S ∈ F, I ⊆ S) ∧
      (∀ S ∈ F, ((stInduced G S).card:ℝ)≤ ratio r*(stInduced G U).card) ∧
      (F.card:ℝ)≤ exp (expense r τ*n) := by
  let H:=stInduced G U
  have hu':stUniform r H:=fun e he => hu e (Multiset.mem_filter.mp he).1
  have hs:=(step_params r).1
  have h2:(2:ℝ)≤ r := by exact_mod_cast hr
  have hr':(0:ℝ)< r := by linarith
  have hscale:scale r*τ≤1 := by
    rw [scale,div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [(le_div_iff₀ hr').mp hτ]
  have hscale0:0< scale r := by unfold scale; positivity
  obtain ⟨C,hC,_⟩:=base n r hn hr H hh hu' τ (slack r) ht hs hd
  let K:=smallFamilies r n ((r:ℝ)*(scale r*τ)*n)
  let A:=K.filter (fun T => stDegreeMeasure H (C T)≤ ratio r)
  refine ⟨A.image (fun T => U ∩ C T),?_,?_,?_⟩
  · intro I hi hind
    have hi':stIndependent H I:=fun e he => hind e (Multiset.mem_filter.mp he).1
    obtain ⟨T,_,hsub,_,hp,hq⟩:=hC I (Or.inl hi')
    have hk:T ∈ K := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [Nat.cast_sum]
      apply (sum_le_sum (fun i _ => hp i)).trans
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,scale]
      exact le_of_eq (by ring)
    have hcost:stDegreeMeasure H (C T)≤ ratio r := by
      have h':2*r*τ/slack r≤2*slack r := by
        rw [div_le_iff₀ hs]; linarith [(le_div_iff₀ hr').mp hτ]
      apply hq.trans
      have he:1-1/(r.factorial:ℝ)+4*slack r+2*slack r = ratio r := by
        unfold slack ratio
        ring
      linarith only [h',he]
    exact ⟨U ∩ C T,mem_image_of_mem _ (mem_filter.mpr ⟨hk,hcost⟩),subset_inter hi hsub⟩
  · intro S hS
    obtain ⟨T,hT,rfl⟩:=mem_image.mp hS
    have he:stInduced G (U ∩ C T) = stInduced H (C T) := by
      simp only [H,stInduced,Multiset.filter_filter,subset_inter_iff,and_comm]
    rw [he]
    obtain ⟨h1,h2,h3⟩:=prove_claim_36 n r hn (by omega) H hh hu' (C T)
    exact ((h1.trans h2.le).trans h3.le).trans
      (mulR (mem_filter.mp hT).2 (Nat.cast_nonneg _))
  apply (Nat.cast_le.mpr (card_image_le.trans (show A.card≤ K.card from card_filter_le _ _))).trans
  apply (prove_claim_59 r n (scale r*τ) (mul_pos hscale0 ht).le hscale).trans
  exact le_of_eq (congrArg exp (by unfold expense; ring))

lemma iterate_cover (base:claim_39) (hn:0< n) (hr:2≤ r) (hu:stUniform r G)
    {τ γ:ℝ} (ht:0<τ) (hτ:τ≤(slack r)^2/r)
    (hx:0≤ expense r τ) (hγ:0<γ)
    (hd:∀ U, γ*(G.card:ℝ)<(stInduced G U).card →
      stCodegree r (stInduced G U) τ≤ slack r)
    (z:ℕ) (U:Finset (Fin n))
    (hstep:(ratio r)^z*((stInduced G U).card:ℝ)≤γ*G.card) :
    ∃ B:Finset (Finset (Fin n)),
      (∀ I ⊆ U, stIndependent G I → ∃ S ∈ B, I ⊆ S) ∧
      (∀ S ∈ B, ((stInduced G S).card:ℝ)≤γ*G.card) ∧
      (B.card:ℝ)≤ exp (z * (expense r τ*n)) := by
  induction z generalizing U with
  | zero =>
    rw [pow_zero,one_mul] at hstep
    exact ⟨{U},fun _ hi _ => ⟨U,mem_singleton_self _,hi⟩,
      fun S hs => (mem_singleton.mp hs).symm ▸ hstep,by simp⟩
  | succ z ih =>
    by_cases h:((stInduced G U).card:ℝ)≤γ*G.card
    · refine ⟨{U},fun _ hi _ => ⟨U,mem_singleton_self _,hi⟩,
        fun S hs => (mem_singleton.mp hs).symm ▸ h,?_⟩
      rw [card_singleton,Nat.cast_one,one_le_exp_iff]
      positivity
    have hp:=lt_of_not_ge h
    have hh:=Nat.cast_pos.mp ((show 0≤γ*(G.card:ℝ) by positivity).trans_lt hp)
    obtain ⟨A,hA,hc,ha⟩:=next_cover base hn hr hu hh ht hτ (hd _ hp)
    have hsmall (a:A):(ratio r)^z*((stInduced G a.val).card:ℝ)≤γ*G.card := by
      rw [pow_succ,mul_assoc] at hstep
      exact (mulL (hc _ a.property)
        (pow_nonneg (step_params r).2.2.1 z)).trans hstep
    choose B hB hs hb using fun a:A => ih _ (hsmall a)
    refine ⟨univ.biUnion B,?_,?_,?_⟩
    · intro I hi hind
      obtain ⟨a,ha',hia⟩:=hA I hi hind
      obtain ⟨S,hS,hsub⟩:=hB ⟨a,ha'⟩ I hia hind
      exact ⟨S,mem_biUnion.mpr ⟨_,mem_univ _,hS⟩,hsub⟩
    · intro S hS
      obtain ⟨a,_,h'⟩:=mem_biUnion.mp hS
      exact hs a S h'
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun a _ => hb a)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,Nat.cast_succ,
      add_comm (z:ℝ),add_mul,one_mul,exp_add]
    exact mulR ha (exp_pos _).le

lemma expense_bound {p q η d:ℝ} (hη:0<η) (hd:1< d) (hq:0< q)
    (hp:p = q+2*η) (z:ℕ) (k:ℕ)
    (h:2*z*r*scale r*(1+p/η)≤ d^η) (hk:(k:ℝ)≤2*d^q) (hk':0< k) :
    z * expense r (d^(-p))≤1/(k:ℝ) := by
  have hp':0< p := by linarith
  have hd':0< d := by linarith
  have hs:=(step_params r).2.1
  have hs':0< scale r := by linarith
  have hlog:log (1/(scale r*d^(-p)))≤ p*log d := by
    calc
      _≤ log (1/(d^(-p))):=log_le_log (by positivity)
        (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hs))
      _ = _ := by rw [one_div,log_inv,log_rpow hd'];ring
  have hbig:=one_lt_rpow hd hη
  have hline:1 + log (1/(scale r*d^(-p)))≤(1+p/η)*(d^η) := by
    have ht:=log_le_sub_one_of_pos (rpow_pos_of_pos hd' η)
    rw [log_rpow hd'] at ht
    have h':=mulL ht (show 0≤ p/η by positivity)
    rw [show p/η*(η*log d) = p*log d by field_simp] at h'
    linarith [show 0≤ p/η by positivity]
  have hunit:d^η*(d^(-p)*d^η*d^q) = 1 := by
    rw [← rpow_add hd',← rpow_add hd',← rpow_add hd',
      show η+(-p+η+q) = 0 by linarith,rpow_zero]
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk')]
  calc
    _≤ z*(r*(scale r*d^(-p))*((1+p/η)*d^η))*(2*d^q) := by
      unfold expense
      exact mul_le_mul (mulL
        (mulL hline (by positivity)) (Nat.cast_nonneg z)) hk
        (Nat.cast_nonneg _) (by positivity)
    _ = (2*z*r*scale r*(1+p/η))*(d^(-p)*d^η*d^q) := by ring
    _≤_:=(mulR h (by positivity)).trans hunit.le

lemma constants_eventually {p q γ η:ℝ} (hr:2≤ r) (hγ:0<γ) (hη:0<η)
    (hq:0< q) (hp:p = q+2*η) (hu:p+2*η = rate r)
    {ζ v:ℝ} (hs:0<ζ) (hv:0< v) (z k₀:ℕ) :
    ∀ᶠ d:ℝ in Filter.atTop, 1< d ∧
      ∃ k:ℕ, k₀< k ∧ d^q≤ k ∧ (k:ℝ)≤ v*d ∧ d^(-p)≤ζ^2/r ∧
      codeSum r * (d^(-η)/γ)≤ζ ∧
      z*expense r (d^(-p))≤1/(k:ℝ) := by
  have hr':(0:ℝ)< r := by exact_mod_cast (by omega:0< r)
  have hp':0< p := by linarith
  filter_upwards [Filter.eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hq).eventually (Filter.eventually_gt_atTop (k₀:ℝ)),
    (tendsto_rpow_atTop hp').eventually (Filter.eventually_ge_atTop ((r:ℝ)/ζ^2)),
    (tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop
      (codeSum r/(ζ*γ))),
    (tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop
      (2*z*r*scale r*(1+p/η))),
    (tendsto_rpow_atTop hη).eventually (Filter.eventually_ge_atTop (2/v))] with d hd h0 h1 h2 h3 h5
  let k:=⌈d^q⌉₊
  have hk:d^q≤ k:=Nat.le_ceil _
  have hk':k₀< k := by exact_mod_cast (h0.trans_le hk)
  have h4:(k:ℝ)≤2*d^q := by
    have hh:(k:ℝ)< d^q+1:=Nat.ceil_lt_add_one (by positivity)
    linarith [one_lt_rpow hd hq]
  have hd':0< d := by linarith
  refine ⟨hd,k,hk',hk,?_,?_,?_,expense_bound hη hd hq hp z k h3 h4 (by omega)⟩
  · have hR:rate r≤1 := by
      have hr2:(2:ℝ)≤ r := by exact_mod_cast hr
      unfold rate
      exact div_le_self (by norm_num) (by linarith)
    apply h4.trans
    have hle:d^η*d^q≤ d := by
      rw [← rpow_add hd']
      exact (rpow_le_rpow_of_exponent_le hd.le
        (show η+q≤1 by linarith)).trans (rpow_one _).le
    have hb:=mulR ((div_le_iff₀ hv).mp h5)
      (rpow_pos_of_pos hd' q).le
    linarith [mulL hle hv.le]
  · rw [rpow_neg hd'.le,← one_div,div_le_div_iff₀ (by positivity) hr']
    exact (one_mul _).le.trans (by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp h1)
  · rw [rpow_neg hd'.le]
    have h':=(div_le_iff₀ (mul_pos hs hγ)).mp h2
    field_simp
    linarith

lemma log_to_list {ε θ q d:ℝ} (hr:2≤ r)
    (ht:0<θ) (ht':θ<1) (hε:3*θ*rate r≤ε)
    (he:q = (1-θ)*rate r) (hc:c = 1/(r:ℝ)^(1+θ))
    (hd:1< d) (hk:d^q≤ k) :
    (rate r-ε)*logb r d≤(1-θ)*log k/log (1/c) := by
  have hr1:(1:ℝ)< r := by exact_mod_cast hr
  have hr0:(0:ℝ)< r := by linarith
  have hR:0< rate r := by unfold rate; positivity
  have hd':0< d := by linarith
  have h1:=log_pos hr1
  have h2:=log_pos hd
  have h3:=log_le_log (rpow_pos_of_pos hd' q) hk
  rw [log_rpow hd'] at h3
  rw [hc,one_div,one_div,inv_inv,log_rpow hr0,Real.logb]
  have h4:(rate r-ε)*(1+θ)≤(1-θ)*q := by
    rw [he]
    have hε':=mulR hε ht.le
    nlinarith [mul_nonneg (sq_nonneg θ) hR.le]
  have h5:=mulR h4 h2.le
  have h6:=mulL h3 (sub_nonneg.mpr ht'.le)
  rw [le_div_iff₀ (mul_pos (by positivity) h1)]
  have hx:(rate r-ε)*(log d/log r)*((1+θ)*log r) = (rate r-ε)*(1+θ)*log d := by
    field_simp
  rw [hx]
  linarith

lemma cover_card {η p γ d:ℝ} (base:claim_39)
    (hr:2≤ r) (hγ:0<γ) (hn:0< n) (hG:0< G.card)
    (hu:stUniform r G) (hreg:∀ v, (stDegree G {v}:ℝ) = stAverageDegree G)
    (he:d = stAverageDegree G) (hd:1< d)
    (hη:0<η) (hp:p+2*η = rate r)
    (hc:sparseMax G r η d) {z:ℕ} (hz:(ratio r)^z<γ)
    (hτ:d^(-p)≤(slack r)^2/r)
    (hs:codeSum r * (d^(-η)/γ)≤ slack r)
    (hb:z * expense r (d^(-p))≤1/(k:ℝ)) :
    ∃ B:Finset (Finset (Fin n)),
      (∀ I, stIndependent G I → ∃ S ∈ B, I ⊆ S) ∧
      (∀ S ∈ B, (S.card:ℝ)≤(1-1/(r:ℝ)+γ/r)*n) ∧
      (B.card:ℝ)≤ exp ((n:ℝ)/k) := by
  have hd':0< d := by linarith
  have hτ':0< d^(-p) := by positivity
  have h2:(2:ℝ)≤ r := by exact_mod_cast hr
  have hr':(0:ℝ)< r := by linarith
  have hsmall:scale r*d^(-p)≤1 := by
    have:=(step_params r).1
    rw [scale,div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [(le_div_iff₀ hr').mp hτ]
  have hcode (U:Finset (Fin n)) (h:γ*(G.card:ℝ)<(stInduced G U).card) :
      stCodegree r (stInduced G U) (d^(-p))≤ slack r := by
    have hu':stUniform r (stInduced G U):=fun f hf => hu f (Multiset.mem_filter.mp hf).1
    apply (sparse_subgraph hr hn hd hγ hη hp hc _).trans hs
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn:(0:ℝ)< n)
    rw [he,mul_left_comm,mass_iff hu hn,mass_iff hu' hn]
    linarith [mulL h.le hr'.le]
  have hstep:ratio r^z*((stInduced G univ).card:ℝ)≤γ*G.card := by
    rw [show stInduced G univ = G by simp [stInduced]]
    exact mulR hz.le (Nat.cast_nonneg _)
  obtain ⟨B,hB,hS,hcount⟩:=iterate_cover base hn hr hu hτ' hτ (expense_nonneg hτ' hsmall)
    hγ hcode z univ hstep
  refine ⟨B,fun I => hB I (subset_univ _),fun S h => ?_,hcount.trans (exp_le_exp.mpr ?_)⟩
  · exact (prove_claim_42 n r hn (by omega) G hG hu S γ (hS S h)).2 hreg
  · rw [← mul_assoc]
    exact (mulR hb (Nat.cast_nonneg _)).trans (by
      rw [one_div_mul_eq_div])

lemma regular_theorem (base:claim_39):claim_65 := by
  intro r hr ε he
  have hr1:(1:ℝ)< r := by exact_mod_cast hr
  have hr0:(0:ℝ)< r := by linarith
  have hR:0< rate r := by unfold rate; positivity
  let θ:=min (1/2) (ε/(3*rate r))
  have ht:0<θ := by unfold θ; positivity
  have ht':θ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hε:3*θ*rate r≤ε := by
    rw [mul_comm (3:ℝ),mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let q:=(1-θ)*rate r
  let η:=θ*rate r/4
  let p:=q+2*η
  let c:=1/(r:ℝ)^(1+θ)
  let γ:=1-c*r
  have hc:0< c := by unfold c; positivity
  have hcr:c*r<1 := by
    unfold c
    rw [one_div_mul_eq_div,div_lt_one (by positivity)]
    simpa using (rpow_lt_rpow_of_exponent_lt hr1
      (show (1:ℝ)<1+θ by linarith))
  have hc1:c<1:=(le_mul_of_one_le_right hc.le hr1.le).trans_lt hcr
  have hγ:0<γ:=sub_pos.mpr hcr
  have hq:0< q:=mul_pos (sub_pos.mpr ht') hR
  have hη:0<η := by unfold η; positivity
  have hp:p+2*η = rate r := by unfold p q η; ring
  obtain ⟨z,hz⟩:=exists_pow_lt_of_lt_one hγ (step_params r).2.2.2
  obtain ⟨k₀,hk₀⟩:=constants θ c ht ht' hc hc1
  obtain ⟨D,hD⟩:=Filter.eventually_atTop.1 (constants_eventually hr hγ hη hq
    (show p=q+2*η from rfl) hp (step_params r).1 (show (0:ℝ)<1 by norm_num) z k₀)
  refine ⟨η,D,hη,(hD D le_rfl).1,?_⟩
  intro n G hu _ hreg hd hmax
  let d:=stAverageDegree G
  obtain ⟨hd1,k,hkk,hqk,_,hτ,hs,hb⟩:=hD d hd
  have hn:0< n := by
    by_contra! h
    have h0:n = 0 := by omega
    norm_num [d,stAverageDegree,h0] at hd1
  have hG:0< G.card := by
    have h':=mass_iff hu hn
    change n*d = _ at h'
    have h1:(0:ℝ)< n*d:=mul_pos (Nat.cast_pos.mpr hn) (by linarith)
    rw [h'] at h1
    exact Nat.cast_pos.mp (pos_of_mul_pos_right h1 hr0.le)
  obtain ⟨B,hB,hsize,hcount⟩:=cover_card base hr hγ hn hG hu hreg
    (show d = _ from rfl) hd1 hη hp hmax hz hτ hs hb
  obtain ⟨b,δ,hb0,hd0,hcδ,hk,hlog,hl,ht1,ht2,hbound⟩:=hk₀ k hkk
  have hsize':∀ S ∈ B, (S.card:ℝ)≤(1-c)*n := by
    intro S hS
    have h':1-1/(r:ℝ)+γ/r = 1-c := by unfold γ; field_simp; ring
    exact (hsize _ hS).trans (by rw [h'])
  have hlo:=list_lower hn hu hr hb0 hd0 hcδ hk hlog hl ht1 ht2 hbound B hB hsize' hcount
  have hh:=log_to_list hr ht ht' hε (show q=(1-θ)*rate r from rfl)
    (show c=1/(r:ℝ)^(1+θ) from rfl) hd1 hqk
  change (rate r-ε)*logb r d≤(listNum G:ℝ)
  exact hh.trans (Nat.lt_of_floor_lt hlo).le

lemma simple_bound (hs:stSimple G) (i:Fin n) (j:ℕ) (hj:2≤ j) :
    stMaximumDegree G i j≤1 := by
  apply Finset.sup_le
  intro U hu
  have he:=(mem_powersetCard.mp (mem_filter.mp hu).1).2
  let S:=(G.filter fun e => U ⊆ e).toFinset
  have hc:S.card = stDegree G U:=Multiset.toFinset_card_of_nodup (hs.1.filter _)
  rw [← hc]
  apply card_le_one.mpr
  intro e he' f hf'
  rw [Multiset.mem_toFinset,Multiset.mem_filter] at he' hf'
  by_contra h
  have h':=(card_le_card (subset_inter he'.2 hf'.2)).trans (hs.2 e he'.1 f hf'.1 h)
  omega

lemma star_bound (hu:stUniform r G) (hr:2≤ r) (hs:stSimple G)
    (v:Fin n):stDegree G {v}≤ n := by
  let S:=(G.filter fun e => v ∈ e).toFinset
  have hc:S.card = stDegree G {v} := by
    simp only [stDegree,singleton_subset_iff]
    exact Multiset.toFinset_card_of_nodup (hs.1.filter _)
  have hchoice (e:S):∃ w, w ∈ e.val ∧ w ≠ v := by
    obtain ⟨he,hv⟩:=Multiset.mem_filter.mp (Multiset.mem_toFinset.mp e.property)
    obtain ⟨w,hw⟩:=card_pos.mp (show 0<(e.val.erase v).card by
      rw [card_erase_of_mem hv,hu _ he];omega)
    exact ⟨w,(mem_erase.mp hw).2,(mem_erase.mp hw).1⟩
  choose f hf using hchoice
  have hi:Function.Injective f := by
    intro e g h
    obtain ⟨he,hv⟩:=Multiset.mem_filter.mp (Multiset.mem_toFinset.mp e.property)
    obtain ⟨hg,hw⟩:=Multiset.mem_filter.mp (Multiset.mem_toFinset.mp g.property)
    by_contra hne
    have h1:=hs.2 _ he _ hg (fun h' => hne (Subtype.ext h'))
    exact (hf e).2 (card_le_one.mp h1 _ (mem_inter.mpr
      ⟨(hf e).1,h.symm ▸ (hf g).1⟩) _ (mem_inter.mpr ⟨hv,hw⟩))
  simpa only [Fintype.card_coe,hc,Fintype.card_fin] using Fintype.card_le_of_injective f hi

lemma reorder (hu:stUniform r G) (hr:2≤ r) (hs:stSimple G) :
    ∃ H:STGraph n, stUniform r H ∧ stSimple H ∧ Antitone (fun i => stDegree H {i}) ∧
      stAverageDegree H = stAverageDegree G ∧ listNum H≤ listNum G := by
  let w:=fun i => stDegree G {i}
  let f:=Tuple.sortDesc w
  let m:=Finset.map f.symm.toEmbedding
  let H:=G.map m
  have hdeg (i:Fin n):stDegree H {i} = w (f i) := by
    have he (E:Finset (Fin n)):i ∈ m E ↔ f i ∈ E := by
      simp [m]
    simp only [stDegree,H,w,Multiset.filter_map,Multiset.card_map,Function.comp_def,
      singleton_subset_iff,he]
  refine ⟨H,?_,⟨hs.1.map (map_injective f.symm.toEmbedding),?_⟩,?_,?_,?_⟩
  · intro E hE
    obtain ⟨X,hX,rfl⟩:=Multiset.mem_map.mp hE
    exact (card_map _).trans (hu X hX)
  · intro E hE F hF hn
    obtain ⟨X,hX,rfl⟩:=Multiset.mem_map.mp hE
    obtain ⟨Y,hY,rfl⟩:=Multiset.mem_map.mp hF
    rw [show m X ∩ m Y = m (X ∩ Y) from (map_inter _ _).symm,card_map]
    exact hs.2 _ hX _ hY (fun h => hn (congrArg m h))
  · simp_rw [hdeg]; exact Tuple.antitone_sortDesc w
  · unfold stAverageDegree
    simp_rw [hdeg]
    rw [Equiv.sum_comp f (fun v => (w v:ℝ))]
  apply Nat.sInf_le
  intro L hL
  have h:choosable G (listNum G) :=
    Nat.sInf_mem (s:={k | choosable G k}) ⟨n,by_matching hu hr⟩
  obtain ⟨c,hc,hc'⟩:=h (L ∘ f.symm) (fun i => hL _)
  refine ⟨c ∘ f,fun i => by simpa using hc (f i),?_⟩
  rintro E hE ⟨j,hj⟩
  obtain ⟨X,hX,rfl⟩:=Multiset.mem_map.mp hE
  apply hc' X hX
  exact ⟨j,fun i hi => by simpa using hj _ (mem_map_of_mem f.symm.toEmbedding hi)⟩

noncomputable def charge (i:ℕ):ℝ:=1/(i+1:ℝ) - 1/(i+2:ℝ)

lemma charge_pos (i:ℕ):0≤ charge i := by
  rw [charge,sub_nonneg]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma sum_charge (m:ℕ):(∑ i:Fin m, charge i.val)<1 := by
  rw [Fin.sum_univ_eq_sum_range charge]
  have hh:=sum_range_sub (fun i => (1:ℝ)/(i+1)) m
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,div_one,
    add_assoc,show (1:ℝ)+1 = 2 by norm_num,sum_sub_distrib] at hh
  unfold charge
  rw [sum_sub_distrib]
  linarith [show 0<(1:ℝ)/(m+1) by positivity]

lemma envelope {k t i:ℕ} {b:ℝ} (hk:0< k) (hlog:1≤ log k)
    (hi:k≤ i+1) (hb:(t:ℝ)+3*log k≤ b*k) :
    exp ((i+1:ℝ)*t/k) * exp (-(b*(i+1:ℝ)))≤ charge i := by
  let v:=(i:ℝ)+1
  have hk0:0<(k:ℝ) := by exact_mod_cast hk
  have hk2:2≤(k:ℝ) := by
    have:=(Real.le_log_iff_exp_le hk0).mp hlog
    linarith [Real.add_one_le_exp 1]
  have hkv:(k:ℝ)≤ v := by unfold v; exact_mod_cast hi
  have hv:0< v := by linarith
  have hlogv:log v≤ v/k*log k := by
    have h:=log_le_sub_one_of_pos (div_pos hv hk0)
    rw [log_div hv.ne' hk0.ne'] at h
    nlinarith [show 1≤ v/k by exact (one_le_div hk0).mpr hkv]
  rw [←exp_add]
  calc
    _≤ exp (-(3*log v)) := by
      apply exp_le_exp.mpr
      change v*t/k + -(b*v)≤_
      have h:v/k*t+3*(v/k*log k)≤ b*v := by
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←mul_div_assoc,←add_div,div_le_iff₀ hk0]
        linarith [mulL hb hv.le]
      rw [←div_mul_eq_mul_div]
      linarith
    _ = 1/v^3 := by
      rw [exp_neg,show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,exp_log hv,one_div]
    _≤ charge i := by
      rw [charge,show (i:ℝ)+2 = v+1 by unfold v; ring]
      change 1/v^3≤1/v-1/(v+1)
      field_simp
      nlinarith

noncomputable def profiles (F:Finset (Finset (Fin m)))
    (g:(Fin r → ↥F) → Fin m) (v:Fin m) :=
  (univ.filter (fun C:Fin r → ↥F => g C = v)).image
    (fun C i => (C i).val ∩ stPrefix v)

noncomputable def failure (l:ℕ) (b δ:ℝ) (F:Finset (Finset (Fin m)))
    (g:(Fin r → ↥F) → Fin m) (v:Fin m) :=
  (profiles F g v).biUnion (fun R => pool l R v b δ)

lemma failure_count {F:Finset (Finset (Fin m))} {g:(Fin r → ↥F) → Fin m}
    (hb:0< b) (hd:0<δ) (hc:b+2*δ=c)
    (hk:0< k) (hlog:1≤ log k) (hl:1≤ l) (hlt:l≤ r)
    (hl':(l:ℝ)≤δ*r) (hbound:(r:ℝ)+3*log k≤δ*b^l*k)
    (hg:∀ C, k≤(g C).val+1)
    (havg:∀ C, stAveragePrefix (fun i => (C i).val) (g C)≤(1-c)*((g C).val+1:ℝ))
    (hnum:∀ v, ((profiles F g v).card:ℝ)≤ exp ((v.val+1:ℝ)*r/k))
    (v:Fin m) :
    ((failure l b δ F g v).card:ℝ)≤ charge v.val*(allLists m r l).card := by
  by_cases hv:k≤ v.val+1
  · let q:=exp (-(δ*b^l*(v.val+1)))
    let M:ℝ:=(allLists m r l).card
    have hm:0≤ M:=Nat.cast_nonneg _
    have hcount (R) (hR:R ∈ profiles F g v):((pool l R v b δ).card:ℝ)≤ M*q := by
      obtain ⟨C,hC,rfl⟩:=mem_image.mp hR
      apply pool_size _ _ hb hd hlt hl'
      apply many_light _ _ (fun _ => inter_subset_right) (by omega) hb hd
      have ha:=havg C
      rw [(mem_filter.mp hC).2] at ha
      rw [hc]
      exact ha
    calc
      _≤∑ R ∈ profiles F g v, ((pool l R v b δ).card:ℝ) := by
        rw [←Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _≤∑ _ ∈ profiles F g v, M*q:=sum_le_sum hcount
      _ = ((profiles F g v).card:ℝ)*q*M := by rw [sum_const,nsmul_eq_mul]; ring
      _≤_:=mulR
        ((mulR (hnum v) (show 0≤ q from (exp_pos _).le)).trans
          (envelope hk hlog hv hbound)) hm
  have he:profiles F g v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro R hr
    obtain ⟨C,hc,_⟩:=mem_image.mp hr
    exact hv (by rw [←(mem_filter.mp hc).2]; exact hg _)
  simp only [failure,he,biUnion_empty,card_empty,Nat.cast_zero]
  exact mul_nonneg (charge_pos _) (by positivity)

lemma obstruct {F:Finset (Finset (Fin m))} {g:(Fin r → ↥F) → Fin m}
    (C:Fin r → ↥F) {L:Lists m r} (hL:L ∈ allLists m r l)
    (f:Fin m → Fin r) (hf:∀ u, f u ∈ L u ∧ u ∈ (C (f u)).val) :
    L ∈ failure l b δ F g (g C) := by
  let v:=g C
  let R:=fun i => (C i).val ∩ stPrefix v
  have hr:R ∈ profiles F g v :=
    mem_image.mpr ⟨C,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  refine mem_biUnion.mpr ⟨R,hr,Fintype.mem_piFinset.mpr ?_⟩
  intro u
  have h:=Fintype.mem_piFinset.mp hL u
  split
  next hu =>
    apply mem_sdiff.mpr
    refine ⟨h,?_⟩
    intro hm
    have hno:=(mem_filter.mp ((mem_powersetCard.mp hm).1 (hf u).1)).2
    exact hno (mem_inter.mpr ⟨(hf u).2,(mem_filter.mp hu).1⟩)
  next => exact h


lemma list_prefix (hu:stUniform r G) (hr:2≤ r) {t:ℕ}
    (hb:0< b) (hd:0<δ) (hc:b+2*δ=c)
    (hk:0< k) (hlog:1≤ log k) (hl:1≤ l) (hlt:l≤ t)
    (hl':(l:ℝ)≤δ*t) (hbound:(t:ℝ)+3*log k≤δ*b^l*k)
    (F:Finset (Finset (Fin n))) (g:(Fin t → F) → Fin n) (hcov:covers G F)
    (hg:∀ C, k≤(g C).val+1)
    (ha:∀ C, stAveragePrefix (fun i => (C i).val) (g C)≤(1-c)*((g C).val+1:ℝ))
    (hn:∀ v, ((profiles F g v).card:ℝ)≤ exp ((v.val+1:ℝ)*t/k)) :
    l< listNum G := by
  by_contra! hlo
  let M:=allLists n t l
  let bad:=failure l b δ F g
  have hpos:0<(M.card:ℝ) := by
    have hh:0< t.choose l:=Nat.choose_pos hlt
    unfold M allLists
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      card_powersetCard,card_univ,Fintype.card_fin]
    positivity
  have hv (v:Fin n):((bad v).card:ℝ)≤ charge v.val * M.card :=
    failure_count hb hd hc hk hlog hl hlt hl' hbound hg ha hn v
  have hlt':(univ.biUnion bad).card< M.card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_sum]
    apply lt_of_le_of_lt (sum_le_sum (fun v _ => hv v))
    rw [←sum_mul]
    exact mul_lt_of_lt_one_left hpos (sum_charge _)
  obtain ⟨L,hL,hfree⟩:=exists_mem_notMem_of_card_lt_card hlt'
  obtain ⟨f,hf,hind⟩:=available hu hr hlo t L hL
  choose C hC hsub using fun j => hcov _ (hind j)
  let cs:Fin t → F:=fun j => ⟨C j,hC j⟩
  exact hfree (mem_biUnion.mpr ⟨g cs,mem_univ _,obstruct cs hL f
    (fun i => ⟨hf i,hsub _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)⟩)⟩)

variable {s t:ℕ}

lemma prefix_card (v:Fin n):(stPrefix v).card = v.val + 1 := by
  have h:stPrefix v = Finset.Iic v := by ext i; simp [stPrefix]
  rw [h,Fin.card_Iic]

-- A decreasing integer weight is a sum of indicators of prefixes.
lemma lower_weight (w:Fin n → ℕ) (hw:Antitone w)
    (f:Fin n → ℝ) (h:∀ v:Fin n, (v.val+1:ℝ)≤∑ i ∈ stPrefix v, f i) :
    (∑ i, (w i:ℝ))≤∑ i, (w i:ℝ)*f i := by
  let D:=univ.sup w
  have he (i:Fin n) :
      (w i:ℝ)*(f i-1) = ∑ j ∈ range D, if j< w i then f i-1 else 0 := by
    have hi:w i≤ D:=Finset.le_sup (mem_univ _)
    have ht:((range D).filter fun j => j< w i) = range (w i) := by
      ext j
      simp [and_iff_right_of_imp (fun hj => Nat.lt_of_lt_of_le hj hi)]
    rw [← sum_filter,ht,sum_const,card_range,nsmul_eq_mul]
  rw [← sub_nonneg,← sum_sub_distrib]
  simp_rw [← mul_sub_one,he]
  rw [sum_comm]
  apply sum_nonneg
  intro j _
  rw [← sum_filter]
  let S:=univ.filter fun i => j< w i
  change 0≤∑ i ∈ S, (f i-1)
  by_cases hs:S.Nonempty
  · obtain ⟨v,hv,hmax⟩:=S.exists_max_image id hs
    have heq:S = stPrefix v := by
      ext i
      constructor
      · intro hi
        exact mem_filter.mpr ⟨mem_univ _,hmax i hi⟩
      intro hi
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hv).2
        (hw (mem_filter.mp hi).2)⟩
    rw [heq,sum_sub_distrib,sum_const,prefix_card,nsmul_eq_mul]
    push_cast
    linarith [h v]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]

noncomputable def freq (T:Fin s → Finset (Fin n)) (v:Fin n):ℝ :=
  (∑ j, if v ∈ T j then 1 else 0)/s

lemma freq_sum (T:Fin s → Finset (Fin n)) (v:Fin n) :
    ∑ i ∈ stPrefix v, freq T i = stAveragePrefix T v := by
  unfold freq stAveragePrefix
  rw [← sum_div,sum_comm]
  simp only [sum_boole,filter_mem_eq_inter,inter_comm]

lemma freq_cost (T:Fin s → Finset (Fin n)) (w:Fin n → ℕ)
    (hs:0< s) {B:ℝ} (h:∀ j, ∑ i ∈ T j, (w i:ℝ)≤ B) :
    ∑ i, w i * freq T i≤ B := by
  unfold freq
  simp only [← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs)]
  simp only [mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_mem,univ_inter]
  calc
    _≤∑ _j:Fin s, B:=sum_le_sum fun j _ => h j
    _ = B*s := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

lemma common_prefix (w:Fin n → ℕ) (hw:Antitone w)
    (hD:0<∑ i, (w i:ℝ)) (k:Fin n)
    (hs:0< s) (ht:0< t)
    (T:Fin s → Finset (Fin n)) (C:Fin t → Finset (Fin n))
    (θ R x y z:ℝ) (hθ:0<θ) (hR:0< R) (h:x/θ + y/R + z<1)
    (hT:∀ j, ∑ i ∈ T j, (w i:ℝ)≤ x*(∑ i, (w i:ℝ)))
    (hC:∀ j, ∑ i ∈ C j, (w i:ℝ)≤ y*(∑ i, (w i:ℝ)))
    (hk:∑ i ∈ stPrefix k, (w i:ℝ)≤ z*(∑ i, (w i:ℝ))) :
    ∃ v, k≤ v ∧ stAveragePrefix T v≤θ*(v.val+1:ℝ) ∧
      stAveragePrefix C v≤ R*(v.val+1:ℝ) := by
  let f (i:Fin n):=freq T i/θ + freq C i/R + if i ∈ stPrefix k then 1 else 0
  by_contra! hn
  have hu (v:Fin n):(v.val+1:ℝ)≤∑ i ∈ stPrefix v, f i := by
    unfold f
    rw [sum_add_distrib,sum_add_distrib,← sum_div,← sum_div,freq_sum,freq_sum]
    have h1:0≤ stAveragePrefix T v / θ :=
      div_nonneg (by unfold stAveragePrefix; positivity) hθ.le
    have h2:0≤ stAveragePrefix C v / R :=
      div_nonneg (by unfold stAveragePrefix; positivity) hR.le
    have h3:0≤∑ i ∈ stPrefix v, if i ∈ stPrefix k then (1:ℝ) else 0 := by positivity
    rcases le_total k v with hv|hv
    · by_cases h':stAveragePrefix T v≤θ*(v.val+1:ℝ)
      · have hl:=(lt_div_iff₀ hR).mpr (by rw [mul_comm]; exact hn _ hv h')
        linarith
      have hl:=(lt_div_iff₀ hθ).mpr (by rw [mul_comm]; exact lt_of_not_ge h')
      linarith
    have hb:stPrefix v ⊆ stPrefix k:=fun i hi =>
      mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 hv⟩
    rw [sum_boole,filter_mem_eq_inter,inter_eq_left.mpr hb,prefix_card]
    push_cast
    linarith
  have hl:=lower_weight w hw f hu
  unfold f at hl
  simp only [mul_add,← mul_div_assoc,mul_ite,mul_one,mul_zero,sum_add_distrib,
    ← sum_div,sum_ite_mem,univ_inter] at hl
  have hh:=mul_lt_mul_of_pos_right h hD
  rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div] at hh
  have hh1:=div_le_div_of_nonneg_right (freq_cost T w hs hT) hθ.le
  have hh2:=div_le_div_of_nonneg_right (freq_cost C w ht hC) hR.le
  linarith only [hh,hh1,hh2,hl,hk]

lemma prefix_scale {τ ζ:ℝ} (hτ:0<τ) (hζ:0<ζ) (hr:2≤ r)
    (hz:ζ≤1/(12*(r.factorial:ℝ))) (ht:τ≤ζ^2/r) :
    let a:=(r.factorial:ℝ)
    let R:=1-1/a+8*ζ
    let θ:=τ/ζ^2
    0< R ∧ θ≤1 ∧ 2*r*τ/ζ≤2*ζ ∧
      (2*τ/ζ)/θ + (R-2*ζ)/R + ζ/(2*a)<1 ∧
        1 + log (1/θ)≤ log (1/τ) := by
  let a:=(r.factorial:ℝ)
  let R:=1-1/a+8*ζ
  have ha:(1:ℝ)≤ a := by unfold a; exact_mod_cast Nat.factorial_pos r
  have ha0:0< a := by linarith
  have hr':(1:ℝ)≤ r := by exact_mod_cast (by omega:1≤ r)
  have hr0:(0:ℝ)< r := by linarith
  have hz1:ζ≤1/12 :=
    hz.trans (one_div_le_one_div_of_le (by norm_num) (by change (12:ℝ)≤12*a;linarith))
  have hR:0< R := by
    unfold R
    linarith [one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) ha]
  have hz2:12*ζ*a≤1 := by
    have h:=(le_div_iff₀ (by positivity:0<12*a)).mp hz
    linarith
  have he:R*a≤ a-1/3 := by
    unfold R
    rw [add_mul,sub_mul,one_div_mul_cancel ha0.ne']
    linarith
  have hR1:R≤1 := by
    apply le_of_mul_le_mul_right _ ha0
    linarith
  refine ⟨hR,(div_le_one (by positivity)).mpr (ht.trans (div_le_self (sq_nonneg _) hr')),?_,?_,?_⟩
  · rw [div_le_iff₀ hζ]
    linarith [(le_div_iff₀ hr0).mp ht]
  · change (2*τ/ζ)/(τ/ζ^2)+(R-2*ζ)/R+ζ/(2*a)<1
    rw [show 2*τ/ζ/(τ/ζ^2) = 2*ζ by field_simp]
    have hh:4*R*a + R<4*a := by linarith
    field_simp
    linarith only [mul_lt_mul_of_pos_right hh hζ]
  · have hlog:1≤ log (1/ζ^2) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr (by
        apply le_trans exp_one_lt_d9.le
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_self_le_mul_self hζ.le hz1])
    rw [show 1/(τ/ζ^2) = 1/τ/(1/ζ^2) by field_simp,
      log_div (by positivity) (by positivity)]
    linarith

def compressSet (v:Fin n) (S:Finset (Fin n)):Finset (Fin (v.val+1)) :=
  (S ∩ stPrefix v).image (fun i => Fin.ofNat _ i.val)

def restoreSet (v:Fin n) (S:Finset (Fin (v.val+1))):Finset (Fin n) :=
  S.image (Fin.castLE (show v.val+1≤ n from v.isLt))

lemma restore_compress (v:Fin n) (S:Finset (Fin n)) :
    restoreSet v (compressSet v S) = S ∩ stPrefix v := by
  rw [restoreSet,compressSet,image_image]
  refine (image_congr (g:=id) ?_).trans image_id
  intro i hi
  apply Fin.ext
  change (Fin.ofNat (v.val+1) i.val).val = i.val
  rw [Fin.val_ofNat,Nat.mod_eq_of_lt]
  exact Nat.lt_succ_of_le (show i≤ v from (mem_filter.mp (mem_inter.mp hi).2).2)

lemma small_code (v:Fin n) (T:Fin s → Finset (Fin n)) (θ:ℝ)
    (hs:0< s) (h:stAveragePrefix T v≤θ*(v.val+1:ℝ)) :
    (fun i => compressSet v (T i)) ∈ smallFamilies s (v.val+1) ((s:ℝ)*θ*(↑(v.val+1:ℕ))) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum (fun i _ => Nat.cast_le.mpr
    (show (compressSet v (T i)).card≤(T i ∩ stPrefix v).card from card_image_le)))
  have hh:=(div_le_iff₀ (Nat.cast_pos.mpr hs)).mp h
  push_cast
  linarith only [hh]

noncomputable def traces (B:Finset (Finset (Fin n)))
    (g:(Fin t → B) → Fin n) (v:Fin n) :=
  ((univ:Finset (Fin t → B)).filter fun cs => g cs = v).image
    (fun cs i => (cs i).val ∩ stPrefix v)

def concatTuple {B:Finset (Finset (Fin n))}
    (T:B → Fin r → Finset (Fin n)) (cs:Fin t → B) (a:Fin (t*r)) :=
  T (cs (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2

lemma traces_card {B:Finset (Finset (Fin n))} (g:(Fin t → B) → Fin n)
    (T:B → Fin r → Finset (Fin n))
    (C:(Fin r → Finset (Fin n)) → Finset (Fin n))
    (hc:∀ c:B, C (T c) = c.val)
    (ho:∀ D v, C D ∩ stPrefix v = C (fun i => D i ∩ stPrefix v) ∩ stPrefix v)
    (θ:ℝ) (hθ:0<θ) (hθ1:θ≤1) (hs:0< t*r)
    (h:∀ cs, stAveragePrefix (concatTuple T cs) (g cs)≤θ*((g cs).val+1:ℝ))
    (v:Fin n) :
    ((traces B g v).card:ℝ) ≤
      exp ((↑(t*r:ℕ):ℝ)*θ*(↑(v.val+1:ℕ))*(1+log (1/θ))) := by
  let decode:=fun (D:Fin (t*r) → Finset (Fin (v.val+1))) (i:Fin t) =>
    C (fun j => restoreSet v (D (finProdFinEquiv (i,j)))) ∩ stPrefix v
  let S:=smallFamilies (t*r) (v.val+1) ((↑(t*r:ℕ):ℝ)*θ*(↑(v.val+1:ℕ)))
  have hsub:traces B g v ⊆ S.image decode := by
    intro z hz
    obtain ⟨cs,hcs,rfl⟩:=mem_image.mp hz
    have h':=h cs
    rw [(mem_filter.mp hcs).2] at h'
    refine mem_image.mpr ⟨_,small_code v _ θ hs h',?_⟩
    funext i
    change C (fun j => restoreSet v (compressSet v (concatTuple T cs
      (finProdFinEquiv (i,j))))) ∩ stPrefix v = (cs i).val ∩ stPrefix v
    simp only [concatTuple,Equiv.symm_apply_apply,restore_compress,← ho,hc]
  exact (Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)).trans
    (prove_claim_59 _ _ _ hθ.le hθ1)

lemma prefix_thm (h0:claim_39):claim_43 := by
  intro n r hn hr G hg hu hs hmono ζ τ hz hz' ht hd ht' k hk t hpos
  obtain ⟨C,hC,online⟩:=h0 n r hn hr G hg hu τ ζ ht hz hd
  let θ:=τ/ζ^2
  let R:=1 - 1/(r.factorial:ℝ) + 8*ζ
  have hθ:0<θ := by unfold θ; positivity
  obtain ⟨hR,hθ1,hb,hbudget,hlog⟩:=prefix_scale ht hz hr hz' ht'
  let w:=fun i:Fin n => stDegree G {i}
  let D:=∑ i, (w i:ℝ)
  have hD:0< D := by
    obtain ⟨E,hE⟩:=Multiset.card_pos_iff_exists_mem.mp hg
    obtain ⟨i,hi⟩:=card_pos.mp (show 0< E.card by rw [hu _ hE]; omega)
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    exact ⟨i,mem_univ _,Nat.cast_pos.mpr (Multiset.card_pos_iff_exists_mem.mpr
      ⟨E,Multiset.mem_filter.mpr ⟨hE,singleton_subset_iff.mpr hi⟩⟩)⟩
  have hcost (S:Finset (Fin n)) (x:ℝ) (h:stDegreeMeasure G S≤ x) :
      ∑ i ∈ S, (w i:ℝ)≤ x*D := by
    unfold stDegreeMeasure stAverageDegree at h
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')] at h
    exact (div_le_iff₀ hD).mp h
  let good:=fun T:Fin r → Finset (Fin n) =>
    (∀ i, stDegreeMeasure G (T i)≤2*τ/ζ) ∧ stDegreeMeasure G (C T)≤ R-2*ζ
  let B:=(univ.filter good).image C
  have exists_code (b:B):∃ T, good T ∧ C T = b.val := by
    obtain ⟨T,hT,he⟩:=mem_image.mp b.property
    exact ⟨T,(mem_filter.mp hT).2,he⟩
  choose T hT hdecode using exists_code
  have hp:0< t*r:=Nat.mul_pos hpos (by omega)
  have common (cs:Fin t → B):∃ v, k≤ v ∧
      stAveragePrefix (concatTuple T cs) v≤θ*(v.val+1:ℝ) ∧
      stAveragePrefix (fun i => (cs i).val) v≤ R*(v.val+1:ℝ) := by
    apply common_prefix w hmono hD k hp hpos _ _ θ R (2*τ/ζ) (R-2*ζ)
      (ζ/(2*(r.factorial:ℝ))) hθ hR hbudget
    · intro j
      exact hcost _ _ ((hT _).1 _)
    · intro i
      apply hcost
      rw [← hdecode]
      exact (hT _).2
    exact hcost _ _ hk
  choose g hkg hsmall hsize using common
  refine ⟨B,g,hkg,?_,?_,hsize⟩
  · intro I hi
    obtain ⟨U,_,hI,h1,_,h2⟩:=hC I hi
    have hgood:good U:=⟨h1,by unfold R; linarith only [hb,h2]⟩
    exact ⟨C U,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hgood⟩),hI⟩
  intro v
  apply (traces_card g T C hdecode (online hs) θ hθ hθ1 hp hsmall v).trans
  apply exp_le_exp.mpr
  apply (mulL hlog (show (0:ℝ) ≤
    (↑(t*r:ℕ):ℝ)*θ*(↑(v.val+1:ℕ)) by positivity)).trans
  unfold θ
  push_cast
  exact le_of_eq (by ring)

lemma edge_scale {θ:ℝ} (hr:2≤ r) (h:0<θ) :
    (1/(r:ℝ)^(1+θ))^(r-1)<1/(r.factorial:ℝ) := by
  have h1:(1:ℝ)< r := by exact_mod_cast hr
  have h2:r.factorial≤ r^(r-1) := by
    suffices h:∀ j:ℕ, (j+1).factorial≤(j+1)^j by
      cases r with
      | zero => omega
      | succ j => simpa using h j
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.factorial_succ,pow_succ']
      exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (by omega) _))
  rw [one_div,inv_pow,one_div]
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  apply (show (r.factorial:ℝ)≤(r:ℝ)^(r-1) by exact_mod_cast h2).trans_lt
  exact pow_lt_pow_left₀ (by simpa using rpow_lt_rpow_of_exponent_lt h1 (show (1:ℝ)<1+θ by linarith)) (by positivity) (by omega)

lemma front_rate {ε θ q d:ℝ} (hr:2≤ r) (ht:0<θ) (ht':θ<1)
    (hε:3*θ*rate r≤ε) (he:q = (1-θ)*rate r)
    (hc:c = (1/(r:ℝ)^(1+θ))^(r-1)) (hd:1< d) (hk:d^q≤ k) :
    (1/((r:ℝ)-1)^2-ε)*logb r d≤(1-θ)*log k/log (1/c) := by
  have h:=log_to_list hr ht ht' hε he rfl hd hk
  have hr2:(2:ℝ)≤ r := by exact_mod_cast hr
  have hr1:1<(r:ℝ) := by linarith
  have hge:0≤ logb r d:=div_nonneg (log_pos hd).le (log_pos hr1).le
  have hx (x:ℝ):1/x^(r-1) = (1/x)^(r-1) := by simp
  rw [hc,hx (1/(r:ℝ)^(1+θ)),log_pow,Nat.cast_sub (by omega:1≤ r),Nat.cast_one,
    mul_comm ((r:ℝ)-1),← div_div]
  apply le_trans _ (div_le_div_of_nonneg_right h (by linarith:0≤(r:ℝ)-1))
  rw [le_div_iff₀ (by linarith:0<(r:ℝ)-1),mul_right_comm]
  apply mulR _ hge
  have h0:0≤ε := by
    have:0< rate r := by unfold rate; positivity
    exact (show 0≤3*θ*rate r by positivity).trans hε
  have h':1/((r:ℝ)-1)^2*((r:ℝ)-1) = rate r := by
    have hh:0<(r:ℝ)-1 := by linarith
    unfold rate
    field_simp
  nlinarith

lemma simple_data {η d:ℝ} (hu:stUniform r G) (hs:stSimple G)
    (hn:0< n) (hr:2≤ r) (hη:0<η) (hd:1< d)
    (he:d = stAverageDegree G) :
    sparseMax G r η d ∧ d≤ n ∧ ∀ v, stDegreeMeasure G (stPrefix v)≤(v.val+1:ℝ)/d := by
  have h2:(1:ℝ)< r := by exact_mod_cast hr
  have hd0:0< d := by linarith
  have hw (i:Fin n):(stDegree G {i}:ℝ)≤ n := by
    exact_mod_cast star_bound hu hr hs i
  refine ⟨?_,?_,?_⟩
  · intro i j hj hj'
    have h0:(j:ℝ)≤ r := by exact_mod_cast hj'
    apply (show (stMaximumDegree G i j:ℝ)≤1 by exact_mod_cast simple_bound hs i j hj).trans
    exact one_le_rpow hd.le (by have:=sub_nonneg.mpr h0; positivity)
  · rw [he,stAverageDegree,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    simpa [sq] using sum_le_sum (s:=univ) (fun i _ => hw i)
  intro v
  rw [stDegreeMeasure,← he,div_le_div_iff₀ (by positivity) hd0]
  have h:=sum_le_sum (s:=stPrefix v) (fun i _ => hw i)
  rw [sum_const,prefix_card,nsmul_eq_mul] at h
  push_cast at h
  rw [← mul_assoc]
  exact mulR h hd0.le

lemma cost_ceiling {ζ τ:ℝ} {z:ℕ} (hζ:0<ζ) (ht:0<τ)
    (hr:2≤ r) (hu:ζ≤ slack r) (hτ:τ≤ζ^2/r)
    (hz:ζ⁻¹^2≤(z:ℝ)) (h:z*expense r τ≤1/(k:ℝ)) :
    r*ζ⁻¹^2*τ*log (1/τ)≤1/(k:ℝ) := by
  have hr2:(2:ℝ)≤ r := by exact_mod_cast hr
  have h1:=(step_params r).2.1
  have hs:scale r*τ≤1 := by
    have:=(step_params r).1
    rw [scale,div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith [(le_div_iff₀ (by linarith:(0:ℝ)< r)).mp hτ]
  have hl:=log_nonneg ((le_div_iff₀ (by positivity)).mpr (by simpa using hs :
    1*(scale r*τ)≤1))
  have hh:log (1/τ)≤ scale r*(1+log (1/(scale r*τ))) := by
    have he:log (1/τ) = log (scale r) + log (1/(scale r*τ)) := by
      rw [← log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    linarith [log_le_sub_one_of_pos (show 0< scale r by linarith),
      le_mul_of_one_le_left hl h1]
  apply le_trans _ ((mulR hz (expense_nonneg ht hs)).trans h)
  apply (mulL hh (by positivity:0≤(r:ℝ)*ζ⁻¹^2*τ)).trans
  exact le_of_eq (by unfold expense; ring)

lemma all_theorem (base:claim_39):claim_3 := by
  intro r hr ε he
  have hr1:(1:ℝ)< r := by exact_mod_cast hr
  have hR:0< rate r := by unfold rate; positivity
  let θ:=min (1/2) (ε/(3*rate r))
  have ht:0<θ := by unfold θ; positivity
  have ht':θ<1:=(min_le_left _ _).trans_lt (by norm_num)
  have hε:3*θ*rate r≤ε := by
    rw [mul_comm (3:ℝ),mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let q:=(1-θ)*rate r
  let η:=θ*rate r/4
  let p:=q+2*η
  let c:=(1/(r:ℝ)^(1+θ))^(r-1)
  let ζ:=min (slack r) ((1/r.factorial-c)/8)
  let v:=ζ/(2*r.factorial)
  have hc:0< c := by unfold c; positivity
  have hc':c<1/(r.factorial:ℝ):=edge_scale hr ht
  have hζ:0<ζ:=lt_min (step_params r).1 (by linarith)
  have hz:ζ≤ slack r:=min_le_left _ _
  have hf:(1:ℝ)≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hv:0< v := by unfold v; positivity
  have hv':v≤1 := by
    have h:ζ≤1:=hz.trans ((div_le_one (by positivity)).mpr (by linarith))
    unfold v
    rw [div_le_one (by positivity)]
    linarith
  have hc1:=hc'.trans_le (div_le_self (by norm_num) hf)
  have hq:0< q:=mul_pos (sub_pos.mpr ht') hR
  have hη:0<η := by unfold η; positivity
  have hp:p+2*η = rate r := by unfold p q η; ring
  obtain ⟨k₀,hk₀⟩:=constants θ c ht ht' hc hc1
  obtain ⟨D,hD⟩:=Filter.eventually_atTop.1 (constants_eventually hr
    (show (0:ℝ)<1 by norm_num) hη hq (show p=q+2*η from rfl) hp hζ hv ⌈ζ⁻¹^2⌉₊ k₀)
  obtain ⟨β,D',hβ,hD',reg⟩:=regular_theorem base r hr ε he
  refine ⟨max D D',lt_of_lt_of_le (by linarith:0< D') (le_max_right _ _),?_⟩
  intro n G hu hs hd
  have hd1:=(hD _ (max_le_iff.mp hd).1).1
  have hn:0< n := by
    by_contra! h
    have h0:n = 0 := by omega
    norm_num [stAverageDegree,h0] at hd1
  refine ⟨?_,fun hreg => reg n G hu hs.1 hreg (max_le_iff.mp hd).2
    (simple_data hu hs hn hr hβ hd1 rfl).1⟩
  obtain ⟨H,hu,hs,ha,hdg,hcomp⟩:=reorder hu hr hs
  rw [← hdg] at hd hd1 ⊢
  let d:=stAverageDegree H
  obtain ⟨_,k,hkk,hqk,hkd,hτ,hcode,hcost⟩:=hD d (max_le_iff.mp hd).1
  obtain ⟨hm,hdn,hpre⟩:=simple_data hu hs hn hr hη hd1 rfl
  have hG:0< H.card := by
    have h':=mass_iff hu hn
    have h1:(0:ℝ)< n*stAverageDegree H:=mul_pos (Nat.cast_pos.mpr hn) (by linarith)
    rw [h'] at h1
    exact Nat.cast_pos.mp (pos_of_mul_pos_right h1 (Nat.cast_nonneg _))
  have hd0:0< d := by unfold d; linarith
  have hδ:stCodegree r H (d^(-p))≤ζ := by
    have h:=sparse_subgraph hr hn hd1 (show (0:ℝ)<1 by norm_num) hη hp hm
      (U:=univ) (by simp [stInduced])
    simpa only [show stInduced H univ = H by simp [stInduced]] using h.trans hcode
  obtain ⟨b,δ,hb0,hδ0,hcδ,hk,hlog,hl,ht1,ht2,hbound⟩:=hk₀ k hkk
  have hkn:k≤ n := by
    exact_mod_cast (hkd.trans ((mul_le_of_le_one_left hd0.le hv').trans hdn))
  let w:Fin n:=⟨k-1,by omega⟩
  have hw:w.val+1 = k:=Nat.sub_add_cancel hk
  have hw':stDegreeMeasure H (stPrefix w)≤ v := by
    apply (hpre w).trans
    rw [show (w.val+1:ℝ)=k by exact_mod_cast hw]
    exact (div_le_iff₀ hd0).mpr hkd
  let l:=⌊(1-θ)*log k/log (1/c)⌋₊
  let t:=⌊2*(l:ℝ)^2/c⌋₊
  obtain ⟨B,g,hg,hcover,hcount,hsize⟩:=prefix_thm base n r hn hr H hG hu hs ha
    ζ (d^(-p)) hζ hz (by positivity) hδ hτ w hw' t (hl.trans ht1)
  have hlo:l< listNum H := by
    apply list_prefix hu hr hb0 hδ0 hcδ hk hlog hl ht1 ht2 hbound B g
      (fun I hi => hcover I (Or.inl hi))
    · intro cs
      rw [← hw]
      exact Nat.add_le_add_right (hg _) _
    · intro cs
      apply (hsize cs).trans
      apply mulR _ (by positivity)
      linarith [show ζ≤(1/r.factorial-c)/8 from min_le_right _ _]
    intro u
    apply (hcount u).trans
    apply exp_le_exp.mpr
    have hx:=cost_ceiling hζ (rpow_pos_of_pos hd0 (-p)) hr hz hτ
      (Nat.le_ceil _) hcost
    have hu:=mulR hx (show 0≤(u.val+1:ℝ)*t by positivity)
    rw [one_div_mul_eq_div] at hu
    linarith only [hu]
  exact (front_rate hr ht ht' hε (show q=(1-θ)*rate r from rfl)
    (show c = _ from rfl) hd1 hqk).trans (Nat.lt_of_floor_lt (hlo.trans_le hcomp)).le

theorem prove_claim_65 : Audit.A4248.claim_65 := regular_theorem Audit.A4248.prove_claim_39

theorem prove_claim_3 : Audit.A4248.claim_3 := all_theorem Audit.A4248.prove_claim_39

end Sub.S8497
