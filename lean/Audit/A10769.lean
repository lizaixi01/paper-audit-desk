import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10769

open Real

open Set hiding univ

open scoped Classical

variable {p q x y D : ℝ}

theorem cmul_log_pos (hx : 0 < x) : 0 < (x+1)*log (x+1)-x := by
  have h : 0 < x+1 := by linarith
  have h1 := log_lt_sub_one_of_pos (inv_pos.mpr h)
    (show (x+1)⁻¹ ≠ 1 from inv_ne_one.mpr (by linarith))
  rw [log_inv] at h1
  have h2 := mul_lt_mul_of_pos_left h1 h
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at h2
  linarith

noncomputable def rootL (p t : ℝ) := (t*p+1)^(1/t)

noncomputable def compK (p t : ℝ) := (t*p+1)^((t-1)/t)

noncomputable def rateL (p t : ℝ) := (t*p+1)*log (t*p+1)/t^2 - p/t

theorem rootL_pos (hp : 0 < p) (hx : 0 < x) : 0 < rootL p x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem compK_pos (hp : 0 < p) (hx : 0 < x) : 0 < compK p x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem rootL_compK (hp : 0 < p) (hx : 0 < x) : rootL p x * compK p x = x*p+1 := by
  rw [rootL,compK,← Real.rpow_add (by positivity),show 1/x+(x-1)/x = 1 by field_simp;ring,
    Real.rpow_one]

theorem rateL_pos (hp : 0 < p) (hx : 0 < x) : 0 < rateL p x := by
  unfold rateL
  have h := cmul_log_pos (mul_pos hx hp)
  field_simp
  nlinarith

theorem rootL_deriv (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (rootL p) (-(rateL p x) / compK p x) x := by
  have ht : 0 < x*p+1 := by positivity
  have h := (((hasDerivAt_id' x).mul_const p).add_const 1).rpow
    ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx.ne') ht
  convert h using 1
  · rfl
  have hw := rootL_compK hp hx
  have hh := compK_pos hp hx
  have h1 : 1/x-1 = -((x-1)/x) := by field_simp;ring
  rw [h1,Real.rpow_neg ht.le,show (x*p+1)^((x-1)/x) = compK p x from rfl,
    show (x*p+1)^(1/x) = rootL p x from rfl,rateL]
  field_simp
  linear_combination log (x*p+1) * hw

theorem rootL_anti (hp : 0 < p) : StrictAntiOn (rootL p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ h => (rootL_deriv hp h).continuousAt.continuousWithinAt
  intro t ht
  have h0 : 0 < t := interior_subset ht
  rw [(rootL_deriv hp h0).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (rateL_pos hp h0)) (compK_pos hp h0)

variable {V W : Type}

open Finset

variable (G : SimpleGraph V)

def stableIn (S : Finset V) : Prop := ∀ i ∈ S, ∀ j ∈ S, ¬ G.Adj i j

noncomputable def part (S : Finset V) (z : V → ℝ) :=
  ∑ T ∈ S.powerset, if stableIn G T then ∏ i ∈ T, z i else 0

noncomputable def indep (S : Finset V) := (S.powerset.filter (stableIn G)).card

noncomputable def indPoly (S : Finset V) (p : ℝ) := part G S (fun _ => p)

noncomputable def nb (S : Finset V) (i : V) := S.filter (G.Adj i)

noncomputable def deg (S : Finset V) (i : V) := (nb G S i).card

theorem nb_mem {S : Finset V} {i j : V} : j ∈ nb G S i ↔ j ∈ S ∧ G.Adj i j := Finset.mem_filter

theorem nb_sub (S : Finset V) (i : V) : nb G S i ⊆ S := Finset.filter_subset _ _

theorem nb_mono {S T : Finset V} (h : S ⊆ T) (i : V) : nb G S i ⊆ nb G T i :=
  fun _ hj => (nb_mem G).mpr ⟨h ((nb_mem G).mp hj).1,((nb_mem G).mp hj).2⟩

theorem deg_mono {S T : Finset V} (h : S ⊆ T) (i : V) : deg G S i ≤ deg G T i :=
  Finset.card_le_card (nb_mono G h i)

theorem deg_pos {S : Finset V} {i j : V} (hj : j ∈ S) (h : G.Adj i j) : 0 < deg G S i :=
  Finset.card_pos.mpr ⟨j,(nb_mem G).mpr ⟨hj,h⟩⟩

theorem part_one (S : Finset V) : indPoly G S 1 = indep G S := by
  simp [indPoly,part,indep,Finset.sum_boole]

variable [DecidableEq V]

noncomputable def closedN (S : Finset V) (i : V) := insert i (nb G S i)

noncomputable def restV (S : Finset V) (i : V) := S \ closedN G S i

theorem closed_mem {S : Finset V} {i j : V} :
    j ∈ closedN G S i ↔ j = i ∨ j ∈ S ∧ G.Adj i j := by
  rw [closedN,Finset.mem_insert,nb_mem]

theorem rest_mem {S : Finset V} {i j : V} :
    j ∈ restV G S i ↔ j ∈ S ∧ j ≠ i ∧ ¬ G.Adj i j := by
  rw [restV,Finset.mem_sdiff,closed_mem]
  tauto

theorem rest_sub (S : Finset V) (i : V) : restV G S i ⊆ S.erase i := by
  intro j hj
  obtain ⟨h,h',_⟩ := (rest_mem G).mp hj
  exact Finset.mem_erase.mpr ⟨h',h⟩

theorem stable_insert (T : Finset V) (i : V) :
    stableIn G (insert i T) ↔ stableIn G T ∧ ∀ j ∈ T, ¬ G.Adj i j := by
  constructor
  · intro h
    exact ⟨fun j hj k hk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk),
      fun j hj => h i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)⟩
  rintro ⟨h,ha⟩ u hu v hv e
  rcases Finset.mem_insert.mp hu with rfl|hu'
  · rcases Finset.mem_insert.mp hv with rfl|hv'
    · exact e.ne rfl
    exact ha _ hv' e
  rcases Finset.mem_insert.mp hv with rfl|hv'
  · exact ha _ hu' e.symm
  exact h _ hu' _ hv' e

theorem part_recur {S : Finset V} {i : V} (hi : i ∈ S) (z : V → ℝ) :
    part G S z = part G (S.erase i) z + z i * part G (restV G S i) z := by
  let f := fun T : Finset V => if stableIn G T then ∏ j ∈ T, z j else 0
  change (∑ T ∈ S.powerset, f T) = _
  conv_lhs => rw [← Finset.insert_erase hi,Finset.sum_powerset_insert (Finset.notMem_erase i S)]
  apply congrArg ((∑ T ∈ (S.erase i).powerset, f T) + ·)
  change _ = z i * ∑ T ∈ (restV G S i).powerset, f T
  rw [Finset.mul_sum]
  symm
  apply Eq.trans _ (Finset.sum_subset (Finset.powerset_mono.mpr (rest_sub G S i)) (f := fun T => f (insert i T)) ?_)
  · apply Finset.sum_congr rfl
    intro T ht
    have hs := Finset.mem_powerset.mp ht
    have hne : i ∉ T := fun h => ((rest_mem G).mp (hs h)).2.1 rfl
    have hh : ∀ j ∈ T, ¬ G.Adj i j := fun j hj => ((rest_mem G).mp (hs hj)).2.2
    simp [f,stable_insert,and_iff_left hh,Finset.prod_insert hne]
  intro T ht hn
  suffices ¬stableIn G (insert i T) by simp [f,this]
  intro h
  apply hn
  refine Finset.mem_powerset.mpr fun j hj => ?_
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp (Finset.mem_powerset.mp ht hj)
  exact (rest_mem G).mpr ⟨hm,hne,((stable_insert G _ _).mp h).2 _ hj⟩

def partLemma9 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (w : V), w ∈ S →
    indep G S = indep G (S.erase w) + indep G (restV G S w) ∧
    ∀ p : ℝ, indPoly G S p = indPoly G (S.erase w) p + p * indPoly G (restV G S w) p

theorem prove_partLemma9 : partLemma9 := by
  intro V di G S w hw
  refine ⟨?_,fun _ => part_recur G hw _⟩
  have h : indPoly G S 1 = indPoly G (S.erase w) 1 + 1 * indPoly G (restV G S w) 1 :=
    part_recur G hw _
  rw [part_one,part_one,part_one,one_mul] at h
  exact_mod_cast h

theorem nb_erase (S : Finset V) (i j : V) : nb G (S.erase i) j = (nb G S j).erase i := by
  ext u
  simp only [nb_mem,Finset.mem_erase,and_assoc]

theorem deg_erase_adj {S : Finset V} {i j : V} (hi : i ∈ S) (h : G.Adj i j) :
    deg G (S.erase i) j + 1 = deg G S j := by
  rw [deg,deg,nb_erase]
  exact Finset.card_erase_add_one ((nb_mem G).mpr ⟨hi,h.symm⟩)

theorem deg_erase_ne {S : Finset V} {i j : V} (h : ¬G.Adj i j) :
    deg G (S.erase i) j = deg G S j := by
  rw [deg,nb_erase,Finset.erase_eq_of_notMem (by rw [nb_mem,G.adj_comm];tauto)]
  rfl

def maximumAt (S : Finset V) (i : V) : Prop := i ∈ S ∧ ∀ j ∈ S, deg G S j ≤ deg G S i

noncomputable def remXY (x y : ℝ) :=
  x*log x+y*log y+x*y/(x+y-1)*log x*log y-(x+y-1)*log (x+y-1)

noncomputable def qraw (d x : ℝ) := d+x*log x

noncomputable def balance (c t : ℝ) := qraw (2*c-1) (c-t) * qraw (2*c-1) (c+t)

noncomputable def gammaL (c t : ℝ) :=
  (c-t-1)*log (c+t)-(c+t-1)*log (c-t)

noncomputable def balSlope (c t : ℝ) :=
  gammaL c t - 2*t*log (c+t)*log (c-t)

theorem gamma_nonpos {c t : ℝ} (ht : 0 ≤ t) (hc : t ≤ c-1) : gammaL c t ≤ 0 := by
  have h (x y : ℝ) (hx : 1 ≤ x) (hy : x ≤ y) : (x-1)*log y ≤ (y-1)*log x := by
    by_cases he : x = 1
    · simp [he]
    have hx' : 0 < x-1 := sub_pos.mpr (lt_of_le_of_ne hx (Ne.symm he))
    have hy' : 0 < y-1 := by linarith
    have ha := (rootL_anti one_pos).antitoneOn (show x-1 ∈ Ioi (0:ℝ) from hx')
      (show y-1 ∈ Ioi (0:ℝ) from hy') (sub_le_sub_right hy 1)
    have hl := Real.log_le_log (rootL_pos one_pos hy') ha
    simp only [rootL,mul_one,sub_add_cancel,Real.log_rpow (show 0 < x by linarith),
      Real.log_rpow (show 0 < y by linarith)] at hl
    field_simp at hl
    linarith
  exact sub_nonpos.mpr (h _ _ (by linarith) (by linarith))

theorem balSlope_nonpos {c t : ℝ} (ht : 0 ≤ t) (hc : t ≤ c-1) : balSlope c t ≤ 0 :=
  sub_nonpos.mpr ((gamma_nonpos ht hc).trans
    (mul_nonneg (mul_nonneg (by positivity) (log_nonneg (by linarith))) (log_nonneg (by linarith))))

theorem qraw_deriv (d : ℝ) (hx : 0 < x) :
    HasDerivAt (qraw d) (log x+1) x := by
  have h := ((hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne')).const_add d
  convert h using 1
  · rfl
  field_simp

theorem balance_deriv {c t : ℝ} (ht : 0 ≤ t) (hc : t ≤ c-1) :
    HasDerivAt (balance c) (balSlope c t) t := by
  have h := ((qraw_deriv (2*c-1) (show 0 < c-t by linarith)).comp t
    ((hasDerivAt_id' t).const_sub c)).mul
    ((qraw_deriv (2*c-1) (show 0 < c+t by linarith)).comp t ((hasDerivAt_id' t).const_add c))
  convert h using 1
  · rfl
  simp only [balSlope,gammaL,qraw,Function.comp_apply]
  ring

theorem balance_anti (c : ℝ) : AntitoneOn (balance c) (Icc 0 (c-1)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun _ ht => (balance_deriv ht.1 ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have h := interior_subset ht
    exact (balance_deriv h.1 h.2).differentiableAt.differentiableWithinAt
  intro t ht
  have h := interior_subset ht
  rw [(balance_deriv h.1 h.2).deriv]
  exact balSlope_nonpos h.1 h.2

theorem remXY_nonneg (hx : 1 ≤ x) (hy : 1 ≤ y) : 0 ≤ remXY x y := by
  wlog h : x ≤ y generalizing x y
  · have hh := this hy hx (le_of_not_ge h)
    rwa [show remXY x y = remXY y x by unfold remXY;rw [add_comm x y];ring]
  let c := (x+y)/2
  let a := (y-x)/2
  have hc : 1 ≤ c := by unfold c;linarith
  have ha : a ∈ Icc 0 (c-1) := by unfold c a;constructor <;> linarith
  have hh := balance_anti c ha (show c-1 ∈ Icc 0 (c-1) from ⟨by linarith,le_rfl⟩) ha.2
  have hd : 0 < x+y-1 := by linarith
  rw [balance,balance,show c-a=x by unfold c a;ring,show c+a=y by unfold c a;ring,
    show c-(c-1) = 1 by ring,show c+(c-1) = x+y-1 by unfold c;ring,
    show 2*c-1=x+y-1 by unfold c;ring] at hh
  simp only [qraw,log_one,mul_zero,add_zero] at hh
  apply le_of_mul_le_mul_left _ hd
  rw [mul_zero]
  have he : (x+y-1)*remXY x y =
      (x+y-1+x*log x)*(x+y-1+y*log y) - (x+y-1)*(x+y-1+(x+y-1)*log (x+y-1)) := by
    unfold remXY
    field_simp
    ring
  rw [he]
  exact sub_nonneg.mpr hh

noncomputable def mix (p q x y : ℝ) := (1+q)^y+(1+p)^x-1

noncomputable def edgeVal (p q x y : ℝ) := (mix p q x y)^(1/(y*x))

noncomputable def phi (p q x y : ℝ) := (1/(y*x))*log (mix p q x y)

noncomputable def slopeX (p q x y : ℝ) :=
  (1+p)^x*log (1+p)/(y*x*mix p q x y) - log (mix p q x y)/(y*x^2)

theorem mass_ge (hp : 0 ≤ p) (hx : 0 ≤ x) : 1 ≤ (1+p)^x :=
  Real.one_le_rpow (by linarith) hx

theorem mix_ge (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1 ≤ mix p q x y := by unfold mix;linarith [mass_ge hp hx,mass_ge hq hy]

theorem mix_pos (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < mix p q x y := one_pos.trans_le (mix_ge hp hq hx hy)

theorem edgeVal_pos (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < edgeVal p q x y := Real.rpow_pos_of_pos (mix_pos hp hq hx hy) _

theorem log_edge (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    log (edgeVal p q x y) = phi p q x y := Real.log_rpow (mix_pos hp hq hx hy) _

theorem phi_slope (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z => phi p q z y) (slopeX p q x y) x := by
  have h := (((hasDerivAt_id' x).const_rpow (show 0 < 1+p by positivity)).const_add
    ((1+q)^y)).sub_const 1
  have hM := mix_pos hp hq hx.le hy.le
  have hh := ((hasDerivAt_const x (1:ℝ)).fun_div ((hasDerivAt_id' x).const_mul y)
    (by positivity)).mul (h.log hM.ne')
  convert hh using 1
  · rfl
  unfold slopeX mix
  unfold mix at hM
  field_simp
  ring

theorem slopeX_deriv (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (slopeX p q x) (-remXY ((1+p)^x) ((1+q)^y)/(x^2*y^2*mix p q x y)) y := by
  have h := (((hasDerivAt_id' y).const_rpow (show 0 < 1+q by positivity)).add_const
    ((1+p)^x)).sub_const 1
  have hM := mix_pos hp hq hx.le hy.le
  have hd := ((hasDerivAt_const y ((1+p)^x*log (1+p))).fun_div
    (((hasDerivAt_id' y).mul_const x).mul h)
      (show y*x*mix p q x y ≠ 0 from by positivity)).fun_sub
    ((h.log hM.ne').fun_div ((hasDerivAt_id' y).mul_const (x^2)) (by positivity))
  convert hd using 1
  · rfl
  rw [remXY,Real.log_rpow (show 0 < 1+p by positivity),Real.log_rpow (show 0 < 1+q by positivity),
    add_comm ((1+p)^x) ((1+q)^y)]
  simp only [Pi.mul_apply]
  unfold mix at hM ⊢
  field_simp
  ring

theorem slopeX_anti (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) :
    AntitoneOn (slopeX p q x) (Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ ht => (slopeX_deriv hp hq hx ht).continuousAt.continuousWithinAt
  · exact fun _ ht => (slopeX_deriv hp hq hx (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  have ht0 : 0 < t := interior_subset ht
  rw [(slopeX_deriv hp hq hx ht0).deriv]
  have hM := mix_pos hp hq hx.le ht0.le
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (remXY_nonneg (mass_ge hp hx.le) (mass_ge hq ht0.le))) (by positivity)

def partLemma17 : Prop :=
  ∀ a b p q : ℝ, 0 < a → a ≤ b → 0 ≤ p → 0 ≤ q →
    MonotoneOn (fun t => edgeVal p q t a / edgeVal p q t b) (Ioi 0)

theorem prove_partLemma17 : partLemma17 := by
  intro a b p q ha hab hp hq
  have hb := ha.trans_le hab
  let f := fun x => phi p q x a - phi p q x b
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (slopeX p q x a - slopeX p q x b) x :=
    (phi_slope hp hq hx ha).fun_sub (phi_slope hp hq hx hb)
  have hm : MonotoneOn f (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun _ h => (hd _ h).continuousAt.continuousWithinAt
    · exact fun _ h => (hd _ (interior_subset h)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht0 : 0 < t := interior_subset ht
    rw [(hd t ht0).deriv]
    exact sub_nonneg.mpr (slopeX_anti hp hq ht0 ha hb hab)
  intro x hx y hy hxy
  have hx' : 0 ≤ x := (show 0 < x from hx).le
  have hy' : 0 ≤ y := (show 0 < y from hy).le
  have hpos (t : ℝ) (ht : 0 ≤ t) :=
    div_pos (edgeVal_pos hp hq ht ha.le) (edgeVal_pos hp hq ht hb.le)
  apply (Real.log_le_log_iff (hpos _ hx') (hpos _ hy')).mp
  rw [Real.log_div (edgeVal_pos hp hq hx' ha.le).ne' (edgeVal_pos hp hq hx' hb.le).ne',
    Real.log_div (edgeVal_pos hp hq hy' ha.le).ne' (edgeVal_pos hp hq hy' hb.le).ne',
    log_edge hp hq hx' ha.le,log_edge hp hq hx' hb.le,log_edge hp hq hy' ha.le,
    log_edge hp hq hy' hb.le]
  exact hm hx hy hxy

theorem edge_symm (p q x y : ℝ) : edgeVal p q x y = edgeVal q p y x := by
  rw [edgeVal,edgeVal,mix,mix,add_comm ((1+q)^y),mul_comm y x]

variable {a b d t : ℝ}

noncomputable def softL (b x : ℝ) := log (exp x+b)

theorem softL_deriv (hb : 0 < b) (x : ℝ) :
    HasDerivAt (softL b) (exp x/(exp x+b)) x :=
  ((Real.hasDerivAt_exp x).add_const b).log (by dsimp;positivity)

theorem softL_strict (hb : 0 < b) : StrictConvexOn ℝ Set.univ (softL b) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_univ)
    (fun x _ => (softL_deriv hb x).continuousAt.continuousWithinAt)
  intro x _ y _ h
  rw [(softL_deriv hb x).deriv,(softL_deriv hb y).deriv,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right (exp_lt_exp.mpr h) hb]

theorem softL_jensen (ha : 1 < a) (hd : 1 < d) (hb : 0 < b) :
    log (a*d)*log (a+b) < log a*log (a*d+b)+log d*log (1+b) := by
  have ha' : 0 < a := by linarith
  have hd' : 0 < d := by linarith
  have hl := log_pos ha
  have hld := log_pos hd
  have hp : 0 < log (a*d) := by rw [Real.log_mul ha'.ne' hd'.ne']; positivity
  have h := (softL_strict hb).2 (Set.mem_univ (log (a*d))) (Set.mem_univ 0) hp.ne'
    (div_pos hl hp) (div_pos hld hp) (by rw [← add_div,← Real.log_mul ha'.ne' hd'.ne',div_self hp.ne'])
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hp.ne',softL,exp_log ha',
    exp_log (mul_pos ha' hd'),exp_zero] at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,lt_div_iff₀ hp] at h
  rwa [mul_comm (log (a*d))]

noncomputable def gapA (a d b : ℝ) := (a*d+b)*log (a*d+b)*log a+
    (1+b)*log (1+b)*log d-(a+b)*log (a+b)*log (a*d)-(a*d-a)*log (a*d)*log a

theorem gapA_deriv (ha : 1 < a) (hd : 1 < d) (hb : 0 ≤ b) :
    HasDerivAt (gapA a d) (log a*log (a*d+b)+log d*log (1+b)-log (a*d)*log (a+b)) b := by
  have h (x : ℝ) (hx : 0 < x) := ((hasDerivAt_id' b).const_add x).mul
    (((hasDerivAt_id' b).const_add x).log (by dsimp;positivity))
  have hp : 0 < a := by linarith
  have hq : 0 < d := by linarith
  convert ((((h (a*d) (by positivity)).mul_const (log a)).add
    ((h 1 one_pos).mul_const (log d))).sub ((h a hp).mul_const (log (a*d)))).sub_const
      ((a*d-a)*log (a*d)*log a) using 1
  · rfl
  simp only [one_mul,mul_one_div_cancel (by positivity : a*d+b ≠ 0),
    mul_one_div_cancel (by positivity : 1+b ≠ 0),mul_one_div_cancel (by positivity : a+b ≠ 0),
    Real.log_mul hp.ne' hq.ne']
  ring

theorem gapA_mono (ha : 1 < a) (hd : 1 < d) : StrictMonoOn (gapA a d) (Ici 0) := by
  have hm : StrictMonoOn (gapA a d) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (gapA_deriv ha hd hx).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(gapA_deriv ha hd (le_of_lt hx)).deriv]
    exact sub_pos.mpr (softL_jensen ha hd hx)
  exact hm

theorem gapA_pos (ha : 1 < a) (hd : 1 < d) (hb : 0 < b) : 0 < gapA a d b := by
  have eq0 : gapA a d 0 = 0 := by simp [gapA];ring
  rw [← eq0]
  exact gapA_mono ha hd (Set.mem_Ici.mpr le_rfl) hb.le hb

noncomputable def shiftRate (b x : ℝ) := (x+b)*log ((x+b)/x)

theorem shiftRate_deriv (hb : 0 < b) (hx : 0 < x) :
    HasDerivAt (shiftRate b) (log (1+b/x)-b/x) x := by
  have h := (hasDerivAt_id' x).add_const b
  have h1 := (h.div (hasDerivAt_id' x) hx.ne').log (by dsimp;positivity)
  convert h.mul h1 using 1
  · rfl
  simp only [Pi.div_apply]
  rw [show 1+b/x = (x+b)/x by field_simp]
  field_simp
  ring

def graphStep21 : Prop :=
  ∀ b : ℝ, 0 < b → (∀ x : ℝ, 0 < x →
    deriv (shiftRate b) x = log (1+b/x)-b/x ∧ log (1+b/x)-b/x ≤ 0) ∧
    StrictAntiOn (shiftRate b) (Ioi 0) ∧
    ∀ x : ℝ, 1 < x → log ((x+b)/x)*(x+b) ≤ log (b+1)*(b+1)

theorem prove_graphStep21 : graphStep21 := by
  intro b hb
  have hn (x : ℝ) (hx : 0 < x) : log (1+b/x)-b/x < 0 := by
    have ht := div_pos hb hx
    linarith [log_lt_sub_one_of_pos (by positivity : 0 < 1+b/x) (by linarith)]
  have hm : StrictAntiOn (shiftRate b) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun x hx => (shiftRate_deriv hb hx).continuousAt.continuousWithinAt
    intro x hx
    have hp : 0 < x := interior_subset hx
    rw [(shiftRate_deriv hb hp).deriv]
    exact hn x hp
  refine ⟨fun x hx => ⟨(shiftRate_deriv hb hx).deriv,(hn x hx).le⟩,hm,?_⟩
  intro x hx
  have hz := hm (show 1 ∈ Ioi (0:ℝ) from (one_pos : (0:ℝ) < 1)) (show 0 < x by linarith) hx
  simp only [shiftRate,div_one,add_comm (1:ℝ) b] at hz
  linarith

noncomputable def rateA (a b d : ℝ) := (a*d+b)/(a*d)

noncomputable def initA (d : ℝ) := (d-1)/d

noncomputable def weightA (a d : ℝ) := log d/log a

noncomputable def constA (a b d : ℝ) := log ((a+b)/(a*d+b))+weightA a d*log (a+b)

noncomputable def costA (a b d : ℝ) := weightA a d*log (b+1)

noncomputable def denA (a b t : ℝ) := (b+1)^t+a-1

noncomputable def scaleA (a b d t : ℝ) := rateA a b d^t-initA d

noncomputable def slopeA (a b d t : ℝ) := constA a b d-costA a b d*((b+1)^t/denA a b t)-
    log (rateA a b d)*initA d/scaleA a b d t

noncomputable def scaledA (a b d t : ℝ) := scaleA a b d t*
    (constA a b d-costA a b d*((b+1)^t/denA a b t))-log (rateA a b d)*initA d

theorem rateA_gt (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : 1 < rateA a b d := by
  rw [rateA,lt_div_iff₀ (by positivity)]
  linarith

theorem initA_bounds (hd : 1 < d) : 0 < initA d ∧ initA d < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_iff₀ (by linarith : 0 < d)).mpr (by linarith)⟩

theorem costA_pos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : 0 < costA a b d :=
  mul_pos (div_pos (log_pos hd) (log_pos ha)) (log_pos (by linarith))

theorem denA_pos (ha : 1 < a) (hb : 0 < b) (t : ℝ) : 0 < denA a b t := by
  unfold denA
  linarith [Real.rpow_pos_of_pos (by linarith : 0 < b+1) t]

theorem scaleA_pos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) : 0 < scaleA a b d t :=
  sub_pos.mpr ((initA_bounds hd).2.trans_le (Real.one_le_rpow (rateA_gt ha hb hd).le (by linarith)))

theorem constA_lt (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : constA a b d < costA a b d := by
  have h := softL_jensen ha hd hb
  rw [Real.log_mul (by positivity : a ≠ 0) (by positivity : d ≠ 0),add_comm (1:ℝ) b] at h
  have hla := log_pos ha
  unfold constA costA weightA
  rw [Real.log_div (by positivity) (by positivity)]
  field_simp
  linarith

theorem scaleA_one (ha : 1 < a) (hd : 1 < d) : scaleA a b d 1 = (a+b)/(a*d) := by
  rw [scaleA,Real.rpow_one,rateA,initA]
  field_simp
  ring

theorem denA_one : denA a b 1 = a+b := by rw [denA,Real.rpow_one];ring

theorem slopeA_one (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    slopeA a b d 1 = -gapA a d b/((a+b)*log a) := by
  rw [slopeA,Real.rpow_one,denA_one,scaleA_one ha hd,constA,costA,weightA,rateA,
    initA,gapA,Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity : a ≠ 0) (by positivity : d ≠ 0),add_comm (1:ℝ) b]
  have h := log_pos ha
  field_simp
  ring

theorem rateA_comp_one (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    log (rateA a b d)*(1+(a-1)/(b+1)) ≤ log (b+1)*(1-initA d/rateA a b d) := by
  have hx : 1 < a*d := one_lt_mul_of_lt_of_le ha hd.le
  have h := (prove_graphStep21 b hb).2.2 (a*d) hx
  rw [rateA,initA,show 1+(a-1)/(b+1) = (a+b)/(b+1) by field_simp;ring,
    show 1-(d-1)/d/((a*d+b)/(a*d)) = (a+b)/(a*d+b) by field_simp;ring]
  field_simp
  linarith

theorem rateA_comp (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    log (rateA a b d)*(1+(a-1)/(b+1)^t) ≤ log (b+1)*(1-initA d/rateA a b d^t) := by
  have hr := rateA_gt ha hb hd
  have hB : 1 < b+1 := by linarith
  calc
    _ ≤ log (rateA a b d)*(1+(a-1)/(b+1)) := by
      gcongr
      · exact (log_pos hr).le
      · exact Real.self_le_rpow_of_one_le hB.le ht
    _ ≤ _ := by
      apply (rateA_comp_one ha hb hd).trans
      have hi := (initA_bounds hd).1
      have hj := log_pos hB
      gcongr
      exact Real.self_le_rpow_of_one_le hr.le ht

theorem denA_deriv (hb : 0 < b) (a t : ℝ) :
    HasDerivAt (denA a b) (log (b+1)*(b+1)^t) t := by
  convert (((hasDerivAt_id' t).const_rpow
    (by linarith : 0 < b+1)).add_const a).sub_const 1 using 1
  · rfl
  simp

theorem scaleA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) :
    HasDerivAt (scaleA a b d) (log (rateA a b d)*rateA a b d^t) t := by
  have hp := one_pos.trans (rateA_gt ha hb hd)
  convert ((hasDerivAt_id' t).const_rpow hp).sub_const (initA d) using 1
  · rfl
  simp

noncomputable def scaledSlope (a b d t : ℝ) :=
  log (rateA a b d)*rateA a b d^t*(constA a b d-costA a b d*((b+1)^t/denA a b t))-
    scaleA a b d t*costA a b d*log (b+1)*(a-1)*(b+1)^t/denA a b t^2

theorem scaledA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) :
    HasDerivAt (scaledA a b d) (scaledSlope a b d t) t := by
  have hn := denA_pos ha hb t
  have hg : HasDerivAt (fun x => (b+1)^x/denA a b x)
      (log (b+1)*(a-1)*(b+1)^t/denA a b t^2) t := by
    convert ((hasDerivAt_id' t).const_rpow (by linarith : 0 < b+1)).div
      (denA_deriv hb a t) hn.ne' using 1
    unfold denA
    ring
  convert ((scaleA_deriv ha hb hd t).mul ((hg.const_mul
    (costA a b d)).const_sub (constA a b d))).sub_const (log (rateA a b d)*initA d) using 1
  · rfl
  unfold scaledSlope
  ring

theorem scaledSlope_nonpos_aux {R U c e L Z : ℝ} (hR : 0 < R) (hU : 0 < U)
    (ha : 1 < a) (hL : 0 < L) (hc : 0 < c) (hz : Z ≤ c)
    (hc2 : L*(1+(a-1)/U) ≤ e*(1-x/R)) :
    L*R*(Z-c*(U/(U+a-1)))-(R-x)*c*e*(a-1)*U/(U+a-1)^2 ≤ 0 := by
  have hn : 0 < U+a-1 := by linarith
  have he : L*R*(U+a-1) ≤ e*(R-x)*U := by
    field_simp at hc2
    linarith
  have h := mul_le_mul_of_nonneg_right he (show 0 ≤ a-1 by positivity)
  rw [sub_nonpos]
  calc
    _ ≤ L*R*(c-c*(U/(U+a-1))) := by gcongr
    _ ≤ _ := by
      field_simp
      linarith

theorem scaledSlope_nonpos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    scaledSlope a b d t ≤ 0 := by
  have hr := rateA_gt ha hb hd
  exact scaledSlope_nonpos_aux (Real.rpow_pos_of_pos (one_pos.trans hr) _)
    (by positivity) ha (log_pos hr) (costA_pos ha hb hd) (constA_lt ha hb hd).le (rateA_comp ha hb hd ht)

theorem scaledA_eq (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    scaledA a b d t = scaleA a b d t*slopeA a b d t := by
  unfold scaledA slopeA
  have hm := scaleA_pos ha hb hd ht
  field_simp

theorem scaledA_anti (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    AntitoneOn (scaledA a b d) (Ici 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun x _ => (scaledA_deriv ha hb hd x).continuousAt.continuousWithinAt
  · exact fun x _ => (scaledA_deriv ha hb hd x).differentiableAt.differentiableWithinAt
  intro x hx
  rw [(scaledA_deriv ha hb hd x).deriv]
  exact scaledSlope_nonpos ha hb hd (interior_subset hx)

theorem slopeA_neg (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    slopeA a b d t < 0 := by
  have h := scaledA_anti ha hb hd (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [scaledA_eq ha hb hd ht,scaledA_eq ha hb hd le_rfl,slopeA_one ha hb hd] at h
  have h1 := log_pos ha
  exact neg_of_mul_neg_right (lt_of_le_of_lt h (mul_neg_of_pos_of_neg
    (scaleA_pos ha hb hd le_rfl) (div_neg_of_neg_of_pos (neg_neg_of_pos (gapA_pos ha hd hb))
      (by positivity)))) (scaleA_pos ha hb hd ht).le

noncomputable def termA (a b d t : ℝ) := initA d/(rateA a b d)^t

noncomputable def termB (a b d t : ℝ) :=
  ((a+b)/(a*d+b))^t*((a+b)^t/denA a b t)^weightA a d

noncomputable def diffA (a b d t : ℝ) :=
  log (termB a b d t)-log (1-termA a b d t)

noncomputable def linearA (a b d t : ℝ) :=
  t*(constA a b d+log (rateA a b d))-weightA a d*log (denA a b t)-log (scaleA a b d t)

theorem termA_bounds (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    0 < termA a b d t ∧ termA a b d t < 1 := by
  have hr := rateA_gt ha hb hd
  have hi := initA_bounds hd
  have hu := Real.one_le_rpow hr.le (show 0 ≤ t by linarith)
  exact ⟨div_pos hi.1 (one_pos.trans_le hu), (div_lt_one (one_pos.trans_le hu)).mpr
    (hi.2.trans_le hu)⟩

theorem termB_pos (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) : 0 < termB a b d t := by
  have hn := denA_pos ha hb t
  unfold termB
  positivity

theorem diffA_eq (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (hm : 0 < scaleA a b d t) :
    diffA a b d t = linearA a b d t := by
  have hr := rateA_gt ha hb hd
  have hrp := one_pos.trans hr
  have hn := denA_pos ha hb t
  have hu : 1-termA a b d t = scaleA a b d t/rateA a b d^t := by
    rw [termA,scaleA,sub_div,div_self (by positivity)]
  rw [diffA,linearA,hu,termB,Real.log_mul (by positivity) (by positivity),Real.log_rpow
    (by positivity),Real.log_rpow (by positivity),Real.log_div (by positivity) hn.ne',
    Real.log_div hm.ne' (by positivity),Real.log_rpow (by positivity),Real.log_rpow hrp,constA]
  ring

theorem linearA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    HasDerivAt (linearA a b d) (slopeA a b d t) t := by
  have hn := denA_pos ha hb t
  have hm := scaleA_pos ha hb hd ht
  convert (((hasDerivAt_id' t).mul_const (constA a b d+log (rateA a b d))).sub
    (((denA_deriv hb a t).log hn.ne').const_mul (weightA a d))).sub
      ((scaleA_deriv ha hb hd t).log hm.ne') using 1
  · rfl
  rw [slopeA,costA,show rateA a b d^t = scaleA a b d t+initA d by rw [scaleA,sub_add_cancel]]
  field_simp
  ring

theorem diffA_deriv (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (ht : 1 ≤ t) :
    HasDerivAt (diffA a b d) (slopeA a b d t) t := by
  apply (linearA_deriv ha hb hd ht).congr_of_eventuallyEq
  filter_upwards [(scaleA_deriv ha hb hd t).continuousAt.eventually
    (lt_mem_nhds (scaleA_pos ha hb hd ht))] with u hu
  exact diffA_eq ha hb hd hu

theorem diffA_one (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) : diffA a b d 1 = 0 := by
  have h : termB a b d 1 = 1-termA a b d 1 := by
    rw [termB,termA,Real.rpow_one,Real.rpow_one,Real.rpow_one,denA_one,
      div_self (by positivity),Real.one_rpow,mul_one,initA,rateA]
    field_simp
    ring
  rw [diffA,h,sub_self]

theorem diffA_anti (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) :
    StrictAntiOn (diffA a b d) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · exact fun x hx => (diffA_deriv ha hb hd hx).continuousAt.continuousWithinAt
  intro x hx
  have hp : 1 ≤ x := interior_subset hx
  rw [(diffA_deriv ha hb hd hp).deriv]
  exact slopeA_neg ha hb hd hp

theorem termA_eq (ha : 1 < a) (hb : 0 < b) (hd : 1 < d) (t : ℝ) :
    termA a b d t = (a*(d-1)/(a+a*(d-1)+b))^t*(d/(d-1))^(t-1) := by
  have hx : 0 < d-1 := by linarith
  have hr := one_pos.trans (rateA_gt ha hb hd)
  have hi := (initA_bounds hd).1
  rw [Real.rpow_sub (by positivity),Real.rpow_one,
    ← mul_div_assoc,← Real.mul_rpow (by positivity) (by positivity),
    show a*(d-1)/(a+a*(d-1)+b)*(d/(d-1)) = (rateA a b d)⁻¹ by
      rw [rateA,inv_div,show a+a*(d-1) = a*d by ring];field_simp,
    Real.inv_rpow hr.le,termA,initA]
  field_simp

def graphStep23 : Prop :=
  ∀ a b d : ℝ, 1 < a → 0 < b → 1 < d → diffA a b d 1 = 0 ∧
    deriv (diffA a b d) 1 = -gapA a d b/((a+b)*log a) ∧ deriv (diffA a b d) 1 < 0 ∧
    StrictAntiOn (diffA a b d) (Ici 1) ∧ ∀ t : ℝ, 1 ≤ t →
    deriv (diffA a b d) t = slopeA a b d t ∧ diffA a b d t ≤ 0 ∧
    (diffA a b d t = 0 ↔ t = 1) ∧
    termA a b d t = (a*(d-1)/(a+a*(d-1)+b))^t*(d/(d-1))^(t-1) ∧
    termA a b d t+termB a b d t ≤ 1 ∧ (termA a b d t+termB a b d t = 1 ↔ t = 1)

theorem prove_graphStep23 : graphStep23 := by
  intro a b d ha hb hd
  have hm := diffA_anti ha hb hd
  have hz := diffA_one ha hb hd
  have h0 := (diffA_deriv ha hb hd (le_refl 1)).deriv
  refine ⟨hz,h0.trans (slopeA_one ha hb hd),h0.symm ▸ slopeA_neg ha hb hd le_rfl,hm,?_⟩
  intro t ht
  have h1 := hm.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hz] at h1
  have h2 : diffA a b d t = 0 ↔ t = 1 := by
    rw [← hz]
    exact hm.injOn.eq_iff (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr le_rfl)
  refine ⟨(diffA_deriv ha hb hd ht).deriv,h1,h2,termA_eq ha hb hd t,?_⟩
  have hp := termB_pos ha hb hd t
  have hq := sub_pos.mpr (termA_bounds ha hb hd ht).2
  rw [diffA,sub_nonpos,Real.log_le_log_iff hp hq] at h1
  rw [diffA,sub_eq_zero,Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hq)] at h2
  exact ⟨by linarith,(show termA a b d t+termB a b d t = 1 ↔
    termB a b d t = 1-termA a b d t by constructor <;> intro <;> linarith).trans h2⟩

def partLemma24 : Prop :=
  ∀ (V : Type) (S : Finset V) (x y w : V → ℝ),
    (∀ i ∈ S, 0 ≤ x i) → (∀ i ∈ S, 0 ≤ y i) → (∀ i ∈ S, 0 ≤ w i) →
    (∑ i ∈ S, w i) = 1 →
    (∏ i ∈ S, (x i)^(w i))+(∏ i ∈ S, (y i)^(w i)) ≤ ∏ i ∈ S, (x i+y i)^(w i)

theorem prove_partLemma24 : partLemma24 := by
  intro V S x y w hx hy hw hw1
  by_cases hp : ∀ i ∈ S, 0 < x i+y i
  · have pos : 0 < ∏ i ∈ S, (x i+y i)^(w i) :=
      Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hp i hi) _
    rw [← div_le_one pos,add_div,← prod_div_distrib,← prod_div_distrib]
    have hm (f : V → ℝ) (h : ∀ i ∈ S, 0 ≤ f i) :
        (∏ i ∈ S, (f i)^(w i)/(x i+y i)^(w i)) ≤ ∑ i ∈ S, w i*(f i/(x i+y i)) := by
      refine le_trans ?_ (Real.geom_mean_le_arith_mean_weighted S w (fun i => f i/(x i+y i)) hw hw1
        (fun i hi => div_nonneg (h i hi) (hp i hi).le))
      exact le_of_eq (prod_congr rfl (fun i hi => (Real.div_rpow (h i hi) (hp i hi).le _).symm))
    apply (add_le_add (hm _ hx) (hm _ hy)).trans
    rw [← sum_add_distrib]
    apply le_of_eq
    refine Eq.trans ?_ hw1
    apply sum_congr rfl
    intro i hi
    rw [← mul_add,← add_div,div_self (hp i hi).ne',mul_one]
  push Not at hp
  obtain ⟨i,hi,hn⟩ := hp
  have hx0 := hx i hi
  have hy0 := hy i hi
  by_cases hw0 : w i = 0
  · have hh : ∀ j ∈ S, w j = 0 ∨ 0 < w j :=
      fun j hj => (hw j hj).eq_or_lt.imp_left Eq.symm
    have hm : (∑ j ∈ S.filter (fun j => 0 < w j), w j) = 1 := by
      rw [← hw1]
      exact sum_subset (filter_subset _ _) (fun j hj h =>
        (hh j hj).resolve_right (fun h' => h (mem_filter.mpr ⟨hj,h'⟩)))
    have hS : (S.filter (fun j => 0 < w j)).card < S.card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (filter_subset _ _)).mpr
        ⟨i,hi,fun h => (mem_filter.mp h).2.ne hw0.symm⟩)
    have hp' (f : V → ℝ) :
        (∏ j ∈ S.filter (fun j => 0 < w j), f j^w j) = ∏ j ∈ S, f j^w j :=
      prod_subset (filter_subset _ _) (fun j hj h => by
        rw [(hh j hj).resolve_right (fun h' => h (mem_filter.mpr ⟨hj,h'⟩)), Real.rpow_zero])
    rw [← hp' x,← hp' y,← hp' (fun j => x j+y j)]
    exact prove_partLemma24 V _ x y w (fun j hj => hx j (mem_filter.mp hj).1)
      (fun j hj => hy j (mem_filter.mp hj).1) (fun j hj => hw j (mem_filter.mp hj).1) hm
  rw [prod_eq_zero hi (by rw [show x i = 0 by linarith,Real.zero_rpow hw0]),
    prod_eq_zero hi (by rw [show y i = 0 by linarith,Real.zero_rpow hw0]),add_zero]
  exact Finset.prod_nonneg fun j hj => Real.rpow_nonneg (add_nonneg (hx j hj) (hy j hj)) _
termination_by V S x y w _ _ _ _ => S.card

theorem holderPair {r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r+s = 1) :
    a^r*x^s+b^r*y^s ≤ (a+b)^r*(x+y)^s := by
  have h := prove_partLemma24 Bool {true,false} (fun i => if i then a else x)
    (fun i => if i then b else y) (fun i => if i then r else s)
    (by rintro (_|_) _ <;> simp [ha,hx]) (by rintro (_|_) _ <;> simp [hb,hy])
    (by rintro (_|_) _ <;> simp [hr,hs]) (by simp [he])
  simpa using h

theorem holderPair_eq (ha : 1 < a) (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) :
    a^t+b < (a+b)^t*(1+b)^(1-t) := by
  have h := (softL_strict hb).2 (Set.mem_univ (log a)) (Set.mem_univ 0) (log_pos ha).ne'
    ht (sub_pos.mpr ht') (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,softL,exp_log (by positivity : 0 < a),exp_zero] at h
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_rpow (by positivity),Real.rpow_def_of_pos (by positivity),mul_comm (log a)]
  exact h

def partLemma25 : Prop :=
  ∀ a b t : ℝ, 0 < a → 0 < b → 0 ≤ t → t ≤ 1 →
    a^t+b ≤ (a+b)^t*(1+b)^(1-t) ∧
    (1 < a → (a^t+b = (a+b)^t*(1+b)^(1-t) ↔ t = 0 ∨ t = 1))

theorem prove_partLemma25 : partLemma25 := by
  intro a b t ha hb ht ht'
  have h := holderPair ha.le hb.le (zero_le_one : (0:ℝ) ≤ 1) hb.le ht
    (sub_nonneg.mpr ht') (by ring)
  rw [Real.one_rpow,mul_one,← Real.rpow_add hb,show t+(1-t)=1 by ring,Real.rpow_one] at h
  refine ⟨h,fun ha' => ⟨fun he => ?_,?_⟩⟩
  · by_contra! hn
    exact (holderPair_eq ha' hb (lt_of_le_of_ne ht hn.1.symm) (lt_of_le_of_ne ht' hn.2)).ne he
  rintro (rfl|rfl) <;> simp

variable {u v w : ℝ}

theorem denA_pow (hd : 1 < d) (hv : 1 < v) : 1 < d^(v-1) :=
  Real.one_lt_rpow hd (sub_pos.mpr hv)

theorem kA_pow (hd : 1 < d) (hv : 1 < v) :
    weightA (d^(v-1)) d = 1/(v-1) := by
  rw [weightA,Real.log_rpow (by positivity)]
  have hp := log_pos hd
  field_simp

theorem powA_eq (hd : 0 < d) (v : ℝ) : d^(v-1)*d = d^v := by
  rw [Real.rpow_sub hd,Real.rpow_one,div_mul_cancel₀ _ hd.ne']

noncomputable def pairX (d v t : ℝ) := (d-1)*d^(v*t-1)

noncomputable def pairY (a b v t : ℝ) := ((a+b)^(v*t)/denA a b t)^(1/(v-1))

theorem termA_pair (hd : 1 < d) (hb : 0 < b) (v t : ℝ) :
    (d^v+b)^t*termA (d^(v-1)) b d t = pairX d v t := by
  have hd' : 0 < d := by linarith
  rw [termA,rateA,powA_eq hd',Real.div_rpow (by positivity) (by positivity),initA,pairX,
    Real.rpow_sub hd',Real.rpow_one,Real.rpow_mul hd'.le]
  field_simp

theorem termB_pair (hd : 1 < d) (hb : 0 < b) (hv : 1 < v) (t : ℝ) :
    (d^v+b)^t*termB (d^(v-1)) b d t = pairY (d^(v-1)) b v t := by
  have hd' : 0 < d := by linarith
  have hn := denA_pos (denA_pow hd hv) hb t
  rw [termB,powA_eq hd',kA_pow hd hv,Real.div_rpow (by positivity) (by positivity),pairY,
    ← mul_assoc,mul_div_cancel₀ _ (by positivity),Real.div_rpow (by positivity) hn.le,
    Real.div_rpow (by positivity) hn.le,← mul_div_assoc,
    ← Real.rpow_mul (by positivity),← Real.rpow_add (by positivity),
    ← Real.rpow_mul (by positivity)]
  congr 2
  field_simp
  ring

theorem pairX_eq (hd : 1 < d) (hv : 1 < v) (t : ℝ) :
    ((d-1)*d^(v-1))^(1/v)*(pairX d v t)^((v-1)/v) = d^((v-1)*t)*(d-1) := by
  have hp : 0 < d-1 := by linarith
  rw [pairX,Real.mul_rpow hp.le (by positivity),Real.mul_rpow hp.le (by positivity),mul_mul_mul_comm,
    ← Real.rpow_add hp,show 1/v+(v-1)/v = 1 by field_simp;ring,Real.rpow_one,
    ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity),mul_comm (d-1)]
  congr 2
  field_simp
  ring

theorem pairY_eq (ha : 1 < a) (hb : 0 < b) (hv : 1 < v) (t : ℝ) :
    denA a b t^(1/v)*(pairY a b v t)^((v-1)/v) = (a+b)^t := by
  have hn := denA_pos ha hb t
  rw [pairY,← Real.rpow_mul (by positivity),show 1/(v-1)*((v-1)/v) = 1/v by field_simp,
    Real.div_rpow (by positivity) hn.le,mul_div_cancel₀ _ (by positivity),
    ← Real.rpow_mul (by positivity),show v*t*(1/v) = t by field_simp]

def graphStep26 : Prop :=
  ∀ d b v t : ℝ, 1 < d → 0 < b → 1 < v → 1 ≤ t →
    let a := d^(v-1)
    let X := pairX d v t
    let Y := pairY a b v t
    d^((v-1)*t)*(d-1)+(a+b)^t =
      ((d-1)*a)^(1/v)*X^((v-1)/v)+denA a b t^(1/v)*Y^((v-1)/v) ∧
    d^((v-1)*t)*(d-1)+(a+b)^t ≤
      (d^v+(b+1)^t-1)^(1/v)*(X+Y)^((v-1)/v) ∧
    X+Y ≤ (d^v+b)^t ∧ (X+Y = (d^v+b)^t ↔ t = 1)

theorem prove_graphStep26 : graphStep26 := by
  intro d b v t hd hb hv ht
  dsimp only
  have ha := denA_pow hd hv
  have hn := denA_pos ha hb t
  have hp : 0 < pairX d v t := by unfold pairX;positivity
  have hq : 0 < pairY (d^(v-1)) b v t := by unfold pairY;positivity
  have h := holderPair (show 0 ≤ (d-1)*d^(v-1) by positivity) hn.le hp.le hq.le
    (show 0 ≤ 1/v by positivity) (show 0 ≤ (v-1)/v by positivity) (by field_simp;ring)
  rw [pairX_eq hd hv,pairY_eq ha hb hv,
    show (d-1)*d^(v-1)+denA (d^(v-1)) b t = d^v+(b+1)^t-1 by
      rw [denA,← powA_eq (by positivity : 0 < d) v];ring] at h
  have hh := (prove_graphStep23 _ _ _ ha hb hd).2.2.2.2 t ht
  have hh' := hh.2.2.2.2
  refine ⟨by rw [pairX_eq hd hv,pairY_eq ha hb hv],h,?_⟩
  rw [← termA_pair hd hb,← termB_pair hd hb hv,← mul_add]
  have ht0 : 0 < (d^v+b)^t := by positivity
  exact ⟨mul_le_of_le_one_right ht0.le hh'.1,
    (mul_right_eq_self₀.trans (or_iff_left ht0.ne')).trans hh'.2⟩

theorem tPower_eq (hq : 0 ≤ q) (hu : 1 ≤ u) (w : ℝ) :
    ((1+q)^u-1+1)^(w/u) = (1+q)^w := by
  rw [sub_add_cancel,← Real.rpow_mul (by positivity),mul_div_cancel₀ _ (by positivity : u ≠ 0)]

noncomputable def mainLeft (p q u v w : ℝ) :=
  (1+p)^((v-1)*(w/u))*p+(mix p q (v-1) u)^(w/u)

noncomputable def mainRight (p q u v w : ℝ) :=
  (mix p q v u)^(w*(v-1)/(u*v))*(mix p q v w)^(1/v)

theorem main_strict (hp : 0 < p) (hq : 0 < q) (hu : 1 ≤ u) (hv : 1 < v) (hw : u < w) :
    mainLeft p q u v w < mainRight p q u v w := by
  have hd : 1 < 1+p := by linarith
  have hb := sub_pos.mpr (Real.one_lt_rpow (by linarith : 1 < 1+q) (by positivity : 0 < u))
  have ht : 1 < w/u := (one_lt_div (by positivity)).mpr hw
  have hh := (prove_graphStep26 _ _ _ _ hd hb hv ht.le).2
  have hk := lt_of_le_of_ne hh.2.1 (mt hh.2.2.mp ht.ne')
  have hy := denA_pos (denA_pow hd hv) hb (w/u)
  have hu0 := mix_pos hp.le hq.le (by positivity : 0 ≤ v) (by linarith : 0 ≤ w)
  have hv0 := mix_pos hp.le hq.le (by positivity : 0 ≤ v) (by positivity : 0 ≤ u)
  have ha : ∀ r : ℝ, (1+p)^r+((1+q)^u-1) = mix p q r u := by intro r;unfold mix;ring
  have h := hh.1.trans_lt (mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (by unfold pairX pairY;positivity) hk (by positivity : 0 < (v-1)/v))
    (by rw [tPower_eq hq.le hu,add_comm];exact Real.rpow_pos_of_pos hu0 _))
  rw [add_sub_cancel_left,ha,ha,tPower_eq hq.le hu,add_comm ((1+p)^v),
    ← Real.rpow_mul hv0.le,show w/u*((v-1)/v) = w*(v-1)/(u*v) by ring] at h
  rw [mainRight,mul_comm (mix p q v u ^ _)]
  exact h

theorem main_eq_w (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    mainLeft p q u v u = mainRight p q u v u := by
  have h := mix_pos hp hq (by positivity : 0 ≤ v) (by positivity : 0 ≤ u)
  rw [mainLeft,mainRight,div_self (by positivity),mul_one,Real.rpow_one,← Real.rpow_add h,
    show u*(v-1)/(u*v)+1/v = 1 by field_simp;ring,Real.rpow_one,mix,mix,
    ← powA_eq (by positivity : 0 < 1+p) v]
  ring

theorem main_eq_v (_hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 1 ≤ u) (w : ℝ) :
    mainLeft p q u 1 w = mainRight p q u 1 w := by
  simp only [mainLeft, mainRight, mix, sub_self,zero_mul,mul_zero,Real.rpow_zero,one_mul,
    add_sub_cancel_right,zero_div,Real.rpow_one,div_one,
    ← Real.rpow_mul (by positivity : 0 ≤ 1+q),mul_div_cancel₀ _ (by positivity : u ≠ 0)]
  ring

theorem main_eq_p (hq : 0 ≤ q) (hu : 1 ≤ u) (hv : 1 ≤ v) (w : ℝ) :
    mainLeft 0 q u v w = mainRight 0 q u v w := by
  have h : 0 < 1+q := by positivity
  simp only [mainLeft,mainRight,mix,mul_zero,zero_add,add_zero,Real.one_rpow,add_sub_cancel_right,
    ← Real.rpow_mul h.le,← Real.rpow_add h]
  congr 1
  field_simp
  ring

theorem main_eq_q (hp : 0 ≤ p) (hu : 1 ≤ u) (hv : 1 ≤ v) (w : ℝ) :
    mainLeft p 0 u v w = mainRight p 0 u v w := by
  have h : 0 < 1+p := by positivity
  simp only [mainLeft,mainRight,mix,add_zero,Real.one_rpow,add_sub_cancel_left,
    ← Real.rpow_mul h.le,← Real.rpow_add h]
  rw [show v*(w*(v-1)/(u*v))+v*(1/v) = (v-1)*(w/u)+1 by field_simp,
    Real.rpow_add h,Real.rpow_one]
  ring

def partLemma27 : Prop :=
  ∀ p q u v w : ℝ, 0 ≤ p → 0 ≤ q → 1 ≤ u → u ≤ w → 1 ≤ v → v ≤ w →
    mainLeft p q u v w ≤ mainRight p q u v w ∧
    (mainLeft p q u v w = mainRight p q u v w ↔ v = 1 ∨ w = u ∨ p*q = 0)

theorem prove_partLemma27 : partLemma27 := by
  intro p q u v w hp hq hu hw hv _
  by_cases h : v = 1 ∨ w = u ∨ p*q = 0
  · have hh : mainLeft p q u v w = mainRight p q u v w := by
      rcases h with h|h|h
      · rw [h];exact main_eq_v hp hq hu w
      · rw [h];exact main_eq_w hp hq hu hv
      rcases mul_eq_zero.mp h with h|h
      · rw [h];exact main_eq_p hq hu hv w
      · rw [h];exact main_eq_q hp hu hv w
    exact ⟨hh.le,iff_of_true hh h⟩
  have h' := h
  push Not at h'
  have hs := main_strict (lt_of_le_of_ne hp (left_ne_zero_of_mul h'.2.2).symm)
    (lt_of_le_of_ne hq (right_ne_zero_of_mul h'.2.2).symm)
    hu (lt_of_le_of_ne hv h'.1.symm) (lt_of_le_of_ne hw h'.2.1.symm)
  exact ⟨hs.le,iff_of_false hs.ne h⟩

variable {f : ℝ}

noncomputable def capCut (p q D u f : ℝ) :=
  mix p q D f^(1/D) / mix p q D u^(f/(u*D))

def partLemma28 : Prop :=
  ∀ p q D u f : ℝ, 0 < p → 0 < q → 0 < D → 0 < u → 0 ≤ f → f ≤ u →
    mix p q D f ≤ mix p q D u^(f/u)*(1+p)^(D*(1-f/u)) ∧
    (mix p q D f = mix p q D u^(f/u)*(1+p)^(D*(1-f/u)) ↔ f = 0 ∨ f = u) ∧
    capCut p q D u f ≤ (1+p)^(1-f/u) ∧
    (capCut p q D u f = (1+p)^(1-f/u) ↔ f = 0 ∨ f = u)

theorem prove_partLemma28 : partLemma28 := by
  intro p q D u f hp hq hD hu hf hfu
  have h1 := Real.one_lt_rpow (by linarith : 1 < 1+q) hu
  have h2 := Real.one_lt_rpow (by linarith : 1 < 1+p) hD
  obtain ⟨h,h'⟩ := prove_partLemma25 _ _ (f/u) (one_pos.trans h1) (sub_pos.mpr h2)
    (div_nonneg hf hu.le) ((div_le_one hu).mpr hfu)
  specialize h' h1
  rw [div_eq_zero_iff,or_iff_left hu.ne',(div_eq_one_iff_eq hu.ne')] at h'
  rw [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ hu.ne',
    show 1+((1+p)^D-1) = (1+p)^D by ring,
    ← Real.rpow_mul (by positivity),← add_sub_assoc,← add_sub_assoc] at h h'
  change mix p q D f ≤ mix p q D u^(f/u)*(1+p)^(D*(1-f/u)) at h
  refine ⟨h,h',?_⟩
  have hm := mix_pos hp.le hq.le hD.le hf
  have hn := mix_pos hp.le hq.le hD.le hu.le
  have ht : 0 < 1/D := by positivity
  have hs : (mix p q D u^(f/u)*(1+p)^(D*(1-f/u)))^(1/D) =
      (1+p)^(1-f/u)*mix p q D u^(f/(u*D)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hn.le,
      ← Real.rpow_mul (by positivity),show D*(1-f/u)*(1/D) = 1-f/u by field_simp,
      show f/u*(1/D) = f/(u*D) by ring,mul_comm]
  rw [capCut,div_le_iff₀ (by positivity),div_eq_iff (by positivity),← hs]
  refine ⟨Real.rpow_le_rpow hm.le h ht.le,?_⟩
  refine Iff.trans ?_ h'
  constructor
  · exact fun he => h.eq_or_lt.resolve_right fun hs => (Real.rpow_lt_rpow hm.le hs ht).ne he
  intro he
  exact congrArg (fun x : ℝ => x^(1/D)) he

theorem finite_prod_rpow (S : Finset V) (z : V → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i) (r : ℝ) :
    (∏ i ∈ S, z i)^r = ∏ i ∈ S, z i^r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, 0 ≤ z j := fun j hj => hz _ (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (hz i (mem_insert_self _ _)) (prod_nonneg hS),ih hS]

omit [DecidableEq V] in
theorem prod_sharp {S : Finset V} {r z : V → ℝ} (hr : ∀ i ∈ S, 0 < r i)
    (hz : ∀ i ∈ S, r i ≤ z i) (he : (∏ i ∈ S, r i) = ∏ i ∈ S, z i) :
    ∀ i ∈ S, r i = z i := by
  intro i hi
  exact (hz i hi).eq_or_lt.resolve_right fun h =>
    (Finset.prod_lt_prod₀ hr hz ⟨i,hi,h⟩).ne he

omit [DecidableEq V] in
theorem root_prod_const (S : Finset V) (hs : S.Nonempty) (hx : 0 < x) :
    (∏ _i ∈ S, x^(1/(S.card:ℝ))) = x := by
  have hc := Finset.card_pos.mpr hs
  rw [Finset.prod_const,← Real.rpow_natCast,one_div,Real.rpow_inv_rpow hx.le (by positivity)]

omit [DecidableEq V] in
theorem simplex_holder (S : Finset V) (hs : S.Nonempty) (z r : V → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i) (hr : ∀ i ∈ S, 0 ≤ r i) :
    (∏ i ∈ S, z i)+(∏ i ∈ S, r i) ≤
      ∏ i ∈ S, (z i^(S.card:ℝ)+r i^(S.card:ℝ))^(1/(S.card:ℝ)) := by
  have hc := Finset.card_pos.mpr hs
  have h := prove_partLemma24 V S (fun i => z i^(S.card:ℝ)) (fun i => r i^(S.card:ℝ))
    (fun _ => 1/(S.card:ℝ)) (fun i hi => Real.rpow_nonneg (hz i hi) _)
    (fun i hi => Real.rpow_nonneg (hr i hi) _) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_one_div_cancel (by positivity)])
  apply le_trans (le_of_eq ?_) h
  congr 1
  · exact prod_congr rfl fun i hi => by rw [one_div,Real.rpow_rpow_inv (hz i hi) (by positivity)]
  exact prod_congr rfl fun i hi => by rw [one_div,Real.rpow_rpow_inv (hr i hi) (by positivity)]

noncomputable def bonus (p : ℝ) (s : ℕ) := if s = 0 then 1+p else 1

theorem bonus_pos (hp : 0 ≤ p) (s : ℕ) : 0 < bonus p s := by unfold bonus;split <;> positivity

noncomputable def preRow (p q D : ℝ) (S : Finset V) (k : V → ℝ) :=
  edgeVal p q ((S.card:ℝ)+1) D * ∏ i ∈ S, edgeVal p q ((S.card:ℝ)+1) (k i)

noncomputable def postRow (p q : ℝ) (S : Finset V) (k : V → ℝ) :=
  bonus q S.card * ∏ i ∈ S, edgeVal p q S.card (k i)

noncomputable def payRow (p D : ℝ) (S : Finset V) (k : V → ℝ) :=
  p^(1/D) * ∏ i ∈ S, (1+p)^(1/k i)

noncomputable def midRow (p q D : ℝ) (S : Finset V) (k : V → ℝ) :=
  (postRow p q S k^D+payRow p D S k^D)^(1/D)

noncomputable def holdRow (p q D : ℝ) (S : Finset V) (k : V → ℝ) :=
  ((∏ i ∈ S, (mainLeft p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))))^(1/D)

omit [DecidableEq V] in
theorem rows_pos (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} {k : V → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    0 < preRow p q D S k ∧ 0 < postRow p q S k ∧ 0 < payRow p D S k ∧
    0 < midRow p q D S k := by
  have h1 : 0 < preRow p q D S k := mul_pos
    (edgeVal_pos hp.le hq.le (by positivity) hD.le)
    (prod_pos fun i hi => edgeVal_pos hp.le hq.le (by positivity) (hk i hi).le)
  have h2 : 0 < postRow p q S k := mul_pos (bonus_pos hq.le _)
    (prod_pos fun i hi => edgeVal_pos hp.le hq.le (by positivity) (hk i hi).le)
  have h3 : 0 < payRow p D S k :=
    mul_pos (by positivity) (prod_pos fun _ _ => by positivity)
  exact ⟨h1,h2,h3,by unfold midRow;positivity⟩

theorem mainLeft_pos (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) (hv : 1 ≤ v) (w : ℝ) :
    0 < mainLeft p q u v w := by
  have h := mix_pos hp.le hq.le (sub_nonneg.mpr hv) hu.le
  unfold mainLeft;positivity

theorem mainLeft_parts (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hu : 0 < u) (D : ℝ) :
    (edgeVal p q x u^D)^x + ((p^(1/x))*((1+p)^(1/u))^D)^x =
      mainLeft p q u (x+1) D := by
  have hx' := mix_pos hp.le hq.le hx.le hu.le
  rw [mainLeft,add_sub_cancel_right,edgeVal,
    ← Real.rpow_mul hx'.le,← Real.rpow_mul hx'.le,
    Real.mul_rpow (by positivity) (by positivity),one_div x,Real.rpow_inv_rpow hp.le hx.ne',
    ← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity),
    show 1/(u*x)*D*x = D/u by field_simp,show 1/u*(D*x) = x*(D/u) by ring,mul_comm p,add_comm]

theorem mainRight_parts (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hu : 0 < u) (hD : 0 < D) :
    mainRight p q u (x+1) D ^ (1/x) =
      (edgeVal p q (x+1) D ^ D)^(1/x)*edgeVal p q (x+1) u ^ D := by
  have hu' := mix_pos hp.le hq.le (by positivity : 0 ≤ x+1) hu.le
  have hw' := mix_pos hp.le hq.le (by positivity : 0 ≤ x+1) hD.le
  rw [mainRight,add_sub_cancel_right,Real.mul_rpow (by positivity) (by positivity),
    edgeVal,edgeVal,← Real.rpow_mul hu'.le,← Real.rpow_mul hu'.le,← Real.rpow_mul hw'.le,
    ← Real.rpow_mul hw'.le,← Real.rpow_mul hw'.le,
    show D*x/(u*(x+1))*(1/x) = 1/(u*(x+1))*D by field_simp,
    show 1/(D*(x+1))*D = 1/(x+1) by field_simp,mul_comm]

omit [DecidableEq V] in
theorem row_holder (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} (hs : S.Nonempty) {k : V → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    midRow p q D S k ≤ holdRow p q D S k := by
  have hc := Finset.card_pos.mpr hs
  have hc' : 0 < (S.card:ℝ) := by positivity
  have he (i) (hi : i ∈ S) := edgeVal_pos hp.le hq.le hc'.le (hk i hi).le
  have h := simplex_holder S hs (fun i => edgeVal p q S.card (k i)^D)
    (fun i => p^(1/(S.card:ℝ))*((1+p)^(1/k i))^D)
    (fun i hi => Real.rpow_nonneg (he i hi).le _) (fun i _ => by positivity)
  have hs' := rows_pos hp hq hD hk
  unfold midRow holdRow
  apply Real.rpow_le_rpow (by have h1 := hs'.2.1;have h2 := hs'.2.2.1; positivity) _ (by positivity)
  apply le_trans _ (h.trans (le_of_eq (prod_congr rfl fun i hi => by
    rw [mainLeft_parts hp hq hc' (hk i hi)])))
  rw [postRow,payRow,bonus,ite_eq_right hc.ne',one_mul,
    finite_prod_rpow _ _ (fun i hi => (he i hi).le),
    Real.mul_rpow (by positivity) (prod_nonneg (fun _ _ => by positivity)),
    finite_prod_rpow _ _ (fun _ _ => by positivity),
    prod_mul_distrib,root_prod_const S hs hp,one_div D,Real.rpow_inv_rpow hp.le hD.ne']

omit [DecidableEq V] in
theorem row_distribute (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} (hs : S.Nonempty) {k : V → ℝ} (hk : ∀ i ∈ S, 0 < k i) :
    (∏ i ∈ S, (mainRight p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))) = preRow p q D S k^D := by
  have hc := Finset.card_pos.mpr hs
  have hc' : 0 < (S.card:ℝ) := by positivity
  have he := edgeVal_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) hD.le
  have hp' (i) (hi : i ∈ S) := edgeVal_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) (hk i hi).le
  apply Eq.trans (prod_congr rfl fun i hi => mainRight_parts hp hq hc' (hk i hi) hD)
  rw [prod_mul_distrib,root_prod_const S hs (Real.rpow_pos_of_pos he D),preRow,
    Real.mul_rpow he.le (prod_nonneg fun i hi => (hp' i hi).le),
    finite_prod_rpow _ _ (fun i hi => (hp' i hi).le)]

def partLemma29 : Prop :=
  ∀ (V : Type) (S : Finset V) (k : V → ℝ) (p q D : ℝ),
    S.Nonempty → 0 < p → 0 < q → (S.card:ℝ)+1 ≤ D →
    (∀ i ∈ S, 1 ≤ k i ∧ k i ≤ D) →
    midRow p q D S k ≤ holdRow p q D S k ∧ holdRow p q D S k ≤ preRow p q D S k ∧
    (∏ i ∈ S, (mainRight p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))) = preRow p q D S k^D ∧
    (holdRow p q D S k = preRow p q D S k → ∀ i ∈ S, k i = D)

theorem prove_partLemma29 : partLemma29 := by
  intro V S k p q D hs hp hq hd hk
  have hc := Finset.card_pos.mpr hs
  have hc' : 0 < (S.card:ℝ) := by positivity
  have h1 : 1 ≤ (S.card:ℝ)+1 := by linarith
  have hD : 0 < D := by linarith
  have hk' (i) (hi : i ∈ S) := one_pos.trans_le (hk i hi).1
  have ht := row_distribute hp hq hD hs hk'
  have hpre := (rows_pos hp hq hD hk').1
  let r := fun i => (mainLeft p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))
  let z := fun i => (mainRight p q (k i) ((S.card:ℝ)+1) D)^(1/(S.card:ℝ))
  have hm (i) (hi : i ∈ S) := prove_partLemma27 p q (k i) _ D hp.le hq.le
    (hk i hi).1 (hk i hi).2 h1 hd
  have hr0 (i) (hi : i ∈ S) := mainLeft_pos hp hq (hk' i hi) h1 D
  have hr (i) (hi : i ∈ S) : 0 < r i := Real.rpow_pos_of_pos (hr0 i hi) _
  have hz (i) (hi : i ∈ S) : r i ≤ z i :=
    Real.rpow_le_rpow (hr0 i hi).le (hm i hi).1 (by positivity)
  have hpz := Finset.prod_pos hr
  refine ⟨row_holder hp hq hD hs hk',?_,ht,?_⟩
  · rw [holdRow]
    have hh := Real.rpow_le_rpow hpz.le
      (Finset.prod_le_prod₀ (fun i hi => (hr i hi).le) hz) (by positivity : 0 ≤ 1/D)
    change (∏ i ∈ S, r i)^(1/D) ≤ _
    have ht' : (∏ i ∈ S, z i) = preRow p q D S k^D := ht
    rw [one_div D]
    rwa [ht',one_div D,Real.rpow_rpow_inv hpre.le hD.ne'] at hh
  intro he i hi
  have hh := congrArg (fun x : ℝ => x^D) he
  change ((∏ i ∈ S, r i)^(1/D))^D = _ at hh
  rw [one_div,Real.rpow_inv_rpow hpz.le hD.ne'] at hh
  have heq := prod_sharp hr hz (hh.trans ht.symm) i hi
  have he' := (hm i hi).1.eq_or_lt.resolve_right fun h =>
    (Real.rpow_lt_rpow (hr0 i hi).le h (by positivity : 0 < 1/(S.card:ℝ))).ne heq
  rcases (hm i hi).2.mp he' with h|h|h
  · linarith
  · exact h.symm
  exact absurd h (mul_pos hp hq).ne'

theorem rpow_prod_count {n : ℕ} (hx : 0 < x) (r : ℝ) :
    (x^r)^n = x^(r*(n:ℝ)) := by rw [Real.rpow_mul_natCast hx.le]

omit [DecidableEq V] in
theorem row_flat (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} {k : V → ℝ} (hk : ∀ i ∈ S, k i = D) :
    preRow p q D S k = mix p q ((S.card:ℝ)+1) D^(1/D) ∧
    postRow p q S k = mix p q S.card D^(1/D) ∧
    payRow p D S k = (p*(1+p)^(S.card:ℝ))^(1/D) := by
  have sub (g : ℝ → ℝ) : (∏ i ∈ S, g (k i)) = (g D)^S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => congrArg g (hk i hi)
  have h1 := mix_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)+1) hD.le
  have h2 := mix_pos hp.le hq.le (by positivity : 0 ≤ (S.card:ℝ)) hD.le
  refine ⟨?_,?_,?_⟩
  · rw [preRow,sub (edgeVal p q ((S.card:ℝ)+1)),edgeVal,rpow_prod_count h1,← Real.rpow_add h1]
    congr 1
    field_simp
    ring
  · rw [postRow,sub (edgeVal p q (S.card:ℝ)),bonus]
    by_cases h : S.card = 0
    · simp only [h,ite_true,pow_zero,mul_one,Nat.cast_zero,mix,Real.rpow_zero,
        add_sub_cancel_right,one_div,Real.rpow_rpow_inv (by positivity : 0 ≤ 1+q) hD.ne']
    rw [ite_eq_right h,one_mul,edgeVal,rpow_prod_count h2]
    congr 1
    field_simp
  rw [payRow,sub (fun x => (1+p)^(1/x)),Real.mul_rpow hp.le (by positivity),
    rpow_prod_count (by positivity : 0 < 1+p),← Real.rpow_mul (by positivity),mul_comm (1/D)]

omit [DecidableEq V] in
theorem row_flat_eq (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    {S : Finset V} {k : V → ℝ} (hk : ∀ i ∈ S, k i = D) :
    midRow p q D S k = preRow p q D S k := by
  obtain ⟨h1,h2,h3⟩ := row_flat hp hq hD hk
  have hm := mix_pos hp.le hq.le (Nat.cast_nonneg S.card) hD.le
  rw [midRow,h1,h2,h3,one_div,Real.rpow_inv_rpow hm.le hD.ne',
    Real.rpow_inv_rpow (by positivity) hD.ne']
  congr 1
  rw [mix,mix,Real.rpow_add (by positivity),Real.rpow_one]
  ring

omit [DecidableEq V] in
theorem row_step (hp : 0 < p) (hq : 0 < q) {S : Finset V} {k : V → ℝ}
    (hd : (S.card:ℝ)+1 ≤ D) (hk : ∀ i ∈ S, 1 ≤ k i ∧ k i ≤ D) :
    midRow p q D S k ≤ preRow p q D S k ∧
    (midRow p q D S k = preRow p q D S k ↔ ∀ i ∈ S, k i = D) := by
  have he := row_flat_eq hp hq (show 0 < D by linarith [Nat.cast_nonneg (α := ℝ) S.card])
    (S := S) (k := k)
  rcases S.eq_empty_or_nonempty with h|h
  · subst S;have ht : ∀ i ∈ (∅ : Finset V), k i = D := by simp
    exact ⟨(he ht).le,fun _ => ht,he⟩
  obtain ⟨h1,h2,_,h3⟩ := prove_partLemma29 V S k p q D h hp hq hd hk
  exact ⟨h1.trans h2,fun eq => h3 (le_antisymm h2 (eq.symm.trans_le h1)),he⟩

omit [DecidableEq V] in
theorem grid_holder {T : Finset V} (ht : T.Nonempty) (S : V → Finset V) (k : V → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hd : ∀ j ∈ T, ((S j).card:ℝ)+1 ≤ T.card)
    (hk : ∀ j ∈ T, ∀ i ∈ S j, 1 ≤ k i ∧ k i ≤ T.card) :
    (∏ j ∈ T, postRow p q (S j) k)+p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) ≤
      ∏ j ∈ T, midRow p q T.card (S j) k ∧
    (∏ j ∈ T, midRow p q T.card (S j) k) ≤ ∏ j ∈ T, preRow p q T.card (S j) k ∧
    ((∏ j ∈ T, midRow p q T.card (S j) k) = (∏ j ∈ T, preRow p q T.card (S j) k) →
      ∀ j ∈ T, ∀ i ∈ S j, k i = T.card) := by
  have hD : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hpos (j) (hj : j ∈ T) := rows_pos hp hq hD
    (S := S j) (k := k) (fun i hi => one_pos.trans_le (hk j hj i hi).1)
  have hstep (j) (hj : j ∈ T) := row_step (k := k) hp hq (hd j hj) (hk j hj)
  refine ⟨?_,Finset.prod_le_prod₀ (fun j hj => (hpos j hj).2.2.2.le)
    (fun j hj => (hstep j hj).1),?_⟩
  · have hh := simplex_holder T ht (fun j => postRow p q (S j) k)
      (fun j => payRow p T.card (S j) k) (fun j hj => (hpos j hj).2.1.le)
      (fun j hj => (hpos j hj).2.2.1.le)
    apply le_trans _ hh
    unfold payRow
    rw [prod_mul_distrib,root_prod_const T ht hp]
  intro eq j hj
  exact (hstep j hj).2.mp (prod_sharp (fun j hj => (hpos j hj).2.2.2)
    (fun j hj => (hstep j hj).1) eq j hj)

omit [DecidableEq V] in
theorem grid_flat {T : Finset V} (ht : T.Nonempty) (S : V → Finset V) (k : V → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hs : ∀ j ∈ T, ∀ l ∈ T, S j = S l)
    (hk : ∀ j ∈ T, ∀ i ∈ S j, k i = T.card) :
    (∏ j ∈ T, postRow p q (S j) k)+p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) =
      ∏ j ∈ T, preRow p q T.card (S j) k := by
  have hD : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  obtain ⟨l,hl⟩ := ht
  have hp' (g : Finset V → ℝ) : (∏ j ∈ T, g (S j)) = (g (S l))^(T.card:ℝ) := by
    rw [Real.rpow_natCast,← prod_const]
    exact prod_congr rfl fun j hj => congrArg g (hs j hj l hl)
  have h1 : (∏ j ∈ T, payRow p T.card (S j) k) = p*(∏ j ∈ T, ∏ i ∈ S j, (1+p)^(1/k i)) := by
    unfold payRow
    rw [prod_mul_distrib,root_prod_const T ⟨l,hl⟩ hp]
  have h2 := rows_pos hp hq hD (S := S l) (k := k) fun i hi => (hk l hl i hi).symm ▸ hD
  rw [← h1,hp' (fun U => postRow p q U k),hp' (fun U => payRow p T.card U k),
    hp' (fun U => preRow p q T.card U k),← row_flat_eq hp hq hD (hk l hl),midRow,
    one_div,Real.rpow_inv_rpow (add_nonneg (Real.rpow_nonneg h2.2.1.le _)
      (Real.rpow_nonneg h2.2.2.1.le _)) hD.ne']

variable {L R U T : Finset V} {i j l : V}

omit [DecidableEq V] in
theorem swap_nb (L R : Finset V) (g : V → V → ℝ) :
    (∏ j ∈ R, ∏ i ∈ nb G L j, g i j) = ∏ i ∈ L, ∏ j ∈ nb G R i, g i j := by
  simp only [nb,Finset.prod_filter]
  rw [Finset.prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [G.adj_comm]

noncomputable def rowG (L R : Finset V) (p q : ℝ) (U : Finset V) (j : V) :=
  bonus q (deg G L j) * ∏ i ∈ nb G U j, edgeVal p q (deg G L j) (deg G R i)

noncomputable def isos (L R : Finset V) (p : ℝ) := ∏ i ∈ L, bonus p (deg G R i)

noncomputable def blockG (L R : Finset V) (p q : ℝ) (U T : Finset V) :=
  isos G U R p * ∏ j ∈ T, rowG G L R p q U j

noncomputable def bound (L R : Finset V) (p q : ℝ) := blockG G L R p q L R

omit [DecidableEq V] in
theorem rowG_pos (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (U : Finset V) (j : V) :
    0 < rowG G L R p q U j :=
  mul_pos (bonus_pos hq.le _) (prod_pos fun _ _ =>
    edgeVal_pos hp.le hq.le (Nat.cast_nonneg _) (Nat.cast_nonneg _))

omit [DecidableEq V] in
theorem blockG_pos (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (U T : Finset V) :
    0 < blockG G L R p q U T :=
  mul_pos (prod_pos fun _ _ => bonus_pos hp.le _)
    (prod_pos fun _ _ => rowG_pos G L R hp hq U _)

omit [DecidableEq V] in
theorem blockG_swap (L R : Finset V) (p q : ℝ) (U T : Finset V) :
    blockG G L R p q U T = blockG G R L q p T U := by
  unfold blockG rowG
  rw [prod_mul_distrib,prod_mul_distrib (s := U),← mul_assoc,← mul_assoc]
  unfold isos
  rw [mul_comm (∏ i ∈ U, bonus p (deg G R i)),swap_nb G U T
    (fun i j => edgeVal p q (deg G L j) (deg G R i))]
  congr 1
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => edge_symm _ _ _ _

omit [DecidableEq V] in
theorem bound_swap (L R : Finset V) (p q : ℝ) :
    bound G L R p q = bound G R L q p := blockG_swap G _ _ _ _ _ _

noncomputable def outsideR (R : Finset V) (w : V) := R \ nb G R w

theorem outside_mem : j ∈ outsideR G R i ↔ j ∈ R ∧ ¬ G.Adj i j := by
  rw [outsideR,Finset.mem_sdiff,nb_mem]
  tauto

theorem nb_outside (R : Finset V) (l i : V) :
    nb G (outsideR G R l) i = nb G R i \ nb G (nb G R l) i := by
  ext j
  simp only [nb_mem,outside_mem,Finset.mem_sdiff]
  tauto

theorem deg_split (R : Finset V) (l i : V) :
    deg G (outsideR G R l) i+deg G (nb G R l) i = deg G R i := by
  have hs := nb_mono G (nb_sub G R l) i
  rw [deg,deg,deg,nb_outside,card_sdiff_of_subset hs,Nat.sub_add_cancel (Finset.card_le_card hs)]

noncomputable def shadows (L : Finset V) (w j : V) := nb G (L.erase w) j

noncomputable def orig (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, preRow p q (deg G R w) (shadows G L w j) (fun i => deg G R i)

noncomputable def firstDrop (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, postRow p q (shadows G L w j) (fun i => deg G R i)

noncomputable def middle (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, midRow p q (deg G R w) (shadows G L w j) (fun i => deg G R i)

noncomputable def across (L R : Finset V) (p : ℝ) (w : V) :=
  ∏ j ∈ nb G R w, ∏ i ∈ shadows G L w j, (1+p)^(1/(deg G R i:ℝ))

noncomputable def untouched (L R : Finset V) (p q : ℝ) (w : V) :=
  blockG G L R p q (L.erase w) (outsideR G R w)

theorem outside_rows (L R : Finset V) (p q : ℝ) (l : V) :
    (∏ j ∈ outsideR G R l, rowG G L R p q L j) =
      ∏ j ∈ outsideR G R l, rowG G L R p q (L.erase l) j := by
  apply prod_congr rfl
  intro j hj
  have hne := ((outside_mem G).mp hj).2
  rw [rowG,rowG,nb_erase,Finset.erase_eq_of_notMem (show l ∉ nb G L j from
    fun h => hne ((nb_mem G).mp h).2.symm)]

theorem bound_factor {l : V} (hl : l ∈ L) (hD : 0 < deg G R l) (p q : ℝ) :
    bound G L R p q = untouched G L R p q l*orig G L R p q l := by
  have hiso : isos G L R p = isos G (L.erase l) R p := by
    unfold isos
    rw [← Finset.mul_prod_erase L _ hl,bonus,ite_eq_right hD.ne',one_mul]
  have he (j) (hj : j ∈ nb G R l) : rowG G L R p q L j =
      preRow p q (deg G R l) (shadows G L l j) (fun i => deg G R i) := by
    have hadj := ((nb_mem G).mp hj).2
    have hd := deg_erase_adj G hl hadj
    rw [rowG,bonus,ite_eq_right (show deg G L j ≠ 0 by omega),one_mul,
        ← Finset.mul_prod_erase (nb G L j) _ ((nb_mem G).mpr ⟨hl,hadj.symm⟩),preRow,shadows]
    change _ = edgeVal p q ((deg G (L.erase l) j:ℝ)+1) _ * _
    simp only [deg,nb_erase] at hd ⊢
    simp only [← hd,Nat.cast_add,Nat.cast_one]
  rw [bound,blockG,hiso,← Finset.prod_sdiff (nb_sub G R l),← mul_assoc,
    ← show outsideR G R l = R \ nb G R l from rfl,outside_rows,prod_congr rfl he]
  rfl

theorem bound_after (L R : Finset V) (p q : ℝ) (l : V) :
    bound G (L.erase l) R p q = untouched G L R p q l*firstDrop G L R p q l := by
  have h : (∏ j ∈ outsideR G R l, rowG G (L.erase l) R p q (L.erase l) j) =
      ∏ j ∈ outsideR G R l, rowG G L R p q (L.erase l) j := by
    refine prod_congr rfl fun j hj => ?_
    unfold rowG
    rw [deg_erase_ne G ((outside_mem G).mp hj).2]
  rw [bound,blockG,← Finset.prod_sdiff (nb_sub G R l),← mul_assoc,
    ← show outsideR G R l = R \ nb G R l from rfl,h]
  rfl

noncomputable def cutRatio (L R : Finset V) (p q : ℝ) (w i : V) :=
  let T := outsideR G R w
  rowG G T L q p T i / rowG G R L q p T i

noncomputable def secondDrop (L R : Finset V) (p q : ℝ) (w : V) :=
  ∏ i ∈ L.erase w, cutRatio G L R p q w i

theorem cutRatio_pos (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (w i : V) :
    0 < cutRatio G L R p q w i :=
  div_pos (rowG_pos G _ _ hq hp _ _) (rowG_pos G _ _ hq hp _ _)

theorem bound_rest (L R : Finset V) (hp : 0 < p) (hq : 0 < q) (l : V) :
    bound G (L.erase l) (outsideR G R l) p q = untouched G L R p q l*secondDrop G L R p q l := by
  let B := outsideR G R l
  have he : isos G B (L.erase l) q = isos G B L q := by
    exact prod_congr rfl fun j hj => congrArg (bonus q) (deg_erase_ne G ((outside_mem G).mp hj).2)
  have hr (i : V) : rowG G B (L.erase l) q p B i = rowG G B L q p B i := by
    unfold rowG
    congr 1
    exact prod_congr rfl fun j hj => by rw [deg_erase_ne G ((outside_mem G).mp (nb_sub G B i hj)).2]
  have h := prod_pos (s := L.erase l) (fun i _ => rowG_pos G R L hq hp B i)
  rw [bound,blockG_swap,untouched,blockG_swap G L R p q,blockG,blockG]
  dsimp [B] at he hr h
  rw [he]
  unfold secondDrop cutRatio
  simp only [hr,prod_div_distrib,mul_assoc]
  rw [mul_div_cancel₀ _ h.ne']

noncomputable def groupLimit (p q D : ℝ) (R : Finset V) (l i : V) :=
  if deg G R i = 0 then 1 else
    capCut p q D (deg G R i) (deg G (outsideR G R l) i)

noncomputable def groupShare (p : ℝ) (R : Finset V) (l i : V) :=
  ∏ _j ∈ nb G (nb G R l) i, (1+p)^(1/(deg G R i:ℝ))

theorem groupShare_across (L R : Finset V) (p : ℝ) (l : V) :
    (∏ i ∈ L.erase l, groupShare G p R l i) = across G L R p l :=
  (swap_nb G (L.erase l) (nb G R l) (fun i _ => (1+p)^(1/(deg G R i:ℝ)))).symm

theorem capCut_zero (hp : 0 < p) (hD : 0 < D) (q u : ℝ) :
    capCut p q D u 0 = 1+p := by
  rw [capCut,zero_div,Real.rpow_zero,div_one,mix,Real.rpow_zero,add_sub_cancel_left,
    one_div,Real.rpow_rpow_inv (by positivity) hD.ne']

theorem capCut_prod (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (hu : 0 < u) (hf : 0 < f) :
    (edgeVal p q D f/edgeVal p q D u)^f = capCut p q D u f := by
  have h1 := mix_pos hp.le hq.le hD.le hf.le
  have h2 := mix_pos hp.le hq.le hD.le hu.le
  rw [capCut,edgeVal,edgeVal,Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul h1.le,← Real.rpow_mul h2.le,
    show 1/(f*D)*f = 1/D by field_simp,show 1/(u*D)*f = f/(u*D) by ring]

omit [DecidableEq V] in
theorem row_bare {U : Finset V} (T : Finset V) (p q : ℝ) (i : V) (h : deg G U i = 0) :
    rowG G U T q p U i = 1+p := by
  rw [rowG,h,bonus,Finset.card_eq_zero.mp (show (nb G U i).card = 0 from h)]
  simp

theorem cut_zero (L R : Finset V) (p q : ℝ) (l i : V) (h : deg G (outsideR G R l) i = 0) :
    cutRatio G L R p q l i = (1+p)/bonus p (deg G R i) := by
  rw [cutRatio,row_bare G L p q i h,rowG,Finset.card_eq_zero.mp (show
    (nb G (outsideR G R l) i).card = 0 from h),Finset.prod_empty,mul_one]

def topLeft (L R : Finset V) (w : V) :=
  w ∈ L ∧ 0 < deg G R w ∧ (∀ i ∈ L, deg G R i ≤ deg G R w) ∧
    (∀ j ∈ R, deg G L j ≤ deg G R w)

theorem cut_limit (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) (hi : i ∈ L) :
    cutRatio G L R p q l i ≤ groupLimit G p q (deg G R l) R l i := by
  have hd := hl.2.1
  have hu := deg_mono G (show outsideR G R l ⊆ R from Finset.sdiff_subset) i
  by_cases hf : deg G (outsideR G R l) i = 0
  · rw [cut_zero G L R p q l i hf,groupLimit,hf,Nat.cast_zero,bonus,capCut_zero hp (by positivity)]
    split
    · rw [div_self (by positivity)]
    rw [div_one]
  have hf' := Nat.pos_of_ne_zero hf
  have hu' := hf'.trans_le hu
  rw [groupLimit,ite_eq_right hu'.ne',← capCut_prod hp hq (by positivity) (by positivity)
    (by positivity),Real.rpow_natCast,cutRatio,rowG,rowG,bonus,bonus,
    ite_eq_right hf,ite_eq_right hu'.ne',one_mul,one_mul,← prod_div_distrib,
    show deg G (outsideR G R l) i = (nb G (outsideR G R l) i).card from rfl,← prod_const]
  refine Finset.prod_le_prod₀ (fun j _ => (div_pos
    (edgeVal_pos hq.le hp.le (by positivity) (by positivity))
    (edgeVal_pos hq.le hp.le (by positivity) (by positivity))).le) ?_
  intro j hj
  obtain ⟨hB,hadj⟩ := (nb_mem G).mp hj
  have hpr := (outside_mem G).mp hB
  have hj' := deg_pos G hi hadj.symm
  rw [edge_symm q p,edge_symm q p]
  exact prove_partLemma17 (deg G (outsideR G R l) i) (deg G R i) p q (by positivity) (by exact_mod_cast hu) hp.le hq.le
    (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      (by exact_mod_cast hl.2.2.2 j hpr.1)

theorem groupShare_exp (hp : 0 < p) (R : Finset V) (l i : V) (hu : 0 < deg G R i) :
    groupShare G p R l i = (1+p)^(1-(deg G (outsideR G R l) i:ℝ)/deg G R i) := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (deg_split G R l i)
  rw [Nat.cast_add] at h
  rw [groupShare,prod_const,rpow_prod_count (by positivity)]
  congr 1
  change 1/(deg G R i:ℝ)*(deg G (nb G R l) i:ℝ) = _
  field_simp
  linarith

theorem limit_share (hp : 0 < p) (hq : 0 < q) (hd : 0 < D) (R : Finset V) (l i : V) :
    groupLimit G p q D R l i ≤ groupShare G p R l i ∧
    (groupLimit G p q D R l i = groupShare G p R l i ↔
      deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0) := by
  have h := deg_split G R l i
  by_cases hu : deg G R i = 0
  · have h1 : deg G (nb G R l) i = 0 := by omega
    simp [groupLimit,hu,groupShare,Finset.card_eq_zero.mp (show (nb G (nb G R l) i).card = 0 from h1),h1]
  have hu' := Nat.pos_of_ne_zero hu
  have hle : deg G (outsideR G R l) i ≤ deg G R i := by omega
  have hh := (prove_partLemma28 p q D _ (deg G (outsideR G R l) i) hp hq hd
    (by positivity : 0 < (deg G R i:ℝ)) (by positivity) (by exact_mod_cast hle)).2.2
  rw [groupLimit,ite_eq_right hu,groupShare_exp G hp R l i hu']
  refine ⟨hh.1,hh.2.trans ?_⟩
  norm_cast
  omega

theorem cut_share_eq (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) (hi : i ∈ L) :
    cutRatio G L R p q l i = groupShare G p R l i ↔
      deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0 := by
  have hd := hl.2.1
  have hlim := limit_share G hp hq (by positivity : 0 < (deg G R l:ℝ)) R l i
  constructor
  · exact fun he => hlim.2.mp (le_antisymm hlim.1 (he.symm.trans_le (cut_limit G hp hq hl hi)))
  intro he
  rw [← hlim.2.mpr he]
  rcases he with h|h
  · rw [cut_zero G L R p q l i h,groupLimit,h,Nat.cast_zero,bonus,capCut_zero hp (by positivity)]
    split
    · rw [div_self (by positivity)]
    rw [div_one]
  have hn := Finset.card_eq_zero.mp (show (nb G (nb G R l) i).card = 0 from h)
  have hd' : deg G (outsideR G R l) i = deg G R i := by
    simpa [h] using deg_split G R l i
  rw [hlim.2.mpr (Or.inr h),groupShare,hn,Finset.prod_empty,cutRatio,rowG,rowG,hd']
  exact div_self (rowG_pos G R L hq hp _ i).ne'

noncomputable def cutTop (L R : Finset V) (p q : ℝ) (l : V) :=
  ∏ i ∈ L.erase l, groupLimit G p q (deg G R l) R l i

theorem cut_chain (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    secondDrop G L R p q l ≤ cutTop G L R p q l ∧
    cutTop G L R p q l ≤ across G L R p l ∧
    (secondDrop G L R p q l = across G L R p l ↔
      ∀ i ∈ L.erase l, deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0) := by
  have hd := hl.2.1
  have hh (i) (_hi : i ∈ L.erase l) := (limit_share G hp hq
    (by positivity : 0 < (deg G R l:ℝ)) R l i).1
  have hp' (i) (_hi : i ∈ L.erase l) := cutRatio_pos G L R hp hq l i
  have h1 (i) (hi : i ∈ L.erase l) := cut_limit G hp hq hl (Finset.mem_erase.mp hi).2
  rw [← groupShare_across]
  refine ⟨Finset.prod_le_prod₀ (fun i hi => (hp' i hi).le) h1,Finset.prod_le_prod₀
    (fun i hi => (hp' i hi).le.trans (h1 i hi)) hh,?_⟩
  constructor
  · intro he i hi
    exact (cut_share_eq G hp hq hl (Finset.mem_erase.mp hi).2).mp
      (prod_sharp hp' (fun i hi => (h1 i hi).trans (hh i hi)) he i hi)
  intro h
  exact prod_congr rfl fun i hi => (cut_share_eq G hp hq hl (Finset.mem_erase.mp hi).2).mpr (h i hi)

def sameBlockAt (L R : Finset V) (w : V) : Prop :=
  ∀ j ∈ nb G R w, ∀ i ∈ nb G L j, nb G R i = nb G R w

theorem shadows_mem : i ∈ shadows G L l j ↔ i ≠ l ∧ i ∈ L ∧ G.Adj j i := by
  rw [shadows,nb_mem,Finset.mem_erase,and_assoc]

theorem grid_chain (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    firstDrop G L R p q l+p*across G L R p l ≤ middle G L R p q l ∧
    middle G L R p q l ≤ orig G L R p q l ∧
    (middle G L R p q l = orig G L R p q l →
      ∀ j ∈ nb G R l, ∀ i ∈ shadows G L l j, deg G R i = deg G R l) := by
  have hD : (nb G R l).Nonempty := Finset.card_pos.mp hl.2.1
  have hh := grid_holder hD (shadows G L l) (fun i => (deg G R i:ℝ)) hp hq
    (fun j hj => by
      obtain ⟨hr,ha⟩ := (nb_mem G).mp hj
      have h := (deg_erase_adj G hl.1 ha).trans_le (hl.2.2.2 j hr)
      change ((deg G (L.erase l) j:ℝ))+1 ≤ (deg G R l:ℝ)
      exact_mod_cast h)
    (fun j hj i hi => by
      have hr := ((nb_mem G).mp hj).1
      obtain ⟨_,hL,ha⟩ := (shadows_mem G).mp hi
      have he := deg_pos G hr ha.symm
      change _ ≤ _ ∧ (deg G R i : ℝ) ≤ (deg G R l:ℝ)
      exact ⟨by exact_mod_cast he,by exact_mod_cast hl.2.2.1 i hL⟩)
  exact ⟨hh.1,hh.2.1,fun he j hj i hi => Nat.cast_injective (R := ℝ) (hh.2.2 he j hj i hi)⟩

theorem local_iff (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    firstDrop G L R p q l + p*secondDrop G L R p q l = orig G L R p q l ↔ sameBlockAt G L R l := by
  obtain ⟨h1,h2,h3⟩ := cut_chain G hp hq hl
  obtain ⟨h4,h5,h6⟩ := grid_chain G hp hq hl
  have h7 := add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2) hp.le)
    (firstDrop G L R p q l)
  constructor
  · intro he j hj i hi
    have he' := h6 (le_antisymm h5 (he.symm.trans_le (h7.trans h4)))
    have h8 := h3.mp (le_antisymm (h1.trans h2) (le_of_mul_le_mul_left
      (le_of_add_le_add_left ((h4.trans h5).trans_eq he.symm)) hp))
    by_cases hh : i = l
    · rw [hh]
    obtain ⟨hi',ha⟩ := (nb_mem G).mp hi
    have hd := he' j hj i ((shadows_mem G).mpr ⟨hh,hi',ha⟩)
    have hz := (h8 i (Finset.mem_erase.mpr ⟨hh,hi'⟩)).resolve_right (deg_pos G hj ha.symm).ne'
    refine Finset.eq_of_subset_of_card_le ?_ hd.symm.le
    intro x hx
    have hr := ((nb_mem G).mp hx).1
    by_contra hn
    have hm := (outside_mem G).mpr ⟨hr,fun h => hn ((nb_mem G).mpr ⟨hr,h⟩)⟩
    exact (deg_pos G hm ((nb_mem G).mp hx).2).ne' hz
  intro he
  have hcut : ∀ i ∈ L.erase l, deg G (outsideR G R l) i = 0 ∨ deg G (nb G R l) i = 0 := by
    intro i hi
    by_cases hz : deg G (nb G R l) i = 0
    · exact Or.inr hz
    left
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨hj',ha⟩ := (nb_mem G).mp hj
    have hi' := he j hj' i ((nb_mem G).mpr ⟨(Finset.mem_erase.mp hi).2,ha.symm⟩)
    by_contra h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨hx',ha'⟩ := (nb_mem G).mp hx
    have hn : x ∈ nb G R i := (nb_mem G).mpr ⟨((outside_mem G).mp hx').1,ha'⟩
    rw [hi'] at hn
    exact ((outside_mem G).mp hx').2 ((nb_mem G).mp hn).2
  rw [h3.mpr hcut]
  apply grid_flat (Finset.card_pos.mp hl.2.1) (shadows G L l) (fun i => deg G R i) hp hq
  · have hsub (j) (hj : j ∈ nb G R l) (x) (hx : x ∈ nb G R l) :
        shadows G L l j ⊆ shadows G L l x := by
      intro i hi
      obtain ⟨h1',h2',h3'⟩ := (shadows_mem G).mp hi
      have h := he j hj i ((nb_mem G).mpr ⟨h2',h3'⟩)
      rw [← h] at hx
      exact (shadows_mem G).mpr ⟨h1',h2',((nb_mem G).mp hx).2.symm⟩
    exact fun j hj x hx => Finset.Subset.antisymm (hsub j hj x hx) (hsub x hx j hj)
  intro j hj i hi
  obtain ⟨_,hL,ha⟩ := (shadows_mem G).mp hi
  rw [deg,he j hj i ((nb_mem G).mpr ⟨hL,ha⟩)]

theorem local_bound (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l) :
    firstDrop G L R p q l + p*secondDrop G L R p q l ≤ orig G L R p q l := by
  obtain ⟨h1,h2,_⟩ := cut_chain G hp hq hl
  obtain ⟨h4,h5,_⟩ := grid_chain G hp hq hl
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (h1.trans h2) hp.le) _).trans (h4.trans h5)

def partLemma30 : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V) (p q : ℝ),
    0 < p → 0 < q → topLeft G L R w →
    bound G L R p q = untouched G L R p q w*orig G L R p q w ∧
    bound G (L.erase w) R p q = untouched G L R p q w*firstDrop G L R p q w ∧
    bound G (L.erase w) (outsideR G R w) p q = untouched G L R p q w*secondDrop G L R p q w ∧
    0 < untouched G L R p q w

theorem prove_partLemma30 : partLemma30 := by
  intro V _ G L R w p q hp hq hw
  exact ⟨bound_factor G hw.1 hw.2.1 p q,bound_after G L R p q w,bound_rest G L R hp hq w,
    blockG_pos G _ _ hp hq _ _⟩

theorem root_bound_iff (V : Type) [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V) (p q : ℝ) :
    0 < p → 0 < q → topLeft G L R w →
    let rhs := bound G (L.erase w) R p q+p*bound G (L.erase w) (outsideR G R w) p q
    bound G L R p q ≥ rhs ∧ (bound G L R p q = rhs ↔ sameBlockAt G L R w) := by
  intro hp hq hw
  obtain ⟨h1,h2,h3,h4⟩ := prove_partLemma30 V G L R w p q hp hq hw
  dsimp only
  rw [h1,h2,h3,mul_left_comm p,← mul_add,mul_right_inj' h4.ne',eq_comm]
  exact ⟨mul_le_mul_of_nonneg_left (local_bound G hp hq hw) h4.le,local_iff G hp hq hw⟩

def bigraph (L R : Finset V) : Prop :=
  Disjoint L R ∧ stableIn G L ∧ stableIn G R

def twoWeights (L R : Finset V) (z : V → ℝ) (p q : ℝ) : Prop :=
  (∀ i ∈ L, z i = p) ∧ ∀ j ∈ R, z j = q

def threeStep (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj a d

omit [DecidableEq V] in
theorem three_sub (h : U ⊆ L) (ht : threeStep G L) : threeStep G U :=
  fun a ha b hb c hc d hd => ht a (h ha) b (h hb) c (h hc) d (h hd)

omit [DecidableEq V] in
theorem three_nb {S : Finset V} (h : threeStep G S) (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S)
    (hij : G.Adj i j) (hjl : G.Adj j l) : nb G S i = nb G S l := by
  ext v
  simp only [nb_mem]
  exact ⟨fun hv => ⟨hv.1,h l hl j hj i hi v hv.1 hjl.symm hij.symm hv.2⟩,
    fun hv => ⟨hv.1,h i hi j hj l hl v hv.1 hij hjl hv.2⟩⟩

omit [DecidableEq V] in
theorem bi_swap (h : bigraph G L R) : bigraph G R L := ⟨h.1.symm,h.2.2,h.2.1⟩

omit [DecidableEq V] in
theorem stable_sub (h : U ⊆ L) (hs : stableIn G L) : stableIn G U :=
  fun i hi j hj => hs i (h hi) j (h hj)

omit [DecidableEq V] in
theorem bi_sub (h : bigraph G L R) (hu : U ⊆ L) (ht : T ⊆ R) : bigraph G U T :=
  ⟨Disjoint.mono hu ht h.1,stable_sub G hu h.2.1,stable_sub G ht h.2.2⟩

theorem nb_left (h : bigraph G L R) (hi : i ∈ L) : nb G (L ∪ R) i = nb G R i := by
  ext v
  simp only [nb_mem,Finset.mem_union]
  exact ⟨fun h' => ⟨h'.1.resolve_left fun hv => h.2.1 i hi v hv h'.2,h'.2⟩,
    fun h' => ⟨Or.inr h'.1,h'.2⟩⟩

theorem nb_right (h : bigraph G L R) (hi : i ∈ R) : nb G (L ∪ R) i = nb G L i := by
  rw [Finset.union_comm]
  exact nb_left G (bi_swap G h) hi

theorem bi_rest (h : bigraph G L R) (hl : l ∈ L) :
    restV G (L ∪ R) l = L.erase l ∪ outsideR G R l := by
  have hne := Finset.disjoint_left.mp h.1 hl
  ext i
  simp only [rest_mem,Finset.mem_union,Finset.mem_erase,outside_mem]
  constructor
  · rintro ⟨hi|hi,hn,ha⟩
    · exact Or.inl ⟨hn,hi⟩
    exact Or.inr ⟨hi,ha⟩
  rintro (⟨hn,hi⟩|⟨hi,hn⟩)
  · exact ⟨Or.inl hi,hn,h.2.1 l hl i hi⟩
  exact ⟨Or.inr hi,fun he => hne (he ▸ hi),hn⟩

theorem bi_erase (h : bigraph G L R) (hl : l ∈ L) :
    (L ∪ R).erase l = L.erase l ∪ R := by
  rw [Finset.erase_union_distrib,Finset.erase_eq_of_notMem (Finset.disjoint_left.mp h.1 hl)]

theorem top_left (h : bigraph G L R) (hl : l ∈ L)
    (hm : maximumAt G (L ∪ R) l) (hD : 0 < deg G (L ∪ R) l) : topLeft G L R l := by
  have h1 : deg G (L ∪ R) l = deg G R l := congrArg Finset.card (nb_left G h hl)
  rw [h1] at hD
  refine ⟨hl,hD,?_,?_⟩
  · exact fun i hi => (deg_mono G Finset.subset_union_right i).trans
      ((hm.2 i (Finset.mem_union_left R hi)).trans_eq h1)
  exact fun j hj => (deg_mono G Finset.subset_union_left j).trans
    ((hm.2 j (Finset.mem_union_right L hj)).trans_eq h1)

theorem center_iff (h : bigraph G L R) (hl : l ∈ L) :
    sameBlockAt G L R l ↔ sameBlockAt G (L ∪ R) (L ∪ R) l := by
  unfold sameBlockAt
  rw [nb_left G h hl]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [nb_right G h (nb_sub G R l hj)]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [nb_left G h (nb_sub G L j hi)]

omit [DecidableEq V] in
theorem three_center {S : Finset V} (hs : threeStep G S) (hl : l ∈ S) : sameBlockAt G S S l := by
  intro j hj i hi
  obtain ⟨hj',h1⟩ := (nb_mem G).mp hj
  obtain ⟨hi',h2⟩ := (nb_mem G).mp hi
  exact three_nb G hs hi' hj' hl h2.symm h1.symm

theorem center_three {S : Finset V} (hc : sameBlockAt G S S l) (he : threeStep G (S.erase l)) :
    threeStep G S := by
  have h (i j) (hi : i ∈ S) (hj : j ∈ S) (h1 : G.Adj l i) (h2 : G.Adj i j) :
      nb G S j = nb G S l := hc i ((nb_mem G).mpr ⟨hi,h1⟩) j ((nb_mem G).mpr ⟨hj,h2⟩)
  intro a ha b hb c hc' d hd h1 h2 h3
  by_cases h4 : a = l
  · subst a
    have ht := h b c hb hc' h1 h2
    exact ((nb_mem G).mp (ht ▸ ((nb_mem G).mpr ⟨hd,h3⟩) : d ∈ nb G S l)).2
  by_cases h5 : b = l
  · subst b
    have ht := h c d hc' hd h2 h3
    exact ((nb_mem G).mp (ht.symm ▸ ((nb_mem G).mpr ⟨ha,h1.symm⟩) : a ∈ nb G S d)).2.symm
  by_cases h6 : c = l
  · subst c
    have ht := h b a hb ha h2.symm h1.symm
    exact ((nb_mem G).mp (ht.symm ▸ ((nb_mem G).mpr ⟨hd,h3⟩) : d ∈ nb G S a)).2
  by_cases h7 : d = l
  · subst d
    have ht := h c b hc' hb h3.symm h2.symm
    exact ((nb_mem G).mp (ht ▸ ((nb_mem G).mpr ⟨ha,h1.symm⟩) : a ∈ nb G S l)).2.symm
  exact he a (Finset.mem_erase.mpr ⟨h4,ha⟩) b (Finset.mem_erase.mpr ⟨h5,hb⟩)
    c (Finset.mem_erase.mpr ⟨h6,hc'⟩) d (Finset.mem_erase.mpr ⟨h7,hd⟩) h1 h2 h3

omit [DecidableEq V] in
theorem part_stable {S : Finset V} (h : stableIn G S) (z : V → ℝ) :
    part G S z = ∏ i ∈ S, (1+z i) := by
  rw [part,Finset.prod_one_add]
  exact sum_congr rfl fun _ hT => by rw [ite_eq_left (stable_sub G (mem_powerset.mp hT) h)]

theorem bi_stable {z : V → ℝ} (h : bigraph G L R) (hz : twoWeights L R z p q)
    (hs : stableIn G (L ∪ R)) : part G (L ∪ R) z = bound G L R p q := by
  have h1 (i) (hi : i ∈ L) : deg G R i = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      hs i (Finset.mem_union_left _ hi) j (Finset.mem_union_right _ ((nb_mem G).mp hj).1)
        ((nb_mem G).mp hj).2)
  have h2 (j) (hj : j ∈ R) : deg G L j = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hs j (Finset.mem_union_right _ hj) i (Finset.mem_union_left _ ((nb_mem G).mp hi).1)
        ((nb_mem G).mp hi).2)
  rw [part_stable G hs,Finset.prod_union h.1,bound,blockG]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => by
    rw [hz.1 i hi,h1 i hi,bonus];simp) (prod_congr rfl fun j hj => by
    rw [hz.2 j hj,row_bare G R q p j (h2 j hj)])

def biResult (L R : Finset V) (z : V → ℝ) (p q : ℝ) : Prop :=
  part G (L ∪ R) z ≤ bound G L R p q ∧ (part G (L ∪ R) z = bound G L R p q ↔ threeStep G (L ∪ R))

def biInduct (S : Finset V) : Prop :=
  ∀ (L R : Finset V) (z : V → ℝ) (p q : ℝ), L ∪ R = S →
    bigraph G L R → twoWeights L R z p q → 0 < p → 0 < q → biResult G L R z p q

theorem biResult_swap {z : V → ℝ} (h : biResult G R L z q p) : biResult G L R z p q := by
  rwa [biResult,Finset.union_comm,bound_swap]

theorem bi_ind_step {z : V → ℝ} (h : bigraph G L R) (hz : twoWeights L R z p q)
    (hp : 0 < p) (hq : 0 < q) (hl : topLeft G L R l)
    (ih : ∀ S, S ⊂ L ∪ R → biInduct G S) : biResult G L R z p q := by
  have hls := Finset.mem_union_left R hl.1
  have hs := Finset.erase_ssubset hls
  have ht : restV G (L ∪ R) l ⊂ L ∪ R :=
    (Finset.ssubset_iff_of_subset (show restV G (L ∪ R) l ⊆ L ∪ R from Finset.sdiff_subset)).mpr
      ⟨l,hls,fun h' => ((rest_mem G).mp h').2.1 rfl⟩
  have h1 := ih _ hs (L.erase l) R z p q (bi_erase G h hl.1).symm
    (bi_sub G h (Finset.erase_subset _ _) (Finset.Subset.refl _))
      ⟨fun i hi => hz.1 i (Finset.mem_erase.mp hi).2,hz.2⟩ hp hq
  have h2 := ih _ ht (L.erase l) (outsideR G R l) z p q (bi_rest G h hl.1).symm
    (bi_sub G h (Finset.erase_subset _ _) Finset.sdiff_subset)
      ⟨fun i hi => hz.1 i (Finset.mem_erase.mp hi).2,fun j hj => hz.2 j ((outside_mem G).mp hj).1⟩ hp hq
  rw [biResult,← bi_erase G h hl.1] at h1
  rw [biResult,← bi_rest G h hl.1] at h2
  obtain ⟨h3,h4⟩ := root_bound_iff V G L R l p q hp hq hl
  have h5 := add_le_add h1.1 (mul_le_mul_of_nonneg_left h2.1 hp.le)
  rw [biResult,part_recur G hls,hz.1 l hl.1]
  refine ⟨h5.trans h3,?_,?_⟩
  · intro eq
    have e := h4.mp (le_antisymm (eq.symm.trans_le h5) h3)
    apply center_three G ((center_iff G h hl.1).mp e)
    apply h1.2.mp
    exact h1.1.eq_or_lt.resolve_right fun hlt =>
      (add_lt_add_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h2.1 hp.le)).ne
        (eq.trans (h4.mpr e))
  intro ht'
  have e := (center_iff G h hl.1).mpr (three_center G ht' hls)
  rw [h1.2.mpr (three_sub G (Finset.erase_subset _ _) ht'),
    h2.2.mpr (three_sub G Finset.sdiff_subset ht')]
  exact (h4.mpr e).symm

theorem bi_all (S : Finset V) : biInduct G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro L R z p q hS h hz hp hq
    subst S
    by_cases hs : stableIn G (L ∪ R)
    · have hh := bi_stable G h hz hs
      exact ⟨hh.le,fun _ a ha b hb _ _ _ _ he => False.elim (hs a ha b hb he),fun _ => hh⟩
    unfold stableIn at hs
    push Not at hs
    obtain ⟨i,hi,j,hj,hij⟩ := hs
    obtain ⟨l,hl,hm⟩ := Finset.exists_max_image (L ∪ R) (deg G (L ∪ R)) ⟨i,hi⟩
    have hd := (deg_pos G hj hij).trans_le (hm i hi)
    rcases Finset.mem_union.mp hl with h'|h'
    · exact bi_ind_step G h hz hp hq (top_left G h h' ⟨hl,hm⟩ hd) ih
    apply biResult_swap
    rw [Finset.union_comm] at hd hl hm ih
    exact bi_ind_step G (bi_swap G h) ⟨hz.2,hz.1⟩ hq hp
      (top_left G (bi_swap G h) h' ⟨hl,hm⟩ hd) ih

def noIso (S : Finset V) : Prop := ∀ i ∈ S, 0 < deg G S i

variable {X Y : Type}

def crossG (R : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj a b := match a, b with
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

variable [Fintype V]

def leftCopy (X Y : Type) [Fintype X] : Finset (X ⊕ Y) := univ.map Function.Embedding.inl

def rightCopy (X Y : Type) [Fintype Y] : Finset (X ⊕ Y) := univ.map Function.Embedding.inr

theorem copy_union (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    leftCopy X Y ∪ rightCopy X Y = univ := by
  ext v
  cases v <;> simp [leftCopy,rightCopy]

theorem cross_bigraph [Fintype X] [Fintype Y] (E : X → Y → Prop) :
    bigraph (crossG E) (leftCopy X Y) (rightCopy X Y) := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_,?_⟩
  · intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp hw
    cases h
  · intro i hi j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
    exact id
  intro i hi j hj
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
  exact id

noncomputable def earlier (i j : V) : Prop := Fintype.equivFin V i < Fintype.equivFin V j

omit [DecidableEq V] in
theorem earlier_rev (h : G.Adj i j) : ¬ earlier i j ↔ earlier j i := by
  have hne := (Fintype.equivFin V).injective.ne h.ne
  exact not_lt.trans (le_iff_lt_or_eq.trans (or_iff_left hne.symm))

noncomputable def onEdges (S : Finset V) (z : V → V → ℝ) :=
  ∏ i ∈ S, ∏ j ∈ (nb G S i).filter (earlier i), z i j

omit [DecidableEq V] in
theorem onEdges_sq (S : Finset V) (z : V → V → ℝ)
    (hs : ∀ i j, z i j = z j i) :
    (onEdges G S z)^2 = ∏ i ∈ S, ∏ j ∈ nb G S i, z i j := by
  have ht : (∏ i ∈ S, ∏ j ∈ (nb G S i).filter (fun j => ¬ earlier i j), z i j) =
      onEdges G S z := by
    simp only [onEdges,Finset.prod_filter]
    rw [swap_nb G S S (fun j i => if ¬ earlier i j then z i j else 1)]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    simp only [earlier_rev G ((nb_mem G).mp hj).2.symm,hs j i]
  rw [sq]
  conv_lhs => arg 2; rw [← ht]
  rw [onEdges,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => Finset.prod_filter_mul_prod_filter_not _ (earlier i) (z i)

noncomputable def pairVal (S : Finset V) (p : ℝ) (i j : V) :=
  edgeVal p p (deg G S j) (deg G S i)

noncomputable def ub (S : Finset V) (p : ℝ) :=
  isos G S S p * onEdges G S (pairVal G S p)

omit [DecidableEq V] in
theorem ub_pos (S : Finset V) (hp : 0 ≤ p) : 0 < ub G S p :=
  mul_pos (prod_pos fun _ _ => bonus_pos hp _) (prod_pos fun _ _ =>
    prod_pos fun _ _ => edgeVal_pos hp hp (by positivity) (by positivity))

omit [DecidableEq V] in
theorem ub_sq (S : Finset V) (p : ℝ) :
    ub G S p ^ 2 = bound G S S p p := by
  rw [ub,mul_pow,onEdges_sq G S (pairVal G S p) (fun i j => edge_symm _ _ _ _),bound,blockG]
  unfold rowG pairVal isos
  rw [prod_mul_distrib,← mul_assoc,sq]
  refine congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => edge_symm _ _ _ _

omit [Fintype V] in
theorem self_row_side (h : bigraph G L R) (p : ℝ) (hi : i ∈ L) :
    rowG G (L ∪ R) (L ∪ R) p p (L ∪ R) i = rowG G R L p p R i := by
  rw [rowG,rowG,nb_left G h hi,show deg G (L ∪ R) i = deg G R i from
    congrArg Finset.card (nb_left G h hi)]
  refine congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun j hj => by
    rw [show deg G (L ∪ R) j = deg G L j from congrArg Finset.card (nb_right G h (nb_sub G _ _ hj))]

omit [Fintype V] in
theorem self_block (h : bigraph G L R) (p : ℝ) :
    bound G (L ∪ R) (L ∪ R) p p = bound G L R p p ^ 2 := by
  have ha : isos G (L ∪ R) (L ∪ R) p = isos G L R p * isos G R L p := by
    unfold isos
    rw [Finset.prod_union h.1]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi => congrArg (bonus p)
      (congrArg Finset.card (nb_left G h hi))) (prod_congr rfl fun j hj => congrArg (bonus p)
      (congrArg Finset.card (nb_right G h hj)))
  have hb : (∏ i ∈ L, rowG G (L ∪ R) (L ∪ R) p p (L ∪ R) i) =
      ∏ i ∈ L, rowG G R L p p R i := prod_congr rfl fun _ hi => self_row_side G h p hi
  have hc : (∏ i ∈ R, rowG G (L ∪ R) (L ∪ R) p p (L ∪ R) i) =
      ∏ i ∈ R, rowG G L R p p L i := by
    rw [Finset.union_comm]
    exact prod_congr rfl fun _ hi => self_row_side G (bi_swap G h) p hi
  rw [sq]
  conv_rhs => arg 1;rw [bound_swap]
  unfold bound blockG
  rw [ha,Finset.prod_union h.1,hb,hc]
  ring

theorem ub_side (hp : 0 < p) (h : bigraph G L R) : ub G (L ∪ R) p = bound G L R p p := by
  have he := (ub_sq G (L ∪ R) p).trans (self_block G h p)
  have ht : 0 < bound G L R p p := blockG_pos G _ _ hp hp _ _
  nlinarith [ub_pos G (L ∪ R) hp.le]

theorem bipartite_bound {S : Finset V} (he : L ∪ R = S) (h : bigraph G L R) (hp : 0 < p) :
    indPoly G S p ≤ ub G S p ∧ (indPoly G S p = ub G S p ↔ threeStep G S) := by
  subst S
  rw [ub_side G hp h]
  exact bi_all G _ L R (fun _ => p) p p rfl h ⟨fun _ _ => rfl,fun _ _ => rfl⟩ hp hp

omit [Fintype V] in
theorem complete_part (h : bigraph G L R) (he : ∀ i ∈ L, ∀ j ∈ R, G.Adj i j)
    (z : V → ℝ) : part G (L ∪ R) z = (∏ i ∈ L, (1+z i))+(∏ i ∈ R, (1+z i))-1 := by
  have hf : (L ∪ R).powerset.filter (stableIn G) = L.powerset ∪ R.powerset := by
    ext I
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_union]
    constructor
    · rintro ⟨hi,hs⟩
      by_cases hL : I ⊆ L
      · exact Or.inl hL
      obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hL
      have hR := (Finset.mem_union.mp (hi hj)).resolve_left hj'
      exact Or.inr fun i hui => (Finset.mem_union.mp (hi hui)).resolve_left
        fun hh => hs i hui j hj (he i hh j hR)
    rintro (h'|h')
    · exact ⟨Finset.Subset.trans h' Finset.subset_union_left,stable_sub G h' h.2.1⟩
    exact ⟨Finset.Subset.trans h' Finset.subset_union_right,stable_sub G h' h.2.2⟩
  have hi : L.powerset ∩ R.powerset = {∅} := by
    ext I
    simp only [Finset.mem_inter,Finset.mem_powerset,Finset.mem_singleton]
    constructor
    · rintro ⟨h1,h2⟩
      exact Finset.eq_empty_iff_forall_notMem.mpr fun _ h' =>
        Finset.disjoint_left.mp h.1 (h1 h') (h2 h')
    rintro rfl; simp
  rw [part,← Finset.sum_filter,hf,Finset.prod_one_add,Finset.prod_one_add,eq_sub_iff_add_eq]
  have e := Finset.sum_union_inter (s₁ := L.powerset) (s₂ := R.powerset)
    (f := fun I => ∏ i ∈ I, z i)
  simpa only [hi,Finset.sum_singleton,Finset.prod_empty] using e

def completeK (a b : ℕ) := crossG (fun (_ : Fin a) (_ : Fin b) => True)

theorem complete_eq (a b : ℕ) (p : ℝ) :
    indPoly (completeK a b) univ p = (1+p)^a+(1+p)^b-1 := by
  have h := cross_bigraph (fun (_ : Fin a) (_ : Fin b) => True)
  have he : ∀ i ∈ leftCopy (Fin a) (Fin b), ∀ j ∈ rightCopy (Fin a) (Fin b),
      (completeK a b).Adj i j := by
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hj
    exact True.intro
  have hh := complete_part (completeK a b) h he (fun _ => p)
  rw [copy_union,prod_const,prod_const] at hh
  simpa only [indPoly,leftCopy,rightCopy,Finset.card_map,Finset.card_univ,Fintype.card_fin] using hh

def partLemma38 : Prop :=
  ∀ a b : ℕ, (indep (completeK a b) univ:ℝ) = (2:ℝ)^a+2^b-1 ∧
    ∀ p : ℝ, indPoly (completeK a b) univ p = (1+p)^a+(1+p)^b-1

theorem prove_partLemma38 : partLemma38 := by
  intro a b
  have h := complete_eq a b 1
  rw [part_one,show (1:ℝ)+1=2 by norm_num] at h
  exact ⟨h,complete_eq _ _⟩

noncomputable def upperCount (S : Finset V) :=
  onEdges G S (fun i j => (indep (completeK (deg G S i) (deg G S j)) univ:ℝ)^
    (1/((deg G S i:ℝ)*deg G S j)))

noncomputable def upperFormula (S : Finset V) (p : ℝ) :=
  onEdges G S (fun i j => ((1+p)^deg G S i+(1+p)^deg G S j-1)^
    (1/((deg G S i:ℝ)*deg G S j)))

omit [DecidableEq V] in
theorem upperFormula_eq (S : Finset V) (p : ℝ) : upperFormula G S p = onEdges G S (pairVal G S p) := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [pairVal,edgeVal,mix,Real.rpow_natCast,Real.rpow_natCast]

omit [DecidableEq V] in
theorem upperCount_eq (S : Finset V) : upperCount G S = upperFormula G S 1 := by
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  dsimp only
  rw [(prove_partLemma38 _ _).1,show (1:ℝ)+1=2 by norm_num]

noncomputable def isoNum (S : Finset V) := (S.filter fun i => deg G S i = 0).card

noncomputable def jCount (S : Finset V) := (2:ℝ)^isoNum G S * upperCount G S

omit [DecidableEq V] [Fintype V] in
theorem isos_exp (S : Finset V) (p : ℝ) : isos G S S p = (1+p)^isoNum G S := by
  rw [isos,isoNum,← Finset.prod_const,Finset.prod_filter]
  rfl

omit [DecidableEq V] in
theorem ub_one (S : Finset V) : ub G S 1 = jCount G S := by
  rw [jCount,ub,isos_exp,upperCount_eq,upperFormula_eq,show (1:ℝ)+1=2 by norm_num]

theorem ub_recur_left {S : Finset V} (he : L ∪ R = S) (h : bigraph G L R)
    (hl : l ∈ L) (hm : maximumAt G S l) (hd : 0 < deg G S l) (hp : 0 < p) :
    ub G (S.erase l) p+p*ub G (restV G S l) p ≤ ub G S p := by
  subst S
  have h1 := bi_sub G h (Finset.erase_subset l L) (Finset.Subset.refl R)
  have h2 := bi_sub G h (Finset.erase_subset l L) (show outsideR G R l ⊆ R from Finset.sdiff_subset)
  rw [bi_erase G h hl,bi_rest G h hl,ub_side G hp h,ub_side G hp h1,ub_side G hp h2]
  exact (root_bound_iff V G L R l p p hp hp (top_left G h hl hm hd)).1

theorem ub_recur {S : Finset V} (he : L ∪ R = S) (h : bigraph G L R)
    (hm : maximumAt G S l) (hp : 0 < p) :
    ub G (S.erase l) p+p*ub G (restV G S l) p ≤ ub G S p := by
  by_cases hd : 0 < deg G S l
  · have hh := hm.1
    rw [← he] at hh
    rcases Finset.mem_union.mp hh with hh|hh
    · exact ub_recur_left G he h hh hm hd hp
    exact ub_recur_left G ((Finset.union_comm _ _).trans he) (bi_swap G h) hh hm hd hp
  have hs : stableIn G S := fun i hi j hj hij => hd ((deg_pos G hj hij).trans_le (hm.2 i hi))
  have ha (T : Finset V) (hT : T ⊆ S) : indPoly G T p = ub G T p := by
    have ht := stable_sub G hT hs
    have hb : bigraph G T ∅ := ⟨by simp,ht,by simp [stableIn]⟩
    exact (bipartite_bound G (Finset.union_empty _) hb hp).2.mpr
      (fun a a' b b' _ _ _ _ ab => False.elim (ht a a' b b' ab))
  rw [← ha _ (Finset.erase_subset _ _),← ha (restV G S l) Finset.sdiff_subset,
    ← ha _ (Finset.Subset.refl S),(prove_partLemma9 V G S l hm.1).2 p]

def graphStep45 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (w : V), (∃ L R, L ∪ R = S ∧ bigraph G L R) → maximumAt G S w →
    jCount G (S.erase w)+jCount G (restV G S w) ≤ jCount G S

theorem prove_graphStep45 : graphStep45 := by
  rintro V _ _ G S w ⟨L,R,he,h⟩ hm
  simpa only [ub_one,one_mul] using ub_recur G he h hm one_pos

noncomputable def shellG (w : V) (k : ℕ) := univ.filter (fun i => G.dist w i = k)

omit [DecidableEq V] in
theorem shell_mem {w i : V} {k : ℕ} : i ∈ shellG G w k ↔ G.dist w i = k := by
  simp [shellG]

omit [DecidableEq V] [Fintype V] in
theorem walk_faces (h : bigraph G L R) {i j : V} (f : G.Walk i j)
    (hs : ∀ u, u ∈ L ∨ u ∈ R) :
    (i ∈ L → (f.length % 2 = 0 ∧ j ∈ L ∨ f.length % 2 = 1 ∧ j ∈ R)) ∧
    (i ∈ R → (f.length % 2 = 0 ∧ j ∈ R ∨ f.length % 2 = 1 ∧ j ∈ L)) := by
  induction f with
  | nil => simp
  | @cons a b c hab f ih =>
    rw [SimpleGraph.Walk.length_cons]
    constructor
    · intro ha
      rcases ih.2 ((hs b).resolve_left (fun hb => h.2.1 a ha b hb hab)) with ⟨he,hc⟩|⟨he,hc⟩
      · exact .inr ⟨by omega,hc⟩
      · exact .inl ⟨by omega,hc⟩
    intro ha
    rcases ih.1 ((hs b).resolve_right (fun hb => h.2.2 a ha b hb hab)) with ⟨he,hc⟩|⟨he,hc⟩
    · exact .inr ⟨by omega,hc⟩
    · exact .inl ⟨by omega,hc⟩

theorem distance_face (h : bigraph G L R) (hu : L ∪ R = univ) (hc : G.Connected)
    {w : V} (hw : w ∈ L) (i : V) :
    G.dist w i % 2 = 0 ∧ i ∈ L ∨ G.dist w i % 2 = 1 ∧ i ∈ R := by
  obtain ⟨f,hf⟩ := hc.exists_walk_length_eq_dist w i
  rw [← hf]
  exact (walk_faces G h f (fun u => Finset.mem_union.mp (hu.symm ▸ mem_univ u))).1 hw

theorem distance_step (h : bigraph G L R) (hu : L ∪ R = univ) (hc : G.Connected)
    {w : V} (hw : w ∈ L) {a b : V} (he : G.Adj a b) :
    G.dist w a + 1 = G.dist w b ∨ G.dist w b + 1 = G.dist w a := by
  have h1 := hc.dist_triangle (u := w) (v := a) (w := b)
  have h2 := hc.dist_triangle (u := w) (v := b) (w := a)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr he] at h1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr he.symm] at h2
  rcases distance_face G h hu hc hw a with ⟨ha,ha'⟩|⟨ha,ha'⟩ <;>
    rcases distance_face G h hu hc hw b with ⟨hb,hb'⟩|⟨hb,hb'⟩
  · exact (h.2.1 a ha' b hb' he).elim
  · omega
  · omega
  exact (h.2.2 a ha' b hb' he).elim

def pathSide (n r : ℕ) := (univ : Finset (Fin n)).filter (fun i => i.val % 2 = r)

theorem path_split (n : ℕ) :
    bigraph (SimpleGraph.pathGraph n) (pathSide n 1) (pathSide n 0) ∧
    pathSide n 1 ∪ pathSide n 0 = univ := by
  have hs (k : ℕ) : stableIn (SimpleGraph.pathGraph n) (pathSide n k) := by
    intro a ha b hb he
    simp only [pathSide,Finset.mem_filter] at ha hb
    rw [SimpleGraph.pathGraph_adj] at he
    omega
  refine ⟨⟨Finset.disjoint_left.mpr ?_,hs 1,hs 0⟩,?_⟩
  · intro i ha hb
    simp only [pathSide,Finset.mem_filter] at ha hb
    omega
  ext i
  simp only [pathSide,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
  omega

theorem path_nb {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    nb (SimpleGraph.pathGraph n) S i =
      S.filter fun j => i.val+1=j.val ∨ j.val+1=i.val := by
  ext j
  simp only [nb_mem,SimpleGraph.pathGraph_adj,Finset.mem_filter]

theorem path_walk {n : ℕ} {i j : Fin n} (f : (SimpleGraph.pathGraph n).Walk i j) :
    j.val ≤ i.val + f.length := by
  induction f with
  | nil => simp
  | cons h _ ih =>
    rw [SimpleGraph.pathGraph_adj] at h
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem path_radius {n : ℕ} (hn : 5 ≤ n) (w : Fin n) (hw : w.val = 1) (i : Fin n) :
    (SimpleGraph.pathGraph n).dist w i ≤ 3 ↔ i.val < 5 := by
  have hc := SimpleGraph.connected_pathGraph.mpr (show n ≠ 0 by omega)
  constructor
  · intro he
    obtain ⟨f,hf⟩ := hc.exists_walk_length_eq_dist w i
    have := path_walk f
    omega
  intro hi
  let x : Fin n := ⟨2,by omega⟩
  let y : Fin n := ⟨3,by omega⟩
  have hx : (SimpleGraph.pathGraph n).dist w x = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [x,hw])))
  have hy : (SimpleGraph.pathGraph n).dist x y = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  by_cases he : i.val = 1
  · rw [show i=w from Fin.ext (he.trans hw.symm),SimpleGraph.dist_self]
    decide
  by_cases hj : i.val ≤ 2
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (show (SimpleGraph.pathGraph n).Adj w i by
      rw [SimpleGraph.pathGraph_adj];omega)]
    decide
  have hb := hc.dist_triangle (u := w) (v := x) (w := y)
  by_cases hk : i.val = 3
  · rw [show i=y from Fin.ext hk]
    omega
  have he' : (SimpleGraph.pathGraph n).dist y i = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl (by
      change 3+1=i.val
      omega)))
  have := hc.dist_triangle (u := w) (v := y) (w := i)
  omega

noncomputable def reducedBoth (w : V) := (jCount G (univ.erase w) + jCount G (restV G univ w)) / jCount G univ

theorem reducedBoth_eq (h : bigraph G L R) (hu : L ∪ R = univ) {w : V} (hw : w ∈ L)
    (hd : 0 < deg G R w) :
    reducedBoth G w = (firstDrop G L R 1 1 w + secondDrop G L R 1 1 w) / orig G L R 1 1 w := by
  have h1 := bi_sub G h (Finset.erase_subset w L) (Finset.Subset.refl R)
  have h2 := bi_sub G h (Finset.erase_subset w L) (show outsideR G R w ⊆ R from Finset.sdiff_subset)
  have hu' : 0 < untouched G L R 1 1 w := blockG_pos G L R one_pos one_pos _ _
  rw [reducedBoth,← ub_one,← ub_one,← ub_one,← hu,bi_erase G h hw,bi_rest G h hw,
    ub_side G one_pos h1,ub_side G one_pos h2,ub_side G one_pos h,bound_after,
    bound_rest G L R one_pos one_pos w,bound_factor G hw hd,← mul_add,
    mul_div_mul_left _ _ hu'.ne']

theorem path5_reduced :
    maximumAt (SimpleGraph.pathGraph 5) univ 1 ∧
    reducedBoth (SimpleGraph.pathGraph 5) 1 =
      (2 * edgeVal 1 1 1 2 + edgeVal 1 1 1 1 / edgeVal 1 1 2 1) /
      (edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2)) := by
  let L := pathSide 5 1
  let R := pathSide 5 0
  let P := SimpleGraph.pathGraph 5
  have h (S : Finset (Fin 5)) (i : Fin 5) : nb P S i = S.filter (fun j =>
      i.val+1=j.val ∨ j.val+1=i.val) := path_nb S i
  have hn : nb P R 1 = {0,2} := by rw [h];decide
  have hd : deg P R 1 = 2 := by rw [deg,h];decide
  have ht : outsideR P R 1 = {4} := by rw [outsideR,hn];decide
  have hl : L.erase 1 = {3} := by decide
  have hh : nb P {4} 3 = {4} := by rw [h];decide
  have hx : deg P {4} 3 = 1 := by rw [deg,h];decide
  have h3 : deg P R 3 = 2 := by rw [deg,h];decide
  have h4 : deg P L 4 = 1 := by rw [deg,h];decide
  have h0 : shadows P L 1 0 = ∅ := by rw [shadows,h];decide
  have h2 : shadows P L 1 2 = {3} := by rw [shadows,h];decide
  have hc : cutRatio P L R 1 1 1 3 = edgeVal 1 1 1 1 / edgeVal 1 1 2 1 := by
    simp only [cutRatio,ht,rowG,hx,h3,hh,h4,Finset.prod_singleton,bonus]
    norm_num
  change maximumAt P _ _ ∧ reducedBoth P 1 = _
  constructor
  · refine ⟨mem_univ _,fun i _ => ?_⟩
    rw [deg,deg,h,h]
    fin_cases i <;> decide
  rw [reducedBoth_eq P (L := L) (R := R) (path_split 5).1 (path_split 5).2
    (show (1:Fin 5) ∈ L by decide) (by rw [hd];decide)]
  have hor : orig P L R 1 1 1 =
      edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2) := by
    rw [orig,hn,Finset.prod_pair (by decide : (0:Fin 5) ≠ 2),h0,h2,hd]
    simp only [preRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num
  have hfo : firstDrop P L R 1 1 1 = 2 * edgeVal 1 1 1 2 := by
    rw [firstDrop,hn,Finset.prod_pair (by decide : (0:Fin 5) ≠ 2),h0,h2]
    simp only [postRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num [bonus]
  rw [hor,hfo,secondDrop,hl,Finset.prod_singleton,hc]

theorem path6_reduced :
    maximumAt (SimpleGraph.pathGraph 6) univ 1 ∧
    reducedBoth (SimpleGraph.pathGraph 6) 1 =
      (2 * edgeVal 1 1 1 2 + edgeVal 1 1 1 2 / edgeVal 1 1 2 2) /
      (edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2)) := by
  let L := pathSide 6 1
  let R := pathSide 6 0
  let P := SimpleGraph.pathGraph 6
  have h (S : Finset (Fin 6)) (i : Fin 6) : nb P S i = S.filter (fun j =>
      i.val+1=j.val ∨ j.val+1=i.val) := path_nb S i
  have hn : nb P R 1 = {0,2} := by rw [h];decide
  have hd : deg P R 1 = 2 := by rw [deg,h];decide
  have ht : outsideR P R 1 = {4} := by rw [outsideR,hn];decide
  have hl : L.erase 1 = {3,5} := by decide
  have hh : nb P {4} 3 = {4} := by rw [h];decide
  have hx : deg P {4} 3 = 1 := by rw [deg,h];decide
  have h3 : deg P R 3 = 2 := by rw [deg,h];decide
  have h4 : deg P L 4 = 2 := by rw [deg,h];decide
  have h0 : shadows P L 1 0 = ∅ := by rw [shadows,h];decide
  have h2 : shadows P L 1 2 = {3} := by rw [shadows,h];decide
  have hc : cutRatio P L R 1 1 1 3 = edgeVal 1 1 1 2 / edgeVal 1 1 2 2 := by
    simp only [cutRatio,ht,rowG,hx,h3,hh,h4,Finset.prod_singleton,bonus]
    norm_num
  have h5 : cutRatio P L R 1 1 1 5 = 1 := by
    have hb : deg P {4} 5 = deg P R 5 := by rw [deg,deg,h,h];decide
    simp only [cutRatio,ht,rowG,hb]
    exact div_self (rowG_pos P _ _ one_pos one_pos _ _).ne'
  change maximumAt P _ _ ∧ reducedBoth P 1 = _
  constructor
  · refine ⟨mem_univ _,fun i _ => ?_⟩
    rw [deg,deg,h,h]
    fin_cases i <;> decide
  rw [reducedBoth_eq P (L := L) (R := R) (path_split 6).1 (path_split 6).2
    (show (1:Fin 6) ∈ L by decide) (by rw [hd];decide)]
  have hor : orig P L R 1 1 1 =
      edgeVal 1 1 1 2 * (edgeVal 1 1 2 2 * edgeVal 1 1 2 2) := by
    rw [orig,hn,Finset.prod_pair (by decide : (0:Fin 6) ≠ 2),h0,h2,hd]
    simp only [preRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num
  have hfo : firstDrop P L R 1 1 1 = 2 * edgeVal 1 1 1 2 := by
    rw [firstDrop,hn,Finset.prod_pair (by decide : (0:Fin 6) ≠ 2),h0,h2]
    simp only [postRow,Finset.prod_empty,Finset.prod_singleton,Finset.card_empty,Finset.card_singleton,h3]
    norm_num [bonus]
  rw [hor,hfo,secondDrop,hl,Finset.prod_pair (by decide : (3:Fin 6) ≠ 5),hc,h5,mul_one]

def ballAgree {U : Type} (H : SimpleGraph U) (w : V) (x : U) (f : V → U) : Prop :=
  f w = x ∧ Set.BijOn f {a | G.dist w a ≤ 3} {a | H.dist x a ≤ 3} ∧
  ∀ i j, G.dist w i ≤ 3 → G.dist w j ≤ 3 → (G.Adj i j ↔ H.Adj (f i) (f j))

noncomputable def distantFactor (w : V) : ℝ :=
  ∏ u : V, ∏ v ∈ (nb G univ u).filter
    (fun v => 3 ≤ G.dist w u ∧ G.dist w u + 1 = G.dist w v),
      edgeVal 1 1 (deg G univ u) (deg G univ v)

omit [DecidableEq V] in
theorem distant_pos (w : V) : 0 < distantFactor G w := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  exact fun j _ => edgeVal_pos zero_le_one zero_le_one (by positivity) (by positivity)

noncomputable def shortTerms (w : V) : ℝ × ℝ :=
  ((jCount G (univ.erase w)+jCount G (restV G univ w)) / distantFactor G w,
    jCount G univ / distantFactor G w)

theorem short_ratio (w : V) : (shortTerms G w).1 / (shortTerms G w).2 = reducedBoth G w := by
  simp only [shortTerms,reducedBoth]
  rw [div_div_div_cancel_right₀ (distant_pos G w).ne']

noncomputable def nearProduct (w : V) (S : Finset V) :=
  onEdges G S fun i j => if G.dist w i ≤ 3 ∧ G.dist w j ≤ 3
    then pairVal G S 1 i j else 1

noncomputable def tailWeight (w i j : V) :=
  if G.dist w i ≤ 3 ∧ G.dist w j ≤ 3 then (1:ℝ) else pairVal G univ 1 i j

noncomputable def tailProduct (w : V) := onEdges G univ (tailWeight G w)

omit [DecidableEq V] in
theorem tailProduct_pos (w : V) : 0 < tailProduct G w := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  unfold tailWeight
  split
  · exact one_pos
  exact edgeVal_pos zero_le_one zero_le_one (by positivity) (by positivity)

omit [DecidableEq V] [Fintype V] in
theorem adj_layers {w i j : V} (hc : G.Connected) (h : G.Adj i j) :
    G.dist w i ≤ G.dist w j + 1 ∧ G.dist w j ≤ G.dist w i + 1 := by
  have a := hc.dist_triangle (u:=w) (v:=j) (w:=i)
  have b := hc.dist_triangle (u:=w) (v:=i) (w:=j)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.symm] at a
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at b
  exact ⟨a,b⟩

omit [DecidableEq V] in
theorem tail_restrict {w : V} {S : Finset V} (hc : G.Connected)
    (hk : ∀ a, 2 ≤ G.dist w a → a ∈ S) :
    onEdges G S (tailWeight G w) = tailProduct G w := by
  unfold tailProduct onEdges
  calc
    _ = ∏ i ∈ S, ∏ j ∈ (nb G univ i).filter (earlier i), tailWeight G w i j := by
      refine prod_congr rfl fun i _ => Finset.prod_subset ?_ ?_
      · exact Finset.filter_subset_filter _ (nb_mono G (subset_univ S) i)
      intro j hj hj'
      obtain ⟨hj,ht⟩ := mem_filter.mp hj
      have e := ((nb_mem G).mp hj).2
      have hj0 : G.dist w j < 2 := lt_of_not_ge fun h =>
        hj' (mem_filter.mpr ⟨(nb_mem G).mpr ⟨hk j h,e⟩,ht⟩)
      have a := adj_layers G (w:=w) hc e
      exact ite_eq_left (by omega)
    _ = _ := by
      refine Finset.prod_subset (subset_univ S) ?_
      intro i _ hi
      apply prod_eq_one
      intro j hj
      have e := ((nb_mem G).mp (mem_filter.mp hj).1).2
      have hi0 : G.dist w i < 2 := lt_of_not_ge fun h => hi (hk i h)
      have a := adj_layers G (w:=w) hc e
      exact ite_eq_left (by omega)

omit [DecidableEq V] in
theorem truncate_edges {w : V} {S : Finset V} (hc : G.Connected)
    (hk : ∀ a, 2 ≤ G.dist w a → a ∈ S) :
    upperCount G S = nearProduct G w S * tailProduct G w := by
  have hd (i : V) (hi : 3 ≤ G.dist w i) : deg G S i = deg G univ i := by
    have hn : nb G S i = nb G univ i := by
      ext j
      simp only [nb_mem,Finset.mem_univ,true_and]
      exact ⟨And.right,fun e => ⟨hk j (by have := adj_layers G (w:=w) hc e; omega),e⟩⟩
    rw [deg,deg,hn]
  rw [upperCount_eq,upperFormula_eq,← tail_restrict G hc hk]
  unfold nearProduct onEdges
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have e := ((nb_mem G).mp (mem_filter.mp hj).1).2
  have a := adj_layers G (w:=w) hc e
  dsimp only [tailWeight]
  by_cases hb : G.dist w i ≤ 3 ∧ G.dist w j ≤ 3
  · rw [ite_eq_left hb,ite_eq_left hb,mul_one]
  rw [ite_eq_right hb,ite_eq_right hb,one_mul]
  unfold pairVal
  rw [hd i (by omega),hd j (by omega)]

noncomputable def droppedIsolates (w : V) (k : ℕ) :=
  (shellG G w (k+1)).filter fun i => nb G univ i ⊆ shellG G w k

theorem iso_after_layers {w : V} {k : ℕ} {S : Finset V} (hc : G.Connected)
    (hn : noIso G univ) (hs : ∀ i, i ∈ S ↔ k+1 ≤ G.dist w i) :
    isoNum G S = (droppedIsolates G w k).card := by
  apply congrArg Finset.card
  ext i
  simp only [droppedIsolates,Finset.mem_filter,hs,shell_mem,deg,card_eq_zero]
  constructor
  · rintro ⟨hi,he⟩
    have hn' (j : V) (e : G.Adj i j) : G.dist w j ≤ k := by
      by_contra! h
      have hm := (nb_mem G).mpr ⟨(hs j).mpr h,e⟩
      simp [he] at hm
    have hx : 0 < (nb G univ i).card := hn i (mem_univ i)
    obtain ⟨j,hj⟩ := card_pos.mp hx
    have e := ((nb_mem G).mp hj).2
    refine ⟨by have := hn' j e; have := adj_layers G (w:=w) hc e; omega,?_⟩
    intro a ha
    have e' := ((nb_mem G).mp ha).2
    rw [shell_mem]
    have := hn' a e'
    have := adj_layers G (w:=w) hc e'
    omega
  rintro ⟨hi,hsub⟩
  refine ⟨hi.ge,Finset.eq_empty_of_forall_notMem ?_⟩
  intro a ha
  obtain ⟨ha,e⟩ := (nb_mem G).mp ha
  have hl := (shell_mem G).mp (hsub ((nb_mem G).mpr ⟨mem_univ a,e⟩))
  have := (hs a).mp ha
  omega

theorem residual_membership (w : V) (hc : G.Connected) :
    (∀ i, i ∈ (univ.erase w) ↔ 0+1 ≤ G.dist w i) ∧
    ∀ i, i ∈ restV G univ w ↔ 1+1 ≤ G.dist w i := by
  have he (i : V) : G.dist w i = 0 ↔ i = w := hc.dist_eq_zero_iff.trans eq_comm
  constructor
  · intro i
    simp only [Finset.mem_erase,Finset.mem_univ,and_true,ne_eq,← he]
    omega
  intro i
  simp only [rest_mem,Finset.mem_univ,true_and,ne_eq,← he,← SimpleGraph.dist_eq_one_iff_adj]
  omega

noncomputable def truncatedJ (w : V) (S : Finset V) :=
  (2:ℝ)^isoNum G S * nearProduct G w S

omit [DecidableEq V] in
theorem truncatedJ_eq {w : V} {S : Finset V} (hc : G.Connected)
    (hk : ∀ a, 2 ≤ G.dist w a → a ∈ S) :
    jCount G S = truncatedJ G w S * tailProduct G w := by
  rw [jCount,truncate_edges G hc hk,truncatedJ,mul_assoc]

theorem cancel_layers (w : V) (hc : G.Connected) :
    0 < tailProduct G w ∧
    jCount G (univ.erase w) = truncatedJ G w (univ.erase w)*tailProduct G w ∧
    jCount G (restV G univ w) = truncatedJ G w (restV G univ w)*tailProduct G w ∧
    jCount G univ = truncatedJ G w univ*tailProduct G w ∧
    (jCount G (univ.erase w)+jCount G (restV G univ w) ≤ jCount G univ ↔
      truncatedJ G w (univ.erase w)+truncatedJ G w (restV G univ w) ≤ truncatedJ G w univ) := by
  obtain ⟨hA,hB⟩ := residual_membership G w hc
  have x := truncatedJ_eq G (w:=w) (S:=univ.erase w) hc (fun i hi => (hA i).mpr (by omega))
  have y := truncatedJ_eq G (w:=w) (S:=restV G univ w) hc (fun i hi => (hB i).mpr hi)
  have z := truncatedJ_eq G (w:=w) (S:=univ) hc (fun i _ => mem_univ i)
  refine ⟨tailProduct_pos G w,x,y,z,?_⟩
  rw [x,y,z,← add_mul,mul_le_mul_iff_left₀ (tailProduct_pos G w)]

def partLemma52 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L R : Finset V) (w : V),
    G.Connected → bigraph G L R → L ∪ R = univ → w ∈ L → maximumAt G univ w →
    let S₁ := (univ.erase w)
    let S₂ := restV G univ w
    let I₁ := droppedIsolates G w 0
    let I₂ := droppedIsolates G w 1
    0 < tailProduct G w ∧
    jCount G S₁ = truncatedJ G w S₁ * tailProduct G w ∧
    jCount G S₂ = truncatedJ G w S₂ * tailProduct G w ∧
    jCount G univ = truncatedJ G w univ * tailProduct G w ∧
    (jCount G S₁ + jCount G S₂ ≤ jCount G univ ↔
      truncatedJ G w S₁ + truncatedJ G w S₂ ≤ truncatedJ G w univ) ∧
    truncatedJ G w S₁ + truncatedJ G w S₂ ≤ truncatedJ G w univ ∧
    (noIso G univ →
      (2:ℝ)^I₁.card * nearProduct G w S₁ + 2^I₂.card * nearProduct G w S₂ ≤ nearProduct G w univ)

theorem prove_partLemma52 : partLemma52 := by
  intro V _ _ G L R w hc hb hu _ hm
  obtain ⟨hp,ha,hb',he,hiff⟩ := cancel_layers G w hc
  have hx := hiff.mp (prove_graphStep45 V G univ w ⟨L,R,hu,hb⟩ hm)
  refine ⟨hp,ha,hb',he,hiff,hx,?_⟩
  intro hn
  obtain ⟨h1,h2⟩ := residual_membership G w hc
  have hn0 : isoNum G univ = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    exact (hn i (mem_filter.mp hi).1).ne' (mem_filter.mp hi).2
  unfold truncatedJ at hx
  rwa [iso_after_layers G hc hn h1,iso_after_layers G hc hn h2,hn0,pow_zero,one_mul] at hx

theorem farProduct_eq {L R : Finset V} {w : V} (hc : G.Connected)
    (hb : bigraph G L R) (hu : L ∪ R = univ) (hw : w ∈ L) :
    tailProduct G w = distantFactor G w := by
  let z (i j : V) := if 3 ≤ G.dist w i ∧ G.dist w i + 1 = G.dist w j
    then edgeVal 1 1 (deg G univ i) (deg G univ j) else 1
  have sym (i j : V) : tailWeight G w i j = tailWeight G w j i := by
    simp only [tailWeight,pairVal,and_comm (a:=G.dist w j ≤ 3) (b:=G.dist w i ≤ 3)]
    exact congrArg (fun t : ℝ => if G.dist w i ≤ 3 ∧ G.dist w j ≤ 3 then 1 else t)
      (edge_symm 1 1 _ _)
  have hz (i j : V) (e : G.Adj i j) : tailWeight G w i j = z i j * z j i := by
    have ht := distance_step G hb hu hc hw e
    dsimp only [tailWeight,pairVal,z]
    split_ifs <;> first | omega | simp only [mul_one,one_mul]
    exact edge_symm _ _ _ _
  have he : distantFactor G w = ∏ i : V, ∏ j ∈ nb G univ i, z i j := by
    simp only [distantFactor,Finset.prod_filter,z]
  apply (sq_eq_sq₀ (tailProduct_pos G w).le (distant_pos G w).le).mp
  calc
    (tailProduct G w)^2 = ∏ i : V, ∏ j ∈ nb G univ i, tailWeight G w i j :=
      onEdges_sq G univ _ sym
    _ = ∏ i : V, ∏ j ∈ nb G univ i, z i j * z j i :=
      prod_congr rfl fun i _ => prod_congr rfl fun j hj => hz i j ((nb_mem G).mp hj).2
    _ = _ := by
      simp only [Finset.prod_mul_distrib]
      rw [swap_nb G univ univ z,← he,sq]

theorem shortTerms_exact {L R : Finset V} {w : V} (hc : G.Connected)
    (hb : bigraph G L R) (hu : L ∪ R = univ) (hw : w ∈ L) :
    shortTerms G w =
      (truncatedJ G w (univ.erase w)+truncatedJ G w (restV G univ w),truncatedJ G w univ) := by
  obtain ⟨hp,a,b,c,_⟩ := cancel_layers G w hc
  rw [shortTerms,← farProduct_eq G hc hb hu hw,a,b,c,← add_mul,
    mul_div_cancel_right₀ _ hp.ne',mul_div_cancel_right₀ _ hp.ne']

-- A root preserving isomorphism of the induced radius-three balls.
-- Distance preservation in the ball is proved, not part of the input.
omit [DecidableEq V] [Fintype V] in
lemma two_neighbors {i j : V} (hc : G.Connected) :
    G.dist i j = 2 ↔ i ≠ j ∧ ¬ G.Adj i j ∧ ∃ k, G.Adj i k ∧ G.Adj j k := by
  have h : G.dist i j = 2 ↔ G.edist i j = 2 := by
    rw [← (hc i j).coe_dist_eq_edist]
    norm_cast
  rw [h,SimpleGraph.edist_eq_two_iff]
  rfl

omit [DecidableEq V] [Fintype V] in
lemma ball_depth {H : SimpleGraph W} {w i : V} {x : W} {f : V → W}
    (hc : G.Connected) (hd : H.Connected) (h : ballAgree G H w x f) (hi : G.dist w i ≤ 3) :
    G.dist w i = H.dist x (f i) := by
  obtain ⟨rfl,hf,ha⟩ := h
  have hw : G.dist w w ≤ 3 := by simp
  have hx : H.dist (f w) (f i) ≤ 3 := hf.mapsTo hi
  have he : w = i ↔ f w = f i := ⟨congrArg f,fun eq => hf.injOn hw hi eq⟩
  have h0 : G.dist w i = 0 ↔ H.dist (f w) (f i) = 0 := by
    rw [hc.dist_eq_zero_iff,hd.dist_eq_zero_iff,he]
  have h1 : G.dist w i = 1 ↔ H.dist (f w) (f i) = 1 := by
    rw [SimpleGraph.dist_eq_one_iff_adj,SimpleGraph.dist_eq_one_iff_adj,ha w i hw hi]
  have h2 : G.dist w i = 2 ↔ H.dist (f w) (f i) = 2 := by
    rw [two_neighbors G hc,two_neighbors H hd,ne_eq,ne_eq,he,ha w i hw hi]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨k,hk,hik⟩
      have hr : G.dist w k ≤ 3 := (SimpleGraph.dist_eq_one_iff_adj.mpr hk).trans_le (by decide)
      exact ⟨f k,(ha w k hw hr).mp hk,(ha i k hi hr).mp hik⟩
    rintro ⟨k,hk,hik⟩
    have hr : H.dist (f w) k ≤ 3 := (SimpleGraph.dist_eq_one_iff_adj.mpr hk).trans_le (by decide)
    obtain ⟨j,hj,rfl⟩ := hf.surjOn hr
    exact ⟨j,(ha w j hw hj).mpr hk,(ha i j hi hj).mpr hik⟩
  omega

omit [DecidableEq V] [Fintype V] in
lemma indexed_product {S : Finset V} {T : Finset W} {f : V → W}
    {p : V → ℝ} {q : W → ℝ} (hf : Set.BijOn f ↑S ↑T) (hm : ∀ v ∈ S, p v = q (f v)) :
    ∏ v ∈ S, p v = ∏ v ∈ T, q v :=
  Finset.prod_bij (fun v _ => f v) (fun _ hv => hf.mapsTo hv)
    (fun _ hv _ hu eq => hf.injOn hv hu eq)
    (fun _ hv => by obtain ⟨a,ha,hf'⟩ := hf.surjOn hv; exact ⟨a,ha,hf'⟩) hm

omit [DecidableEq V] [Fintype V] in
lemma filtered_bij {S : Finset V} {T : Finset W} {f : V → W}
    (hf : Set.BijOn f ↑S ↑T) (p : V → Prop) (q : W → Prop)
    [DecidablePred p] [DecidablePred q] (hm : ∀ i ∈ S, p i ↔ q (f i)) :
    Set.BijOn f ↑(S.filter p) ↑(T.filter q) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨his,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hf.mapsTo his,(hm i his).mp hp⟩
  · intro i hi j hj e
    exact hf.injOn (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 e
  intro k hk
  obtain ⟨hkt,hq⟩ := Finset.mem_filter.mp hk
  obtain ⟨i,hi,rfl⟩ := hf.surjOn hkt
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,(hm i hi).mpr hq⟩,rfl⟩

noncomputable def insideThree (w : V) (S : Finset V) :=
  S.filter fun i => G.dist w i ≤ 3

omit [DecidableEq V] [Fintype V] in
lemma restrict_ball {H : SimpleGraph W} {w : V} {x : W} {f : V → W} {S : Finset V} {T : Finset W}
    (h : ballAgree G H w x f) (hst : ∀ i, G.dist w i ≤ 3 → (i ∈ S ↔ f i ∈ T)) :
    Set.BijOn f ↑(insideThree G w S) ↑(insideThree H x T) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    obtain ⟨his,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(hst i hi').mp his,h.2.1.mapsTo hi'⟩
  · intro i hi j hj e
    exact h.2.1.injOn (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
  intro k hk
  obtain ⟨hkt,hk'⟩ := mem_filter.mp hk
  obtain ⟨i,hi,rfl⟩ := h.2.1.surjOn hk'
  exact ⟨i,mem_filter.mpr ⟨(hst i hi).mpr hkt,hi⟩,rfl⟩

omit [DecidableEq V] [Fintype V] in
lemma inner_neighborhood {w i : V} (hc : G.Connected) (hi : G.dist w i ≤ 2) (S : Finset V) :
    nb G S i = nb G (insideThree G w S) i := by
  ext j
  simp only [nb_mem,insideThree,mem_filter]
  exact ⟨fun ⟨hs,e⟩ => ⟨⟨hs,by have := adj_layers G (w:=w) hc e;omega⟩,e⟩,
    fun h => ⟨h.1.1,h.2⟩⟩

omit [DecidableEq V] [Fintype V] in
lemma inner_bij {H : SimpleGraph W} {w i : V} {x : W} {f : V → W} {S : Finset V} {T : Finset W}
    (hc : G.Connected) (hd : H.Connected) (h : ballAgree G H w x f)
    (hst : ∀ j, G.dist w j ≤ 3 → (j ∈ S ↔ f j ∈ T)) (hi : G.dist w i ≤ 2) :
    Set.BijOn f ↑(nb G S i) ↑(nb H T (f i)) := by
  have hi' : G.dist w i ≤ 3 := by omega
  have hk : H.dist x (f i) ≤ 2 := by rw [← ball_depth G hc hd h hi']; exact hi
  rw [inner_neighborhood G hc hi S,inner_neighborhood H hd hk T]
  exact filtered_bij (restrict_ball G h hst) (G.Adj i) (H.Adj (f i))
    (fun j hj => h.2.2 i j hi' (mem_filter.mp hj).2)

variable [DecidableEq W] [Fintype W]

omit [DecidableEq V] [DecidableEq W] in
lemma inner_degree {H : SimpleGraph W} {w i : V} {x : W} {f : V → W}
    (hc : G.Connected) (hd : H.Connected) (h : ballAgree G H w x f) (hi : G.dist w i ≤ 2) :
    deg G univ i = deg H univ (f i) :=
  (inner_bij G (S:=univ) (T:=univ) hc hd h (by simp) hi).finsetCard_eq

omit [DecidableEq V] in
lemma outer_degree {w i : V} {S : Finset V} (hc : G.Connected)
    (hs : ∀ a, 2 ≤ G.dist w a → a ∈ S) (hi : 3 ≤ G.dist w i) :
    deg G S i = deg G univ i := by
  refine congrArg Finset.card ?_
  ext j
  simp only [nb_mem,Finset.mem_univ,true_and]
  exact ⟨And.right,fun e => ⟨hs j (by have := adj_layers G (w:=w) hc e;omega),e⟩⟩

omit [DecidableEq V] [DecidableEq W] in
lemma degree_match {H : SimpleGraph W} {w i : V} {x : W} {f : V → W}
    {S : Finset V} {T : Finset W} (hc : G.Connected) (hd : H.Connected)
    (h : ballAgree G H w x f)
    (hs : ∀ a, 2 ≤ G.dist w a → a ∈ S) (ht : ∀ b, 2 ≤ H.dist x b → b ∈ T)
    (hst : ∀ j, G.dist w j ≤ 3 → (j ∈ S ↔ f j ∈ T))
    (h3 : ∀ a, G.dist w a = 3 → deg G univ a = deg H univ (f a))
    (hi : G.dist w i ≤ 3) :
    deg G S i = deg H T (f i) := by
  by_cases hi' : G.dist w i ≤ 2
  · exact (inner_bij G hc hd h hst hi').finsetCard_eq
  have hi3 : G.dist w i = 3 := by omega
  have hj3 := (ball_depth G hc hd h hi).symm.trans hi3
  rw [outer_degree G hc hs hi3.ge,outer_degree H hd ht hj3.ge,h3 i hi3]

omit [DecidableEq V] [Fintype V] in
lemma isolates_inside {w : V} {S : Finset V} (hc : G.Connected)
    (hs : ∀ a, 2 ≤ G.dist w a → a ∈ S) :
    (S.filter fun i => deg G S i = 0) =
      (insideThree G w S).filter fun i => deg G S i = 0 := by
  ext i
  simp only [insideThree,mem_filter]
  refine ⟨fun ⟨hi,he⟩ => ⟨⟨hi,?_⟩,he⟩,fun a => ⟨a.1.1,a.2⟩⟩
  by_contra! h
  have hne : w ≠ i := fun eq => by rw [eq,SimpleGraph.dist_self] at h;omega
  have : Nontrivial V := ⟨w,i,hne⟩
  obtain ⟨j,hj⟩ := hc.preconnected.exists_adj_of_nontrivial i
  have hm := hs j (by have := adj_layers G (w:=w) hc hj;omega)
  exact (deg_pos G hm hj).ne' he

omit [DecidableEq V] in
lemma near_positive (w : V) (S : Finset V) : 0 < nearProduct G w S := by
  unfold nearProduct onEdges
  refine Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => ?_))
  dsimp only
  split
  · exact edgeVal_pos zero_le_one zero_le_one (by positivity) (by positivity)
  exact one_pos

-- Squaring avoids choosing compatible linear orders for two vertex types.
-- The product now ranges over both orientations, and only internal edges.
omit [DecidableEq V] in
lemma near_squared (w : V) (S : Finset V) :
    nearProduct G w S ^ 2 =
      ∏ i ∈ insideThree G w S, ∏ j ∈ nb G (insideThree G w S) i, pairVal G S 1 i j := by
  let z (i j : V) : ℝ := if G.dist w i ≤ 3 ∧ G.dist w j ≤ 3 then pairVal G S 1 i j else 1
  have hz (i j : V) : z i j = z j i := by
    simp only [z,and_comm (a:=G.dist w j ≤ 3) (b:=G.dist w i ≤ 3)]
    exact congrArg (fun t : ℝ => if G.dist w i ≤ 3 ∧ G.dist w j ≤ 3 then t else 1)
      (edge_symm 1 1 _ _)
  calc
    _ = ∏ i ∈ S, ∏ j ∈ nb G S i, z i j := onEdges_sq G S _ hz
    _ = ∏ i ∈ insideThree G w S, ∏ j ∈ nb G S i, z i j := by
      symm
      refine prod_subset (Finset.filter_subset _ _) ?_
      intro i hi hn
      refine prod_eq_one fun j _ => ?_
      exact ite_eq_right fun h => hn (mem_filter.mpr ⟨hi,h.1⟩)
    _ = _ := by
      refine prod_congr rfl fun i hi => ?_
      have hj : nb G (insideThree G w S) i =
          (nb G S i).filter fun j => G.dist w j ≤ 3 := by
        ext j
        simp only [nb_mem,mem_filter,insideThree]
        tauto
      rw [hj,prod_filter]
      simp only [z,(mem_filter.mp hi).2,true_and]

omit [DecidableEq V] [DecidableEq W] in
lemma truncated_match {H : SimpleGraph W} {w : V} {x : W} {f : V → W}
    {S : Finset V} {T : Finset W} (hc : G.Connected) (hd : H.Connected)
    (h : ballAgree G H w x f)
    (hs : ∀ a, 2 ≤ G.dist w a → a ∈ S) (ht : ∀ b, 2 ≤ H.dist x b → b ∈ T)
    (hst : ∀ j, G.dist w j ≤ 3 → (j ∈ S ↔ f j ∈ T))
    (h3 : ∀ a, G.dist w a = 3 → deg G univ a = deg H univ (f a)) :
    truncatedJ G w S = truncatedJ H x T := by
  have hf := restrict_ball G h hst
  have deg_eq (i : V) (hi : i ∈ insideThree G w S) :=
    degree_match G hc hd h hs ht hst h3 (i:=i) (mem_filter.mp hi).2
  have hI : isoNum G S = isoNum H T := by
    rw [isoNum,isoNum,isolates_inside G hc hs,isolates_inside H hd ht]
    exact (filtered_bij hf (fun i => deg G S i = 0) (fun j => deg H T j = 0)
      fun i hi => by rw [deg_eq i hi]).finsetCard_eq
  rw [truncatedJ,truncatedJ,hI]
  refine congrArg (fun t : ℝ => (2:ℝ)^isoNum H T * t) ?_
  apply (sq_eq_sq₀ (near_positive G w S).le (near_positive H x T).le).mp
  rw [near_squared,near_squared]
  apply indexed_product hf
  intro i hi
  have hn : Set.BijOn f ↑(nb G (insideThree G w S) i) ↑(nb H (insideThree H x T) (f i)) :=
    filtered_bij hf (G.Adj i) (H.Adj (f i)) (fun j hj =>
      h.2.2 i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  apply indexed_product hn
  intro j hj
  rw [pairVal,pairVal,deg_eq i hi,deg_eq j (nb_sub G _ _ hj)]

noncomputable def cancelledPair (w : V) : ℝ × ℝ :=
  (truncatedJ G w (univ.erase w) + truncatedJ G w (restV G univ w),truncatedJ G w univ)

lemma pair_match {H : SimpleGraph W} {w : V} {x : W} {f : V → W}
    (hc : G.Connected) (hd : H.Connected) (h : ballAgree G H w x f)
    (h3 : ∀ a, G.dist w a = 3 → deg G univ a = deg H univ (f a)) :
    cancelledPair G w = cancelledPair H x := by
  obtain ⟨ha,hb⟩ := residual_membership G w hc
  obtain ⟨hc',hd'⟩ := residual_membership H x hd
  have h1 := truncated_match G hc hd h (S:=univ.erase w) (T:=univ.erase x)
    (fun i hi => (ha i).mpr (by omega)) (fun j hj => (hc' j).mpr (by omega))
    (fun i hi => by rw [ha,hc',ball_depth G hc hd h hi]) h3
  have h2 := truncated_match G hc hd h (S:=restV G univ w) (T:=restV H univ x)
    (fun i hi => (hb i).mpr hi) (fun j hj => (hd' j).mpr hj)
    (fun i hi => by rw [hb,hd',ball_depth G hc hd h hi]) h3
  have h0 := truncated_match G hc hd h (S:=univ) (T:=univ)
    (fun i _ => mem_univ i) (fun j _ => mem_univ j) (by simp) h3
  rw [cancelledPair,cancelledPair,h1,h2,h0]

-- The upper bound used to check (2) can be read on the undecorated ball.
-- These products use the root neighborhood and the degrees of the vertices
-- two steps away. Those degrees count all their neighbors inside the ball.
noncomputable def localBound (L R : Finset V) (w : V) : ℝ :=
  if deg G R w = 0 then 1 else
    (firstDrop G L R 1 1 w + across G L R 1 w) / orig G L R 1 1 w

noncomputable def ballBound (w : V) := localBound G univ univ w

omit [Fintype V] [Fintype W] in
lemma bound_corresponds {H : SimpleGraph W} {L R : Finset V} {P Q : Finset W}
    {w : V} {x : W} {f : V → W}
    (hnt : Set.BijOn f ↑(nb G R w) ↑(nb H Q x))
    (hrow : ∀ j ∈ nb G R w, Set.BijOn f ↑(shadows G L w j) ↑(shadows H P x (f j)))
    (hdeg : ∀ j ∈ nb G R w, ∀ i ∈ shadows G L w j, deg G R i = deg H Q (f i)) :
    localBound G L R w = localBound H P Q x := by
  have hd : deg G R w = deg H Q x := hnt.finsetCard_eq
  have he : orig G L R 1 1 w = orig H P Q 1 1 x := by
    apply indexed_product hnt
    intro j hj
    have hm := hrow j hj
    simp only [preRow,hd,hm.finsetCard_eq]
    refine congrArg (fun r : ℝ => _ * r) ?_
    exact indexed_product hm fun i hi => by rw [hdeg j hj i hi]
  have hl : firstDrop G L R 1 1 w = firstDrop H P Q 1 1 x := by
    apply indexed_product hnt
    intro j hj
    have hm := hrow j hj
    simp only [postRow,hm.finsetCard_eq]
    refine congrArg (fun r : ℝ => _ * r) ?_
    exact indexed_product hm fun i hi => by rw [hdeg j hj i hi]
  have hr : across G L R 1 w = across H P Q 1 x := by
    apply indexed_product hnt
    intro j hj
    exact indexed_product (hrow j hj) fun i hi => by rw [hdeg j hj i hi]
  rw [localBound,localBound,he,hl,hr,hd]

lemma ball_bound_eq {H : SimpleGraph W} {w : V} {x : W} {f : V → W}
    (hc : G.Connected) (hd : H.Connected) (h : ballAgree G H w x f) :
    ballBound G w = ballBound H x := by
  have hw : G.dist w w ≤ 2 := by simp
  have hf : Set.BijOn f ↑(nb G univ w) ↑(nb H univ x) := by
    have hb := inner_bij G (S:=univ) (T:=univ) hc hd h (by simp) hw
    rw [h.1] at hb
    exact hb
  apply bound_corresponds G hf
  · intro j hj
    have hj' := SimpleGraph.dist_eq_one_iff_adj.mpr ((nb_mem G).mp hj).2
    have hmem (i : V) (hi : G.dist w i ≤ 3) :
        i ∈ (univ.erase w) ↔ f i ∈ (univ.erase x) := by
      simp only [Finset.mem_erase,Finset.mem_univ,and_true,← h.1,ne_eq]
      exact not_congr ⟨congrArg f,fun eh => h.2.1.injOn hi (hw.trans (by decide)) eh⟩
    exact inner_bij G hc hd h hmem (by omega)
  intro j hj i hi
  have hj' := SimpleGraph.dist_eq_one_iff_adj.mpr ((nb_mem G).mp hj).2
  have hi' := adj_layers G (w:=w) hc ((shadows_mem G).mp hi).2.2
  exact inner_degree G hc hd h (by omega)

lemma ball_bound_parts {L R : Finset V} {w : V} (hb : bigraph G L R)
    (hu : L ∪ R = univ) (hw : w ∈ L) :
    ballBound G w = localBound G L R w := by
  have hL (i : V) (hi : i ∈ L) : nb G univ i = nb G R i := by
    rw [← hu,nb_left G hb hi]
  have hS (j : V) (hj : j ∈ nb G univ w) : shadows G univ w j = shadows G L w j := by
    rw [hL w hw] at hj
    have hjR := (nb_mem G |>.mp hj).1
    rw [shadows,shadows,nb_erase,nb_erase,← hu,nb_right G hb hjR]
  apply bound_corresponds G (H:=G) (f:=id)
  · rw [hL w hw]
    exact Set.bijOn_id _
  · intro j hj
    rw [hS j hj]
    exact Set.bijOn_id _
  intro j hj i hi
  rw [hS j hj] at hi
  exact congrArg Finset.card (hL i ((shadows_mem G).mp hi).2.1)

omit [DecidableEq V] in
lemma j_positive (S : Finset V) : 0 < jCount G S := by
  rw [← ub_one]
  exact ub_pos G S zero_le_one

lemma ratio_bound {L R : Finset V} {w : V} (hb : bigraph G L R)
    (hu : L ∪ R = univ) (hw : w ∈ L) (hm : maximumAt G univ w) :
    reducedBoth G w ≤ ballBound G w ∧ ballBound G w ≤ 1 := by
  rw [ball_bound_parts G hb hu hw]
  by_cases hD : deg G univ w = 0
  · have hz : deg G R w = 0 := by
      rw [← hu] at hD
      rw [deg,← nb_left G hb hw]
      exact hD
    rw [localBound,ite_eq_left hz,reducedBoth,div_le_one (j_positive G univ)]
    exact ⟨prove_graphStep45 V G univ w ⟨L,R,hu,hb⟩ hm,le_rfl⟩
  have hl : topLeft G L R w := top_left G hb hw (by rwa [hu]) (by rw [hu];omega)
  have hd := hl.2.1
  have hpos : 0 < orig G L R 1 1 w := by
    have hb' := blockG_pos G L R one_pos one_pos L R
    change 0 < bound G L R 1 1 at hb'
    rw [bound_factor G hw hd] at hb'
    exact pos_of_mul_pos_right hb' (blockG_pos G L R one_pos one_pos _ _).le
  obtain ⟨ha,hb',_⟩ := cut_chain G one_pos one_pos hl
  obtain ⟨hc,hd',_⟩ := grid_chain G one_pos one_pos hl
  rw [one_mul] at hc
  rw [reducedBoth_eq G hb hu hw hd,localBound,ite_eq_right hd.ne']
  exact ⟨div_le_div_of_nonneg_right (add_le_add_right (ha.trans hb') _) hpos.le,
    (div_le_one hpos).mpr (hc.trans hd')⟩

lemma ratio_le_one_iff (w : V) :
    reducedBoth G w ≤ 1 ↔
      jCount G (univ.erase w) + jCount G (restV G univ w) ≤ jCount G univ := by
  exact div_le_one (j_positive G univ)

lemma rooted_parts (w : V) (h : ∃ L R, bigraph G L R ∧ L ∪ R = univ) :
    ∃ L R, bigraph G L R ∧ L ∪ R = univ ∧ w ∈ L := by
  obtain ⟨L,R,hb,hu⟩ := h
  have hu' : w ∈ L ∪ R := by simp [hu]
  rcases mem_union.mp hu' with hw|hw
  · exact ⟨L,R,hb,hu,hw⟩
  exact ⟨R,L,bi_swap G hb,by rw [Finset.union_comm,hu],hw⟩

omit [DecidableEq V] in
lemma connected_nonisolated {w : V} (hc : G.Connected) (h : 0 < deg G univ w) :
    noIso G univ := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  have adj := ((nb_mem G).mp hj).2
  have : Nontrivial V := ⟨w,j,adj.ne⟩
  intro i _
  obtain ⟨k,hk⟩ := hc.preconnected.exists_adj_of_nontrivial i
  exact deg_pos G (mem_univ k) hk

-- [REPAIR] L303 concerns the inequality (2). Its proof can use one and the
-- same numerical upper bound on every completion of the rooted induced ball.
-- The bound comes from the two estimates in Section 4 at λ = μ = 1.
-- It does not presume equality of the ratios on different completions.
-- [REPAIR] At maximum degree zero the connected rooted graph is a singleton.
-- Then j(G) = 2 and both deletions have j = 1. We set the common local bound
-- to 1 in this case: the row-product quotient at L501-502 alone would give 2,
-- because it omits the original isolate factor. The inequality retains it.
-- [ADDITION] For every graph under these hypotheses we also prove j(G) > 0:
-- every edge factor in L258 is positive and 2^iso(G) is positive. This
-- justifies division for both graphs. We include the inequality itself,
-- equality of the two local bounds and both directions of the implication
-- for (2). The function f need only be an isomorphism on the induced balls.
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V),
    G.Connected → (∃ L R, bigraph G L R ∧ L ∪ R = univ) → maximumAt G univ w →
    0 < jCount G univ ∧ reducedBoth G w ≤ ballBound G w ∧ ballBound G w ≤ 1 ∧
    jCount G (univ.erase w) + jCount G (restV G univ w) ≤ jCount G univ ∧
    ∀ (U : Type) [Fintype U] [DecidableEq U] (H : SimpleGraph U) (x : U) (f : V → U),
      H.Connected → (∃ L R, bigraph H L R ∧ L ∪ R = univ) → maximumAt H univ x →
      ballAgree G H w x f →
      ballBound G w = ballBound H x ∧ reducedBoth H x ≤ ballBound G w ∧
      (jCount G (univ.erase w) + jCount G (restV G univ w) ≤ jCount G univ ↔
       jCount H (univ.erase x) + jCount H (restV H univ x) ≤ jCount H univ)

theorem prove_claim_1 : claim_1 := by
  intro V _ _ G w hc hb hm
  obtain ⟨L,R,hL,hu,hw⟩ := rooted_parts G w hb
  obtain ⟨hr,ho⟩ := ratio_bound G hL hu hw hm
  have hg := (ratio_le_one_iff G w).mp (hr.trans ho)
  refine ⟨j_positive G univ,hr,ho,hg,?_⟩
  intro U _ _ H x f hd hb' hm' hf
  have he := ball_bound_eq G hc hd hf
  obtain ⟨P,Q,hP,hq,hx⟩ := rooted_parts H x hb'
  have hh := (ratio_bound H hP hq hx hm').1
  rw [← he] at hh
  exact ⟨he,hh,fun _ => (ratio_le_one_iff H x).mp (hh.trans ho),fun _ => hg⟩

end Audit.A10769
