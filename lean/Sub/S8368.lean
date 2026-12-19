import Mathlib
import Audit.A7295

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8368

open Audit.A7295

open Polynomial
open Finset hiding tsum_subtype
open scoped Classical ENNReal

abbrev Vtx (n r:ℕ) := Fin n → Fin (r+1)
variable {n r:ℕ}

def coord (a:Vtx n r) (i:Fin n): ℕ := (a i).val
def cum (u:Fin n → ℕ) (k:ℕ): ℕ :=
  ∑ i: Fin n, if i.val< k then u i else 0

lemma cum_empty (u:Fin n → ℕ): cum u 0=0 := by simp [cum]

lemma cum_full (u:Fin n → ℕ): cum u n=∑ i, u i := by
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq_left i.isLt]

lemma cum_succ (u:Fin n → ℕ) (i:Fin n) :
    cum u (i.val+1)=cum u i.val+u i := by
  have h: u i=∑ j: Fin n, if j=i then u j else 0 := by simp
  unfold cum
  conv => rhs; rhs; rw [h]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

lemma cum_add (u v:Fin n → ℕ) (k:ℕ) :
    cum (u+v) k=cum u k+cum v k := by
  unfold cum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_add_ite]

lemma cum_inj {a b:Vtx n r} (h:∀ i: Fin n,
    cum (coord a) (i.val+1)=cum (coord b) (i.val+1)): a=b := by
  funext i
  have he: cum (coord a) i.val=cum (coord b) i.val := by
    cases hi: i.val with
    | zero => simp [cum_empty]
    | succ j => exact h (⟨j,by omega⟩: Fin n)
  have ht := h i
  rw [cum_succ,cum_succ,he] at ht
  exact Fin.ext (Nat.add_left_cancel ht)

lemma prefix_nat (a:Vtx n r) (i:Fin n) :
    pa_prefix a i=(cum (coord a) (i.val+1): ℤ) := by
  unfold pa_prefix cum
  rw [sum_filter]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  simp only [coord,Fin.le_def,Nat.lt_succ_iff]

def before (a b:Vtx n r): Prop :=
  ∀ i: Fin n, cum (coord a) (i.val+1)≤ cum (coord b) (i.val+1) ∧
    cum (coord b) (i.val+1)≤ cum (coord a) (i.val+1)+1

lemma comparable (a b:Vtx n r) :
    pa_comp a b ↔ before b a ∨ before a b := by
  unfold pa_comp pa_le01 before
  simp only [prefix_nat]
  apply or_congr <;> apply forall_congr' <;> intro i <;> omega

def score (a:Vtx n r) := ∑ i: Fin n, cum (coord a) (i.val+1)

lemma score_le {a b:Vtx n r} (h:before a b): score a≤ score b :=
  sum_le_sum fun i _ => (h i).1

lemma score_eq {a b:Vtx n r} (h:before a b) (he:score a=score b): a=b := by
  apply cum_inj
  intro i
  by_contra hne
  exact he.not_lt (sum_lt_sum (fun j _ => (h j).1)
    ⟨i,mem_univ _,lt_of_le_of_ne (h i).1 hne⟩)

lemma precedes_of_le {a b:Vtx n r} (hc:pa_comp a b) (hle:score a≤ score b) :
    before a b := by
  rcases (comparable _ _).mp hc with h|h
  · rw [score_eq h (le_antisymm (score_le h) hle)] at *
    assumption
  exact h

def supp {α:Type} [Fintype α] (c:α → ℕ): Finset α :=
  univ.filter (fun i => 0< c i)

lemma mem_active {α:Type} [Fintype α] {c:α → ℕ} {i}: i∈supp c ↔ 0< c i :=
  mem_filter.trans (and_iff_right (mem_univ _))

def mass {α:Type} [Fintype α] (c:α → ℕ) := ∑ i, c i

lemma mass_positive {α:Type} [Fintype α] {c:α → ℕ} {i:α} (hi:i∈supp c) :
    0< mass c :=
  (mem_active.mp hi).trans_le (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma mass_zero {α:Type} [Fintype α] {c:α → ℕ} (h:mass c=0): c=0 := by
  funext i
  exact Nat.eq_zero_of_le_zero ((single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h.le)

def vector (c:Vtx n r → ℕ) (i:Fin n): ℕ :=
  ∑ a, c a*coord a i

structure Valid (c:Vtx n r → ℕ): Prop where
  size: ∀ a∈supp c, mass (coord a)=r
  order: ∀ a∈supp c, ∀ b∈supp c, pa_comp a b

variable {c d:Vtx n r → ℕ} {a b:Vtx n r}

lemma mass_vector (h:Valid c): mass (vector c)=mass c*r := by
  unfold mass vector
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  by_cases ha: 0< c a
  · rw [show ∑ i, coord a i=r from h.size a (mem_active.mpr ha)]
  simp [Nat.eq_zero_of_not_pos ha]

lemma cum_vector (c:Vtx n r → ℕ) (k:ℕ) :
    cum (vector c) k=∑ a, c a*cum (coord a) k := by
  unfold cum vector
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a i => c a*(if i.val< k then coord a i else 0))]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma vector_bound (h:Valid c) (ha:a∈supp c) (i:Fin n) :
    mass c*cum (coord a) (i.val+1)< cum (vector c) (i.val+1)+mass c ∧
    cum (vector c) (i.val+1)< mass c*cum (coord a) (i.val+1)+mass c := by
  let k := i.val+1
  have hpair (b) (hb:0< c b) :
      cum (coord a) k≤ cum (coord b) k+1 ∧
      cum (coord b) k≤ cum (coord a) k+1 := by
    rcases (comparable _ _).mp (h.order a ha b (mem_active.mpr hb)) with he|he <;>
      have h0 := he i <;> unfold k <;> omega
  rw [cum_vector,mass,sum_mul,← sum_add_distrib,← sum_add_distrib]
  constructor
  · refine sum_lt_sum ?_ ⟨a,mem_univ _,Nat.lt_add_of_pos_right (mem_active.mp ha)⟩
    intro b _
    by_cases hb: 0< c b
    · simpa only [mul_add,mul_one] using Nat.mul_le_mul_left (c b) (hpair b hb).1
    simp [Nat.eq_zero_of_not_pos hb]
  · refine sum_lt_sum ?_ ⟨a,mem_univ _,Nat.lt_add_of_pos_right (mem_active.mp ha)⟩
    intro b _
    by_cases hb: 0< c b
    · simpa only [mul_add,mul_one] using Nat.mul_le_mul_left (c b) (hpair b hb).2
    simp [Nat.eq_zero_of_not_pos hb]

def topRow (c:Vtx n r → ℕ) (a:Vtx n r) :=
  a∈supp c ∧ ∀ b∈supp c, score b≤ score a

lemma highest_exists (c:Vtx n r → ℕ) (hc:0< mass c): ∃ a, topRow c a := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hc.ne'
  obtain ⟨a,ha,hmax⟩ := exists_max_image (supp c) score ⟨i,mem_active.mpr (Nat.pos_of_ne_zero hi)⟩
  exact ⟨a,ha,hmax⟩

lemma highest_bound (h:Valid c) (ha:topRow c a) (i:Fin n) :
    cum (vector c) (i.val+1)≤ mass c*cum (coord a) (i.val+1) := by
  rw [cum_vector,mass,sum_mul]
  refine sum_le_sum fun b _ => ?_
  by_cases hb: b∈supp c
  · exact Nat.mul_le_mul_left _ ((precedes_of_le (h.order b hb a ha.1) (ha.2 b hb)) i).1
  rw [mem_active] at hb
  simp [Nat.eq_zero_of_not_pos hb]

def bump (c:Vtx n r → ℕ) (a:Vtx n r) (b:Vtx n r) :=
  c b+if b=a then 1 else 0

lemma bump_active (c:Vtx n r → ℕ) (a:Vtx n r) :
    supp (bump c a)=insert a (supp c) := by
  ext b
  simp only [mem_active,bump,mem_insert]
  split_ifs <;> simp_all

lemma bump_mass (c:Vtx n r → ℕ) (a:Vtx n r) :
    mass (bump c a)=mass c+1 := by
  simp [mass,bump,sum_add_distrib]

lemma bump_vector (c:Vtx n r → ℕ) (a:Vtx n r) :
    vector (bump c a)=vector c+coord a := by
  funext i
  simp [vector,bump,add_mul,sum_add_distrib]

lemma unbump (h:Valid c) (ha:a∈supp c) :
    ∃ d, Valid d ∧ c=bump d a := by
  let d (b:Vtx n r) := c b - (if b=a then 1 else 0)
  have hsub {b} (hb:b∈supp d): b∈supp c := by
    rw [mem_active] at hb ⊢
    unfold d at hb
    omega
  refine ⟨d,⟨fun b hb => h.size b (hsub hb),
    fun b hb v hv => h.order b (hsub hb) v (hsub hv)⟩,?_⟩
  funext b
  unfold bump d
  split_ifs with he
  · subst b
    have := mem_active.mp ha
    omega
  simp

lemma highest_ge (hc:Valid c) (hd:Valid d) (ha:topRow c a) (hb:b∈supp d)
    (hm:mass c=mass d) (he:vector c=vector d) (i:Fin n) :
    cum (coord b) (i.val+1)≤ cum (coord a) (i.val+1) := by
  have hu := highest_bound hc ha i
  rw [hm,he] at hu
  have hl := (vector_bound hd hb i).1
  by_contra! h
  have hx := Nat.mul_le_mul_left (mass d) (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hx
  omega

lemma unique_vector (hc:Valid c) (hd:Valid d) (hm:mass c=mass d)
    (he:vector c=vector d): c=d := by
  generalize hx: mass c=m
  induction m generalizing c d with
  | zero =>
    rw [mass_zero hx,mass_zero (hm.symm.trans hx)]
  | succ m ih =>
    obtain ⟨a,ha⟩ := highest_exists c (by omega)
    obtain ⟨b,hb⟩ := highest_exists d (by omega)
    have hab: a=b := cum_inj fun i => le_antisymm
      (highest_ge hd hc hb ha.1 hm.symm he.symm i)
      (highest_ge hc hd ha hb.1 hm he i)
    subst b
    obtain ⟨c',hc',rfl⟩ := unbump hc ha.1
    obtain ⟨d',hd',rfl⟩ := unbump hd hb.1
    rw [bump_mass,bump_mass] at hm
    rw [bump_mass] at hx
    rw [bump_vector,bump_vector] at he
    rw [ih hc' hd' (Nat.succ.inj hm) (add_right_cancel he) (Nat.succ.inj hx)]

-- The greatest vertex is obtained by rounding every cum average upward.
def roundUp (m x:ℕ) := (x+m)/(m+1)

lemma round_bounds (m x:ℕ) :
    x≤(m+1)*roundUp m x ∧ (m+1)*roundUp m x≤ x+m := by
  have h := Nat.mod_add_div (x+m) (m+1)
  have h': (x+m)%(m+1)≤ m := Nat.le_of_lt_succ (Nat.mod_lt (x+m) (Nat.succ_pos m))
  unfold roundUp
  constructor
  · linarith
  exact Nat.mul_div_le _ _

lemma round_le {m x a:ℕ} (h:x≤(m+1)*a): roundUp m x≤ a := by
  by_contra! he
  have hh := Nat.mul_le_mul_left (m+1) (Nat.succ_le_of_lt he)
  rw [Nat.mul_succ] at hh
  have := (round_bounds m x).2
  omega

lemma extract_top (u:Fin n → ℕ) (m:ℕ) (hr:mass u=(m+1)*r) :
    ∃ a: Vtx n r, mass (coord a)=r ∧ (∀ i, coord a i≤ u i) ∧
      ∀ i: Fin n, cum (coord a) (i.val+1) =
        roundUp m (cum u (i.val+1)) := by
  let t k := roundUp m (cum u k)
  have h0: t 0=0 := by
    unfold t roundUp
    rw [cum_empty,zero_add,Nat.div_eq_of_lt (Nat.lt_succ_self _)]
  have hn: t n=r := by
    apply le_antisymm
    · apply round_le
      rw [cum_full]
      exact hr.le
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    have h := (round_bounds m (cum u n)).1
    exact hr.ge.trans ((cum_full u).ge.trans h)
  have hmono: Monotone t := by
    intro i j hij
    apply round_le
    refine le_trans ?_ (round_bounds m (cum u j)).1
    refine sum_le_sum fun l _ => ?_
    split_ifs <;> omega
  have hle (i:Fin n): t (i.val+1) - t i.val≤ u i := by
    apply Nat.sub_le_iff_le_add.mpr
    apply round_le
    rw [cum_succ,mul_add]
    have h1: cum u i.val≤(m+1)*t i.val := (round_bounds _ _).1
    have h2: u i≤(m+1)*u i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  let a (i:Fin n): Fin (r+1) := ⟨t (i.val+1)-t i.val, by
    have := hmono (show i.val+1≤ n by omega)
    omega⟩
  have hc (k:ℕ) (hk:k≤ n): cum (coord a) k=t k := by
    induction k with
    | zero => rw [h0,cum_empty]
    | succ k ih =>
      let i: Fin n := ⟨k,by omega⟩
      change cum (coord a) (i.val+1)=_
      rw [cum_succ]
      change cum (coord a) k+(t (k+1)-t k)=_
      rw [ih (by omega)]
      exact Nat.add_sub_of_le (hmono (Nat.le_succ _))
  refine ⟨a,?_,hle,fun i => hc _ (by omega)⟩
  rw [mass,← cum_full,hc _ le_rfl,hn]

lemma predecessor_order {m:ℕ} (hc:Valid c) (hm:mass c=m)
    (hu:∀ i: Fin n, cum (coord a) (i.val+1) =
        roundUp m (cum (vector c+coord a) (i.val+1)))
    (hb:b∈supp c): before b a := by
  intro i
  have h1 := round_bounds m (cum (vector c+coord a) (i.val+1))
  rw [← hu i,cum_add,Nat.succ_mul] at h1
  have h2 := vector_bound hc hb i
  rw [hm] at h2
  constructor
  · by_contra! h
    have he := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at he
    omega
  · by_contra! h
    have he := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ,Nat.mul_succ] at he
    omega

lemma vector_surj (m:ℕ) (u:Fin n → ℕ) (hu:mass u=m*r) :
    ∃ c: Vtx n r → ℕ, Valid c ∧ mass c=m ∧ vector c=u := by
  induction m generalizing u with
  | zero =>
    rw [zero_mul] at hu
    refine ⟨0,⟨?_,?_⟩,?_,?_⟩ <;> simp [supp,mass,mass_zero hu]
    funext i
    simp [vector]
  | succ m ih =>
    obtain ⟨a,ha,hle,ht⟩ := extract_top u m hu
    have hsum: (u - coord a)+coord a=u := tsub_add_cancel_of_le hle
    have hm: mass (u - coord a)=m*r := by
      have he: mass (u-coord a)+mass (coord a)=mass u := by
        conv => rhs; rw [← hsum]
        simp [mass,sum_add_distrib]
      rw [Nat.succ_mul] at hu
      omega
    obtain ⟨d,hd,hmd,hv⟩ := ih _ hm
    have he: vector d+coord a=u := by rw [hv,hsum]
    have hpred {b} (hb:b∈supp d): before b a :=
      predecessor_order hd hmd (fun i => by rw [he,ht]) hb
    refine ⟨bump d a,⟨?_,?_⟩,by rw [bump_mass,hmd],by rw [bump_vector,he]⟩
    · rw [bump_active]
      intro b hb
      rcases mem_insert.mp hb with rfl|hb'
      · exact ha
      exact hd.size b hb'
    · rw [bump_active]
      intro b hb b' hb'
      rcases mem_insert.mp hb with he1|ha1 <;> rcases mem_insert.mp hb' with he2|ha2
      · subst b b'
        exact (comparable _ _).mpr (Or.inl fun i => ⟨le_rfl,Nat.le_succ _⟩)
      · subst b
        exact (comparable _ _).mpr (Or.inl (hpred ha2))
      · subst b'
        exact (comparable _ _).mpr (Or.inr (hpred ha1))
      · exact hd.order _ ha1 _ ha2

def freeOf (f u:Fin n → ℕ) := ∀ i, 0< f i → u i=0

lemma lat_iff (a:Vtx n r) (F:Finset (Fin n)) :
    pa_isLat F a ↔ (∀ i, i ∉ F → coord a i=0) ∧ mass (coord a)=r := by
  have he (h:∀ i, i ∉ F → coord a i=0): mass (coord a)=∑ i∈F, coord a i := by
    exact (sum_subset (subset_univ _) fun i _ hi => h i hi).symm
  constructor
  · rintro ⟨h,hs⟩
    have hc (i) (hi:i ∉ F): coord a i=0 := by rw [coord,h i hi]; rfl
    exact ⟨hc,(he hc).trans hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨fun i hi => Fin.ext (h i hi),(he h).symm.trans hs⟩

lemma bundle_iff (f:Fin n → ℕ) (c:Vtx n r → ℕ) :
    pa_isFace (supp f)ᶜ (supp c) ↔ Valid c ∧ freeOf f (vector c) := by
  have hu (i:Fin n): i ∉ (supp f)ᶜ ↔ 0< f i := by simp [mem_active]
  constructor
  · rintro ⟨hl,ho⟩
    refine ⟨⟨fun a ha => ((lat_iff _ _).mp (hl a ha)).2,ho⟩,?_⟩
    intro i hi
    refine sum_eq_zero fun a _ => ?_
    by_cases ha: a∈supp c
    · rw [((lat_iff _ _).mp (hl a ha)).1 i ((hu i).mpr hi),mul_zero]
    rw [mem_active] at ha
    rw [Nat.eq_zero_of_not_pos ha,zero_mul]
  · rintro ⟨h,hf⟩
    refine ⟨fun a ha => (lat_iff _ _).mpr ⟨?_,h.size a ha⟩,h.order⟩
    intro i hi
    have hz := hf i ((hu i).mp hi)
    have hx: c a*coord a i≤ vector c i :=
      single_le_sum (f:=fun b => c b*coord b i) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero (hx.trans hz.le))).resolve_left
      (mem_active.mp ha).ne'

-- Digits 0 through r-1 encode multiplicities in the subdivision.
-- Digit r marks a positive multiplicity on a vertex of the other simplex.
def digit (hr:0< r) (f u:ℕ): Fin (r+1) :=
  ⟨if 0< f then r else u%r,by have := Nat.mod_lt u hr; split_ifs <;> omega⟩
def level (r f u:ℕ) := if 0< f then f-1 else u/r
def extra (x:Fin (r+1)) (v:ℕ) := if x.val=r then v+1 else 0
def baseQty (x:Fin (r+1)) (v:ℕ) := if x.val=r then 0 else x.val+r*v

lemma digit_mass (hr:0< r) (f u:ℕ) (h:0< f → u=0) :
    (digit hr f u).val+r*level r f u=r*f+u := by
  by_cases hf: 0< f
  · simp only [digit,level,ite_eq_left hf,h hf,add_zero]
    rw [add_comm,← Nat.mul_succ, show (f-1).succ=f by omega]
  · simp [digit,level,Nat.eq_zero_of_not_pos hf,Nat.mod_add_div]

lemma digit_decode (hr:0< r) (f u:ℕ) (h:0< f → u=0) :
    extra (digit hr f u) (level r f u)=f ∧ baseQty (digit hr f u) (level r f u)=u := by
  by_cases hf: 0< f
  · simp [extra,baseQty,digit,level,hf,h hf,Nat.sub_add_cancel hf]
  · simp [extra,baseQty,digit,level,Nat.eq_zero_of_not_pos hf,(Nat.mod_lt u hr).ne,Nat.mod_add_div]

lemma digit_encode (hr:0< r) (x:Fin (r+1)) (v:ℕ) :
    (0< extra x v → baseQty x v=0) ∧
    digit hr (extra x v) (baseQty x v)=x ∧ level r (extra x v) (baseQty x v)=v := by
  by_cases hx: x.val=r
  · refine ⟨by simp [extra,baseQty,hx],Fin.ext ?_,by simp [level,extra,hx]⟩
    simp [digit,extra,hx]
  · have hx': x.val< r := by omega
    refine ⟨by simp [extra,hx],Fin.ext ?_,?_⟩ <;>
      simp [baseQty,extra,digit,level,hx,Nat.mod_eq_of_lt hx',Nat.add_mul_div_left _ _ hr,
        Nat.div_eq_of_lt hx']

abbrev Bundle (n r:ℕ) := (Fin n → ℕ) × (Vtx n r → ℕ)
abbrev Grid (n r:ℕ) := Vtx n r × (Fin n → ℕ)

def acceptable (p:Bundle n r) := pa_isFace (supp p.1)ᶜ (supp p.2)
def onGrid (p:Grid n r) := r ∣ mass (coord p.1)
def encode (hr:0< r) (f u:Fin n → ℕ): Grid n r :=
  (fun i => digit hr (f i) (u i), fun i => level r (f i) (u i))
def toGrid (hr:0< r) (p:Bundle n r) := encode hr p.1 (vector p.2)

lemma encode_mass (hr:0< r) {f u:Fin n → ℕ} (h:freeOf f u) :
    mass (coord (encode hr f u).1)+r*mass (encode hr f u).2 =
      r*mass f+mass u := by
  unfold mass
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => digit_mass hr _ _ (h i)

lemma grid_mass (hr:0< r) {p:Bundle n r} (h:acceptable p) :
    mass (coord (toGrid hr p).1)+r*mass (toGrid hr p).2 =
      r*(mass p.1+mass p.2) := by
  obtain ⟨hc,hf⟩ := (bundle_iff _ _).mp h
  rw [toGrid,encode_mass hr hf,mass_vector hc,mul_add,mul_comm (mass p.2)]

lemma grid_dvd (hr:0< r) {p:Bundle n r} (h:acceptable p) :
    onGrid (toGrid hr p) := by
  apply (Nat.dvd_add_iff_left (dvd_mul_right r (mass (toGrid hr p).2))).mpr
  rw [grid_mass hr h]
  exact dvd_mul_right _ _

lemma grid_degree (hr:0< r) {p:Bundle n r} (h:acceptable p) :
    mass (coord (toGrid hr p).1) / r+mass (toGrid hr p).2 =
      mass p.1+mass p.2 := by
  rw [← Nat.add_mul_div_left _ _ hr,grid_mass hr h,Nat.mul_div_cancel_left _ hr]

lemma grid_inj (hr:0< r) {p q:Bundle n r} (hp:acceptable p) (hq:acceptable q)
    (he:toGrid hr p=toGrid hr q): p=q := by
  obtain ⟨h1,h2⟩ := (bundle_iff _ _).mp hp
  obtain ⟨h3,h4⟩ := (bundle_iff _ _).mp hq
  have hu (i:Fin n): p.1 i=q.1 i ∧ vector p.2 i=vector q.2 i := by
    have ha: extra ((toGrid hr p).1 i) ((toGrid hr p).2 i)=p.1 i ∧
        baseQty ((toGrid hr p).1 i) ((toGrid hr p).2 i)=vector p.2 i :=
      digit_decode hr _ _ (h2 i)
    rw [he] at ha
    have hb := digit_decode hr _ _ (h4 i)
    exact ⟨ha.1.symm.trans hb.1,ha.2.symm.trans hb.2⟩
  have hv: vector p.2=vector q.2 := funext fun i => (hu i).2
  have hm := congrArg mass hv
  rw [mass_vector h1,mass_vector h3] at hm
  exact Prod.ext (funext fun i => (hu i).1) (unique_vector h1 h3 (Nat.eq_of_mul_eq_mul_right hr hm) hv)

lemma grid_surj (hr:0< r) (q:Grid n r) (h:onGrid q) :
    ∃ p: Bundle n r, acceptable p ∧ toGrid hr p=q := by
  let f i := extra (q.1 i) (q.2 i)
  let u i := baseQty (q.1 i) (q.2 i)
  have hf: freeOf f u := fun i => (digit_encode hr (q.1 i) (q.2 i)).1
  have he: encode hr f u=q := Prod.ext
    (funext fun i => (digit_encode hr (q.1 i) (q.2 i)).2.1)
    (funext fun i => (digit_encode hr (q.1 i) (q.2 i)).2.2)
  have hs := encode_mass hr hf
  rw [he] at hs
  have hd: r ∣ mass u := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right r (mass f))).mpr
    rw [← hs]
    exact dvd_add h (dvd_mul_right _ _)
  obtain ⟨m,hm⟩ := hd
  obtain ⟨c,hc,_,hv⟩ := vector_surj m u (hm.trans (mul_comm r m))
  refine ⟨(f,c),(bundle_iff f c).mpr ⟨hc,by rw [hv]; exact hf⟩,?_⟩
  change encode hr f (vector c)=_
  rw [hv,he]

noncomputable def gridEquiv (hr:0< r) :
    {p:Bundle n r // acceptable p} ≃ {q:Grid n r // onGrid q} := by
  apply Equiv.ofBijective (fun p => ⟨toGrid hr p.val,grid_dvd hr p.property⟩)
  constructor
  · intro p q he
    exact Subtype.ext (grid_inj hr p.property q.property (congrArg Subtype.val he))
  · intro q
    obtain ⟨p,hp,hq⟩ := grid_surj hr q.val q.property
    exact ⟨⟨p,hp⟩,Subtype.ext hq⟩

lemma geom_vector (t:ℝ≥0∞) (n:ℕ) :
    (∑' f: Fin n → ℕ, t ^ mass f)=((1-t)⁻¹)^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    let E := Fin.consEquiv (fun _:Fin (n+1) => ℕ)
    rw [← E.tsum_eq,tsum_prod']
    have he (i:ℕ) (f:Fin n → ℕ): mass (E (i,f))=i+mass f := by
      rw [mass,Fin.sum_univ_succ]
      simp [E,mass]
    simp_rw [he,pow_add,ENNReal.tsum_mul_left,ih]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,pow_one,mul_comm]

variable {α:Type} [Fintype α]
lemma geom_all (t:ℝ≥0∞) (α:Type) [Fintype α] :
    (∑' f: α → ℕ, t ^ mass f)=((1-t)⁻¹)^(Fintype.card α) := by
  let E := Fintype.equivFin α
  let H := E.symm.arrowCongr (Equiv.refl ℕ)
  rw [← H.tsum_eq,← geom_vector]
  refine tsum_congr fun f => congrArg _ ?_
  exact E.sum_comp f

noncomputable def inflate (s:Finset α) (x:↥s → ℕ) (i:α): ℕ :=
  if h: i∈s then x ⟨i,h⟩+1 else 0

lemma active_inflate (s:Finset α) (x:↥s → ℕ): supp (inflate s x)=s := by
  ext i
  rw [mem_active,inflate]
  split_ifs <;> simp_all

lemma mass_inflate (s:Finset α) (x:↥s → ℕ): mass (inflate s x)=mass x+s.card := by
  have h: mass (inflate s x)=∑ i∈s, inflate s x i := by
    exact (sum_subset (subset_univ _) fun i _ hi => by simp [inflate,hi]).symm
  rw [h,← sum_attach]
  simp [inflate,sum_add_distrib,mass]

noncomputable def inflateEquiv (s:Finset α) :
    (↥s → ℕ) ≃ {x:α → ℕ // supp x=s} where
  toFun x := ⟨inflate s x,active_inflate _ _⟩
  invFun x i := x.val i.val - 1
  left_inv x := by
    funext i
    simp [inflate]
  right_inv x := by
    apply Subtype.ext
    funext i
    have hi: 0< x.val i ↔ i∈s := by rw [← mem_active,x.property]
    by_cases hm: i∈s
    · simp [inflate,hm,Nat.sub_add_cancel (hi.mpr hm)]
    · simp [inflate,hm,Nat.eq_zero_of_not_pos (mt hi.mp hm)]

lemma geom_fiber (t:ℝ≥0∞) (s:Finset α) :
    (∑' x: {x:α → ℕ // supp x=s}, t ^ mass x.val)=(t*(1-t)⁻¹)^s.card := by
  rw [← (inflateEquiv s).tsum_eq]
  change (∑' x: ↥s → ℕ, t ^ mass (inflate s x))=_
  simp_rw [mass_inflate,pow_add]
  rw [ENNReal.tsum_mul_right,geom_all,Fintype.card_coe,mul_pow,mul_comm]

lemma regroup (t:ℝ≥0∞) (g:Finset α → ℝ≥0∞) :
    (∑' x: α → ℕ, t ^ mass x*g (supp x)) =
      ∑ s: Finset α, (t*(1-t)⁻¹)^s.card*g s := by
  rw [← tsum_fiberwise _ supp,tsum_fintype]
  refine sum_congr rfl fun s _ => ?_
  rw [← geom_fiber,← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [show supp x.val=s from x.property]

abbrev Faces (n r:ℕ) := Finset (Fin n) × Finset (Vtx n r)
noncomputable def faces (n r:ℕ): Finset (Faces n r) :=
  univ.filter fun P => pa_isFace P.1ᶜ P.2
def arity (P:Faces n r) := P.1.card+P.2.card
noncomputable def digits (n r:ℕ): Finset (Vtx n r) :=
  univ.filter fun d => r ∣ mass (coord d)

lemma left_series (n r:ℕ) (t:ℝ≥0∞) :
    (∑' p: {p:Bundle n r // acceptable p}, t^(mass p.val.1+mass p.val.2)) =
      ∑ P∈faces n r, (t*(1-t)⁻¹)^arity P := by
  refine (tsum_subtype {p:Bundle n r | acceptable p}
    (fun p => t^(mass p.1+mass p.2))).trans ?_
  rw [tsum_prod',faces,sum_filter,Fintype.sum_prod_type]
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,acceptable,arity,pow_add]
  let A := t*(1-t)⁻¹
  have he (x:Fin n → ℕ) :
      (∑' y: Vtx n r → ℕ,
        if pa_isFace (supp x)ᶜ (supp y) then t^mass x*t^mass y else 0) =
        t^mass x*∑ s: Finset (Vtx n r),
          (if pa_isFace (supp x)ᶜ s then A^s.card else 0) := by
    have hu := regroup t (fun s:Finset (Vtx n r) => if pa_isFace (supp x)ᶜ s then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at hu
    unfold A
    rw [← hu,← ENNReal.tsum_mul_left]
    simp [mul_ite]
  simp_rw [he]
  rw [regroup t (fun s:Finset (Fin n) => ∑ u: Finset (Vtx n r),
    if pa_isFace sᶜ u then A^u.card else 0)]
  simp [A,mul_sum,mul_ite]

lemma right_series (n r:ℕ) (t:ℝ≥0∞) :
    (∑' p: {p:Grid n r // onGrid p}, t^(mass (coord p.val.1) / r+mass p.val.2)) =
      (∑ d∈digits n r, t^(mass (coord d)/r))*((1-t)⁻¹)^n := by
  refine (tsum_subtype {p:Grid n r | onGrid p}
    (fun p => t^(mass (coord p.1)/r+mass p.2))).trans ?_
  rw [tsum_prod',tsum_fintype,digits,sum_filter,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,onGrid]
  by_cases hd: r ∣ mass (coord d)
  · simp only [ite_eq_left hd,pow_add,ENNReal.tsum_mul_left,geom_vector]
  simp [hd]

lemma series_eq (n r:ℕ) (hr:0< r) (t:ℝ≥0∞) :
    (∑ P∈faces n r, (t*(1-t)⁻¹)^arity P) =
      (∑ d∈digits n r, t^(mass (coord d)/r))*((1-t)⁻¹)^n := by
  rw [← left_series,← right_series,← (gridEquiv (n:=n) hr).tsum_eq]
  exact tsum_congr fun p => congrArg (t^·) (grid_degree hr p.property).symm

lemma series_real (n r:ℕ) (hr:0< r) {t:ℝ} (ht:0< t) (ht':t<1) :
    (∑ P∈faces n r, (t*(1-t)⁻¹)^arity P) =
      (∑ d∈digits n r, t^(mass (coord d)/r))*((1-t)⁻¹)^n := by
  have hh := congrArg ENNReal.toReal (series_eq n r hr (ENNReal.ofReal t))
  have h1: (1:ℝ≥0∞) - ENNReal.ofReal t=ENNReal.ofReal (1-t) := by
    rw [ENNReal.ofReal_sub 1 ht.le,ENNReal.ofReal_one]
  have h2: 0<1-t := sub_pos.mpr ht'
  rw [h1,← ENNReal.ofReal_inv_of_pos h2, ENNReal.toReal_sum (by intros; finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_sum (by intros; finiteness)] at hh
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (inv_pos.mpr h2).le] using hh

-- The generating function also bounds dimension, without any purity assumption.
lemma size_bound (hr:0< r) (P:Faces n r) (hP:P∈faces n r): arity P≤ n := by
  let s: ℝ := ((digits n r).card:ℝ)*2^n+1
  have hs: 1≤ s := by
    unfold s
    exact le_add_of_nonneg_left (by positivity)
  have hs': 0< s := zero_lt_one.trans_le hs
  let t: ℝ := s/(1+s)
  have ht: 0< t := by unfold t; positivity
  have ht': t<1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hv: (1-t)⁻¹=1+s := by
    unfold t
    field_simp
    ring
  have hx: t*(1+s)=s := div_mul_cancel₀ _ (by positivity)
  have he := series_real n r hr ht ht'
  rw [hv,hx] at he
  have hb: s^arity P≤∑ Q∈faces n r, s^arity Q :=
    single_le_sum (f:=fun Q => s^arity Q) (fun _ _ => by positivity) hP
  rw [he] at hb
  have hd: (∑ d∈digits n r, t^(mass (coord d)/r))≤((digits n r).card:ℝ) := by
    simpa using (sum_le_sum (s:=digits n r) (f:=fun d => t^(mass (coord d)/r))
      (g:=fun _ => (1:ℝ)) (fun _ _ => pow_le_one₀ ht.le ht'.le))
  by_contra! h
  have hpow: (1+s)^n≤(2*s)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hupper: s^(n+1)≤((digits n r).card:ℝ)*(2*s)^n :=
    (pow_le_pow_right₀ hs h).trans (hb.trans (mul_le_mul hd hpow (by positivity) (by positivity)))
  rw [pow_succ',mul_pow,← mul_assoc] at hupper
  have hno := le_of_mul_le_mul_right hupper (pow_pos hs' n)
  unfold s at hno
  linarith

lemma face_count_eq (n r k:ℕ) :
    ((faces n r).filter (fun P => arity P=k)).card=pa_faceCount n r k := by
  unfold faces pa_faceCount arity
  apply congrArg Finset.card
  ext P
  rw [mem_filter,mem_filter,mem_filter]
  simp only [mem_univ,true_and]

lemma empty_count (n r:ℕ): pa_faceCount n r 0=1 := by
  rw [← face_count_eq]
  have he: (faces n r).filter (fun P => arity P=0) =
      {(∅,∅)} := by
    ext ⟨s,t⟩
    rw [mem_filter,faces,mem_filter]
    simp [arity,pa_isFace]
    rintro rfl rfl
    simp
  rw [he,card_singleton]

lemma face_count_sum (hr:0< r) (g:ℕ → ℝ) :
    (∑ P∈faces n r, g (arity P)) =
      g 0+∑ i∈range n, (pa_faceCount n r (i+1):ℝ)*g (i+1) := by
  have he: (∑ P∈faces n r, g (arity P)) =
      ∑ i∈range (n+1), (pa_faceCount n r i:ℝ)*g i := by
    rw [← sum_fiberwise_of_maps_to (g:=arity) (s:=faces n r) (t:=range (n+1))
      (fun P hp => mem_range.mpr (Nat.lt_succ_of_le (size_bound hr P hp)))]
    refine sum_congr rfl fun i _ => ?_
    rw [← face_count_eq,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun P hp => congrArg g (mem_filter.mp hp).2
  rw [he,sum_range_succ',empty_count,Nat.cast_one,one_mul,add_comm]

lemma hDelta_eval (n r:ℕ) (hr:0< r) (t:ℝ) :
    eval₂ (Int.castRingHom ℝ) t (pa_hDelta n r) =
      ∑ P∈faces n r, t^arity P*(1-t)^(n-arity P) := by
  rw [face_count_sum (n:=n) hr (fun k => t^k*(1-t)^(n-k))]
  simp only [pa_hDelta,eval₂_add,eval₂_pow,eval₂_sub,eval₂_one,eval₂_X,
    eval₂_finsetSum,eval₂_mul,eval₂_natCast,pow_zero,one_mul,Nat.sub_zero,mul_assoc]

noncomputable def erMap (r:ℕ): ℤ[X] →+ ℤ[X] where
  toFun := pa_Er r
  map_zero' := by simp [pa_Er]
  map_add' p q := by
    unfold pa_Er
    apply sum_add_index
    · intro a; simp
    · intro a b c; split_ifs <;> simp

lemma er_power (r k:ℕ): erMap r (X^k)=if r ∣ k then X^(k/r) else 0 := by
  change pa_Er r _=_
  rw [pa_Er,X_pow_eq_monomial,sum_monomial_index _ _ (by simp),
    monomial_one_right_eq_X_pow]

lemma grid_poly (n r:ℕ): ((∑ j∈range (r+1), (X:ℤ[X])^j) ^ n) =
    ∑ d: Vtx n r, X^mass (coord d) := by
  have he := Fintype.prod_sum (ι:=Fin n) (κ:=fun _ => Fin (r+1))
    (fun _ j => (X:ℤ[X])^j.val)
  rw [prod_const,card_univ,Fintype.card_fin,Fin.sum_univ_eq_sum_range] at he
  rw [he]
  exact sum_congr rfl fun d _ => by rw [prod_pow_eq_pow_sum]; rfl

lemma er_eval (n r:ℕ) (t:ℝ) :
    eval₂ (Int.castRingHom ℝ) t (pa_Er r ((∑ j∈range (r+1), X^j) ^ n)) =
      ∑ d∈digits n r, t^(mass (coord d)/r) := by
  change eval₂ _ _ (erMap r _)=_
  rw [grid_poly,map_sum,eval₂_finsetSum,digits,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  rw [er_power]
  split_ifs <;> simp

lemma h_equality (n r:ℕ) (hr:0< r) :
    pa_hDelta n r=pa_Er r ((∑ j∈range (r+1), X^j) ^ n) := by
  have hi: Function.Injective (Int.castRingHom ℝ) := by
    intro x y h
    exact_mod_cast (show (x:ℝ)=y from h)
  apply map_injective _ hi
  apply eq_of_infinite_eval_eq
  refine (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).mono ?_
  intro t ht
  simp only [Set.mem_ofPred_eq,eval_map,hDelta_eval _ _ hr,er_eval]
  have h1: (1-t)^n≠0 := pow_ne_zero _ (sub_pos.mpr ht.2).ne'
  calc
    _=(∑ P∈faces n r, (t*(1-t)⁻¹)^arity P)*(1-t)^n := by
      rw [sum_mul]
      refine sum_congr rfl fun P hp => ?_
      have hb := size_bound hr P hp
      rw [mul_pow,inv_pow,mul_assoc,mul_comm ((1-t)^arity P)⁻¹,← pow_sub₀ _ (sub_pos.mpr ht.2).ne' hb]
    _=_ := by
      rw [series_real n r hr ht.1 ht.2,inv_pow,mul_assoc,inv_mul_cancel₀ h1,mul_one]

theorem prove_claim_1: claim_1 := by
  intro n r _ hr
  exact h_equality n r hr

open scoped ComplexConjugate

noncomputable def wedge (a b:ℂ): ℝ := (b*conj a).im
noncomputable def dotR (a b:ℂ): ℝ := (b*conj a).re

def Cone (z a b:ℂ): Prop := 0≤ wedge a b ∧ 0≤ wedge b (z*a)

variable {z a b c u v:ℂ}

lemma wedge_aux (x y t:ℂ) :
    wedge x (t*y)=t.re*wedge x y+t.im*dotR x y := by
  unfold wedge dotR
  rw [mul_assoc,Complex.mul_im]

lemma wedge_flip (x y:ℂ): wedge x y=- wedge y x := by
  simp [wedge,Complex.mul_im]
  ring

lemma pairing_flip (x y:ℂ): dotR x y=dotR y x := by
  simp [dotR,Complex.mul_re]
  ring

lemma wedge_scale (t x y:ℂ): wedge (t*x) (t*y)=Complex.normSq t*wedge x y := by
  simp [wedge,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

lemma wedge_self (x y:ℂ): wedge x (y*x)=y.im*Complex.normSq x := by
  simp [wedge,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

lemma wedge_refl (x:ℂ): wedge x x=0 := by
  linarith [wedge_flip x x]

lemma wedge_plus (x y t:ℂ): wedge (x+y) t=wedge x t+wedge y t := by
  simp [wedge,mul_add]

lemma plus_wedge (x y t:ℂ): wedge t (x+y)=wedge t x+wedge t y := by
  simp [wedge,add_mul]

lemma Cone.id (hz:0< z.im) (x:ℂ): Cone z x x := by
  constructor
  · exact (wedge_refl x).ge
  · rw [wedge_self]
    exact mul_nonneg hz.le (Complex.normSq_nonneg x)

lemma Cone.rotate (h:Cone z a b): Cone z b (z*a) :=
  ⟨h.2,by rw [wedge_scale]; exact mul_nonneg (Complex.normSq_nonneg z) h.1⟩

lemma Cone.scale (h:Cone z a b): Cone z (z*a) (z*b) := h.rotate.rotate

lemma Cone.add_left (h₁: Cone z a b) (h₂: Cone z c b): Cone z (a+c) b :=
  ⟨by rw [wedge_plus]; exact add_nonneg h₁.1 h₂.1,
    by rw [mul_add,plus_wedge]; exact add_nonneg h₁.2 h₂.2⟩

lemma Cone.add_right (h₁: Cone z a b) (h₂: Cone z a c): Cone z a (b+c) :=
  ⟨by rw [plus_wedge]; exact add_nonneg h₁.1 h₂.1,
    by rw [wedge_plus]; exact add_nonneg h₁.2 h₂.2⟩

lemma Cone.dot (h₁: Cone z a c) (h₂: Cone z c b) (hab:Cone z a b)
    (hz:0< z.im) (hp:0< dotR a b): 0≤ dotR a c ∧ 0≤ dotR c b := by
  have hleft: wedge c b*Complex.normSq a+dotR a b*wedge a c =
      wedge a b*dotR a c := by
    simp [wedge,dotR,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
    ring
  have hright: wedge a c*Complex.normSq b+dotR a b*wedge c b =
      wedge a b*dotR c b := by
    simp [wedge,dotR,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
    ring
  have h1 := mul_nonneg h₂.1 (Complex.normSq_nonneg a)
  have h2 := mul_nonneg h₁.1 (Complex.normSq_nonneg b)
  rcases hab.1.eq_or_lt with he|he
  · have hx: wedge a c=0 := by
      apply le_antisymm _ h₁.1
      apply nonpos_of_mul_nonpos_right _ hp
      rw [← he] at hleft
      linarith
    have hy: wedge c b=0 := by
      apply le_antisymm _ h₂.1
      apply nonpos_of_mul_nonpos_right _ hp
      rw [← he] at hright
      linarith
    have aux {i j:ℂ} (h:Cone z i j) (hw:wedge i j=0): 0≤ dotR i j := by
      have hh := h.2
      rw [wedge_aux,wedge_flip j i,hw,pairing_flip j i] at hh
      apply nonneg_of_mul_nonneg_right _ hz
      linarith
    exact ⟨aux h₁ hx,aux h₂ hy⟩
  · constructor
    · apply nonneg_of_mul_nonneg_right _ he
      rw [← hleft]
      exact add_nonneg h1 (mul_nonneg hp.le h₁.1)
    · apply nonneg_of_mul_nonneg_right _ he
      rw [← hright]
      exact add_nonneg h2 (mul_nonneg hp.le h₂.1)

lemma Cone.control (h₁: Cone z a c) (h₂: Cone z c b) (hab:Cone z a b)
    (hz:0< z.im): dotR a b≤Complex.normSq (a+c+b) := by
  rcases le_or_gt (dotR a b) 0 with h|h
  · exact h.trans (Complex.normSq_nonneg _)
  obtain ⟨h1,h2⟩ := Cone.dot h₁ h₂ hab hz h
  have he: Complex.normSq (a+c+b) =
      Complex.normSq a+Complex.normSq c+Complex.normSq b +
      2*(dotR a c+dotR c b+dotR a b) := by
    simp [dotR,Complex.normSq_apply,Complex.mul_re]
    ring
  linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg c,Complex.normSq_nonneg b]

-- A row cut at a tie contains that entry twice, once with multiplier z.
-- Compare two cuts by collecting the ties a and b, the entries c between
-- them, and the common outside contribution u.
lemma Cone.sweep (hz:0< z.im) (hac:Cone z a c) (hcb:Cone z c b)
    (hab:Cone z a b) (hau:Cone z a u) (hbu:Cone z b u) (hcu:Cone z c u) :
    0≤ wedge (u+(1+z)*a+c+b) (u+z*a+z*c+(1+z)*b) := by
  have hid: wedge (u+(1+z)*a+c+b) (u+z*a+z*c+(1+z)*b) =
      wedge (a+c) u+wedge u (z*(c+b)) +
      z.im*(Complex.normSq (a+c+b) - dotR a b) +
      Complex.normSq z*wedge a c+wedge c b +
      (Complex.normSq z+1+z.re)*wedge a b := by
    simp [wedge,dotR,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  have hz': 0≤Complex.normSq z+1+z.re := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re+1/2), sq_nonneg z.im]
  rw [hid]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (hau.add_left hcu).1 (hcu.add_left hbu).2)
    (mul_nonneg hz.le (sub_nonneg.mpr (Cone.control hac hcb hab hz))))
    (mul_nonneg (Complex.normSq_nonneg _) hac.1)) hcb.1) (mul_nonneg hz' hab.1)

lemma Cone.cuts (hz:0< z.im) (hac:Cone z a c) (hcb:Cone z c b)
    (hab:Cone z a b) (hau:Cone z a u) (hbu:Cone z b u) (hcu:Cone z c u) :
    Cone z (u+(1+z)*a+c+b) (u+z*a+z*c+(1+z)*b) := by
  refine ⟨Cone.sweep hz hac hcb hab hau hbu hcu,?_⟩
  have h := Cone.sweep hz hbu hau.rotate hab.rotate hcb.rotate hac.scale hcu.rotate
  rw [show u+z*a+z*c+(1+z)*b=z*c+(1+z)*b+u+z*a by ring,
    show z*(u+(1+z)*a+c+b)=z*c+z*b+z*u+(1+z)*(z*a) by ring]
  exact h

lemma Cone.nz (h:Cone z a b) (hz:0< z.im) (ha:a≠0 ∨ b≠0) :
    b+z*a≠0 := by
  intro he
  have hn: a≠0 := by
    intro he'
    rw [he',mul_zero,add_zero] at he
    exact ha.elim (· he') (· he)
  have hb := h.1
  rw [eq_neg_of_add_eq_zero_left he,show wedge a (-(z*a))=-wedge a (z*a) by simp [wedge],
    wedge_self] at hb
  exact (neg_neg_of_pos (mul_pos hz (Complex.normSq_pos.mpr hn))).not_ge hb

variable {ι:Type} [Fintype ι] {g:ι → ℚ} {f:ι → ℂ}

structure Coherent (z:ℂ) (g:ι → ℚ) (f:ι → ℂ): Prop where
  nz: ∀ i, f i≠0
  pair: ∀ i j, g i≤ g j → Cone z (f i) (f j)

noncomputable def band (g:ι → ℚ) (f:ι → ℂ) (P:ℚ → Prop) [DecidablePred P]: ℂ :=
  ∑ i∈univ.filter (fun i => P (g i)), f i

noncomputable def nextVal (z:ℂ) (g:ι → ℚ) (f:ι → ℂ) (x:ℚ): ℂ :=
  ∑ i, (if g i< x then z else if g i=x then 1+z else 1)*f i

omit [Fintype ι] in
lemma wedge_sum (s:Finset ι) (f:ι → ℂ) (x:ℂ) :
    wedge x (∑ i∈s, f i)=∑ i∈s, wedge x (f i) := by
  simp [wedge,sum_mul]

omit [Fintype ι] in
lemma sum_wedge (s:Finset ι) (f:ι → ℂ) (x:ℂ) :
    wedge (∑ i∈s, f i) x=∑ i∈s, wedge (f i) x := by
  simp [wedge,Finset.mul_sum]

lemma Coherent.bands (h:Coherent z g f) {P Q:ℚ → Prop} [DecidablePred P] [DecidablePred Q]
    (hord:∀ x y, P x → Q y → x≤ y): Cone z (band g f P) (band g f Q) := by
  unfold band
  constructor
  · rw [sum_wedge]
    refine sum_nonneg fun i hi => ?_
    rw [wedge_sum]
    exact sum_nonneg fun j hj =>
      (h.pair i j (hord _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2)).1
  · rw [mul_sum,sum_wedge]
    refine sum_nonneg fun j hj => ?_
    rw [wedge_sum]
    exact sum_nonneg fun i hi =>
      (h.pair i j (hord _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2)).2

lemma Coherent.nonzero (h:Coherent z g f) (hz:0< z.im)
    {P:ℚ → Prop} [DecidablePred P] (hp:∃ i, P (g i)): band g f P≠0 := by
  let s := univ.filter (fun i => P (g i))
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj,hmin⟩ := exists_min_image s g
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hh: 0< wedge (band g f P) (z*f j) := by
    unfold band
    rw [sum_wedge]
    refine sum_pos' (fun k hk => (h.pair j k (hmin k hk)).2) ⟨j,hj,?_⟩
    rw [wedge_self]
    exact mul_pos hz (Complex.normSq_pos.mpr (h.nz _))
  intro he
  rw [he] at hh
  simp [wedge] at hh

lemma Coherent.next_nz [Nonempty ι] (h:Coherent z g f) (hz:0< z.im)
    (x:ℚ): nextVal z g f x≠0 := by
  have he: nextVal z g f x =
      band g f (fun t => x≤ t)+z*band g f (fun t => t≤ x) := by
    unfold nextVal band
    rw [sum_filter,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (g i) x with hi|hi|hi
    · simp [hi,hi.le,hi.not_ge]
    · simp [hi,add_mul]
    · simp [hi.le,hi.not_ge,hi.ne',hi.not_gt]
  rw [he]
  apply Cone.nz (h.bands fun _ _ h1 h2 => h1.trans h2) hz
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (le_total (g i) x).imp (fun hi => h.nonzero hz ⟨i,hi⟩) (fun hi => h.nonzero hz ⟨i,hi⟩)

lemma Coherent.next_pair (h:Coherent z g f) (hz:0< z.im)
    {x y:ℚ} (hxy:x≤ y): Cone z (nextVal z g f x) (nextVal z g f y) := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact Cone.id hz _
  let L := band g f (fun t => t< x)
  let A := band g f (fun t => t=x)
  let C := band g f (fun t => x< t ∧ t< y)
  let B := band g f (fun t => t=y)
  let R := band g f (fun t => y< t)
  have he: nextVal z g f x=(R+z*L)+(1+z)*A+C+B ∧
      nextVal z g f y=(R+z*L)+z*A+z*C+(1+z)*B := by
    unfold nextVal L A C B R band
    constructor <;> simp only [sum_filter,mul_sum,← sum_add_distrib] <;>
      refine sum_congr rfl fun i _ => ?_
    all_goals
      rcases lt_trichotomy (g i) x with h1|h1|h1
      · have h2 := h1.trans hxy
        simp [h1,h1.not_gt,h1.ne,h2,h2.not_gt,h2.ne]
      · simp [h1,hxy,hxy.ne,hxy.not_gt]
      · rcases lt_trichotomy (g i) y with h2|h2|h2
        · simp [h1,h1.not_gt,h1.ne',h2,h2.not_gt,h2.ne]
        · simp [h2,hxy,hxy.ne',hxy.not_gt]
        · simp [h1,h1.not_gt,h1.ne',h2,h2.not_gt,h2.ne']
  rw [he.1,he.2]
  apply Cone.cuts hz
  · exact h.bands fun u v hu hv => by change u=x at hu; exact hu.le.trans hv.1.le
  · exact h.bands fun u v hu hv => by change v=y at hv; exact hu.2.le.trans hv.ge
  · exact h.bands fun u v hu hv => by change u=x at hu; change v=y at hv; linarith
  · exact (h.bands (P:=fun t => t=x) (Q:=fun t => y< t) (by intros; linarith)).add_right
      (h.bands (P:=fun t => t< x) (Q:=fun t => t=x) (by intros; linarith)).rotate
  · exact (h.bands (P:=fun t => t=y) (Q:=fun t => y< t) (by intros; linarith)).add_right
      (h.bands (P:=fun t => t< x) (Q:=fun t => t=y) (by intros; linarith)).rotate
  · exact (h.bands (P:=fun t => x< t ∧ t< y) (Q:=fun t => y< t)
      (fun _ _ hu hv => hu.2.le.trans hv.le)).add_right
      (h.bands (P:=fun t => t< x) (Q:=fun t => x< t ∧ t< y)
        (fun _ _ hu hv => hu.le.trans hv.1.le)).rotate

noncomputable def evR (w:ℂ): ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom w
lemma evR_conj (w:ℂ) (p:ℝ[X]): evR (conj w) p=conj (evR w p) := by
  change eval₂ Complex.ofRealHom (conj w) p=conj (eval₂ Complex.ofRealHom w p)
  simp [eval₂_eq_sum_range]

lemma splits_of_upper {p:ℝ[X]} (h:∀ w: ℂ, 0< w.im → evR w p≠0): p.Splits := by
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro w hw
  have he := (Polynomial.mem_roots'.mp hw).2
  rw [IsRoot,eval_map] at he
  have he': evR w p=0 := he
  have hi: w.im=0 := by
    rcases lt_trichotomy 0 w.im with hp|hp|hp
    · exact (h w hp he').elim
    · exact hp.symm
    · apply (h (conj w) (by simpa using hp)).elim
      rw [evR_conj,he',map_zero]
  exact ⟨w.re,by simpa [hi] using Complex.re_add_im w⟩

noncomputable def argSum (w:ℂ): List ℝ → ℝ
  | [] => 0
  | r :: l => (w-r).arg+argSum w l

lemma wave_list (hz:0< z.im) (l:List ℝ) :
    ∃ m: ℝ, 0< m ∧ (l.map (fun r:ℝ => z-r)).prod =
      (m:ℂ)*Complex.exp (argSum z l*Complex.I) := by
  induction l with
  | nil => exact ⟨1,by norm_num,by simp [argSum]⟩
  | cons r t ih =>
    obtain ⟨m,hm,he⟩ := ih
    have hn: z-(r:ℂ)≠0 := by
      intro he'
      rw [sub_eq_zero.mp he',Complex.ofReal_im] at hz
      exact lt_irrefl _ hz
    refine ⟨‖z-(r:ℂ)‖*m,mul_pos (norm_pos_iff.mpr hn) hm,?_⟩
    rw [List.map_cons,List.prod_cons,he,Complex.ofReal_mul,argSum,Complex.ofReal_add,
      add_mul,Complex.exp_add,mul_mul_mul_comm,Complex.norm_mul_exp_arg_mul_I]

lemma wave_poly {p:ℝ[X]} (hp:p.Splits) (hpos:0< p.leadingCoeff) (hz:0< z.im) :
    ∃ m: ℝ, 0< m ∧ evR z p =
      (m:ℂ)*Complex.exp (argSum z (pa_rootsDesc p)*Complex.I) := by
  have he := congrArg (eval₂ Complex.ofRealHom z) hp.eq_prod_roots
  rw [eval₂_mul,eval₂_C,eval₂_multiset_prod,Multiset.map_map] at he
  have hlist: (↑(pa_rootsDesc p): Multiset ℝ)=p.roots := by
    rw [pa_rootsDesc,Multiset.coe_reverse,Multiset.sort_eq]
  rw [← hlist,Multiset.map_coe,Multiset.prod_coe] at he
  simp only [Function.comp_def,eval₂_sub,eval₂_X,eval₂_C] at he
  obtain ⟨m,hm,hmz⟩ := wave_list hz (pa_rootsDesc p)
  refine ⟨p.leadingCoeff*m,mul_pos hpos hm,?_⟩
  rw [Complex.ofReal_mul,mul_assoc,← hmz]
  exact he

lemma phase_sign {p q:ℝ[X]} (hp:p.Splits) (hq:q.Splits)
    (hp':0< p.leadingCoeff) (hq':0< q.leadingCoeff)
    (hz:0< z.im) (h:0≤ wedge (evR z p) (evR z q)) :
    0≤Real.sin (argSum z (pa_rootsDesc q) - argSum z (pa_rootsDesc p)) := by
  obtain ⟨m,hm,he⟩ := wave_poly hp hp' hz
  obtain ⟨n,hn,hf⟩ := wave_poly hq hq' hz
  rw [he,hf] at h
  apply nonneg_of_mul_nonneg_right _ (mul_pos hm hn)
  rw [Real.sin_sub]
  simp only [wedge,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h
  linarith only [h]

noncomputable def above (x:ℝ): List ℝ → ℕ
  | [] => 0
  | r :: l => (if x< r then 1 else 0)+above x l

lemma arg_at_real (x:ℝ) (l:List ℝ) :
    argSum x l=(above x l:ℝ)*Real.pi := by
  induction l with
  | nil => simp [argSum,above]
  | cons r t ih =>
    rw [argSum,above,← Complex.ofReal_sub,ih]
    rcases lt_or_ge x r with h|h
    · rw [ite_eq_left h,Complex.arg_ofReal_of_neg (sub_neg.mpr h)]
      push_cast
      ring
    · rw [ite_eq_right h.not_gt,Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr h)]
      simp

lemma above_nil {x:ℝ} {l:List ℝ} (h:∀ r∈l, r≤ x): above x l=0 := by
  induction l with
  | nil => rfl
  | cons r t ih =>
    rw [above,ite_eq_right (h _ (List.mem_cons_self)).not_gt,zero_add]
    exact ih fun _ hr => h _ (List.mem_cons_of_mem _ hr)

lemma away_right (x:ℝ) (l:List ℝ) :
    ∃ y: ℝ, x< y ∧ ∀ r∈l, r≤ x ∨ y< r := by
  induction l with
  | nil => exact ⟨x+1,by linarith,by simp⟩
  | cons r t ih =>
    obtain ⟨y,hy,he⟩ := ih
    rcases le_or_gt r x with h|h
    · exact ⟨y,hy,by simpa [h] using he⟩
    refine ⟨min y ((x+r)/2),lt_min hy (by linarith),?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    exact (he a ha).imp_right ((min_le_left _ _).trans_lt ·)

lemma away_eq {x y:ℝ} {l:List ℝ} (hy:x< y) (he:∀ r∈l, r≤ x ∨ y< r) :
    above y l=above x l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := he a List.mem_cons_self
    have hh: y< a ↔ x< a := ⟨hy.trans,fun h => ha.resolve_left h.not_ge⟩
    rw [above,above,if_congr hh rfl rfl,ih (fun _ hr => he _ (List.mem_cons_of_mem _ hr))]

noncomputable def arcZ (u x t:ℝ): ℂ :=
  ((1-t)*u+t*x: ℝ)+((t*(1-t):ℝ):ℂ)*Complex.I

lemma rootArc_zero (u x:ℝ): arcZ u x 0=u := by simp [arcZ]
lemma rootArc_one (u x:ℝ): arcZ u x 1=x := by simp [arcZ]

lemma rootArc_pos {u x t:ℝ} (ht:t∈Set.Ioo (0:ℝ) 1): 0<(arcZ u x t).im := by
  simpa [arcZ] using mul_pos ht.1 (sub_pos.mpr ht.2)

lemma arc_cont {u x:ℝ} {l:List ℝ} (hu:∀ r∈l, r< u) (hx:∀ r∈l, x≠r) :
    ContinuousOn (fun t => argSum (arcZ u x t) l) (Set.Icc (0:ℝ) 1) := by
  induction l with
  | nil => exact continuousOn_const
  | cons r l ih =>
    have hr := hu r List.mem_cons_self
    have hxr := hx r List.mem_cons_self
    have hc: Continuous (fun t => arcZ u x t - (r:ℂ)) := by unfold arcZ; fun_prop
    have hn (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 1): arcZ u x t - (r:ℂ)≠0 := by
      rcases ht.1.eq_or_lt with he|h1
      · rw [← he,rootArc_zero,← Complex.ofReal_sub]
        exact_mod_cast (sub_pos.mpr hr).ne'
      rcases ht.2.eq_or_lt with he|h2
      · rw [he,rootArc_one]
        exact sub_ne_zero.mpr (by exact_mod_cast hxr)
      intro he
      have hh := rootArc_pos (u:=u) (x:=x) (show t∈Set.Ioo (0:ℝ) 1 from ⟨h1,h2⟩)
      rw [sub_eq_zero.mp he,Complex.ofReal_im] at hh
      exact lt_irrefl _ hh
    simp only [argSum]
    refine ContinuousOn.add ?_ (ih (fun a ha => hu a (by simp [ha])) (fun a ha => hx a (by simp [ha])))
    have hd := Complex.continuous_re.comp hc
    have ht := hd.continuousOn.div hc.norm.continuousOn
      (fun t ht => norm_ne_zero_iff.mpr (hn t ht))
    refine (Real.continuous_arccos.comp_continuousOn ht).congr fun t ht => ?_
    exact Complex.arg_of_im_nonneg_of_ne_zero
      (by simpa [arcZ] using mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (hn t ht)

-- Along the upper arc a continuous difference of phases starts at zero.
-- It cannot cross -π/2 or 3π/2 while its sine remains nonnegative.
lemma number_bounds (F:ℝ → ℝ) (hF:ContinuousOn F (Set.Icc 0 1))
    (h0:F 0=0) (hs:∀ t∈Set.Ioo (0:ℝ) 1, 0≤Real.sin (F t))
    (i j:ℕ) (h1:F 1=i*Real.pi - j*Real.pi) :
    j≤ i ∧ i≤ j+1 := by
  have hp := Real.pi_pos
  constructor
  · by_contra! hh
    have hh': (i:ℝ)+1≤ j := by exact_mod_cast hh
    have hl: -(Real.pi/2)∈Set.Ioo (F 1) (F 0) := by
      constructor <;> linarith [mul_le_mul_of_nonneg_right hh' hp.le]
    obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' zero_le_one hF hl
    have ht' := hs t ht
    rw [he,Real.sin_neg,Real.sin_pi_div_two] at ht'
    norm_num at ht'
  · by_contra! hh
    have hh': (j:ℝ)+1+1≤ i := by exact_mod_cast hh
    have hl: Real.pi/2+Real.pi∈Set.Ioo (F 0) (F 1) := by
      constructor <;> linarith [mul_le_mul_of_nonneg_right hh' hp.le]
    obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one hF hl
    have ht' := hs t ht
    rw [he,Real.sin_add_pi,Real.sin_pi_div_two] at ht'
    norm_num at ht'

lemma phase_counts {l t:List ℝ}
    (h:∀ w: ℂ, 0< w.im → 0≤Real.sin (argSum w l - argSum w t)) (x:ℝ) :
    above x t≤ above x l ∧ above x l≤ above x t+1 := by
  obtain ⟨u,hu⟩ := (List.finite_toSet (l++t)).bddAbove
  obtain ⟨y,hy,haway⟩ := away_right x (l++t)
  have haux (L:List ℝ) (hL:∀ a∈L, a∈l++t) :
      ContinuousOn (fun s => argSum (arcZ (u+1) y s) L) (Set.Icc (0:ℝ) 1) ∧
      above (u+1) L=0 ∧ above y L=above x L := by
    have ha (a) (ha:a∈L): a< u+1 := by
      have: a≤ u := hu (hL _ ha)
      linarith
    have hb (a) (ha:a∈L) := haway _ (hL _ ha)
    refine ⟨arc_cont ha ?_, above_nil (fun r hr => (ha r hr).le), away_eq hy hb⟩
    intro a ha'
    rcases hb a ha' with hh|hh
    · exact (hh.trans_lt hy).ne'
    · exact hh.ne
  obtain ⟨h1,hl,hl'⟩ := haux l (fun a ha => List.mem_append_left _ ha)
  obtain ⟨h2,ht,ht'⟩ := haux t (fun a ha => List.mem_append_right _ ha)
  refine number_bounds _ (h1.sub h2) ?_ (fun s hs => h _ (rootArc_pos hs)) _ _ ?_
  · change argSum (arcZ (u+1) y 0) l - argSum (arcZ (u+1) y 0) t=0
    rw [rootArc_zero,arg_at_real,arg_at_real,hl,ht,sub_self]
  · simp [rootArc_one,arg_at_real,hl',ht']

lemma zip_succ (a:ℝ) (l t:List ℝ): pa_zipAlt (a::l) t=a :: pa_zipAlt t l := by
  induction l generalizing a t with
  | nil => cases t <;> simp [pa_zipAlt]
  | cons x l ih =>
    cases t with
    | nil => rfl
    | cons b t => simp only [pa_zipAlt,ih]

lemma zip_count (n:ℕ) (l t:List ℝ) (hn:l.length+t.length≤ n)
    (hl:l.Pairwise (· ≥ ·)) (ht:t.Pairwise (· ≥ ·))
    (h:∀ x, above x t≤ above x l ∧ above x l≤ above x t+1) :
    (t.length=l.length ∨ t.length+1=l.length) ∧ pa_chainGe (pa_zipAlt l t) := by
  induction n generalizing l t with
  | zero =>
    have h1: l=[] := List.length_eq_zero_iff.mp (by omega)
    have h2: t=[] := List.length_eq_zero_iff.mp (by omega)
    simp [h1,h2,pa_zipAlt,pa_chainGe]
  | succ n ih =>
    cases l with
    | nil =>
      cases t with
      | nil => simp [pa_zipAlt,pa_chainGe]
      | cons b t =>
        have he := (h (b-1)).1
        simp [above,show b-1< b by linarith] at he
    | cons a l =>
      obtain ⟨ha,hl'⟩ := List.pairwise_cons.mp hl
      have hb (x) (hx:x∈t): x≤ a := by
        cases t with
        | nil => simp at hx
        | cons b t =>
          have hb: b≤ a := by
            by_contra! hh
            have he := (h a).1
            rw [above_nil (l:=a::l) (by
              intro r hr
              rcases List.mem_cons.mp hr with rfl|hr
              · exact le_rfl
              exact ha r hr),above,ite_eq_left hh] at he
            omega
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hb
          exact le_trans ((List.pairwise_cons.mp ht).1 _ hx) hb
      have he (x:ℝ) :
          above x l≤ above x t ∧ above x t≤ above x l+1 := by
        rcases lt_or_ge x a with hx|hx
        · have h' := h x
          rw [above,ite_eq_left hx] at h'
          omega
        · rw [above_nil (l:=l) (fun i hi => le_trans (ha i hi) hx),
            above_nil (l:=t) (fun i hi => (hb i hi).trans hx)]
          simp
      obtain ⟨hlen,hchain⟩ := ih t l (by simp only [List.length_cons] at hn; omega) ht hl' he
      constructor
      · simp only [List.length_cons]
        omega
      rw [zip_succ]
      cases t with
      | nil =>
        have: l=[] := by
          simpa using hlen
        simp [this,pa_zipAlt,pa_chainGe]
      | cons b t =>
        rw [zip_succ] at hchain ⊢
        exact ⟨hb b List.mem_cons_self,hchain⟩

lemma interlaces_of_phase {p q:ℝ[X]} (hp:p.Splits) (hq:q.Splits)
    (hp':0< p.leadingCoeff) (hq':0< q.leadingCoeff)
    (h:∀ w: ℂ, 0< w.im → 0≤ wedge (evR w p) (evR w q)): pa_Interlaces p q := by
  refine Or.inr (Or.inr ⟨leadingCoeff_ne_zero.mp hp'.ne',leadingCoeff_ne_zero.mp hq'.ne',
    hq,hp,hq',hp',?_⟩)
  have hs (f:ℝ[X]): (pa_rootsDesc f).Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr (Multiset.pairwise_sort f.roots (·≤·))
  exact zip_count _ _ _ le_rfl (hs q) (hs p)
    (phase_counts (fun w hw => phase_sign hp hq hp' hq' hw (h w hw)))

noncomputable def residue (r i:ℕ): ℤ[X] →+ ℤ[X] where
  toFun := pa_partZ r i
  map_zero' := by simp [pa_partZ]
  map_add' p q := by
    unfold pa_partZ
    apply sum_add_index
    · intro a
      simp
    · intro a b c
      split_ifs <;> simp

lemma part_monomial (r i m:ℕ) (a:ℤ) :
    residue r i (monomial m a) =
      if m%r=i then monomial (m/r) a else 0 := by
  change pa_partZ r i _=_
  rw [pa_partZ,sum_monomial_index _ _ (by simp)]

lemma increment (r i m k:ℕ) (hr:0< r) (hk:k< r) (a:ℤ) :
    residue r i (monomial (m+k) a) =
    if m%r+k< r then
      if m%r+k=i then monomial (m/r) a else 0
    else if m%r+k-r=i then monomial (m/r+1) a else 0 := by
  rw [part_monomial]
  have hm := Nat.mod_lt m hr
  have he := Nat.mod_add_div m r
  by_cases h: m%r+k< r
  · have h1: m+k=m%r+k+r*(m/r) := by omega
    rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt h,zero_add,ite_eq_left h]
  · have h1: m+k=m%r+k-r+r*(m/r+1) := by rw [mul_add,mul_one]; omega
    have h2: m%r+k-r< r := by omega
    rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h2,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt h2,zero_add,ite_eq_right h]

noncomputable def diagWt (j i:ℕ): ℤ[X] :=
  if i< j then X else if i=j then 1+X else 1

lemma residue_monomial (r i m:ℕ) (hr:0< r) (hi:i< r) (a:ℤ) :
    residue r i ((∑ j∈range (r+1), X^j)*monomial m a) =
      diagWt (m%r) i*monomial (m/r) a := by
  rw [sum_mul,map_sum,sum_range_succ,X_pow_mul_monomial,part_monomial,
    Nat.add_mod_right,Nat.add_div_right _ hr]
  simp only [X_pow_mul_monomial]
  let k := if i< m%r then i+r-m%r else i-m%r
  have hm := Nat.mod_lt m hr
  have hk: k< r := by unfold k; split_ifs <;> omega
  rw [sum_eq_single k]
  · rw [increment _ _ _ _ hr hk]
    unfold k diagWt
    split_ifs <;> first | (exfalso; omega) | simp [add_mul,X_mul_monomial]
  · intro j hj hj'
    rw [increment _ _ _ _ hr (mem_range.mp hj)]
    rw [mem_range] at hj
    have h0: m%r+j≠i := by
      intro h
      apply hj'
      unfold k
      split_ifs <;> omega
    have h1: ¬m%r+j< r → m%r+j-r≠i := by
      intro h h'
      apply hj'
      unfold k
      split_ifs <;> omega
    split_ifs <;> first | rfl | (exfalso; tauto)
  · intro hn
    exact (hn (mem_range.mpr hk)).elim

lemma residue_row (r:ℕ) (i:Fin r) (p:ℤ[X]) :
    residue r i ((∑ j∈range (r+1), X^j)*p) =
      ∑ k: Fin r, diagWt k i*residue r k p := by
  have hr: 0< r := Nat.zero_le _ |>.trans_lt i.isLt
  conv => lhs; rw [as_sum_support p]
  rw [mul_sum,map_sum]
  conv => rhs; arg 2; ext; rw [as_sum_support p,map_sum,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun m _ => ?_
  let k: Fin r := ⟨m%r,Nat.mod_lt _ hr⟩
  rw [residue_monomial _ _ _ hr i.isLt,sum_eq_single k]
  · rw [part_monomial,ite_eq_left rfl]
  · intro j _ hj
    rw [part_monomial,ite_eq_right (fun h => hj (Fin.ext h.symm)),mul_zero]
  · simp

noncomputable def evZ (w:ℂ) := (evR w).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

noncomputable def packet {r:ℕ} (p:ℤ[X]) (i:Fin r) := residue r (r-1-i.val) p

def rankQ {r:ℕ} (i:Fin r): ℚ := i.val

lemma rev_index {r:ℕ} (i:Fin r): (Fin.revPerm i).val=r-1-i.val := by
  change i.rev.val=_
  rw [Fin.val_rev]
  omega

lemma packet_apply {r:ℕ} (i:Fin r) (p:ℤ[X]) (w:ℂ) :
    evZ w (packet ((∑ j∈range (r+1), X^j)*p) i) =
      nextVal w rankQ (fun j:Fin r => evZ w (packet p j)) (rankQ i) := by
  rw [packet,← rev_index,residue_row,← Equiv.sum_comp Fin.revPerm,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,rev_index,rev_index]
  unfold packet
  congr 1
  have hx: evZ w X=w := by
    change evR w (Polynomial.map _ X)=w
    rw [map_X]
    exact eval₂_X _ _
  have hl: rankQ j< rankQ i ↔ j.val< i.val := by unfold rankQ; norm_cast
  have he: rankQ j=rankQ i ↔ j.val=i.val := by unfold rankQ; norm_cast
  rw [diagWt,if_congr hl rfl rfl,if_congr he rfl rfl]
  split_ifs <;> first | (exfalso; omega) | simp [hx]



lemma recover (hr:0< r) (i j:Fin r) (p:ℤ[X]) :
    residue r i (X^j.val*p.comp (X^r))=if j=i then p else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,mul_add,map_add,hp,hq]
    split_ifs <;> simp
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,← pow_mul,
      mul_left_comm,← pow_add,C_mul_X_pow_eq_monomial,part_monomial,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt j.isLt,zero_add,C_mul_X_pow_eq_monomial]
    simp only [Fin.ext_iff]

lemma recover_sum (hr:0< r) (i:Fin r) (h:Fin r → ℤ[X]) :
    residue r i (∑ j, X^j.val*(h j).comp (X^r))=h i := by
  rw [map_sum]
  simp_rw [recover hr]
  simp

lemma residue_one (r i:ℕ): residue r i 1=if i=0 then 1 else 0 := by
  have he := part_monomial r i 0 1
  simpa [eq_comm] using he

noncomputable def pieces (r n:ℕ) := (∑ j∈range (r+1), (X:ℤ[X])^j)^n

lemma pos_packet (n:ℕ) (i:Fin r) (k:ℕ) :
    0≤(pa_toRealZ (packet (pieces r n) i)).coeff k := by
  rw [pa_toRealZ,coeff_map,packet,pieces,grid_poly,map_sum,finsetSum_coeff]
  simp only [Int.coe_castRingHom]
  rw [Int.cast_sum]
  refine sum_nonneg fun x _ => ?_
  rw [X_pow_eq_monomial,part_monomial]
  split_ifs
  · rw [coeff_monomial,Finsupp.single_apply]; split_ifs <;> norm_num
  simp

lemma coherent_pieces (hr:0< r) (hz:0< z.im) (n:ℕ) :
    Coherent z rankQ (fun i:Fin r => evZ z (packet (pieces r (n+1)) i)) := by
  induction n with
  | zero =>
    have he (i:Fin r): evZ z (packet (pieces r 1) i) =
        if i.val=r-1 then 1+z else 1 := by
      rw [pieces,pow_one,packet,← mul_one (∑ j∈range (r+1), (X:ℤ[X])^j),residue_row r
        (⟨r-1-i.val,by omega⟩:Fin r),sum_eq_single (⟨0,hr⟩:Fin r)]
      · have hx: evZ z X=z := by
          change evR z (Polynomial.map _ X)=_
          rw [map_X]
          exact eval₂_X _ _
        simp only [diagWt,residue_one]
        split_ifs <;> first | (exfalso; omega) | simp [hx]
      · intro j _ hj
        rw [residue_one,ite_eq_right (fun h => hj (Fin.ext h)),mul_zero]
      · simp
    constructor
    · intro i
      rw [he]
      split_ifs
      · exact (Cone.id hz 1).nz hz (Or.inl one_ne_zero) |>.imp (by simp)
      exact one_ne_zero
    · intro i j hij
      have hl: i.val≤ j.val := by unfold rankQ at hij; exact_mod_cast hij
      rw [he,he]
      split_ifs <;> first | exact Cone.id hz _ | (exfalso; omega) |
        simpa using (Cone.id hz 1).add_right (Cone.id hz 1).rotate
  | succ n ih =>
    have: Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
    simp only [pieces,pow_succ' _ (n+1),packet_apply]
    exact ⟨fun i => ih.next_nz hz _,fun i j h => ih.next_pair hz h⟩

lemma part_interlace (hr:0< r) (n:ℕ) :
    pa_InterlacingFam (fun i:Fin r => pa_toRealZ (packet (pieces r n) i)) ∧
      (pa_toRealZ (residue r 0 (pieces r n))).Splits := by
  cases n with
  | zero =>
    constructor
    · intro i j hij
      simp only [pieces,pow_zero,packet,residue_one,pa_toRealZ]
      refine Or.inl ⟨?_,?_⟩
      · rw [ite_eq_right (by omega),Polynomial.map_zero]
      split_ifs <;> simp
    simp [pieces,residue_one,pa_toRealZ]
  | succ n =>
    have hs (i:Fin r) := splits_of_upper (p:=pa_toRealZ (packet (pieces r (n+1)) i))
      (fun w hw => (coherent_pieces hr hw n).nz i)
    have hl (i:Fin r): 0<(pa_toRealZ (packet (pieces r (n+1)) i)).leadingCoeff := by
      refine lt_of_le_of_ne (pos_packet _ _ _) (Ne.symm (leadingCoeff_ne_zero.mpr ?_))
      intro he
      have hh: evR Complex.I (pa_toRealZ (packet (pieces r (n+1)) i))≠0 :=
        (coherent_pieces hr (z:=Complex.I) (by simp) n).nz i
      exact hh (by rw [he,map_zero])
    constructor
    · intro i j hij
      refine interlaces_of_phase (hs i) (hs j) (hl i) (hl j) fun w hw => ?_
      exact ((coherent_pieces hr hw n).pair i j (by unfold rankQ; exact_mod_cast hij.le)).1
    simpa [packet] using hs ⟨r-1,by omega⟩

theorem prove_claim_3: claim_3 := by
  intro r n h hr he
  have heq (i:Fin r): h i=residue r i (pieces r n) := by
    rw [pieces,he,recover_sum hr]
  simp only [heq]
  obtain ⟨ha,hb⟩ := part_interlace hr n
  refine ⟨ha,?_,hb⟩
  rw [h_equality _ _ hr]
  change pa_Er r _=pa_partZ r 0 _
  simp only [pa_Er,pa_partZ,Nat.dvd_iff_mod_eq_zero,pieces]

end Sub.S8368
