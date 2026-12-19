import Mathlib
import Audit.A7293

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8358

open Audit.A7293

open Polynomial Finset
open scoped ComplexConjugate

noncomputable def wedge (a b : ℂ) : ℝ := (b * conj a).im
noncomputable def pairing (a b : ℂ) : ℝ := (b * conj a).re

def Cone (z a b : ℂ) : Prop := 0 ≤ wedge a b ∧ 0 ≤ wedge b (z*a)

variable {z a b c u v : ℂ}

lemma wedge_aux (x y t : ℂ) :
    wedge x (t*y) = t.re * wedge x y + t.im * pairing x y := by
  unfold wedge pairing
  rw [mul_assoc,Complex.mul_im]

lemma wedge_flip (x y : ℂ) : wedge x y = - wedge y x := by
  simp [wedge,Complex.mul_im]
  ring

lemma pairing_flip (x y : ℂ) : pairing x y = pairing y x := by
  simp [pairing,Complex.mul_re]
  ring

lemma wedge_scale (t x y : ℂ) : wedge (t*x) (t*y) = Complex.normSq t * wedge x y := by
  simp [wedge,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

lemma wedge_self (x y : ℂ) : wedge x (y*x) = y.im * Complex.normSq x := by
  simp [wedge,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

lemma wedge_refl (x : ℂ) : wedge x x = 0 := by
  linarith [wedge_flip x x]

lemma wedge_plus (x y t : ℂ) : wedge (x+y) t = wedge x t + wedge y t := by
  simp [wedge,mul_add]

lemma plus_wedge (x y t : ℂ) : wedge t (x+y) = wedge t x + wedge t y := by
  simp [wedge,add_mul]

lemma Cone.id (hz : 0 < z.im) (x : ℂ) : Cone z x x := by
  constructor
  · exact (wedge_refl x).ge
  · rw [wedge_self]
    exact mul_nonneg hz.le (Complex.normSq_nonneg x)

lemma Cone.rotate (h : Cone z a b) : Cone z b (z*a) :=
  ⟨h.2,by rw [wedge_scale]; exact mul_nonneg (Complex.normSq_nonneg z) h.1⟩

lemma Cone.scale (h : Cone z a b) : Cone z (z*a) (z*b) := h.rotate.rotate

lemma Cone.add_left (h₁ : Cone z a b) (h₂ : Cone z c b) : Cone z (a+c) b :=
  ⟨by rw [wedge_plus]; exact add_nonneg h₁.1 h₂.1,
    by rw [mul_add,plus_wedge]; exact add_nonneg h₁.2 h₂.2⟩

lemma Cone.add_right (h₁ : Cone z a b) (h₂ : Cone z a c) : Cone z a (b+c) :=
  ⟨by rw [plus_wedge]; exact add_nonneg h₁.1 h₂.1,
    by rw [wedge_plus]; exact add_nonneg h₁.2 h₂.2⟩

lemma Cone.dot (h₁ : Cone z a c) (h₂ : Cone z c b) (hab : Cone z a b)
    (hz : 0 < z.im) (hp : 0 < pairing a b) : 0 ≤ pairing a c ∧ 0 ≤ pairing c b := by
  have hleft : wedge c b * Complex.normSq a + pairing a b * wedge a c =
      wedge a b * pairing a c := by
    simp [wedge,pairing,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
    ring
  have hright : wedge a c * Complex.normSq b + pairing a b * wedge c b =
      wedge a b * pairing c b := by
    simp [wedge,pairing,Complex.normSq_apply,Complex.mul_im,Complex.mul_re]
    ring
  have h1 := mul_nonneg h₂.1 (Complex.normSq_nonneg a)
  have h2 := mul_nonneg h₁.1 (Complex.normSq_nonneg b)
  rcases hab.1.eq_or_lt with he|he
  · have hx : wedge a c = 0 := by
      apply le_antisymm _ h₁.1
      apply nonpos_of_mul_nonpos_right _ hp
      rw [← he] at hleft
      linarith
    have hy : wedge c b = 0 := by
      apply le_antisymm _ h₂.1
      apply nonpos_of_mul_nonpos_right _ hp
      rw [← he] at hright
      linarith
    have aux {i j : ℂ} (h : Cone z i j) (hw : wedge i j = 0) : 0 ≤ pairing i j := by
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

lemma Cone.control (h₁ : Cone z a c) (h₂ : Cone z c b) (hab : Cone z a b)
    (hz : 0 < z.im) : pairing a b ≤ Complex.normSq (a+c+b) := by
  rcases le_or_gt (pairing a b) 0 with h|h
  · exact h.trans (Complex.normSq_nonneg _)
  obtain ⟨h1,h2⟩ := Cone.dot h₁ h₂ hab hz h
  have he : Complex.normSq (a+c+b) =
      Complex.normSq a + Complex.normSq c + Complex.normSq b +
      2*(pairing a c + pairing c b + pairing a b) := by
    simp [pairing,Complex.normSq_apply,Complex.mul_re]
    ring
  linarith [Complex.normSq_nonneg a,Complex.normSq_nonneg c,Complex.normSq_nonneg b]

-- A row cut at a tie contains that entry twice, once with multiplier z.
-- Compare two cuts by collecting the ties a and b, the entries c between
-- them, and the common outside contribution u.
lemma Cone.sweep (hz : 0 < z.im) (hac : Cone z a c) (hcb : Cone z c b)
    (hab : Cone z a b) (hau : Cone z a u) (hbu : Cone z b u) (hcu : Cone z c u) :
    0 ≤ wedge (u+(1+z)*a+c+b) (u+z*a+z*c+(1+z)*b) := by
  have hid : wedge (u+(1+z)*a+c+b) (u+z*a+z*c+(1+z)*b) =
      wedge (a+c) u + wedge u (z*(c+b)) +
      z.im*(Complex.normSq (a+c+b) - pairing a b) +
      Complex.normSq z * wedge a c + wedge c b +
      (Complex.normSq z + 1 + z.re) * wedge a b := by
    simp [wedge,pairing,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  have hz' : 0 ≤ Complex.normSq z + 1 + z.re := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re + 1/2), sq_nonneg z.im]
  rw [hid]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (hau.add_left hcu).1 (hcu.add_left hbu).2)
    (mul_nonneg hz.le (sub_nonneg.mpr (Cone.control hac hcb hab hz))))
    (mul_nonneg (Complex.normSq_nonneg _) hac.1)) hcb.1) (mul_nonneg hz' hab.1)

lemma Cone.cuts (hz : 0 < z.im) (hac : Cone z a c) (hcb : Cone z c b)
    (hab : Cone z a b) (hau : Cone z a u) (hbu : Cone z b u) (hcu : Cone z c u) :
    Cone z (u+(1+z)*a+c+b) (u+z*a+z*c+(1+z)*b) := by
  refine ⟨Cone.sweep hz hac hcb hab hau hbu hcu,?_⟩
  have h := Cone.sweep hz hbu hau.rotate hab.rotate hcb.rotate hac.scale hcu.rotate
  rw [show u+z*a+z*c+(1+z)*b = z*c+(1+z)*b+u+z*a by ring,
    show z*(u+(1+z)*a+c+b) = z*c+z*b+z*u+(1+z)*(z*a) by ring]
  exact h

lemma Cone.nz (h : Cone z a b) (hz : 0 < z.im) (ha : a ≠ 0 ∨ b ≠ 0) :
    b + z*a ≠ 0 := by
  intro he
  have hn : a ≠ 0 := by
    intro he'
    rw [he',mul_zero,add_zero] at he
    exact ha.elim (· he') (· he)
  have hb := h.1
  rw [eq_neg_of_add_eq_zero_left he,show wedge a (-(z*a)) = -wedge a (z*a) by simp [wedge],
    wedge_self] at hb
  exact (neg_neg_of_pos (mul_pos hz (Complex.normSq_pos.mpr hn))).not_ge hb

variable {ι : Type} [Fintype ι] {g : ι → ℚ} {f : ι → ℂ}

structure Coherent (z : ℂ) (g : ι → ℚ) (f : ι → ℂ) : Prop where
  nz : ∀ i, f i ≠ 0
  pair : ∀ i j, g i ≤ g j → Cone z (f i) (f j)

noncomputable def band (g : ι → ℚ) (f : ι → ℂ) (P : ℚ → Prop) [DecidablePred P] : ℂ :=
  ∑ i ∈ univ.filter (fun i => P (g i)), f i

noncomputable def newValue (z : ℂ) (g : ι → ℚ) (f : ι → ℂ) (x : ℚ) : ℂ :=
  ∑ i, (if g i < x then z else if g i = x then 1+z else 1) * f i

omit [Fintype ι] in
lemma wedge_sum (s : Finset ι) (f : ι → ℂ) (x : ℂ) :
    wedge x (∑ i ∈ s, f i) = ∑ i ∈ s, wedge x (f i) := by
  simp [wedge,Finset.sum_mul]

omit [Fintype ι] in
lemma sum_wedge (s : Finset ι) (f : ι → ℂ) (x : ℂ) :
    wedge (∑ i ∈ s, f i) x = ∑ i ∈ s, wedge (f i) x := by
  simp [wedge,Finset.mul_sum]

lemma Coherent.bands (h : Coherent z g f) {P Q : ℚ → Prop} [DecidablePred P] [DecidablePred Q]
    (hord : ∀ x y, P x → Q y → x ≤ y) : Cone z (band g f P) (band g f Q) := by
  unfold band
  constructor
  · rw [sum_wedge]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [wedge_sum]
    exact Finset.sum_nonneg fun j hj =>
      (h.pair i j (hord _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2)).1
  · rw [mul_sum,sum_wedge]
    refine Finset.sum_nonneg fun j hj => ?_
    rw [wedge_sum]
    exact Finset.sum_nonneg fun i hi =>
      (h.pair i j (hord _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2)).2

lemma Coherent.nonzero (h : Coherent z g f) (hz : 0 < z.im)
    {P : ℚ → Prop} [DecidablePred P] (hp : ∃ i, P (g i)) : band g f P ≠ 0 := by
  let s := univ.filter (fun i => P (g i))
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s g
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hh : 0 < wedge (band g f P) (z*f j) := by
    unfold band
    rw [sum_wedge]
    refine Finset.sum_pos' (fun k hk => (h.pair j k (hmin k hk)).2) ⟨j,hj,?_⟩
    rw [wedge_self]
    exact mul_pos hz (Complex.normSq_pos.mpr (h.nz _))
  intro he
  rw [he] at hh
  simp [wedge] at hh

lemma Coherent.next_nz [Nonempty ι] (h : Coherent z g f) (hz : 0 < z.im)
    (x : ℚ) : newValue z g f x ≠ 0 := by
  have he : newValue z g f x =
      band g f (fun t => x ≤ t) + z*band g f (fun t => t ≤ x) := by
    unfold newValue band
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

lemma Coherent.next_pair (h : Coherent z g f) (hz : 0 < z.im)
    {x y : ℚ} (hxy : x ≤ y) : Cone z (newValue z g f x) (newValue z g f y) := by
  rcases hxy.eq_or_lt with rfl|hxy
  · exact Cone.id hz _
  let L := band g f (fun t => t < x)
  let A := band g f (fun t => t = x)
  let C := band g f (fun t => x < t ∧ t < y)
  let B := band g f (fun t => t = y)
  let R := band g f (fun t => y < t)
  have he : newValue z g f x = (R+z*L)+(1+z)*A+C+B ∧
      newValue z g f y = (R+z*L)+z*A+z*C+(1+z)*B := by
    unfold newValue L A C B R band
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
  · exact h.bands fun u v hu hv => by change u = x at hu; exact hu.le.trans hv.1.le
  · exact h.bands fun u v hu hv => by change v = y at hv; exact hu.2.le.trans hv.ge
  · exact h.bands fun u v hu hv => by change u = x at hu; change v = y at hv; linarith
  · exact (h.bands (P:=fun t => t=x) (Q:=fun t => y<t) (by intros; linarith)).add_right
      (h.bands (P:=fun t => t<x) (Q:=fun t => t=x) (by intros; linarith)).rotate
  · exact (h.bands (P:=fun t => t=y) (Q:=fun t => y<t) (by intros; linarith)).add_right
      (h.bands (P:=fun t => t<x) (Q:=fun t => t=y) (by intros; linarith)).rotate
  · exact (h.bands (P:=fun t => x<t ∧ t<y) (Q:=fun t => y<t)
      (fun _ _ hu hv => hu.2.le.trans hv.le)).add_right
      (h.bands (P:=fun t => t<x) (Q:=fun t => x<t ∧ t<y)
        (fun _ _ hu hv => hu.le.trans hv.1.le)).rotate

noncomputable def evR (w : ℂ) : ℝ[X] →+* ℂ := eval₂RingHom Complex.ofRealHom w
noncomputable def evN (w : ℂ) : ℕ[X] →+* ℂ :=
  (evR w).comp (Polynomial.mapRingHom (Nat.castRingHom ℝ))

lemma evN_X (w : ℂ) : evN w X = w := by
  change evR w (Polynomial.map _ X) = w
  rw [Polynomial.map_X]
  exact eval₂_X _ _

lemma evR_conj (w : ℂ) (p : ℝ[X]) : evR (conj w) p = conj (evR w p) := by
  change eval₂ Complex.ofRealHom (conj w) p = conj (eval₂ Complex.ofRealHom w p)
  simp [eval₂_eq_sum_range]

lemma splits_of_upper {p : ℝ[X]} (h : ∀ w : ℂ, 0 < w.im → evR w p ≠ 0) : p.Splits := by
  apply Polynomial.Splits.of_splits_map Complex.ofRealHom (IsAlgClosed.splits _)
  intro w hw
  have he := (Polynomial.mem_roots'.mp hw).2
  rw [Polynomial.IsRoot,eval_map] at he
  have he' : evR w p = 0 := he
  have hi : w.im = 0 := by
    rcases lt_trichotomy 0 w.im with hp|hp|hp
    · exact (h w hp he').elim
    · exact hp.symm
    · apply (h (conj w) (by simpa using hp)).elim
      rw [evR_conj,he',map_zero]
  exact ⟨w.re,by simpa [hi] using Complex.re_add_im w⟩

lemma leading_of_upper {p : ℕ[X]} (h : ∀ w : ℂ, 0 < w.im → evN w p ≠ 0) :
    0 < (pa_toReal p).leadingCoeff := by
  have hn : p ≠ 0 := by
    intro he
    exact h Complex.I (by simp) (by simp [he])
  have hp := Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hn)
  have hinj : Function.Injective (Nat.castRingHom ℝ) := by
    intro i j hij
    exact_mod_cast (show (i:ℝ)=j from hij)
  rw [pa_toReal, Polynomial.leadingCoeff_map_of_injective hinj]
  exact Nat.cast_pos.mpr hp

noncomputable def argSum (w : ℂ) : List ℝ → ℝ
  | [] => 0
  | r :: l => (w-r).arg + argSum w l

lemma wave_list (hz : 0 < z.im) (l : List ℝ) :
    ∃ m : ℝ, 0 < m ∧ (l.map (fun r : ℝ => z-r)).prod =
      (m:ℂ) * Complex.exp (argSum z l * Complex.I) := by
  induction l with
  | nil => exact ⟨1,by norm_num,by simp [argSum]⟩
  | cons r t ih =>
    obtain ⟨m,hm,he⟩ := ih
    have hn : z-(r:ℂ) ≠ 0 := by
      intro he'
      rw [sub_eq_zero.mp he',Complex.ofReal_im] at hz
      exact lt_irrefl _ hz
    refine ⟨‖z-(r:ℂ)‖*m,mul_pos (norm_pos_iff.mpr hn) hm,?_⟩
    rw [List.map_cons,List.prod_cons,he,Complex.ofReal_mul,argSum,Complex.ofReal_add,
      add_mul,Complex.exp_add,mul_mul_mul_comm,Complex.norm_mul_exp_arg_mul_I]

lemma wave_poly {p : ℝ[X]} (hp : p.Splits) (hpos : 0 < p.leadingCoeff) (hz : 0 < z.im) :
    ∃ m : ℝ, 0 < m ∧ evR z p =
      (m:ℂ) * Complex.exp (argSum z (pa_rootsDesc p) * Complex.I) := by
  have he := congrArg (eval₂ Complex.ofRealHom z) hp.eq_prod_roots
  rw [eval₂_mul,eval₂_C,eval₂_multiset_prod,Multiset.map_map] at he
  have hlist : (↑(pa_rootsDesc p) : Multiset ℝ) = p.roots := by
    rw [pa_rootsDesc,Multiset.coe_reverse,Multiset.sort_eq]
  rw [← hlist,Multiset.map_coe,Multiset.prod_coe] at he
  simp only [Function.comp_def,eval₂_sub,eval₂_X,eval₂_C] at he
  obtain ⟨m,hm,hmz⟩ := wave_list hz (pa_rootsDesc p)
  refine ⟨p.leadingCoeff*m,mul_pos hpos hm,?_⟩
  rw [Complex.ofReal_mul,mul_assoc,← hmz]
  exact he

lemma phase_sign {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hp' : 0 < p.leadingCoeff) (hq' : 0 < q.leadingCoeff)
    (hz : 0 < z.im) (h : 0 ≤ wedge (evR z p) (evR z q)) :
    0 ≤ Real.sin (argSum z (pa_rootsDesc q) - argSum z (pa_rootsDesc p)) := by
  obtain ⟨m,hm,he⟩ := wave_poly hp hp' hz
  obtain ⟨n,hn,hf⟩ := wave_poly hq hq' hz
  rw [he,hf] at h
  apply nonneg_of_mul_nonneg_right _ (mul_pos hm hn)
  rw [Real.sin_sub]
  simp only [wedge,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h
  linarith only [h]

noncomputable def aboveCount (x : ℝ) : List ℝ → ℕ
  | [] => 0
  | r :: l => (if x < r then 1 else 0) + aboveCount x l

lemma arg_at_real (x : ℝ) (l : List ℝ) :
    argSum x l = (aboveCount x l : ℝ) * Real.pi := by
  induction l with
  | nil => simp [argSum,aboveCount]
  | cons r t ih =>
    rw [argSum,aboveCount,← Complex.ofReal_sub,ih]
    rcases lt_or_ge x r with h|h
    · rw [ite_eq_left h,Complex.arg_ofReal_of_neg (sub_neg.mpr h)]
      push_cast
      ring
    · rw [ite_eq_right h.not_gt,Complex.arg_ofReal_of_nonneg (sub_nonneg.mpr h)]
      simp

lemma above_nil {x : ℝ} {l : List ℝ} (h : ∀ r ∈ l, r ≤ x) : aboveCount x l = 0 := by
  induction l with
  | nil => rfl
  | cons r t ih =>
    rw [aboveCount,ite_eq_right (h _ (List.mem_cons_self)).not_gt,zero_add]
    exact ih fun _ hr => h _ (List.mem_cons_of_mem _ hr)

lemma away_right (x : ℝ) (l : List ℝ) :
    ∃ y : ℝ, x < y ∧ ∀ r ∈ l, r ≤ x ∨ y < r := by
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

lemma away_eq {x y : ℝ} {l : List ℝ} (hy : x < y) (he : ∀ r ∈ l, r ≤ x ∨ y < r) :
    aboveCount y l = aboveCount x l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := he a List.mem_cons_self
    have hh : y < a ↔ x < a := ⟨hy.trans,fun h => ha.resolve_left h.not_ge⟩
    rw [aboveCount,aboveCount,if_congr hh rfl rfl,ih (fun _ hr => he _ (List.mem_cons_of_mem _ hr))]

noncomputable def rootArc (u x t : ℝ) : ℂ :=
  ((1-t)*u+t*x : ℝ) + ((t*(1-t):ℝ):ℂ) * Complex.I

lemma rootArc_zero (u x : ℝ) : rootArc u x 0 = u := by simp [rootArc]
lemma rootArc_one (u x : ℝ) : rootArc u x 1 = x := by simp [rootArc]

lemma rootArc_pos {u x t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < (rootArc u x t).im := by
  simpa [rootArc] using mul_pos ht.1 (sub_pos.mpr ht.2)

lemma arc_cont {u x : ℝ} {l : List ℝ} (hu : ∀ r ∈ l, r < u) (hx : ∀ r ∈ l, x ≠ r) :
    ContinuousOn (fun t => argSum (rootArc u x t) l) (Set.Icc (0:ℝ) 1) := by
  induction l with
  | nil => exact continuousOn_const
  | cons r l ih =>
    have hr := hu r List.mem_cons_self
    have hxr := hx r List.mem_cons_self
    have hc : Continuous (fun t => rootArc u x t - (r:ℂ)) := by unfold rootArc; fun_prop
    have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : rootArc u x t - (r:ℂ) ≠ 0 := by
      rcases ht.1.eq_or_lt with he|h1
      · rw [← he,rootArc_zero,← Complex.ofReal_sub]
        exact_mod_cast (sub_pos.mpr hr).ne'
      rcases ht.2.eq_or_lt with he|h2
      · rw [he,rootArc_one]
        exact sub_ne_zero.mpr (by exact_mod_cast hxr)
      intro he
      have hh := rootArc_pos (u:=u) (x:=x) (show t ∈ Set.Ioo (0:ℝ) 1 from ⟨h1,h2⟩)
      rw [sub_eq_zero.mp he,Complex.ofReal_im] at hh
      exact lt_irrefl _ hh
    simp only [argSum]
    refine ContinuousOn.add ?_ (ih (fun a ha => hu a (by simp [ha])) (fun a ha => hx a (by simp [ha])))
    have hd := Complex.continuous_re.comp hc
    have ht := hd.continuousOn.div hc.norm.continuousOn
      (fun t ht => norm_ne_zero_iff.mpr (hn t ht))
    refine (Real.continuous_arccos.comp_continuousOn ht).congr fun t ht => ?_
    exact Complex.arg_of_im_nonneg_of_ne_zero
      (by simpa [rootArc] using mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (hn t ht)

-- Along the upper arc a continuous difference of phases starts at zero.
-- It cannot cross -π/2 or 3π/2 while its sine remains nonnegative.
lemma number_bounds (F : ℝ → ℝ) (hF : ContinuousOn F (Set.Icc 0 1))
    (h0 : F 0 = 0) (hs : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ Real.sin (F t))
    (i j : ℕ) (h1 : F 1 = i*Real.pi - j*Real.pi) :
    j ≤ i ∧ i ≤ j+1 := by
  have hp := Real.pi_pos
  constructor
  · by_contra! hh
    have hh' : (i:ℝ)+1 ≤ j := by exact_mod_cast hh
    have hl : -(Real.pi/2) ∈ Set.Ioo (F 1) (F 0) := by
      constructor <;> linarith [mul_le_mul_of_nonneg_right hh' hp.le]
    obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' zero_le_one hF hl
    have ht' := hs t ht
    rw [he,Real.sin_neg,Real.sin_pi_div_two] at ht'
    norm_num at ht'
  · by_contra! hh
    have hh' : (j:ℝ)+1+1 ≤ i := by exact_mod_cast hh
    have hl : Real.pi/2+Real.pi ∈ Set.Ioo (F 0) (F 1) := by
      constructor <;> linarith [mul_le_mul_of_nonneg_right hh' hp.le]
    obtain ⟨t,ht,he⟩ := intermediate_value_Ioo zero_le_one hF hl
    have ht' := hs t ht
    rw [he,Real.sin_add_pi,Real.sin_pi_div_two] at ht'
    norm_num at ht'

lemma phase_counts {l t : List ℝ}
    (h : ∀ w : ℂ, 0 < w.im → 0 ≤ Real.sin (argSum w l - argSum w t)) (x : ℝ) :
    aboveCount x t ≤ aboveCount x l ∧ aboveCount x l ≤ aboveCount x t + 1 := by
  obtain ⟨u,hu⟩ := (List.finite_toSet (l++t)).bddAbove
  obtain ⟨y,hy,haway⟩ := away_right x (l++t)
  have haux (L : List ℝ) (hL : ∀ a ∈ L, a ∈ l++t) :
      ContinuousOn (fun s => argSum (rootArc (u+1) y s) L) (Set.Icc (0:ℝ) 1) ∧
      aboveCount (u+1) L = 0 ∧ aboveCount y L = aboveCount x L := by
    have ha (a) (ha : a ∈ L) : a < u+1 := by
      have : a ≤ u := hu (hL _ ha)
      linarith
    have hb (a) (ha : a ∈ L) := haway _ (hL _ ha)
    refine ⟨arc_cont ha ?_, above_nil (fun r hr => (ha r hr).le), away_eq hy hb⟩
    intro a ha'
    rcases hb a ha' with hh|hh
    · exact (hh.trans_lt hy).ne'
    · exact hh.ne
  obtain ⟨h1,hl,hl'⟩ := haux l (fun a ha => List.mem_append_left _ ha)
  obtain ⟨h2,ht,ht'⟩ := haux t (fun a ha => List.mem_append_right _ ha)
  refine number_bounds _ (h1.sub h2) ?_ (fun s hs => h _ (rootArc_pos hs)) _ _ ?_
  · change argSum (rootArc (u+1) y 0) l - argSum (rootArc (u+1) y 0) t = 0
    rw [rootArc_zero,arg_at_real,arg_at_real,hl,ht,sub_self]
  · simp [rootArc_one,arg_at_real,hl',ht']

lemma zip_succ (a : ℝ) (l t : List ℝ) : pa_zipAlt (a::l) t = a :: pa_zipAlt t l := by
  induction l generalizing a t with
  | nil => cases t <;> simp [pa_zipAlt]
  | cons x l ih =>
    cases t with
    | nil => rfl
    | cons b t => simp only [pa_zipAlt,ih]

lemma zip_count (n : ℕ) (l t : List ℝ) (hn : l.length + t.length ≤ n)
    (hl : l.Pairwise (· ≥ ·)) (ht : t.Pairwise (· ≥ ·))
    (h : ∀ x, aboveCount x t ≤ aboveCount x l ∧ aboveCount x l ≤ aboveCount x t+1) :
    (t.length = l.length ∨ t.length+1 = l.length) ∧ pa_chainGe (pa_zipAlt l t) := by
  induction n generalizing l t with
  | zero =>
    have h1 : l = [] := List.length_eq_zero_iff.mp (by omega)
    have h2 : t = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h1,h2,pa_zipAlt,pa_chainGe]
  | succ n ih =>
    cases l with
    | nil =>
      cases t with
      | nil => simp [pa_zipAlt,pa_chainGe]
      | cons b t =>
        have he := (h (b-1)).1
        simp [aboveCount,show b-1 < b by linarith] at he
    | cons a l =>
      obtain ⟨ha,hl'⟩ := List.pairwise_cons.mp hl
      have hb (x) (hx : x ∈ t) : x ≤ a := by
        cases t with
        | nil => simp at hx
        | cons b t =>
          have hb : b ≤ a := by
            by_contra! hh
            have he := (h a).1
            rw [above_nil (l:=a::l) (by
              intro r hr
              rcases List.mem_cons.mp hr with rfl|hr
              · exact le_rfl
              exact ha r hr),aboveCount,ite_eq_left hh] at he
            omega
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hb
          exact le_trans ((List.pairwise_cons.mp ht).1 _ hx) hb
      have he (x : ℝ) :
          aboveCount x l ≤ aboveCount x t ∧ aboveCount x t ≤ aboveCount x l + 1 := by
        rcases lt_or_ge x a with hx|hx
        · have h' := h x
          rw [aboveCount,ite_eq_left hx] at h'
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
        have : l = [] := by
          simpa using hlen
        simp [this,pa_zipAlt,pa_chainGe]
      | cons b t =>
        rw [zip_succ] at hchain ⊢
        exact ⟨hb b List.mem_cons_self,hchain⟩

lemma interlaces_of_phase {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hp' : 0 < p.leadingCoeff) (hq' : 0 < q.leadingCoeff)
    (h : ∀ w : ℂ, 0 < w.im → 0 ≤ wedge (evR w p) (evR w q)) : pa_Interlaces p q := by
  refine Or.inr (Or.inr ⟨leadingCoeff_ne_zero.mp hp'.ne',leadingCoeff_ne_zero.mp hq'.ne',
    hq,hp,hq',hp',?_⟩)
  have hs (f : ℝ[X]) : (pa_rootsDesc f).Pairwise (· ≥ ·) :=
    List.pairwise_reverse.mpr (Multiset.pairwise_sort f.roots (· ≤ ·))
  exact zip_count _ _ _ le_rfl (hs q) (hs p)
    (phase_counts (fun w hw => phase_sign hp hq hp' hq' hw (h w hw)))

open Finset Polynomial

abbrev Entries (s : ℕ → ℕ) (m : ℕ) := (i : Fin m) → Fin (s (i+1))
variable {s : ℕ → ℕ} {m : ℕ}

def addLast (e : Entries s m) (k : Fin (s (m+1))) : Entries s (m+1) :=
  Fin.snoc (α:=fun i : Fin (m+1) => Fin (s (i+1))) e k

theorem lastAdded (e : Entries s m) (k : Fin (s (m+1))) :
    pa_last (addLast e k) = k.val := by
  rw [pa_last,dite_eq_right (Nat.succ_ne_zero _)]
  change ((addLast e k) (Fin.last m)).val = _
  rw [addLast,Fin.snoc_last]

theorem lastBound (e : Entries s m) (h : 0 < s m) : pa_last e < s m := by
  cases m with
  | zero => simpa [pa_last] using h
  | succ m =>
    rw [pa_last,dite_eq_right (Nat.succ_ne_zero _)]
    exact (e (Fin.last m)).isLt

theorem lastRatio (e : Entries s m) :
    pa_ratio e (Fin.last m) = (pa_last e:ℚ) / (s m:ℚ) := by
  cases m with
  | zero => simp [pa_ratio,pa_last,pa_augVal,pa_augSize]
  | succ m =>
    rw [pa_ratio,pa_last,dite_eq_right (Nat.succ_ne_zero _),
      ← Fin.succ_last,pa_augVal,pa_augSize,Fin.cons_succ,Fin.cons_succ]
    rfl

theorem previousRatio (e : Entries s m) (k : Fin (s (m+1))) (i : Fin (m+1)) :
    pa_ratio (addLast e k) i.castSucc = pa_ratio e i := by
  cases i using Fin.cases with
  | zero => simp [pa_ratio,pa_augVal,pa_augSize]
  | succ i =>
    simp only [Fin.castSucc_succ,pa_ratio,pa_augVal,pa_augSize,Fin.cons_succ,
      addLast,Fin.snoc_castSucc,Fin.val_castSucc]

noncomputable def term (e : Entries s m) : ℕ[X] :=
  (1+X) ^ pa_colCount e * X ^ pa_ascCount e

noncomputable def boundaryWeight (a b k i : ℕ) : ℕ[X] :=
  if (i:ℚ)/a < (k:ℚ)/b then X else if (i:ℚ)/a = (k:ℚ)/b then 1+X else 1

theorem weightAdded (e : Entries s m) (k : Fin (s (m+1))) :
    term (addLast e k) = boundaryWeight (s m) (s (m+1)) k (pa_last e) * term e := by
  have hc : pa_colCount (addLast e k) = pa_colCount e +
      (if (pa_last e:ℚ)/s m = (k.val:ℚ)/s (m+1) then 1 else 0) := by
    rw [pa_colCount,pa_colCount,card_filter,card_filter,Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ,previousRatio,Fin.succ_last,lastRatio,lastAdded]
  have ha : pa_ascCount (addLast e k) = pa_ascCount e +
      (if (pa_last e:ℚ)/s m < (k.val:ℚ)/s (m+1) then 1 else 0) := by
    rw [pa_ascCount,pa_ascCount,card_filter,card_filter,Fin.sum_univ_castSucc]
    simp only [← Fin.castSucc_succ,previousRatio,Fin.succ_last,lastRatio,lastAdded]
  rw [term,term,hc,ha,pow_add,pow_add,boundaryWeight]
  split_ifs <;> first | (exfalso; linarith) | ring

theorem addLastSum (k : Fin (s (m+1))) :
    pa_p s (m+1) k.val = ∑ e : Entries s m, term (addLast e k) := by
  let E : Fin (s (m+1)) × Entries s m ≃ Entries s (m+1) :=
    Fin.snocEquiv (fun i : Fin (m+1) => Fin (s (i+1)))
  change (∑ e : Entries s (m+1), if pa_last e = k.val then term e else 0) = _
  rw [← E.sum_comp,Fintype.sum_prod_type]
  rw [sum_eq_single k]
  · refine sum_congr rfl ?_
    intro e _
    change (if pa_last (addLast e k) = k.val then term (addLast e k) else 0) = _
    rw [lastAdded,ite_eq_left rfl]
  · intro j _ hj
    apply sum_eq_zero
    intro e _
    change (if pa_last (addLast e j) = k.val then term (addLast e j) else 0) = 0
    rw [lastAdded,ite_eq_right (fun he => hj (Fin.ext he))]
  · simp

def window (s : ℕ → ℕ) (m : ℕ) := if m=0 then 1 else s m

theorem splitWindow (h : 0 < window s m) (k : Fin (s (m+1))) :
    pa_p s (m+1) k.val =
      ∑ i ∈ range (window s m), boundaryWeight (window s m) (s (m+1)) k i * pa_p s m i := by
  rw [addLastSum]
  simp_rw [pa_p,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro e _
  rw [weightAdded,sum_eq_single (pa_last e)]
  · rw [ite_eq_left rfl]
    cases m with
    | zero => simp [boundaryWeight,pa_last,window,term]
    | succ m => rfl
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  · intro hn
    apply (hn (mem_range.mpr _)).elim
    cases m with
    | zero => simp [pa_last,window]
    | succ m => exact lastBound e h

def mark {d : ℕ} (i : Fin d) := (i.val:ℚ)/(d:ℚ)

lemma mark_mono {d : ℕ} : Monotone (@mark d) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show i.val ≤ j.val from hij))
    (by positivity)

noncomputable def rowVals (s : ℕ → ℕ) (m : ℕ) (w : ℂ) (i : Fin (window s m)) :=
  evN w (pa_p s m i)

theorem row_eq (h : 0 < window s m) (w : ℂ) (k : Fin (window s (m+1))) :
    rowVals s (m+1) w k = newValue w mark (rowVals s m w) (mark k) := by
  unfold rowVals
  rw [splitWindow h k,map_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]
  congr 1
  change evN w (boundaryWeight _ _ _ _) =
    (if (i.val:ℚ)/window s m < (k.val:ℚ)/s (m+1) then w else
      if (i.val:ℚ)/window s m = (k.val:ℚ)/s (m+1) then 1+w else 1)
  unfold boundaryWeight
  split_ifs <;> simp [evN_X]

theorem rows_coherent (h : ∀ i, 1 ≤ i → i ≤ m → 0 < s i) (hz : 0 < z.im) :
    Coherent z mark (rowVals s m z) := by
  induction m with
  | zero =>
    have he (i : Fin (window s 0)) : rowVals s 0 z i = 1 := by
      have hi : i.val = 0 := by have hh : i.val < 1 := i.isLt; omega
      simp [rowVals,hi,pa_p,pa_last,pa_ascCount,pa_colCount]
    refine ⟨fun i => by rw [he]; exact one_ne_zero,fun i j _ => ?_⟩
    rw [he,he]
    exact Cone.id hz _
  | succ m ih =>
    have hw : 0 < window s m := by
      unfold window
      split
      · decide
      · exact h _ (by omega) (by omega)
    have : Nonempty (Fin (window s m)) := ⟨⟨0,hw⟩⟩
    have hc := ih (fun i hi hi' => h i hi (by omega))
    constructor
    · intro i
      rw [row_eq hw]
      exact hc.next_nz hz _
    · intro i j hij
      rw [row_eq hw,row_eq hw]
      exact hc.next_pair hz hij

theorem tilde_window (h : 0 < window s m) :
    pa_ETilde s m = ∑ i ∈ range (window s m), (if i=0 then 1+X else 1) * pa_p s m i := by
  unfold pa_ETilde
  simp_rw [pa_p,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single (pa_last e)]
  · rw [ite_eq_left rfl,pow_add]
    split_ifs <;> ring
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),mul_zero]
  · intro hn
    apply (hn (mem_range.mpr _)).elim
    cases m with
    | zero => simp [pa_last,window]
    | succ m => exact lastBound e h

theorem tilde_value (h : 0 < window s m) (w : ℂ) :
    evN w (pa_ETilde s m) = newValue w mark (rowVals s m w) 0 := by
  rw [tilde_window h,map_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul]
  unfold rowVals
  congr 1
  have hs : 0 < (window s m : ℚ) := by positivity
  by_cases hi : i.val = 0
  · simp [hi,mark,evN_X]
  · have ht : 0 < mark i := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)) hs
    rw [ite_eq_right hi,ite_eq_right ht.not_gt,ite_eq_right ht.ne',map_one]

theorem prove_claim_1 : Audit.A7293.claim_1 := by
  intro s n hs hn
  constructor
  · intro m hm hmn
    have hw : window s m = s m := ite_eq_right (by omega)
    rw [← hw]
    intro i j hij
    have ha (w : ℂ) (hw : 0 < w.im) := rows_coherent
      (s:=s) (m:=m) (fun l hl hm' => hs l hl (hm'.trans hmn)) hw
    have hnz (k : Fin (window s m)) (w : ℂ) (hw : 0 < w.im) :
        evN w (pa_p s m k) ≠ 0 := (ha w hw).nz k
    refine interlaces_of_phase (splits_of_upper (hnz i)) (splits_of_upper (hnz j))
      (leading_of_upper (hnz i)) (leading_of_upper (hnz j)) fun w hw => ?_
    exact ((ha w hw).pair i j (mark_mono hij.le)).1
  · have hw : 0 < window s n := by
      rw [window,ite_eq_right (by omega)]
      exact hs n hn le_rfl
    have : Nonempty (Fin (window s n)) := ⟨⟨0,hw⟩⟩
    apply splits_of_upper
    intro w hw'
    change evN w (pa_ETilde s n) ≠ 0
    rw [tilde_value hw]
    exact (rows_coherent hs hw').next_nz hw' _

lemma wedge_phase {α β x y : ℝ} :
    wedge ((x:ℂ)*Complex.exp (α*Complex.I)) ((y:ℂ)*Complex.exp (β*Complex.I)) =
    x*y*Real.sin (β-α) := by
  simp only [wedge,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Real.sin_sub]
  ring

lemma upper_arg_mono (hz : 0 < z.im) {x y : ℝ} (h : x ≤ y) :
    (z-x).arg ≤ (z-y).arg := by
  have hr (r : ℝ) : 0 ≤ (z-r).arg ∧ (z-r).arg < Real.pi := by
    exact ⟨Complex.arg_nonneg_iff.mpr (by simp [hz.le]),
      Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [hz.ne']))⟩
  by_contra! he
  have hsin : Real.sin ((z-y).arg-(z-x).arg) < 0 := by
    rw [← neg_sub, Real.sin_neg]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr he)
      (by linarith [(hr x).2,(hr y).1]))
  have heq := wedge_phase (α:=(z-x).arg) (β:=(z-y).arg) (x:=‖z-x‖) (y:=‖z-y‖)
  rw [Complex.norm_mul_exp_arg_mul_I,Complex.norm_mul_exp_arg_mul_I] at heq
  have hnorm (r : ℝ) : 0 < ‖z-r‖ := by
    apply norm_pos_iff.mpr
    intro hh
    rw [sub_eq_zero.mp hh,Complex.ofReal_im] at hz
    exact lt_irrefl _ hz
  have hneg : wedge (z-x) (z-y) < 0 := heq.trans_lt
    (mul_neg_of_pos_of_neg (mul_pos (hnorm x) (hnorm y)) hsin)
  simp [wedge,Complex.mul_im] at hneg
  linarith [mul_le_mul_of_nonneg_left h hz.le]

lemma chain_angles (hz : 0 < z.im) (n : ℕ) (l t : List ℝ) (hn : l.length + t.length ≤ n)
    (hlen : t.length = l.length ∨ t.length+1 = l.length)
    (r : ℝ) (hc : pa_chainGe (r :: pa_zipAlt l t)) :
    0 ≤ argSum z l - argSum z t ∧ argSum z l - argSum z t ≤ (z-r).arg := by
  induction n generalizing l t r with
  | zero =>
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hl,ht,sub_self]
    exact ⟨le_rfl,Complex.arg_nonneg_iff.mpr (by simp [hz.le])⟩
  | succ n ih =>
    cases l with
    | nil =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simp only [List.length_nil] at hlen; omega)
      rw [ht,sub_self]
      exact ⟨le_rfl,Complex.arg_nonneg_iff.mpr (by simp [hz.le])⟩
    | cons a l =>
      rw [zip_succ,pa_chainGe] at hc
      simp only [List.length_cons] at hn hlen
      obtain ⟨h1,h2⟩ := ih t l (by omega) (by omega) a hc.2
      rw [argSum]
      constructor <;> linarith [upper_arg_mono hz hc.1]

lemma cone_of_angles {p q : ℝ[X]} (hp : p.Splits) (hq : q.Splits)
    (hp' : 0 < p.leadingCoeff) (hq' : 0 < q.leadingCoeff) (hz : 0 < z.im)
    (h1 : 0 ≤ argSum z (pa_rootsDesc q)-argSum z (pa_rootsDesc p))
    (h2 : argSum z (pa_rootsDesc q)-argSum z (pa_rootsDesc p) ≤ z.arg) :
    Cone z (evR z p) (evR z q) := by
  obtain ⟨m,hm,he⟩ := wave_poly hp hp' hz
  obtain ⟨n,hn,hf⟩ := wave_poly hq hq' hz
  have hz' := Complex.arg_le_pi z
  rw [he,hf]
  constructor
  · rw [wedge_phase]
    exact mul_nonneg (mul_pos hm hn).le (Real.sin_nonneg_of_nonneg_of_le_pi h1 (h2.trans hz'))
  · have aux (α : ℝ) : z * ((m:ℂ) * Complex.exp (α*Complex.I)) =
        ((‖z‖*m:ℝ):ℂ) * Complex.exp ((z.arg+α:ℝ)*Complex.I) := by
      rw [Complex.ofReal_mul,Complex.ofReal_add,add_mul,Complex.exp_add,
        mul_mul_mul_comm (‖z‖:ℂ),Complex.norm_mul_exp_arg_mul_I]
    rw [aux,wedge_phase]
    refine mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · linarith
    · linarith

lemma leading_positive {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hn : p ≠ 0) :
    0 < p.leadingCoeff :=
  lt_of_le_of_ne (hp p.natDegree) (Ne.symm (leadingCoeff_ne_zero.mpr hn))

lemma root_nonpos {p : ℝ[X]} (hp : ∀ i, 0 ≤ p.coeff i) {x : ℝ} (hx : x ∈ pa_rootsDesc p) :
    x ≤ 0 := by
  rw [pa_rootsDesc,List.mem_reverse] at hx
  have hmem : x ∈ (↑(p.roots.sort (· ≤ ·)) : Multiset ℝ) := hx
  rw [Multiset.sort_eq] at hmem
  obtain ⟨hn,he⟩ := Polynomial.mem_roots'.mp hmem
  by_contra! h
  have hpos : 0 < p.eval x := by
    rw [eval_eq_sum_range]
    refine sum_pos' (fun k _ => mul_nonneg (hp k) (pow_pos h _).le)
      ⟨p.natDegree,mem_range.mpr (Nat.lt_succ_self _),?_⟩
    exact mul_pos (leading_positive hp hn) (pow_pos h _)
  exact hpos.ne' he

lemma wedge_from_interlace {p q : ℝ[X]} (hq : ∀ i, 0 ≤ q.coeff i)
    (hw : pa_Interlaces p q) (hz : 0 < z.im) :
    Cone z (evR z p) (evR z q) := by
  rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,_,hs,hp,hpos,hpos',hlen,hch⟩
  · simp [Cone,wedge]
  · simp [Cone,wedge]
  have hc : pa_chainGe (0::pa_zipAlt (pa_rootsDesc q) (pa_rootsDesc p)) := by
    generalize ht : pa_rootsDesc q = t at *
    cases t with
    | nil =>
      have hh : pa_rootsDesc p = [] := by simpa using hlen
      simp [hh,pa_zipAlt,pa_chainGe]
    | cons a l =>
      rw [zip_succ] at hch ⊢
      exact ⟨root_nonpos hq (ht.symm ▸ List.mem_cons_self),hch⟩
  have hb := chain_angles hz _ _ _ le_rfl hlen 0 hc
  simp only [Complex.ofReal_zero,sub_zero] at hb
  exact cone_of_angles hp hs hpos' hpos hz hb.1 hb.2

lemma splits_input {d : ℕ} {P : Fin d → ℝ[X]} (hP : pa_InterlacingFam P)
    {i j : Fin d} (hij : i < j) (k : Fin d) : (P k).Splits := by
  have hh {p q : ℝ[X]} (h : pa_Interlaces p q) : p.Splits ∧ q.Splits := by
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨_,_,hq,hp,_⟩
    · exact ⟨Polynomial.Splits.zero,h⟩
    · exact ⟨h,Polynomial.Splits.zero⟩
    exact ⟨hp,hq⟩
  rcases lt_or_ge k j with hk|hk
  · exact (hh (hP k j hk)).1
  · exact (hh (hP i k (hij.trans_le hk))).2

lemma roots_nonvanish {p : ℝ[X]} (hp : p.Splits) (hpos : 0 < p.leadingCoeff)
    (hz : 0 < z.im) : evR z p ≠ 0 := by
  obtain ⟨m,hm,he⟩ := wave_poly hp hpos hz
  rw [he]
  exact mul_ne_zero (by exact_mod_cast hm.ne') (Complex.exp_ne_zero _)

noncomputable def residue (r i : ℕ) : ℝ[X] →+ ℝ[X] where
  toFun := pa_part r i
  map_zero' := by simp [pa_part]
  map_add' p q := by
    unfold pa_part
    apply Polynomial.sum_add_index
    · intro a
      simp
    · intro a b c
      split_ifs <;> simp

lemma part_monomial (r i m : ℕ) (a : ℝ) :
    residue r i (monomial m a) =
      if m%r=i then monomial (m/r) a else 0 := by
  change pa_part r i _ = _
  rw [pa_part,Polynomial.sum_monomial_index _ _ (by simp)]

lemma part_nonneg {p : ℝ[X]} (hp : ∀ k, 0 ≤ p.coeff k) (r i k : ℕ) :
    0 ≤ (residue r i p).coeff k := by
  change 0 ≤ (pa_part r i p).coeff k
  rw [pa_part,Polynomial.coeff_sum]
  refine sum_nonneg fun j _ => ?_
  dsimp only
  split_ifs
  · rw [coeff_monomial,Finsupp.single_apply]
    split_ifs <;> first | exact hp _ | exact le_rfl
  · simp

lemma increment (r i m k : ℕ) (hr : 0 < r) (hk : k < r) (a : ℝ) :
    residue r i (monomial (m+k) a) =
    if m%r+k < r then
      if m%r+k=i then monomial (m/r) a else 0
    else if m%r+k-r=i then monomial (m/r+1) a else 0 := by
  rw [part_monomial]
  have hm := Nat.mod_lt m hr
  have he := Nat.mod_add_div m r
  by_cases h : m%r+k < r
  · have h1 : m+k = m%r+k + r*(m/r) := by omega
    rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt h,zero_add,ite_eq_left h]
  · have h1 : m+k = m%r+k-r + r*(m/r+1) := by rw [mul_add,mul_one]; omega
    have h2 : m%r+k-r < r := by omega
    rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h2,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt h2,zero_add,ite_eq_right h]

noncomputable def diagonalWeight (j i : ℕ) : ℝ[X] :=
  if i<j then X else if i=j then 1+X else 1

lemma residue_monomial (r i m : ℕ) (hr : 0 < r) (hi : i < r) (a : ℝ) :
    residue r i ((∑ j ∈ range (r+1), X^j) * monomial m a) =
      diagonalWeight (m%r) i * monomial (m/r) a := by
  rw [sum_mul,map_sum,sum_range_succ,X_pow_mul_monomial,part_monomial,
    Nat.add_mod_right,Nat.add_div_right _ hr]
  simp only [X_pow_mul_monomial]
  let k := if i < m%r then i+r-m%r else i-m%r
  have hm := Nat.mod_lt m hr
  have hk : k < r := by unfold k; split_ifs <;> omega
  rw [sum_eq_single k]
  · rw [increment _ _ _ _ hr hk]
    unfold k diagonalWeight
    split_ifs <;> first | (exfalso; omega) | simp [add_mul,X_mul_monomial]
  · intro j hj hj'
    rw [increment _ _ _ _ hr (mem_range.mp hj)]
    rw [mem_range] at hj
    have h0 : m%r+j ≠ i := by
      intro h
      apply hj'
      unfold k
      split_ifs <;> omega
    have h1 : ¬m%r+j < r → m%r+j-r ≠ i := by
      intro h h'
      apply hj'
      unfold k
      split_ifs <;> omega
    split_ifs <;> first | rfl | (exfalso; tauto)
  · intro hn
    exact (hn (mem_range.mpr hk)).elim

lemma residue_row (r : ℕ) (i : Fin r) (p : ℝ[X]) :
    residue r i ((∑ j ∈ range (r+1), X^j) * p) =
      ∑ k : Fin r, diagonalWeight k i * residue r k p := by
  have hr : 0 < r := Nat.zero_le _ |>.trans_lt i.isLt
  conv => lhs; rw [Polynomial.as_sum_support p]
  rw [mul_sum,map_sum]
  conv => rhs; arg 2; ext; rw [Polynomial.as_sum_support p,map_sum,mul_sum]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun m _ => ?_
  let k : Fin r := ⟨m%r,Nat.mod_lt _ hr⟩
  rw [residue_monomial _ _ _ hr i.isLt,sum_eq_single k]
  · rw [part_monomial,ite_eq_left rfl]
  · intro j _ hj
    rw [part_monomial,ite_eq_right (fun h => hj (Fin.ext h.symm)),mul_zero]
  · simp

noncomputable def packet {r : ℕ} (p : ℝ[X]) (i : Fin r) := residue r (r-1-i.val) p

def indexPoint {r : ℕ} (i : Fin r) : ℚ := i.val

lemma rev_index {r : ℕ} (i : Fin r) : (Fin.revPerm i).val = r-1-i.val := by
  change i.rev.val = _
  rw [Fin.val_rev]
  omega

lemma packet_apply {r : ℕ} (i : Fin r) (p : ℝ[X]) (w : ℂ) :
    evR w (packet ((∑ j ∈ range (r+1), X^j)*p) i) =
      newValue w indexPoint (fun j : Fin r => evR w (packet p j)) (indexPoint i) := by
  rw [packet,← rev_index,residue_row,← Equiv.sum_comp Fin.revPerm,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,rev_index,rev_index]
  unfold packet
  congr 1
  have hx : evR w X = w := eval₂_X _ _
  have hl : indexPoint j < indexPoint i ↔ j.val < i.val := by unfold indexPoint; norm_cast
  have he : indexPoint j = indexPoint i ↔ j.val = i.val := by unfold indexPoint; norm_cast
  rw [diagonalWeight,if_congr hl rfl rfl,if_congr he rfl rfl]
  split_ifs <;> first | (exfalso; omega) | simp [hx]

open scoped Classical in
lemma active_sum {d : ℕ} (P : Fin d → ℝ[X]) (w : ℂ) (x : ℚ) :
    newValue w indexPoint (fun j => evR w (P j)) x =
    newValue w (fun j : {i // P i ≠ 0} => indexPoint j.val)
      (fun j => evR w (P j.val)) x := by
  classical
  unfold newValue
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => P i ≠ 0)]
  rw [add_eq_left]
  refine sum_eq_zero fun i _ => ?_
  dsimp only
  rw [not_not.mp i.property,map_zero,mul_zero]

theorem prove_claim_8 : Audit.A7293.claim_8 := by
  classical
  intro r f g hr hf hg he hfamily i j hij
  change pa_InterlacingFam (packet (r:=r) f) at hfamily
  change pa_Interlaces (packet g i) (packet g j)
  by_cases hn : ∃ k : Fin r, packet f k ≠ 0
  · let S := {k : Fin r // packet f k ≠ 0}
    have : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
    let u (k : S) := indexPoint k.val
    let V (w : ℂ) (k : S) := evR w (packet f k.val)
    have hc (w : ℂ) (hw : 0 < w.im) : Coherent w u (V w) := by
      constructor
      · intro k
        exact roots_nonvanish (splits_input hfamily hij k.val)
          (leading_positive (part_nonneg hf _ _) k.property) hw
      · intro k l hkl
        have hle : k.val ≤ l.val := by
          apply Fin.le_def.mpr
          exact_mod_cast (show (k.val.val:ℚ) ≤ (l.val.val:ℚ) from hkl)
        rcases hle.eq_or_lt with h|h
        · rw [show k = l from Subtype.ext h]
          exact Cone.id hw _
        · exact wedge_from_interlace (part_nonneg hf _ _) (hfamily _ _ h) hw
    have hv (k : Fin r) (w : ℂ) :
        evR w (packet g k) = newValue w u (V w) (indexPoint k) := by
      rw [← he,packet_apply,active_sum]
    have hnz (k : Fin r) (w : ℂ) (hw : 0 < w.im) : evR w (packet g k) ≠ 0 := by
      rw [hv]
      exact (hc w hw).next_nz hw _
    have hpos (k : Fin r) : 0 < (packet g k).leadingCoeff := by
      apply leading_positive (part_nonneg hg _ _)
      intro hz
      exact hnz k Complex.I (by simp) (by rw [packet,hz,map_zero])
    refine interlaces_of_phase (splits_of_upper (hnz i)) (splits_of_upper (hnz j))
      (hpos i) (hpos j) fun w hw => ?_
    rw [hv,hv]
    exact ((hc w hw).next_pair hw (show indexPoint i ≤ indexPoint j from
      Nat.cast_le.mpr (show i.val ≤ j.val from hij.le))).1
  · push Not at hn
    have hzero (k : Fin r) : packet g k = 0 := by
      rw [← he,packet,← rev_index,residue_row,← Equiv.sum_comp Fin.revPerm]
      refine sum_eq_zero fun l _ => ?_
      rw [rev_index (r:=r) l,show residue r (r-1-l.val) f = 0 from hn l,mul_zero]
    exact Or.inl ⟨hzero i,by rw [hzero j]; exact Polynomial.Splits.zero⟩

end Sub.S8358
