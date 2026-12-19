import Mathlib
import Audit.A7293

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8361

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

variable {n : ℕ}

-- Refine ordinary Eulerian polynomials by the rank of the first letter.
noncomputable def joinPerm (k : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) := by
  let f : Fin (n+1) → Fin (n+1) := Fin.cons k (fun i => k.succAbove (σ i))
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [f,Fin.ne_succAbove,Fin.succAbove_ne]

lemma join_zero (k : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : joinPerm k σ 0 = k := by
  change Fin.cons (α:=fun _ : Fin (n+1) => Fin (n+1)) k (fun i => k.succAbove (σ i)) 0 = k
  rw [Fin.cons_zero]

lemma join_tail (k : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    joinPerm k σ i.succ = k.succAbove (σ i) := by
  change Fin.cons (α:=fun _ : Fin (n+1) => Fin (n+1)) k (fun i => k.succAbove (σ i)) i.succ = _
  rw [Fin.cons_succ]

noncomputable def decomp (n : ℕ) :
    Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) := by
  apply Equiv.ofBijective (fun p => joinPerm p.1 p.2)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨i,σ⟩ ⟨j,τ⟩ he
    change joinPerm i σ = joinPerm j τ at he
    have hij := congrArg (fun p : Equiv.Perm (Fin (n+1)) => p 0) he
    simp only [join_zero] at hij
    subst j
    congr 1
    ext k
    have hh := congrArg (fun p : Equiv.Perm (Fin (n+1)) => p k.succ) he
    apply Fin.ext_iff.mp
    simpa only [join_tail,Fin.succAbove_right_inj] using hh
  · simp [Fintype.card_perm,Nat.factorial_succ]

lemma descent_sum (σ : Equiv.Perm (Fin (n+1))) :
    pa_permDes σ = ∑ i : Fin n, if σ i.succ < σ i.castSucc then 1 else 0 := by
  rw [pa_permDes,card_filter,Fin.sum_univ_castSucc]
  simp only [Fin.val_last,lt_self_iff_false,dite_false,ite_false,add_zero]
  refine sum_congr rfl fun i _ => ?_
  simp only [dite_eq_left (show i.castSucc.val + 1 < n+1 by simp [i.isLt])]
  rfl

lemma descent_join (k : Fin (n+2)) (σ : Equiv.Perm (Fin (n+1))) :
    pa_permDes (joinPerm k σ) = (if (σ 0).val < k.val then 1 else 0) + pa_permDes σ := by
  rw [descent_sum,descent_sum,Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero,Fin.castSucc_succ,join_zero,join_tail,
    Fin.succAbove_lt_iff_castSucc_lt,(Fin.strictMono_succAbove k).lt_iff_lt]
  rfl

noncomputable def entry (z : ℂ) (n k : ℕ) :=
  ∑ σ : Equiv.Perm (Fin (n+1)), if (σ 0).val = k then z ^ pa_permDes σ else 0

lemma entry_join (w : ℂ) (k : ℕ) (hk : k ≤ n+1) :
    entry w (n+1) k = ∑ σ : Equiv.Perm (Fin (n+1)),
      (if (σ 0).val < k then w else 1) * w ^ pa_permDes σ := by
  let i : Fin (n+2) := ⟨k,by omega⟩
  rw [entry,← (decomp (n+1)).sum_comp,Fintype.sum_prod_type]
  rw [sum_eq_single i]
  · refine sum_congr rfl fun σ _ => ?_
    change (if (joinPerm i σ 0).val = k then w ^ pa_permDes (joinPerm i σ) else 0) = _
    rw [join_zero,ite_eq_left rfl,descent_join,pow_add]
    change w ^ (if (σ 0).val < k then 1 else 0) * _ = _
    split <;> simp
  · intro j _ hj
    refine sum_eq_zero fun σ _ => ?_
    change (if (joinPerm j σ 0).val = k then w ^ pa_permDes (joinPerm j σ) else 0) = 0
    rw [join_zero,ite_eq_right (fun he => hj (Fin.ext he))]
  · simp

lemma euler_value (w : ℂ) (m : ℕ) :
    evN w (pa_eulerian m) = ∑ σ : Equiv.Perm (Fin m), w ^ pa_permDes σ := by
  simp [pa_eulerian,map_sum,evN_X]

lemma entry_zero (w : ℂ) (n : ℕ) :
    entry w n 0 = evN w (pa_eulerian n) := by
  rw [euler_value]
  cases n with
  | zero => simp [entry,pa_permDes]
  | succ n => simp [entry_join w 0 (Nat.zero_le _)]

lemma entry_last (w : ℂ) (n : ℕ) :
    entry w (n+1) (n+1) = w * evN w (pa_eulerian (n+1)) := by
  rw [entry_join w _ le_rfl,euler_value,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [ite_eq_left (σ 0).isLt]

lemma entry_diff (w : ℂ) {k : ℕ} (hk : k ≤ n) :
    entry w (n+1) (k+1) - entry w (n+1) k = (w-1)*entry w n k := by
  rw [entry_join w _ (by omega),entry_join w _ (by omega),entry,
    ← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs <;> first | (exfalso; omega) | ring

-- A moment functional on an auxiliary variable X, at the fixed point z.
-- Its value on (X+1)^n is the binomial Eulerian polynomial evaluated at z.
noncomputable def mu (z : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 1 else z * evN z (pa_eulerian k)

noncomputable def moment (z : ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum (fun k => LinearMap.toSpanSingleton ℂ ℂ (mu z k))

lemma moment_pow (z : ℂ) (k : ℕ) : moment z (X^k) = mu z k := by
  rw [X_pow_eq_monomial,moment,Polynomial.lsum_apply,Polynomial.sum_monomial_index _ _ (by simp)]
  simp

lemma moment_C (w z : ℂ) (p : ℂ[X]) : moment z (C w * p) = w * moment z p := by
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

noncomputable def Dpoly (z : ℂ) : ℂ[X] := X + C (1-z)

lemma moment_step (w : ℂ) (k n : ℕ) (hk : k ≤ n) :
    moment w (X^(k+1)*Dpoly w^(n+1-(k+1))) - moment w (X^k*Dpoly w^(n+1-k)) =
    (w-1)*moment w (X^k*Dpoly w^(n-k)) := by
  rw [← map_sub,← moment_C]
  congr 1
  rw [show n+1-k=n-k+1 by omega,show n+1-(k+1)=n-k by omega,pow_succ,pow_succ]
  unfold Dpoly
  rw [map_sub,map_sub,map_one]
  ring

lemma mixed_moments (w : ℂ) (n : ℕ) :
    ∀ k ≤ n, moment w (X^k*Dpoly w^(n-k)) = entry w n k := by
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [entry_zero,Nat.sub_self,pow_zero (Dpoly w),mul_one,moment_pow]
    simp [mu,euler_value,pa_permDes]
  | succ n ih =>
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,pow_zero,mul_one,moment_pow,entry_last]
      simp [mu]
    | of_succ k hk ih' =>
      have ht := moment_step w k n (by omega)
      rw [ih', ih k (by omega)] at ht
      have hd := entry_diff w (n:=n) (k:=k) (by omega)
      exact sub_right_inj.mp (ht.trans hd.symm)

lemma plain_moment (w : ℂ) (n : ℕ) : moment w (Dpoly w^n) = evN w (pa_eulerian n) := by
  simpa [entry_zero] using mixed_moments w n 0 (Nat.zero_le _)

lemma moment_translate (w : ℂ) (p : ℂ[X]) :
    moment w (X*p) = w * moment w (Dpoly w * p.comp (Dpoly w)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp,mul_add,mul_add,map_add,map_add,hp,hq,mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_left_comm X,mul_left_comm (Dpoly w),← pow_succ',← pow_succ',
      moment_C,moment_C,moment_pow,plain_moment,mu,ite_eq_right (Nat.succ_ne_zero _)]
    ring

lemma translate_power (w : ℂ) (n : ℕ) :
    moment w (X*(X+C w)^n) =
      w*(moment w ((X+1)^(n+1)) - w*moment w ((X+1)^n)) := by
  rw [moment_translate,pow_comp,add_comp,X_comp,C_comp,
    show Dpoly w + C w = X+1 by simp [Dpoly,add_assoc]]
  apply congrArg (fun x : ℂ => w*x)
  rw [← moment_C,← map_sub,pow_succ']
  congr 1
  unfold Dpoly
  rw [map_sub,map_one]
  ring

lemma binomial_moment (w : ℂ) (n : ℕ) :
    moment w ((X+1)^n) = evN w (pa_binomEulerian n) := by
  rw [add_pow,map_sum,pa_binomEulerian,map_add,map_one,map_mul,evN_X,map_sum,mul_sum]
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ n+1 by omega),sum_range_one]
  congr 1
  · simp only [one_pow,mul_one,Nat.choose_zero_right,Nat.cast_one,moment_pow,mu,ite_eq_left]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≠ 0 := by have := (mem_Ico.mp hk).1; omega
  have hc : C (n.choose k) = (↑(n.choose k) : ℕ[X]) := Polynomial.C_eq_natCast _
  rw [one_pow,mul_one,mul_comm,← Polynomial.C_eq_natCast,moment_C,moment_pow,mu,
    ite_eq_right hk',map_mul,hc,map_natCast]
  ring

noncomputable def brow (w : ℂ) (n : ℕ) : ℕ → ℂ
  | 0 => moment w ((X+1)^n)
  | k+1 => moment w (X*(X+C w)^k*(X+1)^(n-(k+1)))

noncomputable def slope (w : ℂ) (k : ℕ) : ℂ := if k=0 then -1 else w-1

lemma brow_edge (w : ℂ) (n : ℕ) :
    brow w (n+1) (n+1) = w*(brow w (n+1) 0 - w*brow w n 0) := by
  simp only [brow,Nat.sub_self,pow_zero,mul_one,translate_power]

lemma brow_diff (w : ℂ) {k : ℕ} (hk : k ≤ n) :
    brow w (n+1) (k+1) - brow w (n+1) k = slope w k * brow w n k := by
  cases k with
  | zero =>
    simp only [brow,slope,ite_eq_left,Nat.add_sub_cancel,pow_zero,mul_one,neg_one_mul]
    rw [← map_sub,← map_neg]
    congr 1
    rw [pow_succ']
    ring
  | succ k =>
    simp only [brow,slope,ite_false,Nat.succ_ne_zero,Nat.succ_sub_succ_eq_sub]
    rw [show n-k=n-(k+1)+1 by omega,← map_sub,← moment_C]
    congr 1
    rw [map_sub,map_one,pow_succ (X+C w),pow_succ (X+1)]
    ring

noncomputable def transition (w : ℂ) (n : ℕ) (f : ℕ → ℂ) (k : ℕ) :=
  ∑ i : Fin (n+1), (if i.val < k then w else
    if i.val=0 ∧ k=0 then 1+w else 1) * f i.val

lemma transition_edge (w : ℂ) (n : ℕ) (f : ℕ → ℂ) :
    transition w n f (n+1) = w*(transition w n f 0 - w*f 0) := by
  have he : transition w n f 0 = (∑ i : Fin (n+1), f i.val)+w*f 0 := by
    rw [transition,Fin.sum_univ_succ,Fin.sum_univ_succ (f:=fun i : Fin (n+1) => f i.val)]
    simp
    ring
  rw [he,add_sub_cancel_right,transition,mul_sum]
  exact sum_congr rfl fun i _ => by rw [ite_eq_left i.isLt]

lemma transition_diff (w : ℂ) (f : ℕ → ℂ) {k : ℕ} (hk : k ≤ n) :
    transition w n f (k+1) - transition w n f k = slope w k * f k := by
  rw [transition,transition,← sum_sub_distrib,sum_eq_single (⟨k,by omega⟩ : Fin (n+1))]
  · simp only [slope]
    split_ifs <;> first | (exfalso; omega) | ring
  · intro i _ hi
    have h : i.val ≠ k := fun h => hi (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring
  · simp

lemma binomial_row (hz : 0 < z.im) (n k : ℕ) (hk : k ≤ n+1) :
    brow z (n+1) k = transition z n (brow z n) k := by
  let E (j : ℕ) := brow z (n+1) j - transition z n (brow z n) j
  have he (j : ℕ) (hj : j ≤ n+1) : E j = E 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      unfold E
      linear_combination brow_diff z (n:=n) (k:=j) (by omega) -
        transition_diff z (brow z n) (n:=n) (k:=j) (by omega)
  have h1 : E (n+1) = z * E 0 := by
    unfold E
    rw [brow_edge,transition_edge]
    ring
  have hn : z-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,Complex.one_im] at hz
    exact lt_irrefl _ hz
  have h0 : E 0 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*E 0 = 0 by
      linear_combination he (n+1) le_rfl - h1)).resolve_left hn
  exact sub_eq_zero.mp ((he k hk).trans h0)

def position {d : ℕ} (i : Fin d) : ℚ := i.val
def cut {d : ℕ} (i : Fin d) : ℚ := if i.val=0 then 0 else (i.val:ℚ)-1/2

lemma cut_mono {d : ℕ} {i j : Fin d} (h : position i ≤ position j) : cut i ≤ cut j := by
  unfold cut
  unfold position at h
  have hq (k : Fin d) (hk : k.val ≠ 0) : (1:ℚ) ≤ k.val := by
    exact_mod_cast (show 1 ≤ k.val by omega)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith [hq j h2]
  · linarith [hq i h1,show (j.val:ℚ) = 0 by simp [h2]]
  · linarith

lemma transition_cut (w : ℂ) (n : ℕ) (f : ℕ → ℂ) (k : Fin (n+2)) :
    transition w n f k = newValue w position (fun i : Fin (n+1) => f i.val) (cut k) := by
  refine sum_congr rfl fun i _ => ?_
  have hl : position i < cut k ↔ i.val < k.val := by
    unfold position cut
    split
    · next h => simp [h]
    constructor
    · intro h
      have : (i.val:ℚ) < k.val := by linarith
      exact_mod_cast this
    · intro h
      have : (i.val:ℚ)+1 ≤ k.val := by exact_mod_cast h
      linarith
  have he : position i = cut k ↔ i.val = 0 ∧ k.val = 0 := by
    by_cases hk : k.val=0
    · simp [cut,hk,position]
    · have hh : position i ≠ cut k := by
        intro ht
        have hi : k.val ≤ i.val := le_of_not_gt (mt hl.mpr ht.not_lt)
        have h' : (k.val:ℚ) ≤ i.val := by exact_mod_cast hi
        rw [position,cut,ite_eq_right hk] at ht
        linarith
      simp [hh,hk]
  simp only [hl,he]

lemma brow_coherent (hz : 0 < z.im) (n : ℕ) :
    Coherent z position (fun i : Fin (n+1) => brow z n i.val) := by
  induction n with
  | zero =>
    have he (i : Fin 1) : brow z 0 i.val = 1 := by
      rw [show i.val=0 by omega,brow,binomial_moment]
      simp [pa_binomEulerian]
    exact ⟨fun i => by rw [he]; exact one_ne_zero,
      fun i j _ => by rw [he,he]; exact Cone.id hz _⟩
  | succ n ih =>
    have he (k : Fin (n+2)) : brow z (n+1) k.val =
        newValue z position (fun i : Fin (n+1) => brow z n i.val) (cut k) :=
      (binomial_row hz n k.val (by omega)).trans (transition_cut _ _ _ k)
    constructor
    · intro i
      rw [he]
      exact ih.next_nz hz _
    · intro i j hij
      rw [he,he]
      exact ih.next_pair hz (cut_mono hij)

theorem prove_claim_4 : Audit.A7293.claim_4 := by
  intro n _
  apply splits_of_upper
  intro w hw
  change evN w (pa_binomEulerian n) ≠ 0
  rw [← binomial_moment]
  exact (brow_coherent hw n).nz 0

end Sub.S8361
