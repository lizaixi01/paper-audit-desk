import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8509

open scoped Classical
open Finset

-- Each step takes the exact expectation over the two equally likely signs.
noncomputable def avg (g : ℝ → ℝ) : List ℝ → ℝ → ℝ
  | [], x => g x
  | a::l, x => (avg g l (x+a)+avg g l (x-a))/2
noncomputable def pr (l : List ℝ) (x : ℝ) :=
  avg (fun t => if |t| ≤ 1 then 1 else 0) l x
noncomputable def energy (l : List ℝ) : ℝ := (l.map fun x => x^2).sum
noncomputable def F (c : ℝ) := (1-3*c^2)/2
noncomputable def B (p : ℝ) :=
  (2:ℝ)^(p/2) * Real.Gamma ((p+1)/2) / Real.sqrt Real.pi

def claim_1 : Prop := ∀ (x : ℝ) (v : List ℝ), |x| ≤ 1 →
  energy v ≤ (2/7)*(1+|x|)^2 → 37/98 ≤ pr v x
def claim_2 : Prop := ∀ v : List ℝ, energy v ≤ 1 → 37/98 ≤ pr v 0
def claim_3 : Prop := ∀ (c x : ℝ) (v : List ℝ), 0 ≤ c → |x| ≤ 1 →
  energy v ≤ c*(1+|x|)^2 → F c ≤ pr v x
def claim_4 : Prop := ∀ v : List ℝ, energy v ≤ 1 → 13/32 < pr v 0
def claim_5 : Prop := ∀ p : ℝ, 2 ≤ p → ∀ v : List ℝ,
  avg (fun t => |t|^p) v 0 ≤ B p*(energy v)^(p/2)

variable {v w u l : List ℝ} {x y a b c : ℝ}
theorem prStep (a : ℝ) (v : List ℝ) (x : ℝ) :
    pr (a::v) x=(pr v (x+a)+pr v (x-a))/2 := rfl
theorem addE (v w : List ℝ) : energy (v++w)=energy v+energy w := by simp [energy]
theorem consE (a : ℝ) (v : List ℝ) : energy (a::v)=a^2+energy v := by simp [energy]
theorem energyNN (v : List ℝ) : 0 ≤ energy v := by
  induction v with
  | nil => simp [energy]
  | cons a v h => rw [consE];positivity

theorem atZero (h : |x| ≤ 1) (z : ℝ) :
    (1+|x|)^4 ≤ (1+|x|)^4*(pr [] (x+z)+pr [] (x-z))+z^4 := by
  unfold pr
  simp only [avg]
  by_cases d : |z| ≤ 1+|x|
  · have p : |x+z| ≤ 1 ∨ |x-z| ≤ 1 := by
      rw [abs_le,abs_le]
      rw [abs_le] at h
      cases le_total 0 x with
      | inl a => rw [abs_of_nonneg a,abs_le] at d;by_cases v : z ≤ 0 <;> [left;right] <;> constructor <;> linarith
      | inr a => rw [abs_of_nonpos a,abs_le] at d;by_cases v : z ≤ 0 <;> [right;left] <;> constructor <;> linarith
    split_ifs <;> first | tauto | nlinarith [show 0 ≤ (1+|x|)^4 by positivity,show 0 ≤ z^4 by positivity]
  have g := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|x|) (le_of_not_ge d) 4
  rw [Even.pow_abs (by decide : Even 4)] at g
  exact g.trans (le_add_of_nonneg_left (by split_ifs <;> positivity))

theorem moment (h : |x| ≤ 1) (v : List ℝ) (z : ℝ) :
    (1+|x|)^4 ≤ (1+|x|)^4*(pr v (x+z)+pr v (x-z))+
      (z^4+6*z^2*energy v+3*(energy v)^2) := by
  induction v generalizing z with
  | nil => simpa [energy] using atZero h z
  | cons a l ih =>
    have u := ih (z+a)
    have w := ih (z-a)
    rw [prStep,prStep,consE]
    rw [←add_assoc x z a,sub_add_eq_sub_sub x z a] at u
    rw [←add_sub_assoc x z a,show x-(z-a)=x-z+a by ring] at w
    nlinarith only [u,w,show 0 ≤ a^4 by positivity]

theorem prove_claim_3 : claim_3 := by
  intro c x v p h w
  have u := moment h v 0
  simp only [add_zero,sub_zero,zero_pow (by decide : 4 ≠ 0),zero_pow (by decide : 2 ≠ 0),
    mul_zero,zero_mul,zero_add] at u
  have e := pow_le_pow_left₀ (energyNN v) w 2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+|x|)^4)
  unfold F
  nlinarith only [u,e]

theorem prove_claim_1 : claim_1 := by
  intro x v h w
  exact (show (37:ℝ)/98=F (2/7) by norm_num [F]).trans_le
    (prove_claim_3 _ _ _ (by norm_num) h w)

theorem prNN (v : List ℝ) (x) : 0 ≤ pr v x := by
  induction v generalizing x with
  | nil => simp [pr,avg];split <;> simp
  | cons a v ih => rw [prStep];exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem prEven (v : List ℝ) (x) : pr v (-x)=pr v x := by
  induction v generalizing x with
  | nil => simp [pr,avg]
  | cons a l ih =>
    rw [prStep,prStep,show -x+a=-(x-a) by ring,show -x-a=-(x+a) by ring,ih,ih,add_comm]

theorem prPerm (h : v.Perm w) (x) : pr v x=pr w x := by
  induction h generalizing x with
  | nil => rfl
  | cons a h ih => rw [prStep,prStep,ih,ih]
  | swap a b v =>
    simp only [prStep]
    rw [show x+b+a=x+a+b by ring,show x+b-a=x-a+b by ring,
      show x-b+a=x+a-b by ring,show x-b-a=x-a-b by ring]
    ring
  | trans _ _ p q => exact (p _).trans (q _)

theorem prAbs (v : List ℝ) (x) : pr (v.map abs) x=pr v x := by
  induction v generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,prStep,prStep,ih,ih]
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,sub_neg_eq_add,←sub_eq_add_neg,add_comm]

theorem success (h : |x| ≤ 1) : pr [] x=1 := by simp [pr,avg,h]

theorem lastTwo (p : 0 ≤ b) (q : b ≤ a) (r : a ≤ 1) (t : a+2*b ≤ 2)
    (h : |x| ≤ 1) : 1/2 ≤ pr [b,a] x := by
  suffices u : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → 1/2 ≤ pr [b,a] z by
    rcases le_total 0 x with s|s
    · exact u _ s ((le_abs_self x).trans h)
    rw [←prEven]
    exact u _ (neg_nonneg.mpr s) (by rw [←abs_of_nonpos s];exact h)
  intro z w m
  simp only [prStep]
  have k := success (x:=z+b-a) (by rw [abs_le];constructor <;> linarith)
  by_cases e : 1-b < z
  · have v := success (x:=z-b-a) (by rw [abs_le];constructor <;> linarith)
    linarith [prNN [] (z+b+a),prNN [] (z-b+a)]
  have g : z+b ≤ 1 := by linarith
  rcases le_total b z with s|s
  · have v := success (x:=z-b-a) (by rw [abs_le];constructor <;> linarith)
    linarith [prNN [] (z+b+a),prNN [] (z-b+a)]
  have v := success (x:=z-b+a) (by rw [abs_le];constructor <;> linarith)
  linarith [prNN [] (z+b+a),prNN [] (z-b-a)]

variable {K r E : ℝ}
noncomputable def slope (K r : ℝ) := (K^2+K+1-r)/(2*K+1)^2
theorem ceiling (c : ℝ) : F c ≤ 1/2 := by unfold F;nlinarith [sq_nonneg c]

theorem mixed (h : 2 ≤ K) : 13/32 < (F (slope K 0)+F (slope K 2))/2 := by
  have w : 0 < 2*K+1 := by linarith
  unfold F slope
  field_simp
  nlinarith

theorem ratioBound (h : 2 ≤ K) (v : r=0 ∨ r=2)
    (l : (K+r)*(1-x)^2 ≤ E) (m : 1 ≤ (K+1)*(E-(r-1)*(1-x)^2)) :
    1-E ≤ slope K r*(1+x)^2 := by
  let d := K^2+K+1-r
  have p : 0 ≤ d := by unfold d;rcases v with e|e <;> nlinarith
  have a : 0 ≤ K+2*r-1 := by rcases v with e|e <;> linarith
  have b : 0 ≤ K+2-2*r := by rcases v with e|e <;> linarith
  have y : 0 < K+1 := by linarith
  have z : 0 < 2*K+1 := by linarith
  have step : (1-E)*(K+1)*(2*K+1) ≤ d*(2-(K+1)*(1-x)^2) := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_left m a,
      mul_le_mul_of_nonneg_left l (mul_nonneg b y.le)]
  have t : (2*K+1)*(2-(K+1)*(1-x)^2) ≤ (K+1)*(1+x)^2 := by
    nlinarith only [sq_nonneg ((K+1)*x-K)]
  change 1-E ≤ d/(2*K+1)^2*(1+x)^2
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ y
  linarith only [mul_le_mul_of_nonneg_left t p,mul_le_mul_of_nonneg_left step z.le]

theorem stop (h : 2 ≤ K) (b : r=0 ∨ r=2) (u : |x| ≤ 1)
    (l : (K+r)*(1-|x|)^2 ≤ E) (m : 1 ≤ (K+1)*(E-(r-1)*(1-|x|)^2))
    (t : E+energy v ≤ 1) : F (slope K r) ≤ pr v x := by
  have p : 0 ≤ slope K r := by
    unfold slope
    exact div_nonneg (by rcases b with e|e <;> nlinarith) (sq_nonneg _)
  exact prove_claim_3 _ _ _ p u ((le_sub_iff_add_le'.mpr t).trans (ratioBound h b l m))

theorem lowerSq (v : List ℝ) (s : ℝ) :
    2*s*v.sum-v.length*s^2 ≤ energy v := by
  induction v with
  | nil => simp [energy]
  | cons a v ih =>
    rw [List.sum_cons,List.length_cons,consE]
    push_cast
    nlinarith [sq_nonneg (s-a)]

theorem cauchy (v : List ℝ) : v.sum^2 ≤ v.length*energy v := by
  by_cases z : v.length=0
  · simp [List.length_eq_zero_iff.mp z]
  have p : (0:ℝ) < v.length := by positivity
  have g := lowerSq v (v.sum/v.length)
  field_simp at g
  nlinarith

structure EndPair (b a : ℝ) : Prop where
  nn : 0 ≤ b
  le : b ≤ a
  cap : a ≤ 1
  total : a+2*b ≤ 2
def positive (v : List ℝ) := ∀ y ∈ v, 0 ≤ y
def enough (K r E y : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → t ≤ y → (K+r)*t^2 ≤ E ∧ 1 ≤ (K+1)*(E-(r-1)*t^2)

theorem stepAbs (h : |x|+y ≤ 1) (p : 0 ≤ y) :
    |x+y| ≤ 1 ∧ |x-y| ≤ 1 := by
  rw [abs_le,abs_le]
  have := le_abs_self x
  have := neg_le_abs x
  constructor <;> constructor <;> linarith

theorem walk (tail : EndPair b a) (h : 2 ≤ K) (g : r=0 ∨ r=2)
    (p : positive l) (u : |x| ≤ 1) (s : E+energy (l++[b,a]) ≤ 1)
    (q : ∀ y ∈ l, enough K r E y) : F (slope K r) ≤ pr (l++[b,a]) x := by
  induction l generalizing x E with
  | nil => exact (ceiling _).trans (lastTwo tail.nn tail.le tail.cap tail.total u)
  | cons y l ih =>
    by_cases v : y ≤ 1-|x|
    · have t := stepAbs (x:=x) (y:=y) (by linarith) (p y (by simp))
      have step (z) (w : |z| ≤ 1) : F (slope K r) ≤ pr (l++[b,a]) z := by
        apply ih (E:=E+y^2) (fun _ m => p _ (.tail _ m)) w
        · rw [List.cons_append,consE] at s;linarith
        intro v d m b k
        obtain ⟨i,j⟩ := q v (.tail _ d) m b k
        exact ⟨by nlinarith,by nlinarith [mul_nonneg (by linarith : 0 ≤ K+1) (sq_nonneg y)]⟩
      rw [List.cons_append,prStep]
      linarith [step _ t.1,step _ t.2]
    obtain ⟨y,z⟩ := q y (by simp) _ (sub_nonneg.mpr u) (le_of_not_ge v)
    exact stop h g u y z s

theorem safeRun (p : positive l) (u : |x|+l.sum ≤ 1) (t : EndPair b a) :
    1/2 ≤ pr (l++[b,a]) x := by
  induction l generalizing x with
  | nil => exact lastTwo t.nn t.le t.cap t.total (by simpa using u)
  | cons y l ih =>
    have z : 0 ≤ y := p y (by simp)
    rw [List.sum_cons] at u
    have v : |x+y|+l.sum ≤ 1 := by linarith [abs_add_le x y,abs_of_nonneg z]
    have w : |x-y|+l.sum ≤ 1 := by linarith [abs_sub x y,abs_of_nonneg z]
    have q : positive l := fun _ m => p _ (.tail _ m)
    rw [List.cons_append,prStep]
    linarith [ih q v,ih q w]

theorem defer (l : List ℝ) (p : positive l) (x C : ℝ) (v : List ℝ)
    (g : ∀ u, |u| ≤ |x|+l.sum → C ≤ pr v u) : C ≤ pr (l++v) x := by
  induction l generalizing x with
  | nil => exact g x (by simp)
  | cons y l ih =>
    have h : 0 ≤ y := p y (by simp)
    have q : positive l := fun _ m => p _ (.tail _ m)
    simp only [List.sum_cons] at g
    have z := ih q (x+y) (fun u t => g _ (by linarith [abs_add_le x y,abs_of_nonneg h]))
    have w := ih q (x-y) (fun u t => g _ (by linarith [abs_sub x y,abs_of_nonneg h]))
    rw [List.cons_append,prStep]
    linarith

theorem minEnergy (v : List ℝ) (h : 0 ≤ y) (t : ∀ z ∈ v, y ≤ z) :
    (v.length:ℝ)*y^2 ≤ energy v := by
  induction v with
  | nil => simp [energy]
  | cons z l ih =>
    have e := ih (fun _ m => t _ (.tail _ m))
    have d := t z (by simp)
    rw [consE,List.length_cons]
    push_cast
    nlinarith

theorem nextEnergy (v : List ℝ) (b : 1 ≤ v.sum+y) :
    1 ≤ ((v.length:ℝ)+1)*(energy v+y^2) := by
  have m := cauchy (y::v)
  rw [List.sum_cons,consE,List.length_cons] at m
  push_cast at m
  nlinarith

structure Cross (v : List ℝ) (y : ℝ) (w : List ℝ) : Prop where
  size : 2 ≤ (v.length:ℝ)
  nn : 0 ≤ y
  small : v.sum ≤ 1
  large : 1 < v.sum+y
  front : ∀ z ∈ v, y ≤ z
  back : ∀ z ∈ w, 0 ≤ z ∧ z ≤ y
  sort : w.Pairwise (· ≥ ·)

theorem early (tail : EndPair b a) (h : Cross v y w)
    (e : energy v + energy ((y::w)++[b,a]) ≤ 1) (p : |x| ≤ v.sum) :
    F (slope v.length 0) ≤ pr ((y::w)++[b,a]) x := by
  have u := p.trans h.small
  have l := minEnergy v h.nn h.front
  by_cases t : y ≤ 1-|x|
  · have z := stepAbs (x:=x) (y:=y) (by linarith) h.nn
    have nn := nextEnergy v h.large.le
    have g (s) (q : |s| ≤ 1) : F (slope v.length 0) ≤ pr (w++[b,a]) s := by
      apply walk (E:=energy v+y^2) tail h.size (Or.inl rfl) (fun i m => (h.back i m).1) q
      · rw [List.cons_append,consE] at e
        linarith
      intro i m j b d
      have t := pow_le_pow_left₀ b (d.trans (h.back _ m).2) 2
      rw [add_zero]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) v.length)],
        by nlinarith [show (0:ℝ) ≤ (v.length:ℝ)*j^2 by positivity]⟩
    rw [List.cons_append,prStep]
    linarith [g _ z.1,g _ z.2]
  apply stop h.size (Or.inl rfl) u _ _ e
  · rw [add_zero]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr u)
      (le_of_not_ge t) 2) (Nat.cast_nonneg _)).trans l
  have k := nextEnergy v (y:=1-|x|) (by linarith)
  linarith

theorem late (tail : EndPair b a) (h : Cross v y w)
    (e : energy v + energy ((y::w)++[b,a]) ≤ 1) (p : |x|+2*y ≤ v.sum) :
    F (slope v.length 2) ≤ pr ((y::w)++[b,a]) x := by
  have t := h.small
  have m := nextEnergy v h.large.le
  have g := minEnergy v h.nn h.front
  cases w with
  | nil =>
    apply (ceiling _).trans
    exact safeRun (by simp [positive,h.nn]) (by simp;linarith [h.nn]) tail
  | cons z w =>
    obtain ⟨z0,zy⟩ := h.back z (by simp)
    apply defer [y,z] (by simp [positive,h.nn,z0]) x _ (w++[b,a])
    intro s r
    rw [List.sum_cons,List.sum_singleton] at r
    apply walk (E:=energy v+y^2+z^2) tail h.size (Or.inr rfl)
      (fun i u => (h.back i (.tail _ u)).1) (by linarith)
    · simp only [List.cons_append,consE] at e
      linarith
    intro i u j b d
    have r : j^2 ≤ z^2 := pow_le_pow_left₀ b (d.trans ((List.pairwise_cons.mp h.sort).1 i u)) 2
    have a : z^2 ≤ y^2 := pow_le_pow_left₀ z0 zy 2
    have e := mul_le_mul_of_nonneg_left (r.trans a) (Nat.cast_nonneg (α:=ℝ) v.length)
    have f := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α:=ℝ) v.length)
    constructor <;> linarith

theorem cutPoint (l : List ℝ) (x : ℝ) (p : x ≤ 1) (m : 1 < x+l.sum) :
    ∃ v y w, l=v++y::w ∧ x+v.sum ≤ 1 ∧ 1 < x+v.sum+y := by
  induction l generalizing x with
  | nil => simp at m;linarith
  | cons a l ih =>
    by_cases t : x+a ≤ 1
    · rw [List.sum_cons,←add_assoc] at m
      obtain ⟨v,y,w,h,r,s⟩ := ih _ t m
      exact ⟨a::v,y,w,by rw [h];rfl,by rw [List.sum_cons];linarith,by rw [List.sum_cons];linarith⟩
    exact ⟨[],a,l,rfl,by simp [p],by simp;linarith⟩

theorem splitFirst (l : List ℝ) (x y) :
    pr (x::y::l) 0=(pr l (x+y)+pr l (x-y))/2 := by
  simp only [prStep,zero_add,zero_sub]
  rw [show -x+y=-(x-y) by ring,show -x-y=-(x+y) by ring,prEven,prEven]
  ring

theorem arranged (tail : EndPair b a) (p : positive (x::c::l))
    (q : (x::c::l).Pairwise (· ≥ ·)) (s : x+c ≤ 1)
    (t : energy ((x::c::l)++[b,a]) ≤ 1) :
    13/32 < pr ((x::c::l)++[b,a]) 0 := by
  by_cases f : x+c+l.sum ≤ 1
  · apply lt_of_lt_of_le (by norm_num : (13:ℝ)/32<1/2)
    exact safeRun p (by simp;linarith) tail
  obtain ⟨v,y,w,r,h,d⟩ := cutPoint l _ s (lt_of_not_ge f)
  subst l
  let V := x::c::v
  have eq : x::c::(v++y::w)=V++y::w := rfl
  have u : V.sum=x+c+v.sum := by simp [V,add_assoc]
  have xp : 0 ≤ x := p _ (by simp)
  have cp : 0 ≤ c := p _ (by simp)
  have xc : c ≤ x := (List.pairwise_cons.mp q).1 _ (by simp)
  have yc : y ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp q).2).1 _ (by simp)
  have vp : positive v := fun i g => p i (by simp [g])
  have z : Cross V y w := by
    rw [eq,List.pairwise_append] at q
    exact ⟨by simp [V];linarith,p _ (by simp),by linarith,by linarith,
      fun i m => q.2.2 i m _ (by simp),fun i m =>
        ⟨p _ (by simp [m]),(List.pairwise_cons.mp q.2.1).1 i m⟩,(List.pairwise_cons.mp q.2.1).2⟩
  rw [eq,List.append_assoc,addE] at t
  let R := (y::w)++[b,a]
  have m : F (slope V.length 0) ≤ pr (v++R) (x+c) := by
    refine defer v vp _ _ R fun g r => early tail z t ?_
    rw [abs_of_nonneg (add_nonneg xp cp)] at r
    exact r.trans_eq u.symm
  have n : F (slope V.length 2) ≤ pr (v++R) (x-c) := by
    refine defer v vp _ _ R fun g r => late tail z t ?_
    rw [abs_of_nonneg (sub_nonneg.mpr xc)] at r
    linarith
  rw [List.cons_append,List.cons_append,List.append_assoc,splitFirst]
  exact (mixed z.size).trans_le (div_le_div_of_nonneg_right (add_le_add m n) (by norm_num))

theorem sortedBound (p : positive v) (q : v.Pairwise (· ≥ ·)) (m : 4 ≤ v.length)
    (g : energy v ≤ 1) : 13/32 < pr v 0 := by
  obtain _|⟨a,_|⟨x,_|⟨b,_|⟨c,l⟩⟩⟩⟩ := v <;> simp at m
  have d : (a::x::b::c::l).Perm ((x::c::l)++[b,a]) := by
    rw [List.perm_iff_count]
    intro i
    simp [List.count_cons]
    omega
  have t : energy ((x::c::l)++[b,a]) ≤ 1 := (d.map (fun a => a^2)).sum_eq.symm.trans_le g
  obtain ⟨f,q⟩ := List.pairwise_cons.mp q
  obtain ⟨r,q⟩ := List.pairwise_cons.mp q
  obtain ⟨s,q⟩ := List.pairwise_cons.mp q
  have ax : x ≤ a := f x (by simp)
  have xb : b ≤ x := r b (by simp)
  have bc : c ≤ b := s c (by simp)
  have bp := p b (by simp)
  have cp := p c (by simp)
  have lp := energyNN l
  simp only [consE] at g
  have sum : a+x+b+c ≤ 2 := by
    have h := cauchy [a,x,b,c]
    norm_num [energy] at h
    nlinarith
  rw [prPerm d]
  refine arranged ⟨bp,by linarith,by nlinarith [sq_nonneg x,sq_nonneg b,sq_nonneg c],
    by linarith⟩ ?_ (List.pairwise_cons.mpr ⟨?_,q⟩) (by linarith) t
  · intro i h
    exact p i (by simp at h ⊢;tauto)
  intro i h
  exact r _ (.tail _ h)

theorem prove_claim_4 : claim_4 := by
  intro v h
  let w := (0:ℝ)::0::0::0::v.map abs
  let l := w.mergeSort (fun a b => decide (a ≥ b))
  have p := List.mergeSort_perm w (fun a b => decide (a ≥ b))
  have e : energy l=energy v := by
    refine (p.map (fun a => a^2)).sum_eq.trans ?_
    simp [w,energy,Function.comp_def,sq_abs]
  have g : positive l := by
    intro y d
    have r : y ∈ w := p.mem_iff.mp d
    simp [w] at r
    rcases r with rfl|⟨z,_,rfl⟩
    · exact le_rfl
    exact abs_nonneg _
  have s : l.Pairwise (· ≥ ·) := List.sortedGE_mergeSort.pairwise
  have m : 4 ≤ l.length := by rw [p.length_eq];simp [w]
  have t := sortedBound g s m (e.trans_le h)
  rw [prPerm p] at t
  simpa [w,prStep,prAbs] using t

theorem prove_claim_2 : claim_2 := fun v h =>
  (show (37:ℝ)/98 ≤ 13/32 by norm_num).trans (prove_claim_4 v h).le

noncomputable def signed {n : ℕ} (v : Fin n → ℝ) (s : Fin n → Bool) :=
  ∑ i, if s i then v i else -v i

-- The recursive average equals the uniform average of all 2^n sign choices.
theorem uniformCube {n : ℕ} (v : Fin n → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    avg g (List.ofFn v) x =
      (∑ s : Fin n → Bool, g (x+signed v s))/2^n := by
  induction n generalizing x with
  | zero => simp [avg,signed]
  | succ n ih =>
    rw [List.ofFn_succ,avg,ih,ih,
      ←Equiv.sum_comp (Fin.consEquiv (n:=n) (fun _ => Bool)),Fintype.sum_prod_type,Fintype.sum_bool]
    let f := fun i : Fin n => v i.succ
    have e (b : Bool) (s : Fin n → Bool) :
        signed v (Fin.cons b s)=(if b then v 0 else -v 0)+signed f s := by
      unfold signed f
      rw [Fin.sum_univ_succ]
      simp
    simp only [Fin.consEquiv_apply,e,ite_true,Bool.false_eq_true,ite_false,←add_assoc,sub_eq_add_neg]
    ring

theorem uniformGood (v : List ℝ) (x : ℝ) :
    pr v x=
    ((univ.filter fun s => |x+signed v.get s| ≤ 1).card:ℝ)/2^v.length := by
  have h := uniformCube v.get (fun y => if |y| ≤ 1 then (1:ℝ) else 0) x
  rw [List.ofFn_get] at h
  simpa only [pr,sum_boole] using h

end Audit.A8509
