import Mathlib
import Audit.A3546

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8519

open Audit.A3546 Finset Filter
open scoped Classical Topology

-- arXiv 1110.3489v4, Proposition 5.3 and Lemma 5.5.
-- The rescaled log coordinates are an exponential tilt of one fixed
-- finite measure. They concentrate at the unique maximizer of F0.
-- For the deterministic limit, the insertion recursion determines
-- exponential rates. A telescoping product over the unused columns
-- then recovers the leading constant on the diagonal.
variable {N : ℕ} {t₀ : TriArray N}

abbrev Input (N : ℕ) := ℝ × TriArray N
noncomputable def along (t₀ : TriArray N) : Filter (Input N) :=
  atTop ×ˢ nhdsWithin t₀ (W0 N)

def Scaled (t₀ : TriArray N) (a : ℝ) (u : Input N → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (fun p => Real.exp (a*p.1)*u p) (along t₀) (𝓝 c)

variable {a b : ℝ} {u v : Input N → ℝ}

lemma scaledZero : Scaled t₀ 0 u ↔ ∃ c : ℝ, 0 < c ∧ Tendsto u (along t₀) (𝓝 c) := by
  simp [Scaled]

lemma scaledConst {c : ℝ} (hc : 0 < c) : Scaled t₀ 0 (fun _ => c) :=
  scaledZero.mpr ⟨c,hc,tendsto_const_nhds⟩

lemma scaledMul (x : Scaled t₀ a u) (y : Scaled t₀ b v) :
    Scaled t₀ (a+b) (fun p => u p*v p) := by
  obtain ⟨s,hs,f⟩ := x
  obtain ⟨t,ht,g⟩ := y
  refine ⟨s*t,mul_pos hs ht,(f.mul g).congr ?_⟩
  intro p
  rw [add_mul,Real.exp_add]
  ring

lemma scaledDiv (x : Scaled t₀ a u) (y : Scaled t₀ b v) :
    Scaled t₀ (a-b) (fun p => u p/v p) := by
  obtain ⟨s,hs,f⟩ := x
  obtain ⟨t,ht,g⟩ := y
  refine ⟨s/t,div_pos hs ht,(f.div g ht.ne').congr ?_⟩
  intro p
  rw [Pi.div_apply,sub_mul,Real.exp_sub]
  ring

lemma scaledLess (x : Scaled t₀ a u) (h : b < a) :
    Tendsto (fun p => Real.exp (b*p.1)*u p) (along t₀) (𝓝 0) := by
  obtain ⟨s,_,f⟩ := x
  have fst : Tendsto (fun p : Input N => p.1) (along t₀) atTop := tendsto_fst
  have vanish : Tendsto (fun p : Input N => Real.exp ((b-a)*p.1)) (along t₀) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (fst.const_mul_atTop_of_neg (sub_neg.mpr h))
  have z := vanish.mul f
  rw [zero_mul] at z
  apply z.congr
  intro p
  rw [← mul_assoc,← Real.exp_add,show (b-a)*p.1+a*p.1=b*p.1 by ring]

lemma scaledVanish (x : Scaled t₀ a u) (h : 0 < a) : Tendsto u (along t₀) (𝓝 0) := by
  simpa using scaledLess x h

lemma scaledAdd (x : Scaled t₀ a u) (y : Scaled t₀ b v) :
    Scaled t₀ (min a b) (fun p => u p+v p) := by
  rcases lt_trichotomy a b with h|rfl|h
  · obtain ⟨s,hs,f⟩ := x
    rw [min_eq_left h.le]
    refine ⟨s,hs,?_⟩
    simp only [mul_add]
    simpa using f.add (scaledLess y h)
  · obtain ⟨s,hs,f⟩ := x
    obtain ⟨t,ht,g⟩ := y
    rw [min_self]
    refine ⟨s+t,add_pos hs ht,?_⟩
    simp only [mul_add]
    exact f.add g
  · obtain ⟨s,hs,g⟩ := y
    rw [min_eq_right h.le]
    refine ⟨s,hs,?_⟩
    simp only [mul_add]
    simpa using (scaledLess x h).add g

noncomputable def expo (m k l : ℕ) : ℝ :=
  if l ≤ m then 0 else ((k : ℝ)+1+m)/2-l

noncomputable def carry (m l : ℕ) : ℝ := if l ≤ m+1 then 0 else 1/2

lemma expoStart (k l : ℕ) (hl : 1 ≤ l) : expo 0 k l = rhoShift k l := by
  rw [expo,ite_eq_right (by omega),rhoShift]
  push_cast
  ring

lemma expoDiag (m l : ℕ) : expo (m+1) l l = carry m l + expo m l l := by
  rcases le_or_gt l m with hs|hs
  · simp [expo,carry,hs,show l ≤ m+1 by omega]
  rcases eq_or_lt_of_le (show m+1 ≤ l by omega) with rfl|he
  · simp [expo,carry]; ring
  · simp only [expo,carry,ite_eq_right he.not_ge,ite_eq_right hs.not_ge]
    push_cast
    ring

lemma expoRow (m k l : ℕ) (h : l ≤ k) :
    expo (m+1) (k+1) l = carry m l + min (expo (m+1) k l) (expo m (k+1) l) := by
  rcases le_or_gt l m with hs|hs
  · simp [expo,carry,hs,show l ≤ m+1 by omega]
  rcases eq_or_lt_of_le (show m+1 ≤ l by omega) with rfl|he
  · simp [expo,carry]
    have t : (m : ℝ)+1 ≤ k := by exact_mod_cast h
    linarith
  · simp only [expo,carry,ite_eq_right he.not_ge,ite_eq_right hs.not_ge]
    push_cast
    rw [min_eq_left (by linarith)]
    ring

lemma expoCarry (m k l : ℕ) :
    carry m (l+1) = (carry m l + (expo m (k+1) l + expo (m+1) k l)) -
      (expo m k l + expo (m+1) (k+1) l) := by
  unfold expo carry
  split_ifs <;> push_cast <;> first | ring1 | omega

lemma expoFront (m k : ℕ) (h : m+1 < k) : 0 < expo m k (m+1) := by
  rw [expo,ite_eq_right (by omega)]
  have u : (m : ℝ)+1 < k := by exact_mod_cast h
  push_cast
  linarith

abbrev Table := ℕ → ℕ → ℝ

noncomputable def evolve (d : Table) (p : Input N) (m : ℕ) :=
  gRSKIter (initArrFromT N p.1 p.2) d m

noncomputable def feed (d : Table) (p : Input N) (m l : ℕ) :=
  gRSKStepB (evolve d p m) (d (m+1)) l

def positiveInput (N m : ℕ) (d : Table) :=
  ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ N → 0 < d i j

variable (d : Table) {m k l : ℕ}

lemma diagStep (p : Input N) (m : ℕ) (hl : 1 ≤ l) :
    evolve d p (m+1) l l = feed d p m l l * evolve d p m l l := by
  unfold evolve feed
  rw [gRSKIter,gRSKStep,ite_eq_left ⟨hl,le_rfl⟩,rowInsertXi_eq_self _ hl]
  rfl

lemma updateStep (p : Input N) (m : ℕ) (hl : 1 ≤ l) (h : l ≤ k) :
    evolve d p (m+1) (k+1) l = feed d p m l (k+1) *
      (evolve d p (m+1) k l + evolve d p m (k+1) l) := by
  unfold evolve feed
  rw [gRSKIter,gRSKStep,ite_eq_left ⟨hl,h.trans (Nat.le_succ _)⟩,
    rowInsertXi_succ _ _ h,gRSKStep,ite_eq_left ⟨hl,h⟩]
  rfl

lemma updateFeed (p : Input N) (m : ℕ) (hl : 1 ≤ l) (h : l ≤ k) :
    feed d p m (l+1) (k+1) =
      feed d p m l (k+1) * (evolve d p m (k+1) l * evolve d p (m+1) k l) /
        (evolve d p m k l * evolve d p (m+1) (k+1) l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  unfold feed evolve
  rw [gRSKStepB,rowInsertB,ite_eq_right (by omega),gRSKIter,gRSKStep,
    ite_eq_left ⟨hl,h⟩,gRSKStep,ite_eq_left ⟨hl,h.trans (Nat.le_succ _)⟩]
  rfl

def Shape (t₀ : TriArray N) (a : ℝ) (u : Input N → ℝ) : Prop :=
  Scaled t₀ a u ∧ ∀ p, 0 < u p

lemma shapeMul (x : Shape t₀ a u) (y : Shape t₀ b v) :
    Shape t₀ (a+b) (fun p => u p*v p) :=
  ⟨scaledMul x.1 y.1,fun p => mul_pos (x.2 p) (y.2 p)⟩

lemma shapeDiv (x : Shape t₀ a u) (y : Shape t₀ b v) :
    Shape t₀ (a-b) (fun p => u p/v p) :=
  ⟨scaledDiv x.1 y.1,fun p => div_pos (x.2 p) (y.2 p)⟩

lemma shapeAdd (x : Shape t₀ a u) (y : Shape t₀ b v) :
    Shape t₀ (min a b) (fun p => u p+v p) :=
  ⟨scaledAdd x.1 y.1,fun p => add_pos (x.2 p) (y.2 p)⟩

lemma shapeInit (t₀ : TriArray N) (hl : 1 ≤ l) (h : l ≤ k) (hk : k ≤ N) :
    Shape t₀ (expo 0 k l) (fun p => evolve d p 0 k l) := by
  let f (t : TriArray N) := triGet t (k-1) (l-1) (by omega) (by omega)
  have cont : Continuous f := continuous_triGet _ _ _ _
  have snd : Tendsto (fun p : Input N => p.2) (along t₀) (𝓝 t₀) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have e (p : Input N) :
      evolve d p 0 k l = Real.exp (f p.2 - p.1*rhoShift k l) := by
    rw [evolve,gRSKIter,initArrFromT,dite_eq_left ⟨hl,h,hk⟩]
  refine ⟨⟨Real.exp (f t₀),Real.exp_pos _,?_⟩,fun p => by simp only [e]; exact Real.exp_pos _⟩
  apply (((cont.tendsto t₀).comp snd).rexp).congr
  intro p
  simp only [e,expoStart _ _ hl,← Real.exp_add,Function.comp_apply]
  congr 1
  ring

def Shaped (t₀ : TriArray N) (m : ℕ) :=
  ∀ l k, 1 ≤ l → l ≤ k → k ≤ N → Shape t₀ (expo m k l) (fun p => evolve d p m k l)

def Feeding (t₀ : TriArray N) (m l : ℕ) :=
  ∀ k, l ≤ k → k ≤ N → Shape t₀ (carry m l) (fun p => feed d p m l k)

lemma shapeRow (old : Shaped d t₀ m) (hl : 1 ≤ l) (entry : Feeding d t₀ m l)
    (h : l ≤ k) (hk : k ≤ N) :
    Shape t₀ (expo (m+1) k l) (fun p => evolve d p (m+1) k l) := by
  induction k,h using Nat.le_induction with
  | base =>
    rw [expoDiag]
    simp_rw [fun p : Input N => diagStep d p m hl]
    exact shapeMul (entry _ le_rfl hk) (old _ _ hl le_rfl hk)
  | succ k h ih =>
    rw [expoRow _ _ _ h]
    simp_rw [fun p : Input N => updateStep d p m hl h]
    exact shapeMul (entry _ (by omega) hk)
      (shapeAdd (ih (by omega)) (old _ _ hl (by omega) hk))

lemma shapeFeed (old : Shaped d t₀ m) (hd : positiveInput N (m+1) d)
    (hl : 1 ≤ l) : Feeding d t₀ m l := by
  induction l,hl using Nat.le_induction with
  | base =>
    intro k hk hN
    have pos := hd (m+1) k (by omega) le_rfl hk hN
    rw [carry,ite_eq_left (by omega)]
    exact ⟨scaledConst pos,fun _ => pos⟩
  | succ l hl ih =>
    rintro (_|k) h hk
    · omega
    have a : l ≤ k := by omega
    have hN : k ≤ N := by omega
    rw [expoCarry]
    simp_rw [fun p : Input N => updateFeed d p m hl a]
    exact shapeDiv
      (shapeMul (ih _ (by omega) hk) (shapeMul (old _ _ hl (by omega) hk)
        (shapeRow d old hl ih a hN)))
      (shapeMul (old _ _ hl a hN) (shapeRow d old hl ih (by omega) hk))

lemma positivePrev (h : positiveInput N (m+1) d) : positiveInput N m d :=
  fun i j hi hm a b => h i j hi (hm.trans (Nat.le_succ _)) a b

lemma shapeAll (t₀ : TriArray N) (hd : positiveInput N m d) : Shaped d t₀ m := by
  induction m with
  | zero => exact fun _ _ => shapeInit d t₀
  | succ m ih =>
    have old := ih (positivePrev d hd)
    exact fun _ _ hl => shapeRow d old hl (shapeFeed d old hd hl)

lemma vanish (hd : positiveInput N m d) (h : m+1 < k) (hk : k ≤ N) :
    Tendsto (fun p => evolve d p m k (m+1)) (along t₀) (𝓝 0) :=
  scaledVanish (shapeAll d t₀ hd _ _ (by omega) h.le hk).1 (expoFront m k h)

lemma newLimit (t₀ : TriArray N) (hd : positiveInput N (m+1) d) (h : m+1 ≤ k) (hk : k ≤ N) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun p => evolve d p (m+1) k (m+1)) (along t₀) (𝓝 a) := by
  apply scaledZero.mp
  simpa [expo] using (shapeAll d t₀ hd _ _ (by omega) h hk).1

noncomputable def trail (p : Input N) (m k l : ℕ) :=
  ∏ j ∈ Icc l k, evolve d p m k j

lemma trailFront (p : Input N) (m : ℕ) (h : l ≤ k) :
    trail d p m k l = evolve d p m k l * trail d p m k (l+1) := by
  have eq : Icc l k = insert l (Icc (l+1) k) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [trail,trail,eq,prod_insert (by simp)]

lemma trailEmpty (p : Input N) (m k : ℕ) : trail d p m k (k+1) = 1 := by simp [trail]

lemma trailPos (p : Input N) (hd : positiveInput N m d) (hl : 1 ≤ l) (hk : k ≤ N) :
    0 < trail d p m k l := by
  apply prod_pos
  intro j hj
  obtain ⟨z,w⟩ := mem_Icc.mp hj
  exact (shapeAll d 0 hd _ _ (hl.trans z) w hk).2 p

-- Each outgoing factor cancels with the next incoming factor.
lemma trailCross (p : Input N) (hd : positiveInput N (m+1) d)
    (hl : 1 ≤ l) (h : l ≤ k+1) (hk : k+1 ≤ N) :
    trail d p (m+1) (k+1) l * trail d p m k l =
      feed d p m l (k+1) * trail d p m (k+1) l * trail d p (m+1) k l := by
  induction h using Nat.decreasingInduction with
  | self =>
    simp only [trailFront d p (m+1) (le_refl (k+1)),trailFront d p m (le_refl (k+1)),
      trailEmpty,mul_one,diagStep d p m (Nat.succ_pos k)]
  | of_succ j hj ih =>
    have le : j ≤ k := by omega
    have old : evolve d p m k j ≠ 0 :=
      ((shapeAll d 0 (positivePrev d hd) _ _ hl le (by omega)).2 p).ne'
    have new : evolve d p (m+1) (k+1) j ≠ 0 :=
      ((shapeAll d 0 hd _ _ hl hj.le hk).2 p).ne'
    rw [trailFront d p (m+1) hj.le,trailFront d p m le,
      trailFront d p m hj.le,trailFront d p (m+1) le]
    calc
      _ = evolve d p (m+1) (k+1) j * evolve d p m k j *
          (trail d p (m+1) (k+1) (j+1) * trail d p m k (j+1)) := by ring
      _ = _ := by
        rw [ih (by omega),updateFeed d p m hl le]
        field_simp

lemma trailUpdate (p : Input N) (hd : positiveInput N (m+1) d)
    (hl : 1 ≤ l) (h : l ≤ k) (hk : k+1 ≤ N) :
    trail d p (m+1) (k+1) (l+1) =
      trail d p m (k+1) l * (evolve d p (m+1) k l * trail d p (m+1) k (l+1)) /
      (trail d p m k l * (evolve d p (m+1) k l + evolve d p m (k+1) l)) := by
  have hN : k ≤ N := by omega
  have old := shapeAll d (0 : TriArray N) (positivePrev d hd)
  have z := (old _ _ hl (by omega) hk).2 p
  have w := (shapeAll d 0 hd _ _ hl h hN).2 p
  have inc := (shapeFeed d old hd hl _ (by omega) hk).2 p
  rw [eq_div_iff (mul_pos (trailPos d p (positivePrev d hd) hl hN) (add_pos w z)).ne']
  apply mul_left_cancel₀ inc.ne'
  have cross := trailCross d p hd hl (show l ≤ k+1 by omega) hk
  rw [trailFront d p (m+1) (show l ≤ k+1 by omega),
    trailFront d p (m+1) h,updateStep d p m hl h] at cross
  linear_combination cross

lemma rhoBalanced (k : ℕ) :
    ∑ i : Fin (k+1), rhoShift (k+1) (i.val+1) = 0 := by
  let rev : Fin (k+1) ≃ Fin (k+1) :=
    { toFun := fun i => ⟨k-i.val,by omega⟩
      invFun := fun i => ⟨k-i.val,by omega⟩
      left_inv := fun _ => Fin.ext (by dsimp;omega)
      right_inv := fun _ => Fin.ext (by dsimp;omega) }
  have eq (i : Fin (k+1)) :
      rhoShift (k+1) ((rev i).val+1) = -rhoShift (k+1) (i.val+1) := by
    have h : i.val ≤ k := by omega
    change rhoShift _ ((k-i.val)+1) = _
    unfold rhoShift
    push_cast [Nat.cast_sub h]
    ring
  have h := Equiv.sum_comp rev (fun i => rhoShift (k+1) (i.val+1))
  simp only [eq,sum_neg_distrib] at h
  linarith

lemma initialTrail (p : Input N) (hk : k < N) :
    trail d p 0 (k+1) 1 = Real.exp (∑ i : Fin (k+1), p.2 ⟨k,hk⟩ i) := by
  let r (i : Fin (k+1)) := rhoShift (k+1) (i.val+1)
  have t : ∑ i : Fin (k+1), (p.2 ⟨k,hk⟩ i - p.1*r i) = ∑ i : Fin (k+1), p.2 ⟨k,hk⟩ i := by
    rw [sum_sub_distrib,← mul_sum,show ∑ i, r i = 0 from rhoBalanced k,mul_zero,sub_zero]
  rw [←t,Real.exp_sum,trail]
  symm
  apply prod_bij (fun i _ => i.val+1)
  · intro i _
    rw [mem_Icc]
    omega
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨⟨j-1,by omega⟩,mem_univ _,by dsimp;omega⟩
  · intro i _
    rw [evolve,gRSKIter,initArrFromT,dite_eq_left (by omega)]
    rfl

def centered (t : TriArray N) := ∀ k : Fin N, ∑ i : Fin (k.val+1), t k i = 0

lemma firstLimit (h₀ : centered t₀) (h : 1 ≤ k) (hk : k ≤ N) :
    Tendsto (fun p => trail d p 0 k 1) (along t₀) (𝓝 1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hj : j < N := hk
  let i : Fin N := ⟨j,hj⟩
  let g (t : TriArray N) := ∑ l, t i l
  have cg : Continuous g := by unfold g; fun_prop
  have snd : Tendsto (fun p : Input N => p.2) (along t₀) (𝓝 t₀) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have target := ((cg.tendsto t₀).comp snd).rexp
  rw [show g t₀ = 0 from h₀ i,Real.exp_zero] at target
  exact target.congr (fun p => (initialTrail d p hj).symm)

lemma trailLimit (h₀ : centered t₀) (hd : positiveInput N m d)
    (h : m ≤ k) (hk : k ≤ N) :
    Tendsto (fun p => trail d p m k (m+1)) (along t₀) (𝓝 1) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simpa only [trailEmpty] using
        (tendsto_const_nhds : Tendsto (fun _ => (1 : ℝ)) (along t₀) (𝓝 1))
    | succ j => exact firstLimit d h₀ (by omega) hk
  | succ m main =>
    have old := positivePrev d hd
    induction k,h using Nat.le_induction with
    | base =>
      simp_rw [trailEmpty]
      exact tendsto_const_nhds
    | succ k bound ih =>
      have m1 : m+1 ≤ k := by omega
      have hn : k ≤ N := by omega
      obtain ⟨a,pos,live⟩ := newLimit d t₀ hd m1 hn
      have numerator := (main old (k := k+1) (by omega) hk).mul (live.mul (ih hn))
      have denominator := (main old (k := k) (by omega) hn).mul (live.add (vanish d old (by omega) hk))
      have q := numerator.div denominator (by simpa using pos.ne')
      simp only [one_mul,mul_one,add_zero,div_self pos.ne'] at q
      apply q.congr
      intro p
      exact (trailUpdate d p hd (Nat.succ_pos m) m1 hk).symm

lemma frontLimit  (h₀ : centered t₀) (hd : positiveInput N m d)
   (h : m+1 ≤ k) (hk : k ≤ N) :
    Tendsto (fun p => evolve d p m k (m+1)) (along t₀)
      (𝓝 (if k = m+1 then 1 else 0)) := by
  by_cases e : k = m+1
  · subst k
    rw [ite_eq_left rfl]
    have trailL := trailLimit d (t₀ := t₀) h₀ hd (by omega) hk
    apply trailL.congr
    intro p
    rw [trailFront d p m le_rfl,trailEmpty,mul_one]
  · rw [ite_eq_right e]
    exact vanish d hd (lt_of_le_of_ne h (Ne.symm e)) hk

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable def rowShift (M : ℝ) (v : Fin N → ℝ) (i : Fin N) :=
  Real.exp (v i-M*rhoShift N (i.val+1))

noncomputable def arrShift (M : ℝ) (t : TriArray N) : TriArray N :=
  fun k => rowShift M (t k)

noncomputable def coordsLog (z : TriArray N) : TriArray N :=
  fun i j => Real.log (z i j)

noncomputable def baseQ (θ v : Fin N → ℝ) :=
  (Kker N θ (rowShift 0 v)).map coordsLog

lemma rowShiftMeas (M : ℝ) : Measurable (rowShift (N := N) M) := by
  unfold rowShift; fun_prop

lemma arrShiftMeas (M : ℝ) : Measurable (arrShift (N := N) M) :=
  Measurable.of_eval fun i => (rowShiftMeas M).comp (measurable_pi_apply i)

lemma coordsLogMeas : Measurable (coordsLog (N := N)) := by
  unfold coordsLog; fun_prop

lemma haarShift (N : ℕ) (M : ℝ) :
    (volume : Measure (Fin N → ℝ)).map (rowShift M) = haarProd N := by
  let c (i : Fin N) := -(M*rhoShift N (i.val+1))
  let f (x : Fin N → ℝ) := fun i => Real.exp (x i)
  have m : Measurable f := by unfold f;fun_prop
  have : SigmaFinite (volume.map Real.exp) := sigmaFinite_haarPos
  have h : (volume : Measure (Fin N → ℝ)).map f = haarProd N :=
    Measure.pi_map_pi (μ := fun _ : Fin N => (volume : Measure ℝ)) (f := fun _ => Real.exp)
      (fun _ => Real.continuous_exp.measurable.aemeasurable)
  have mc : Measurable (fun x => x+c) := measurable_id.add_const c
  rw [show rowShift M (N := N) = f ∘ (· + c) by rfl,
    ← Measure.map_map m mc,map_add_right_eq_self,h]

variable {k : ℕ}

noncomputable def dropθ (θ : Fin (k+1) → ℝ) := fun i : Fin k => θ i.castSucc

noncomputable def localWeight (M : ℝ) (θ v : Fin (k+1) → ℝ) (x : Fin k → ℝ) :=
  ENNReal.ofReal (LakerDensity (k+1) θ (rowShift M v) (rowShift M x))

lemma shiftedDensity {f g : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (M : ℝ) :
    (∫⁻ x, g x ∂(haarProd k).withDensity f) =
      ∫⁻ y, f (rowShift M y)*g (rowShift M y) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg,←haarShift k M,
    lintegral_map (hf.mul hg) (rowShiftMeas _)]
  rfl

lemma rowIntegral (M : ℝ) (θ v : Fin (k+2) → ℝ)
    (f : TriRow (k+2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂Kker (k+2) θ (rowShift M v)) =
      ∫⁻ x, localWeight M θ v x *
        ∫⁻ w, f (triJoin w (rowShift M v)) ∂Kker (k+1) (dropθ θ) (rowShift M x) := by
  let y := rowShift M v
  let H (x : Fin (k+1) → ℝ) := (Kker (k+1) (dropθ θ) x).map (fun z => triJoin z y)
  have j : Measurable (fun z => triJoin z y) := measurable_curry_right (measurable_triJoin_pair _) y
  have hm : Measurable H := (Measure.measurable_map _ j).comp (measurable_Kker _ _)
  have hi : Measurable (fun x => ∫⁻ w, f w ∂H x) := (Measure.measurable_lintegral hf).comp hm
  have hd : Measurable (fun x : Fin (k+1) → ℝ => ENNReal.ofReal (LakerDensity (k+2) θ y x)) :=
    (measurable_LakerDensity (k+2) θ y).ennreal_ofReal
  rw [Kker]
  change (∫⁻ z, f z ∂(Laker (k+2) θ y).bind H) = _
  rw [Measure.lintegral_bind hm.aemeasurable hf.aemeasurable,Laker]
  refine (shiftedDensity hd hi M).trans ?_
  apply lintegral_congr
  intro x
  exact congrArg (localWeight M θ v x * ·) (lintegral_map hf j)

lemma baseBottom (θ v : Fin (k+1) → ℝ) :
    ∀ᵐ t ∂baseQ θ v, triBot t = v := by
  rw [baseQ,ae_map_iff coordsLogMeas.aemeasurable
    (measurableSet_eq_fun (measurable_triBot _) measurable_const)]
  filter_upwards [Kker_triBot_ae k θ (rowShift 0 v)] with z hz
  funext j
  change Real.log (triBot z j) = _
  simp [hz,rowShift]

lemma baseIntegral (θ v : Fin (k+2) → ℝ)
    (f : TriArray (k+2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t ∂baseQ θ v) = ∫⁻ x, localWeight 0 θ v x *
      ∫⁻ u, f (triJoin u v) ∂baseQ (dropθ θ) x := by
  rw [baseQ,lintegral_map hf coordsLogMeas,rowIntegral 0 θ v (fun a => f (coordsLog a)) (hf.comp coordsLogMeas)]
  apply lintegral_congr
  intro x
  have j : Measurable (fun u => triJoin u v) := measurable_curry_right (measurable_triJoin_pair _) v
  have e (w : TriRow (k+1)) :
      coordsLog (triJoin w (rowShift 0 v)) = triJoin (coordsLog w) v := by
    funext i a
    unfold coordsLog triJoin
    split <;> simp [rowShift]
  have m : Measurable (fun u => f (triJoin u v)) := hf.comp j
  rw [baseQ,lintegral_map m coordsLogMeas]
  simp only [e]

noncomputable def link (v : Fin (k+1) → ℝ) (x : Fin k → ℝ) :=
  - ∑ i, (Real.exp (x i-v i.castSucc) + Real.exp (v i.succ-x i))

noncomputable def drift (M : ℝ) (θ : Fin (k+1) → ℝ) :=
  M/2 * ∑ i : Fin k, (θ (Fin.last k) - θ i.castSucc)

noncomputable def speed (M : ℝ) := Real.exp (M/2)-1
noncomputable def E (x : ℝ) := ENNReal.ofReal (Real.exp x)

lemma Eadd (x y : ℝ) : E (x+y) = E x * E y := by
  rw [E,E,E,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

lemma localForm (M : ℝ) (θ v : Fin (k+1) → ℝ) (x : Fin k → ℝ) :
    localWeight M θ v x =
      E (drift M θ + (∑ i, (x i-v i.castSucc) * (θ (Fin.last k)-θ i.castSucc)) +
        Real.exp (M/2)*link v x) := by
  let s := rowShift M v
  let y := rowShift M x
  have eq (i : Fin k) : y i / s i.castSucc = Real.exp (M/2+(x i-v i.castSucc)) := by
    unfold y s rowShift
    rw [← Real.exp_sub]
    congr 1
    simp only [rhoShift,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    ring
  have eq' (i : Fin k) : s i.succ / y i = Real.exp (M/2+(v i.succ-x i)) := by
    unfold y s rowShift
    rw [← Real.exp_sub]
    congr 1
    simp only [rhoShift,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    ring
  unfold localWeight LakerDensity
  rw [dite_eq_left (Nat.succ_pos _)]
  change ENNReal.ofReal ((∏ i : Fin k, (y i/s i.castSucc)^(θ (Fin.last k)-θ i.castSucc)) *
    Real.exp (- ∑ i : Fin k, (y i/s i.castSucc + s i.succ/y i))) = _
  simp only [eq,eq',← Real.exp_mul,← Real.exp_sum,← Real.exp_add]
  unfold E
  congr 2
  simp only [add_mul,sum_add_distrib,← mul_sum,drift,link,Real.exp_add,mul_neg,mul_add]

lemma localFactor (M : ℝ) (θ v : Fin (k+1) → ℝ) (x : Fin k → ℝ) :
    localWeight M θ v x = E (drift M θ + speed M * link v x) * localWeight 0 θ v x := by
  rw [localForm,localForm,← Eadd]
  congr 1
  simp [drift,speed]
  ring

lemma shiftJoin (M : ℝ) (t : TriArray k) (v : Fin (k+1) → ℝ) :
    arrShift M (triJoin t v) = triJoin (arrShift M t) (rowShift M v) := by
  funext i j
  by_cases h : i.val < k
  · simp [arrShift,triJoin,rowShift,h]
  · have hi : i = Fin.last k := Fin.ext (by simp;omega)
    subst i
    simp [triJoin,arrShift,rowShift]

lemma fAsSum (t : TriArray (k+1)) :
    F0 (k+1) t = ∑ i : Fin k, link (t i.succ) (t i.castSucc) := by
  unfold link
  rw [sum_neg_distrib]
  rfl

lemma linkJoin (t : TriArray (k+1)) (v : Fin (k+2) → ℝ) :
    F0 (k+2) (triJoin t v) = F0 (k+1) t + link v (triBot t) := by
  rw [fAsSum,Fin.sum_univ_castSucc,fAsSum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    simp only [triJoin,Fin.val_succ,Fin.val_castSucc,dite_eq_left (by omega : i.val+1 < k+1),
      dite_eq_left (by omega : i.val < k+1)]
    rfl
  · change link (triBot (triJoin t v)) (triBot (triInit (triJoin t v))) = _
    rw [triBot_triJoin,triInit_triJoin]

noncomputable def densityTilt (c M : ℝ) (t : TriArray N) := E (c + speed M * F0 N t)

lemma tiltMeas (c M : ℝ) : Measurable (densityTilt (N := N) c M) :=
  (measurable_const.add (measurable_const.mul (F0_continuous N).measurable)).exp.ennreal_ofReal

-- The scalar c absorbs the change in all spectral powers and is
-- independent of the free coordinates.
lemma kernelShift (M : ℝ) : ∀ N, 1 ≤ N → ∀ θ : Fin N → ℝ, ∃ c : ℝ,
    ∀ (v : Fin N → ℝ) (f : TriArray N → ℝ≥0∞), Measurable f →
      (∫⁻ z, f z ∂Kker N θ (rowShift M v)) =
        ∫⁻ t, densityTilt c M t * f (arrShift M t) ∂baseQ θ v
  | 0,h,_ => by omega
  | 1,_,θ => by
    refine ⟨0,?_⟩
    intro v f hf
    rw [baseQ,Kker,Kker,Measure.map_dirac' coordsLogMeas,lintegral_dirac,lintegral_dirac]
    have e : arrShift M (coordsLog (triRowOneEquiv (rowShift 0 v))) =
        triRowOneEquiv (rowShift M v) := by
      funext i j
      fin_cases i
      simp [arrShift,coordsLog,triRowOneEquiv,rowShift]
    simp [densityTilt,F0,E,e]
  | k+2,_,θ => by
    obtain ⟨c,ih⟩ := kernelShift M (k+1) (Nat.succ_pos _) (dropθ θ)
    let a := drift M θ
    refine ⟨a+c,?_⟩
    intro v f hf
    rw [rowIntegral M θ v f hf]
    let g (t : TriArray (k+2)) := densityTilt (a+c) M t * f (arrShift M t)
    have mg : Measurable g := (tiltMeas _ _).mul (hf.comp (arrShiftMeas _))
    rw [baseIntegral θ v g mg]
    apply lintegral_congr
    intro x
    let w (u : TriArray (k+1)) := f (triJoin u (rowShift M v))
    have mw : Measurable w := hf.comp (measurable_curry_right (measurable_triJoin_pair _) _)
    have ne (r : ℝ) : localWeight r θ v x ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ih x w mw,←lintegral_const_mul' _ _ (ne M),←lintegral_const_mul' _ _ (ne 0)]
    apply lintegral_congr_ae
    filter_upwards [baseBottom (dropθ θ) x] with t ht
    unfold g w densityTilt
    rw [shiftJoin,linkJoin,ht,localFactor]
    have eq : a+c+speed M * (F0 (k+1) t + link v x) =
        drift M θ + speed M*link v x + (c + speed M*F0 (k+1) t) := by unfold a;ring
    rw [eq,Eadd (drift M θ + _)]
    ac_rfl

lemma joinGet (t : TriArray (k+1)) : triJoin (triInit t) (triBot t) = t := by
  funext i j
  by_cases h : i.val < k
  · simp [triJoin,h,triInit]
  · have hi : i = Fin.last k := Fin.ext (by simp;omega)
    subst i
    simp [triJoin,triBot]

lemma joinCont (k : ℕ) :
    Continuous (fun p : TriArray k × (Fin (k+1) → ℝ) => triJoin p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i.val < k <;> simp only [triJoin,h,↓reduceDIte] <;> fun_prop

lemma baseMeas (θ : Fin N → ℝ) : Measurable (baseQ θ) :=
  (Measure.measurable_map _ coordsLogMeas).comp ((measurable_Kker N θ).comp (rowShiftMeas _))

lemma baseOpen : ∀ k (θ v : Fin (k+1) → ℝ) (S : Set (TriArray (k+1))),
    IsOpen S → ∀ t ∈ S, triBot t = v → 0 < baseQ θ v S
  | 0,θ,v,S,h,t,ht,e => by
    rw [baseQ,Kker,Measure.map_dirac' coordsLogMeas]
    have eq : coordsLog (triRowOneEquiv (rowShift 0 v)) = t := by
      subst v
      funext i j
      fin_cases i
      simp [coordsLog,triRowOneEquiv,rowShift,triBot]
      congr 1;change (0 : Fin 1) = j;exact Subsingleton.elim _ _
    rw [eq,Measure.dirac_apply_of_mem ht]
    exact zero_lt_one
  | k+1,θ,v,S,h,t,ht,e => by
    let V := (fun u => triJoin u v) ⁻¹' S
    have cj : Continuous (fun u => triJoin u v) :=
      (joinCont _).comp (continuous_id.prodMk continuous_const)
    have hv : IsOpen V := h.preimage cj
    let f (x : Fin (k+1) → ℝ) := localWeight 0 θ v x * baseQ (dropθ θ) x V
    have m : Measurable f :=
      (((measurable_LakerDensity (k+2) θ (rowShift 0 v)).comp (rowShiftMeas 0)).ennreal_ofReal).mul
        ((Measure.measurable_coe hv.measurableSet).comp (baseMeas (dropθ θ)))
    have eq : baseQ θ v S = ∫⁻ x, f x := by
      rw [← lintegral_indicator_one h.measurableSet]
      refine (baseIntegral (k := k) θ v (S.indicator 1) (measurable_const.indicator h.measurableSet)).trans ?_
      apply lintegral_congr
      intro x
      unfold f
      rw [←lintegral_indicator_one hv.measurableSet]
      rfl
    rw [eq,lintegral_pos_iff_support m]
    let T := triInit (triInit t)
    have c : Continuous (fun x => triJoin T x) :=
      (joinCont k).comp ((show Continuous (fun _ : Fin (k+1) → ℝ => T) from continuous_const).prodMk continuous_id)
    have inV : triJoin T (triBot (triInit t)) ∈ V := by
      unfold T V
      rw [joinGet,Set.mem_preimage,← e,joinGet]
      exact ht
    apply Measure.measure_pos_of_mem_nhds _ (x := triBot (triInit t))
    filter_upwards [(hv.preimage c).mem_nhds inV] with x hx
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr
      (LakerDensity_pos (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _))).ne'
      (baseOpen k _ _ V hv _ hx (triBot_triJoin _ _)).ne'

noncomputable def tilt (Q : Measure (TriArray N)) (M c : ℝ) := Q.withDensity (densityTilt c M)

lemma tiltLaw (hN : 1 ≤ N) (θ : Fin N → ℝ) (M : ℝ)
    (hp : 0 < wfunc N θ (y0M N M))
    (hw : ENNReal.ofReal (wfunc N θ (y0M N M)) = Kker N θ (y0M N M) Set.univ) :
    ∃ c, IsProbabilityMeasure (tilt (baseQ θ 0) M c) ∧
      (tilt (baseQ θ 0) M c).map (arrShift M) = Kbarker N θ (y0M N M) := by
  let w := wfunc N θ (y0M N M)
  obtain ⟨a,shift⟩ := kernelShift M N hN θ
  let c := Real.log (w⁻¹) + a
  let P := tilt (baseQ θ 0) M c
  have e : rowShift M (0 : Fin N → ℝ) = y0M N M := by
    funext i
    simp [rowShift,y0M]
  have adj (t : TriArray N) :
      densityTilt c M t = ENNReal.ofReal (w⁻¹) * densityTilt a M t := by
    rw [densityTilt,densityTilt,show c = _ from rfl,add_assoc,Eadd]
    simp only [E,Real.exp_log (inv_pos.mpr (show 0 < w from hp))]
  have move : P.map (arrShift M) = Kbarker N θ (y0M N M) := by
    ext S hS
    let f := S.indicator (1 : TriRow N → ℝ≥0∞)
    have hf : Measurable f := measurable_const.indicator hS
    have h := shift 0 f hf
    rw [e] at h
    unfold P tilt Kbarker
    rw [←lintegral_indicator_one hS,lintegral_map hf (arrShiftMeas M),
      ←lintegral_indicator_one hS,lintegral_smul_measure,lintegral_withDensity_eq_lintegral_mul _ (tiltMeas c M)
        (show Measurable (fun x => f (arrShift M x)) from hf.comp (arrShiftMeas _))]
    change _ = ENNReal.ofReal (w⁻¹) * ∫⁻ z, f z ∂Kker N θ (y0M N M)
    rw [h,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro t
    rw [Pi.mul_apply,adj,mul_assoc]
  refine ⟨c,⟨?_⟩,move⟩
  change P Set.univ = 1
  have eP := Measure.map_apply (μ := P) (arrShiftMeas M) MeasurableSet.univ
  rw [Set.preimage_univ] at eP
  rw [←eP]
  rw [move,Kbarker,smul_apply,smul_eq_mul,← hw,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

lemma isolatedPeak (hN : 1 ≤ N)
    (best : IsMaxOn (F0 N) (W0 N) t₀)
    (unique : ∀ y ∈ W0 N, IsMaxOn (F0 N) (W0 N) y → y = t₀)
    {U : Set (TriArray N)} (hu : IsOpen U) (inside : t₀ ∈ U) :
    ∃ a, a < F0 N t₀ ∧ ∀ y ∈ W0 N, y ∉ U → F0 N y ≤ a := by
  let c := |F0 N t₀| + 1
  let r := (N : ℝ)*|Real.log c|
  let K := (W0 N ∩ Metric.closedBall (0 : TriArray N) r) ∩ Uᶜ
  have compact : IsCompact K := ((isCompact_closedBall _ _).inter_left (W0_isClosed N)).inter_right
    hu.isClosed_compl
  have below : -c < F0 N t₀ := by unfold c;linarith [neg_abs_le (F0 N t₀)]
  have high (y : TriArray N) (hy : y ∈ W0 N) (out : y ∉ U) (ge : -c ≤ F0 N y) : y ∈ K := by
    refine ⟨⟨hy,?_⟩,out⟩
    have pos : 0 ≤ r := by unfold r;positivity
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg pos]
    intro i
    rw [pi_norm_le_iff_of_nonneg pos]
    intro j
    let u := N-1-i.val
    have h := F0_coord_bound hN y c (by unfold c; positivity) ge u (by unfold u;omega) i
      (by unfold u;omega) j
    rw [hy (by omega) ⟨j.val,by omega⟩,hy (by omega) ⟨j.val+u,by unfold u;omega⟩] at h
    have z : (u : ℝ) * Real.log c ≤ r := by
      unfold r
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg u)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show u ≤ N by unfold u;omega)) (abs_nonneg _))
    rw [Real.norm_eq_abs,abs_le]
    change -r ≤ triGet y i.val j.val i.prop j.prop ∧ triGet y i.val j.val i.prop j.prop ≤ r
    constructor <;> linarith
  rcases K.eq_empty_or_nonempty with e|ne
  · refine ⟨-c,below,fun y hy out => le_of_not_gt ?_⟩
    intro gt
    have := high y hy out gt.le
    rw [e] at this
    exact this
  obtain ⟨z,hz,mx⟩ := compact.exists_isMaxOn ne (F0_continuous N).continuousOn
  have strict : F0 N z < F0 N t₀ := by
    by_contra! eq
    have h := unique z hz.1.1 (fun _ h => (best h).trans eq)
    exact hz.2 (h.symm ▸ inside)
  refine ⟨max (-c) (F0 N z),max_lt below strict,?_⟩
  intro y hy out
  rcases le_total (F0 N y) (-c) with e|e
  · exact e.trans (le_max_left _ _)
  exact (mx (high y hy out e)).trans (le_max_right _ _)

lemma E_le {x y : ℝ} (h : x ≤ y) : E x ≤ E y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

lemma tiltedMass (Q : Measure (TriArray N)) [IsFiniteMeasure Q]
    (c M a b : ℝ) (hm : 0 ≤ speed M) [IsProbabilityMeasure (tilt Q M c)]
    {S V : Set (TriArray N)} (hs : MeasurableSet S) (hv : MeasurableSet V)
    (pv : 0 < Q V) (low : ∀ x ∈ S, F0 N x ≤ a) (high : ∀ x ∈ V, b ≤ F0 N x) :
    (tilt Q M c).real S ≤ (Q.real Set.univ/Q.real V)*Real.exp ((a-b)*speed M) := by
  have u : tilt Q M c S ≤ E (c+speed M*a) * Q Set.univ := by
    rw [tilt,withDensity_apply _ hs]
    apply le_trans _ (mul_le_mul_right (measure_mono (Set.subset_univ S)) _)
    rw [← Measure.restrict_apply_univ,← lintegral_const]
    exact setLIntegral_mono' hs fun x h => E_le (by gcongr;exact low x h)
  have l : E (c+speed M*b)*Q V ≤ 1 := by
    apply le_trans _ (show tilt Q M c V ≤ 1 from prob_le_one)
    rw [tilt,withDensity_apply _ hv,← Measure.restrict_apply_univ,← lintegral_const]
    exact setLIntegral_mono' hv fun x h => E_le (by gcongr;exact high x h)
  have upper := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) u
  have lower := ENNReal.toReal_mono ENNReal.one_ne_top l
  simp only [E,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at upper lower
  rw [ENNReal.toReal_one] at lower
  have pos := ENNReal.toReal_pos pv.ne' (measure_ne_top _ _)
  apply upper.trans
  unfold Measure.real
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  have eq : c+speed M*a = c+speed M*b+(a-b)*speed M := by ring
  rw [eq,Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right lower (mul_nonneg
    (ENNReal.toReal_nonneg (a := Q Set.univ)) (Real.exp_pos ((a-b)*speed M)).le)]

lemma peakEstimate {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → ℝ} {S : Set X} {a B ε : ℝ} (hε : 0 < ε) (hs : MeasurableSet S)
    (m : Measurable T) (bound : ∀ x, ‖T x‖ ≤ B)
    (near : ∀ᵐ x ∂μ, x ∉ S → dist (T x) a < ε) :
    dist (∫ x, T x ∂μ) a ≤ ε + μ.real S * (B+‖a‖) := by
  let d (x : X) := T x-a
  let P := S.indicator (fun _ => B+‖a‖)
  have ip : Integrable P μ := (integrable_const _).indicator hs
  have it : Integrable T μ := (integrable_const B).mono' m.aestronglyMeasurable
    (Filter.Eventually.of_forall bound)
  have sub : (fun x => ‖d x‖) ≤ᵐ[μ] fun x => ε+P x := by
    filter_upwards [near] with x h
    by_cases e : x ∈ S
    · rw [show P x = B+‖a‖ from Set.indicator_of_mem e _]
      exact (norm_sub_le _ _).trans ((add_le_add_left (bound x) _).trans (le_add_of_nonneg_left hε.le))
    · rw [show P x = 0 from Set.indicator_of_notMem e _,add_zero]
      simpa [dist_eq_norm,d] using (h e).le
  have l := (norm_integral_le_integral_norm d).trans
    (integral_mono_ae (it.sub (integrable_const a)).norm ((integrable_const ε).add ip) sub)
  unfold d at l
  simp only [Pi.add_apply] at l
  rw [integral_sub it (integrable_const a),integral_add (integrable_const ε) ip] at l
  simpa [dist_eq_norm,P,integral_indicator_const _ hs] using l

lemma peakLimit (Q : Measure (TriArray N)) [IsFiniteMeasure Q]
    (full : ∀ᵐ t ∂Q, t ∈ W0 N)
    (support : ∀ V : Set (TriArray N), IsOpen V → t₀ ∈ V → 0 < Q V)
    (hN : 1 ≤ N) (best : IsMaxOn (F0 N) (W0 N) t₀)
    (unique : ∀ y ∈ W0 N, IsMaxOn (F0 N) (W0 N) y → y = t₀)
    (c : ℝ → ℝ) (hc : ∀ M, IsProbabilityMeasure (tilt Q M (c M)))
    (T : ℝ → TriArray N → ℝ) (m : ∀ M, Measurable (T M)) {a B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ M x, ‖T M x‖ ≤ B)
    (lim : Tendsto (fun p : Input N => T p.1 p.2) (along t₀) (𝓝 a)) :
    Tendsto (fun M => ∫ t, T M t ∂tilt Q M (c M)) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ep := half_pos he
  obtain ⟨J,hJ,W,hW,g⟩ := mem_prod_iff.mp (lim (Metric.ball_mem_nhds a ep))
  obtain ⟨U,⟨inside,hu⟩,sub⟩ := (nhdsWithin_basis_open _ _).mem_iff.mp hW
  obtain ⟨r,r₀,lo⟩ := isolatedPeak hN best unique hu inside
  obtain ⟨s,rs,s₀⟩ := exists_between r₀
  let V := {x | s < F0 N x}
  let S := W0 N ∩ Uᶜ
  have hv : IsOpen V := isOpen_lt continuous_const (F0_continuous _)
  have hs : MeasurableSet S := (W0_isClosed _).measurableSet.inter hu.measurableSet.compl
  have pv := support V hv s₀
  have ts : Tendsto speed atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1)
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))))
  let boundM (M : ℝ) := (Q.real Set.univ/Q.real V)*Real.exp ((r-s)*speed M)
  have small : Tendsto (fun M => boundM M * (B+‖a‖)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (ts.const_mul_atTop_of_neg (sub_neg.mpr rs))
    simpa [boundM,Function.comp_def] using
      (h.const_mul (Q.real Set.univ/Q.real V)).mul_const (B+‖a‖)
  filter_upwards [hJ,ts.eventually (eventually_ge_atTop 0),small.eventually (gt_mem_nhds ep)]
    with M hm pos tiny
  have near : ∀ᵐ x ∂tilt Q M (c M), x ∉ S → dist (T M x) a < ε/2 := by
    apply (ae_withDensity_iff (tiltMeas _ _)).mpr
    filter_upwards [full] with x hx
    intro _ hout
    have e : x ∈ U := by by_contra ne;exact hout ⟨hx,ne⟩
    exact g (show (M,x) ∈ J ×ˢ W from ⟨hm,sub ⟨e,hx⟩⟩)
  have z : (tilt Q M (c M)).real S ≤ boundM M :=
    tiltedMass Q _ _ _ _ pos hs hv.measurableSet pv
      (fun x hx => lo x hx.1 hx.2) (fun _ hx => le_of_lt hx)
  apply (peakEstimate ep hs (m M) (bound M) near).trans_lt
  have u := mul_le_mul_of_nonneg_right z (add_nonneg hB (norm_nonneg a))
  linarith

lemma whittakerLimit (θ : Fin N → ℝ) (hN : 1 ≤ N)
    (hp : ∀ y, (∀ i, 0 < y i) → 0 < wfunc N θ y)
    (hw : ∀ y, (∀ i, 0 < y i) → ENNReal.ofReal (wfunc N θ y) = Kker N θ y Set.univ)
    (ht : t₀ ∈ W0 N) (best : IsMaxOn (F0 N) (W0 N) t₀)
    (unique : ∀ y ∈ W0 N, IsMaxOn (F0 N) (W0 N) y → y = t₀)
    {G : TriRow N → ℝ} (mg : Measurable G) {a B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ z, ‖G z‖ ≤ B)
    (lim : Tendsto (fun p : Input N => G (arrShift p.1 p.2)) (along t₀) (𝓝 a)) :
    Tendsto (fun M => ∫ z, G z ∂Kbarker N θ (y0M N M)) atTop (𝓝 a) := by
  cases N with
  | zero => omega
  | succ k =>
    let Q := baseQ θ 0
    have : IsFiniteMeasure (Kker (k+1) θ (rowShift 0 0)) :=
      ⟨by rw [← hw (rowShift 0 0) (fun _ => Real.exp_pos _)];exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure Q := by unfold Q baseQ; infer_instance
    have full : ∀ᵐ t ∂Q, t ∈ W0 (k+1) := by
      filter_upwards [baseBottom θ 0] with t hb
      intro _ j
      exact congrFun hb j
    have support (V) (hv : IsOpen V) (h : t₀ ∈ V) : 0 < Q V :=
      baseOpen k θ 0 V hv t₀ h (funext fun i => ht hN i)
    have pos (M : ℝ) (i : Fin (k+1)) : 0 < y0M (k+1) M i := Real.exp_pos _
    choose c hc eq using fun M => tiltLaw hN θ M (hp _ (pos M)) (hw _ (pos M))
    apply (peakLimit Q full support hN best unique c hc (fun M x => G (arrShift M x))
      (fun M => mg.comp (arrShiftMeas M)) hB (fun _ _ => bound _) lim).congr
    intro M
    rw [← eq,integral_map (arrShiftMeas _).aemeasurable mg.aestronglyMeasurable]

noncomputable def auxI (m l : ℕ) := gRSKEmptyAux (m+1) (gRSKEmptyIter d m) (d (m+1)) l
noncomputable def seed (m k l : ℕ) :=
  if l = m+1 then (if k = m+1 then (1 : ℝ) else 0) else gRSKEmptyIter d m k l

lemma startEmpty (h : 1 ≤ l) (le : l ≤ m+1) :
    gRSKEmptyIter d (m+1) l l = auxI d m l l * seed d m l l := by
  simp only [gRSKEmptyIter,h,le,le_refl,true_and,↓reduceIte,seed]
  by_cases z : l = m+1
  · subst l; simp [auxI,emptyRowInsertXi]
  · simp only [ite_eq_right z,rowInsertXi_eq_self _ h]
    rfl

lemma advanceEmpty (h : 1 ≤ l) (le : l ≤ m+1) (hk : l ≤ k) :
    gRSKEmptyIter d (m+1) (k+1) l = auxI d m l (k+1) *
      (gRSKEmptyIter d (m+1) k l + seed d m (k+1) l) := by
  simp only [gRSKEmptyIter,h,hk,show l ≤ k+1 by omega,le,true_and,↓reduceIte,seed]
  by_cases z : l = m+1
  · subst l
    simp [emptyRowInsertXi,show k ≠ m by omega,hk.not_gt,show ¬k+1 < m+1 by omega,
      prod_Icc_succ_top (show m+1 ≤ k+1 by omega),auxI,mul_comm]
  · simp only [ite_eq_right z,rowInsertXi_succ _ _ hk]
    rfl

lemma feedEmpty (h : 1 ≤ l) (le : l ≤ m) (hk : l ≤ k) :
    auxI d m (l+1) (k+1) = auxI d m l (k+1) *
      (gRSKEmptyIter d m (k+1) l * gRSKEmptyIter d (m+1) k l) /
      (gRSKEmptyIter d m k l * gRSKEmptyIter d (m+1) (k+1) l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [auxI,gRSKEmptyAux,ite_eq_left (by omega),rowInsertB,ite_eq_right (by omega)]
  simp only [gRSKEmptyIter,h,hk,show j+1 ≤ k+1 by omega,show j+1 ≤ m+1 by omega,
    true_and,↓reduceIte,ite_eq_right (show j+1 ≠ m+1 by omega)]
  rfl

def RegLimit (t₀ : TriArray N) (m l k : ℕ) :=
  0 < gRSKEmptyIter d m k l ∧
  Tendsto (fun p => evolve d p m k l) (along t₀) (𝓝 (gRSKEmptyIter d m k l))

def OldLimit (t₀ : TriArray N) (m : ℕ) :=
  ∀ l, 1 ≤ l → l ≤ m → ∀ k, l ≤ k → k ≤ N → RegLimit d t₀ m l k

def InLimit (t₀ : TriArray N) (m l : ℕ) :=
  ∀ k, l ≤ k → k ≤ N → 0 < auxI d m l k ∧
    Tendsto (fun p => feed d p m l k) (along t₀) (𝓝 (auxI d m l k))

lemma nextRow (h₀ : centered t₀) (old : OldLimit d t₀ m)
    (hd : positiveInput N (m+1) d) (hl : 1 ≤ l) (le : l ≤ m+1)
    (inc : InLimit d t₀ m l) (h : l ≤ k) (hk : k ≤ N) : RegLimit d t₀ (m+1) l k := by
  have prev (j : ℕ) (lj : l ≤ j) (jn : j ≤ N) :
      Tendsto (fun p => evolve d p m j l) (along t₀) (𝓝 (seed d m j l)) := by
    rw [seed]
    split
    · rename_i eq;subst l
      exact frontLimit d h₀ (positivePrev d hd) lj jn
    · exact (old l hl (by omega) _ lj jn).2
  unfold RegLimit
  induction k,h using Nat.le_induction with
  | base =>
    have pos : 0 < seed d m l l := by
      by_cases e : l = m+1
      · simp [seed,e]
      · rw [seed,ite_eq_right e]
        exact (old l hl (by omega) _ le_rfl hk).1
    rw [startEmpty d hl le]
    simp_rw [fun p : Input N => diagStep d p m hl]
    exact ⟨mul_pos (inc _ le_rfl hk).1 pos,(inc _ le_rfl hk).2.mul (prev _ le_rfl hk)⟩
  | succ k lower ih =>
    have pos : 0 ≤ seed d m (k+1) l := by
      by_cases e : l = m+1
      · simp [seed,e,show k ≠ m by omega]
      · rw [seed,ite_eq_right e]
        exact (old l hl (by omega) _ (by omega) hk).1.le
    have w := ih (by omega)
    have e := inc (k+1) (by omega) hk
    rw [advanceEmpty d hl le lower]
    simp_rw [fun p : Input N => updateStep d p m hl lower]
    exact ⟨mul_pos e.1 (add_pos_of_pos_of_nonneg w.1 pos),
      e.2.mul (w.2.add (prev _ (by omega) hk))⟩

lemma nextFeed (h₀ : centered t₀) (old : OldLimit d t₀ m)
    (hd : positiveInput N (m+1) d) (hl : 1 ≤ l) (le : l ≤ m+1) : InLimit d t₀ m l := by
  induction l,hl using Nat.le_induction with
  | base =>
    intro k hk hN
    exact ⟨hd (m+1) k (by omega) le_rfl hk hN,tendsto_const_nhds⟩
  | succ l hl ih =>
    rintro (_|k) h hk
    · omega
    have z := ih (by omega)
    have c := z _ (by omega) hk
    have u := old l hl (by omega) k (by omega) (by omega)
    have v := old l hl (by omega) (k+1) (by omega) hk
    have s := nextRow d h₀ old hd hl (by omega) z (k := k) (by omega) (by omega)
    have t := nextRow d h₀ old hd hl (by omega) z (k := k+1) (by omega) hk
    rw [feedEmpty d hl (by omega) (by omega)]
    simp_rw [fun p : Input N => updateFeed d p m hl (k := k) (by omega)]
    exact ⟨div_pos (mul_pos c.1 (mul_pos v.1 s.1)) (mul_pos u.1 t.1),
      (c.2.mul (v.2.mul s.2)).div (u.2.mul t.2) (mul_pos u.1 t.1).ne'⟩

lemma pathLimit (h₀ : centered t₀) (hd : positiveInput N m d) : OldLimit d t₀ m := by
  induction m with
  | zero => intro l _ _; omega
  | succ m ih =>
    have prev := ih (positivePrev d hd)
    exact fun _ hl le _ => nextRow d h₀ prev hd hl le (nextFeed d h₀ prev hd hl le)

variable {n : ℕ}

abbrev Weights (n N : ℕ) := Fin n × Fin N → ℝ
abbrev Vector (n N : ℕ) := CoordIdx n N → ℝ

noncomputable def fromRow (z : TriRow N) (w : Weights n N) : Vector n N := fun p =>
  gRSKIter (triRowToArr z) (weightMat w) p.val.1 p.val.2.1 p.val.2.2

noncomputable def fromEmpty (w : Weights n N) : Vector n N := fun p =>
  gRSKEmptyIter (weightMat w) p.val.1 p.val.2.1 p.val.2.2

noncomputable def testVal (f : PosCoords n N → ℝ) (x : Vector n N) :=
  if h : ∀ i, 0 < x i then f ⟨x,h⟩ else 0

lemma triInitial (M : ℝ) (t : TriArray N) :
    triRowToArr (arrShift M t) = initArrFromT N M t := by
  funext k l
  unfold triRowToArr initArrFromT
  split_ifs with a b c
  · simp [triGet,arrShift,rowShift,Nat.sub_add_cancel a.1,Nat.sub_add_cancel b.1]
  all_goals first | rfl | omega

lemma valPath (f : PosCoords n N → ℝ) (cf : Continuous f)
    (h₀ : centered t₀) (w : Weights n N) (hw : positiveInput N n (weightMat w)) :
    Tendsto (fun p : Input N => testVal f (fromRow (arrShift p.1 p.2) w))
      (along t₀) (𝓝 (testVal f (fromEmpty w))) := by
  let X (p : Input N) := fromRow (arrShift p.1 p.2) w
  have live (p : Input N) (i : CoordIdx n N) : 0 < X p i := by
    obtain ⟨⟨s,k,l⟩,_,sn,hl,le,hk,_⟩ := i
    unfold X fromRow
    rw [triInitial]
    have h : positiveInput N s (weightMat w) := fun i j a b => hw i j a (b.trans sn)
    exact (shapeAll _ t₀ h _ _ hl le hk).2 p
  have target (i : CoordIdx n N) : 0 < fromEmpty w i ∧
      Tendsto (fun p => X p i) (along t₀) (𝓝 (fromEmpty w i)) := by
    obtain ⟨⟨s,k,l⟩,_,sn,hl,le,hk,ls⟩ := i
    have h : positiveInput N s (weightMat w) := fun i j a b => hw i j a (b.trans sn)
    simp only [X,fromRow,triInitial]
    exact pathLimit _ h₀ h l hl ls k le hk
  have he : ∀ i, 0 < fromEmpty w i := fun i => (target i).1
  have lim : Tendsto (fun p => (⟨X p,live p⟩ : PosCoords n N)) (along t₀)
      (𝓝 ⟨fromEmpty w,he⟩) :=
    tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => (target i).2)
  change Tendsto (fun p => testVal f (X p)) _ _
  simp only [testVal,dite_eq_left (live _),dite_eq_left he]
  exact (cf.tendsto _).comp lim

lemma xiMeas {Y : Type} [MeasurableSpace Y] (l : ℕ) (ξ x : Y → ℕ → ℝ)
    (mξ : Measurable ξ) (mx : Measurable x) :
    Measurable (fun y => rowInsertXi l (ξ y) (x y)) := by
  apply Measurable.of_eval
  intro k
  induction k with
  | zero => simp [rowInsertXi,measurable_const]
  | succ k ih =>
    simp only [rowInsertXi]
    split_ifs
    · exact measurable_const
    · exact ((measurable_pi_apply _).comp mx).mul ((measurable_pi_apply _).comp mξ)
    · exact ((measurable_pi_apply _).comp mx).mul (ih.add ((measurable_pi_apply _).comp mξ))

lemma stepMeas {Y : Type} [MeasurableSpace Y] {z : Y → Table} {x : Y → ℕ → ℝ}
    (mz : Measurable z) (mx : Measurable x) :
    Measurable (fun y => gRSKStep (z y) (x y)) := by
  have mξ (l : ℕ) : Measurable (fun y k => z y k l) := Measurable.of_eval fun k =>
    (measurable_pi_apply l).comp ((measurable_pi_apply k).comp mz)
  have mb (l : ℕ) : Measurable (fun y => gRSKStepB (z y) (x y) l) := by
    induction l with
    | zero => simp [gRSKStepB,measurable_const]
    | succ l ih =>
      cases l with
      | zero => exact mx
      | succ l =>
        apply Measurable.of_eval
        intro k
        have t := xiMeas (l+1) _ _ (mξ (l+1)) ih
        simp only [gRSKStepB,rowInsertB]
        by_cases h : k ≤ l+1
        · simp only [h,↓reduceIte]; exact measurable_const
        · simp only [ite_eq_right h]
          exact ((measurable_pi_apply _).comp ih).mul
            (((measurable_pi_apply k).comp (mξ _)).mul ((measurable_pi_apply _).comp t)) |>.div
            (((measurable_pi_apply (k-1)).comp (mξ _)).mul ((measurable_pi_apply _).comp t))
  refine Measurable.of_eval fun k => Measurable.of_eval fun l => ?_
  unfold gRSKStep
  split_ifs
  · exact (measurable_pi_apply k).comp (xiMeas l _ _ (mξ l) (mb l))
  · exact measurable_const

lemma fromRowMeas : Measurable (fun q : TriRow N × Weights n N => fromRow q.1 q.2) := by
  have recM (s : ℕ) : Measurable (fun q : TriRow N × Weights n N =>
      gRSKIter (triRowToArr q.1) (weightMat q.2) s) := by
    induction s with
    | zero =>
      simp only [gRSKIter]
      refine Measurable.of_eval fun k => Measurable.of_eval fun l => ?_
      unfold triRowToArr
      split_ifs
      · exact (continuous_triGet _ _ _ _).measurable.comp measurable_fst
      all_goals exact measurable_const
    | succ s ih =>
      simp only [gRSKIter]
      apply stepMeas ih
      refine Measurable.of_eval fun k => ?_
      unfold weightMat
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_snd
      all_goals exact measurable_const
  exact Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (recM i.val.1))

lemma testMeas (f : PosCoords n N → ℝ) (cf : Continuous f) : Measurable (testVal f) := by
  let S := {x : Vector n N | ∀ i, 0 < x i}
  have hs : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (show Measurable (fun x : Vector n N => x i) from measurable_pi_apply i) (measurableSet_Ioi (a := (0 : ℝ)))
  exact Measurable.dite (s := S) cf.measurable measurable_const hs

lemma weightsGood (η : ℕ → ℝ) (θ : Fin N → ℝ)
    (hγ : ∀ i, 1 ≤ i → ∀ j, 0 < η i + θ j) :
    IsProbabilityMeasure (weightMeasure n N η θ hγ) ∧
      ∀ᵐ w ∂weightMeasure n N η θ hγ, positiveInput N n (weightMat w) := by
  let μ (p : Fin n × Fin N) := invGammaMeasure (η (p.1.val+1) + θ p.2)
  have prob : ∀ p, IsProbabilityMeasure (μ p) :=
    fun p => isProbabilityMeasure_invGamma (hγ (p.1.val+1) (Nat.succ_pos _) p.2)
  constructor
  · exact (inferInstance : IsProbabilityMeasure (Measure.pi μ))
  have pos (p) : ∀ᵐ x ∂μ p, 0 < x := by
    apply (ae_withDensity_iff (measurable_invGammaPDFReal _).ennreal_ofReal).mpr
    exact Filter.Eventually.of_forall fun x h => by
      by_contra q
      simp [invGammaPDFReal,q] at h
  have all (p : Fin n × Fin N) : ∀ᵐ w ∂Measure.pi μ, 0 < w p := by
    have h := measurePreserving_eval μ p
    exact ae_of_ae_map h.measurable.aemeasurable (p := fun t => 0 < t)
      (by rw [h.map_eq]; exact pos p)
  filter_upwards [ae_all_iff.mpr all] with w hw
  intro i j hi a hj b
  rw [weightMat,dite_eq_left ⟨hi,a⟩,dite_eq_left ⟨hj,b⟩]
  exact hw _

lemma boundedExpectation (f : PosCoords n N → ℝ) (cf : Continuous f)
    (μ : Measure (Weights n N)) [IsProbabilityMeasure μ]
    (pos : ∀ᵐ w ∂μ, positiveInput N n (weightMat w))
    (h₀ : centered t₀) {B : ℝ} (bd : ∀ x, |f x| ≤ B) :
    let G := fun z => ∫ w, testVal f (fromRow z w) ∂μ
    Measurable G ∧ (∀ z, ‖G z‖ ≤ |B|) ∧
      Tendsto (fun p : Input N => G (arrShift p.1 p.2)) (along t₀)
        (𝓝 (∫ w, testVal f (fromEmpty w) ∂μ)) := by
  let T (q : TriRow N × Weights n N) := testVal f (fromRow q.1 q.2)
  have m : Measurable T := (testMeas f cf).comp fromRowMeas
  have h (z : TriRow N) (w : Weights n N) : ‖testVal f (fromRow z w)‖ ≤ |B| := by
    rw [Real.norm_eq_abs]
    unfold testVal
    split
    · exact (bd _).trans (le_abs_self _)
    · simp
  refine ⟨(m.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable,?_,?_⟩
  · intro z
    simpa using norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun w => testVal f (fromRow z w)) (ae_of_all _ (h z))
  have : (along t₀).IsCountablyGenerated := by unfold along; infer_instance
  exact tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := fun p : Input N => fun w => testVal f (fromRow (arrShift p.1 p.2) w))
    (fun _ => |B|)
    (Eventually.of_forall fun p =>
      (measurable_curry_left m (arrShift p.1 p.2)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ (h _))
    (integrable_const _)
    (pos.mono fun w hw => valPath f cf h₀ w hw)

theorem prove_claim_10 : Audit.A3546.claim_10 := by
  intro N n hN _ η θ hγ f cf bd
  obtain ⟨_,⟨t,⟨ht,best⟩,unique⟩,zero⟩ := prove_claim_8 N hN
  obtain ⟨B,hB⟩ := bd
  obtain ⟨prob,pos⟩ := weightsGood (n := n) η θ hγ
  obtain ⟨m,bnd,lim⟩ := boundedExpectation f cf _ pos (zero t ht best) hB
  let G := fun z => ∫ w, testVal f (fromRow z w) ∂weightMeasure n N η θ hγ
  exact whittakerLimit θ hN (fun _ hy => wfunc_pos hN θ hy)
    (fun _ hy => ofReal_wfunc hN θ hy) ht best (fun z hz ez => unique z ⟨hz,ez⟩)
    (G := G) m (abs_nonneg B) bnd lim

end Sub.S8519
