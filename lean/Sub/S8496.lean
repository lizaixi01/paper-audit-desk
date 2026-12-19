import Mathlib
import Audit.A3546

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8496

open Audit.A3546 Finset Filter
open scoped Classical Topology

-- arXiv 1110.3489v4, Lemma 5.5. The insertion recursion determines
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

theorem prove_claim_9 : Audit.A3546.claim_9 := by
  intro N hN
  obtain ⟨_,⟨t₀,⟨w,best⟩,unique⟩,zero⟩ := prove_claim_8 N hN
  refine ⟨t₀,w,best,fun y hy ey => unique y ⟨hy,ey⟩,?_⟩
  intro n m k _ h hk _ d hd
  by_cases e : k = m+1
  · subst k
    rw [ite_eq_left rfl]
    have trailL := trailLimit d (t₀ := t₀) (zero t₀ w best) hd (by omega) hk
    apply trailL.congr
    intro p
    rw [trailFront d p m le_rfl,trailEmpty,mul_one]
    rfl
  · rw [ite_eq_right e]
    exact vanish d hd (lt_of_le_of_ne h (Ne.symm e)) hk

end Sub.S8496
