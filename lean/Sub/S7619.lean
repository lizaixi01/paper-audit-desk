import Mathlib
import Audit.A2567

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7619

open Audit.A2567


open Finset
open scoped Classical
variable {a d k l q r j t n : ℕ} {A : List ℕ}

theorem head_choices (pa : 0 < a) :
    repCount2204 (a::A) n ≠ 0 ↔ ∃ w b, n = a*w + b ∧ repCount2204 A b ≠ 0 := by
  rw [repCount2204,if_neg pa.ne']
  constructor
  · intro h
    obtain ⟨w,hw,hw'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have le : a*w ≤ n := by
      rw [mul_comm]
      exact Nat.mul_le_of_le_div _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hw))
    exact ⟨w,n-a*w,(Nat.add_sub_of_le le).symm,hw'⟩
  rintro ⟨w,b,rfl,ok⟩
  have mem : w ∈ Finset.range ((a*w+b)/a+1) := by
    rw [Finset.mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le pa,mul_comm]
    omega
  have le := Finset.single_le_sum (f:=fun i => repCount2204 A (a*w+b-a*i))
    (fun _ _ => Nat.zero_le _) mem
  rw [Nat.add_sub_cancel_left] at le
  exact (lt_of_lt_of_le (Nat.pos_of_ne_zero ok) le).ne'

theorem zero_coin (p : ∀ x ∈ A, 0 < x) : repCount2204 A 0 ≠ 0 := by
  induction A with
  | nil => simp [repCount2204]
  | cons a A ih =>
    exact (head_choices (p a (by simp))).mpr ⟨0,0,by simp,ih (fun y hy => p y (by simp [hy]))⟩

theorem add_coin (p : ∀ x ∈ A, 0 < x) (rep : repCount2204 A n ≠ 0)
    (mem : j ∈ A) : repCount2204 A (n+j) ≠ 0 := by
  induction A generalizing n with
  | nil => simp at mem
  | cons a A ih =>
    have pa := p a (by simp)
    obtain ⟨w,b,e,hb⟩ := (head_choices pa).mp rep
    apply (head_choices pa).mpr
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨w+1,b,by rw [mul_add]; omega,hb⟩
    exact ⟨w,b+j,by omega,ih (fun x hx => p x (by simp [hx])) hb m⟩

theorem ap_mem (x) : x ∈ arithSeq a d k ↔ ∃ i < k, a+i*d = x := by
  simp [arithSeq]

theorem ap_pos (pa : 0 < a) : ∀ x ∈ arithSeq a d k, 0 < x := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := (ap_mem x).mp hx
  omega

theorem ap_head (hk : 0 < k) : (arithSeq a d k).head! = a := by
  cases k with
  | zero => omega
  | succ k =>
    simp [arithSeq,List.range_succ_eq_map]

theorem gcd_mem {x} (hx : x ∈ A) : A.foldr Nat.gcd 0 ∣ x := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Nat.gcd_dvd_left _ _
    exact (Nat.gcd_dvd_right _ _).trans (ih hx)

theorem ap_gcd (g : Nat.gcd a d = 1) (hk : 2 ≤ k) : (arithSeq a d k).foldr Nat.gcd 0 = 1 := by
  have x := gcd_mem ((ap_mem a (a:=a) (k:=k) (d:=d)).mpr ⟨0,by omega,by simp⟩)
  have y := gcd_mem ((ap_mem (a+d) (a:=a) (k:=k) (d:=d)).mpr ⟨1,by omega,by simp⟩)
  have := Nat.dvd_gcd x ((Nat.dvd_add_iff_right x).mpr y)
  rw [g] at this
  exact Nat.eq_one_of_dvd_one this

theorem coin_lower (pa : 0 < a) (sub : ∀ x ∈ A, ∃ i < k, a+i*d = x)
    (rep : repCount2204 A n ≠ 0) :
    ∃ t j, n = t*a+j*d ∧ j ≤ (k-1)*t := by
  induction A generalizing n with
  | nil =>
    have eq : n = 0 := by by_contra ne; simp [repCount2204,ne] at rep
    exact ⟨0,0,by simp [eq]⟩
  | cons b A ih =>
    obtain ⟨i,hi,eq⟩ := sub b (by simp)
    subst b
    obtain ⟨w,b,rfl,hb⟩ := (head_choices (show 0 < a+i*d by omega)).mp rep
    obtain ⟨t,j,rfl,hj⟩ := ih (fun x hx => sub x (by simp [hx])) hb
    exact ⟨w+t,i*w+j,by ring,by rw [mul_add]; exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hj⟩

theorem coin_upper (pa : 0 < a) (hk : 2 ≤ k) (bound : j ≤ (k-1)*t) :
    repCount2204 (arithSeq a d k) (t*a+j*d) ≠ 0 := by
  induction t generalizing j with
  | zero =>
    rw [mul_zero] at bound
    simpa [show j = 0 by omega] using zero_coin (ap_pos (k:=k) (d:=d) pa)
  | succ t ih =>
    rw [Nat.mul_succ] at bound
    let w := min j (k-1)
    have lt : w < k := by unfold w; omega
    have le : w ≤ j := min_le_left _ _
    have h := ih (j:=j-w) (by unfold w; omega)
    have inc := add_coin (ap_pos pa) h ((ap_mem _).mpr ⟨w,lt,rfl⟩)
    have eq : t*a+(j-w)*d+(a+w*d) = (t+1)*a+j*d := by
      have m : (j-w)*d + w*d = j*d := by rw [← add_mul,Nat.sub_add_cancel le]
      linarith
    rwa [eq] at inc

def entryAP (a d l j : ℕ) := (j ⌈/⌉ l) * a + j*d

theorem entry_zero (a d l : ℕ) : entryAP a d l 0 = 0 := by simp [entryAP]

theorem entry_residue (a d l j : ℕ) : entryAP a d l j % a = (j*d) % a := by
  unfold entryAP
  rw [add_comm,Nat.add_mul_mod_self_right]

theorem entry_minimal (pa : 0 < a) (g : Nat.gcd a d = 1) (hk : 2 ≤ k)
    (ja : j < a) (rem : n % a = (j*d) % a) (rep : repCount2204 (arithSeq a d k) n ≠ 0) :
    entryAP a d (k-1) j ≤ n := by
  obtain ⟨t,i,rfl,hi⟩ := coin_lower pa (fun x hx => (ap_mem x).mp hx) rep
  rw [add_comm,Nat.add_mul_mod_self_right] at rem
  have e := Nat.ModEq.cancel_right_of_coprime g (show i*d ≡ j*d [MOD a] from rem)
  have ji : j ≤ i := by
    have eq : i % a = j := Eq.trans e (Nat.mod_eq_of_lt ja)
    exact eq ▸ Nat.mod_le i a
  have ct : j ⌈/⌉ (k-1) ≤ t := (ceilDiv_le_iff_le_mul (by omega)).mpr (ji.trans hi)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ct) (Nat.mul_le_mul_right _ ji)

theorem apery_perm (pa : 0 < a) (g : Nat.gcd a d = 1) (hk : 2 ≤ k) :
    ∃ m : ℕ → ℕ, IsMinRes (arithSeq a d k) m ∧
      ∀ f : ℕ → ℂ, (∑ i ∈ Finset.range a, f (m i)) =
        ∑ j ∈ Finset.range a, f (entryAP a d (k-1) j) := by
  let e := fun j : Fin a => (⟨(j.val*d)%a,Nat.mod_lt _ pa⟩ : Fin a)
  have inj : Function.Injective e := by
    intro i j eq
    have v : i.val*d ≡ j.val*d [MOD a] := congrArg Fin.val eq
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime g v).eq_of_lt_of_lt i.isLt j.isLt)
  let E : Fin a ≃ Fin a := Equiv.ofBijective e
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  let m := fun i : ℕ => if h : i < a then entryAP a d (k-1) (E.symm ⟨i,h⟩).val else 0
  have em (j : Fin a) : m (E j).val = entryAP a d (k-1) j.val := by
    unfold m
    rw [dif_pos (E j).isLt]
    simp
  have modE (j) : (E j).val = (j.val*d)%a := rfl
  refine ⟨m,⟨?_,?_⟩,?_⟩
  · have e0 := em ⟨0,pa⟩
    rw [modE] at e0
    simpa [entry_zero] using e0
  · rw [ap_head (by omega)]
    intro i lo hi
    let j := E.symm ⟨i,hi⟩
    have ei : (E j).val = i := by simp [j]
    have me : m i = entryAP a d (k-1) j.val := ei ▸ em j
    have mod : m i % a = i := by rw [me,entry_residue,← modE j,ei]
    have pos : 0 < m i := by have := Nat.mod_le (m i) a; omega
    refine ⟨pos,mod,?_,?_⟩
    · rw [me]
      exact coin_upper pa hk ((ceilDiv_le_iff_le_mul (by omega)).mp le_rfl)
    intro x _ hx rx
    rw [me]
    exact entry_minimal pa g hk j.isLt (hx.trans (ei.symm.trans (modE j))) rx
  intro f
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (m i)),
    ← Fin.sum_univ_eq_sum_range (fun i => f (entryAP a d (k-1) i)),
    ← E.sum_comp (fun i => f (m i.val))]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (em i))

-- The alternating finite-difference formula in the statement is the usual
-- Stirling number of the second kind. We verify its recurrence explicitly.
def diffSum (n m : ℕ) : ℚ :=
  ∑ i ∈ range (m+1), (-1:ℚ)^i * (m.choose i : ℚ) * ((m-i:ℕ):ℚ)^n

def shifted (n m : ℕ) : ℚ :=
  ∑ i ∈ range (m+1), (-1:ℚ)^i * (m.choose i : ℚ) * ((m+1-i:ℕ):ℚ)^n

theorem diff_step (n m) : diffSum n (m+1) = shifted n m - diffSum n m := by
  let a := fun i => (-1:ℚ)^i * (m.choose i : ℚ) * ((m+1-i:ℕ):ℚ)^n
  let b := fun i => (-1:ℚ)^i * (m.choose i : ℚ) * ((m-i:ℕ):ℚ)^n
  let c := fun i => (-1:ℚ)^i * ((m+1).choose i : ℚ) * ((m+1-i:ℕ):ℚ)^n
  have e (i : ℕ) : c (i+1) = a (i+1) - b i := by
    unfold c a b
    rw [Nat.choose_succ_succ,pow_succ,Nat.add_sub_add_right,Nat.cast_add]
    ring
  have z : c 0 = a 0 := by simp [c,a]
  have q : a (m+1) = 0 := by simp [a]
  have ea : a 0 + (∑ i ∈ range (m+1), a (i+1)) = ∑ i ∈ range (m+1), a i := by
    rw [add_comm,← Finset.sum_range_succ',Finset.sum_range_succ a (m+1),q,add_zero]
  change (∑ i ∈ range (m+1+1), c i) =
    (∑ i ∈ range (m+1), a i) - ∑ i ∈ range (m+1), b i
  rw [Finset.sum_range_succ',z]
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  linarith

theorem diff_succ (n m) :
    diffSum (n+1) (m+1) = ((m:ℚ)+1)*(diffSum n (m+1)+diffSum n m) := by
  rw [diff_step n m,sub_add_cancel]
  unfold diffSum shifted
  rw [Finset.sum_range_succ _ (m+1),Nat.sub_self,Nat.cast_zero,zero_pow (by omega),mul_zero,
    add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : ((m.choose i):ℚ) * ((m:ℚ)+1) =
      ((m+1).choose i:ℚ) * ((m+1-i:ℕ):ℚ) := by
    have h := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_mul_succ_eq m i)
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
    exact h
  rw [pow_succ]
  linear_combination -((-1:ℚ)^i*((m+1-i:ℕ):ℚ)^n) * e

theorem stirling_diff (n m : ℕ) :
    diffSum n m = (m.factorial:ℚ)*(n.stirlingSecond m:ℚ) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => norm_num [diffSum,Nat.stirlingSecond]
    | succ k =>
      rw [diff_step]
      simp [shifted,diffSum]
  | succ n ih =>
    cases m with
    | zero => simp [diffSum]
    | succ m =>
      rw [diff_succ,ih,ih,Nat.stirlingSecond_succ_succ,Nat.factorial_succ]
      push_cast
      ring

theorem stirling_id (n m : ℕ) : (stirling2 n m:ℂ) = (n.stirlingSecond m:ℂ) := by
  have e : stirling2 n m = (n.stirlingSecond m:ℚ) := by
    change (1/(m.factorial:ℚ)) * diffSum n m = _
    rw [stirling_diff,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]
  rw [e,Rat.cast_natCast]

-- A complete block corresponds to one quotient in division by k-1.
theorem block_degree (hl : 0 < l) (hi : j < l) (q : ℕ) :
    (q*l+1+j) ⌈/⌉ l = q+1 := by
  apply Nat.le_antisymm
  · rw [ceilDiv_le_iff_le_mul hl,Nat.mul_succ,mul_comm l q]; omega
  apply Nat.lt_succ_iff.mp
  by_contra! bad
  have e : (q*l+1+j) ⌈/⌉ l ≤ q := by omega
  rw [ceilDiv_le_iff_le_mul hl,mul_comm l q] at e
  omega

theorem ap_block (a d q : ℕ) (hl : 0 < l) (hr : r ≤ l) (x : ℂ) :
    ∑ j ∈ range (q*l+1+r), x ^ entryAP a d l j =
      (∑ j ∈ range (q*l+1), x ^ entryAP a d l j) +
      x ^ (q*(a+l*d)+a+d) * ∑ i ∈ range r, (x^d)^i := by
  rw [Finset.sum_range_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have b := (Finset.mem_range.mp hj).trans_le hr
  rw [entryAP,block_degree hl b,← pow_mul,← pow_add]
  congr 1
  ring

theorem ap_full (a d q : ℕ) (hl : 0 < l) (x : ℂ) :
    ∑ j ∈ range (q*l+1), x ^ entryAP a d l j =
      1 + (x^(a+d) * ∑ i ∈ range l, (x^d)^i) *
        ∑ i ∈ range q, (x^(a+l*d))^i := by
  induction q with
  | zero => simp [entry_zero]
  | succ q h =>
    rw [show (q+1)*l+1 = q*l+1+l by ring,ap_block a d q hl le_rfl,h,
      Finset.sum_range_succ _ q,← pow_mul,mul_comm (a+l*d) q,
      show q*(a+l*d)+a+d = q*(a+l*d)+(a+d) by ring,pow_add]
    ring

noncomputable def ratAP (a d l q r : ℕ) (x : ℂ) := 1 +
  (x ^ d * (x ^ (a+l*d) - x ^ a) / (x ^ d - 1)) *
    ((x ^ (q * (a+l*d)) - 1) / (x ^ (a+l*d) - 1)) +
  (x ^ (q * (a+l*d) + a + d) * (x ^ (r * d) - 1)) / (x ^ d - 1)

noncomputable def polyAP (a d l : ℕ) (x : ℂ) :=
  ∑ j ∈ range a, x ^ entryAP a d l j

theorem rational_eq {x : ℂ} (pa : 0 < a) (hl : 0 < l) (eq : a-1 = q*l+r)
    (hr : r < l) (xd : x^d ≠ 1) (xt : x^(a+l*d) ≠ 1) :
    polyAP a d l x = ratAP a d l q r x := by
  have b := ap_block a d q hl hr.le x
  rw [show q*l+1+r = a by omega,ap_full a d q hl,geom_sum_eq xd l,geom_sum_eq xd r,
    geom_sum_eq xt q,← pow_mul,← pow_mul,← pow_mul,mul_comm d l,mul_comm d r,mul_comm (a+l*d) q] at b
  unfold polyAP ratAP
  rw [b, pow_add x a (l*d),pow_add x a d]
  ring

open Filter Topology

theorem deriv_poly (a d l i : ℕ) (x : ℂ) :
    iteratedDeriv i (polyAP a d l) x =
      ∑ j ∈ range a, ((entryAP a d l j).descFactorial i : ℂ) *
        x ^ (entryAP a d l j-i) := by
  unfold polyAP
  rw [iteratedDeriv_fun_sum (f:=fun j (z:ℂ) => z ^ entryAP a d l j) (by
    intro j _; fun_prop)]
  exact Finset.sum_congr rfl (fun _ _ => iteratedDeriv_pow _ _)

-- Exclude all the finitely many roots except possibly the point of evaluation.
theorem eventually_regular {t : ℕ} (ht : 0 < t) (z : ℂ) :
    ∀ᶠ x in 𝓝[≠] z, x^t ≠ 1 := by
  let W := (Polynomial.nthRootsFinset t (1:ℂ)).erase z
  have closed := W.finite_toSet.isClosed
  have avoid : ∀ᶠ x in 𝓝 z, x ∉ (W : Set ℂ) :=
    closed.isOpen_compl.mem_nhds (by simp [W])
  filter_upwards [avoid.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h hx
  exact fun e => h (Finset.mem_erase.mpr ⟨hx,(Polynomial.mem_nthRootsFinset ht 1).mpr e⟩)

theorem deriv_limit (z : ℂ) (pa : 0 < a) (pd : 0 < d) (hl : 0 < l)
    (eq : a-1 = q*l+r) (hr : r < l) (i : ℕ) :
    Filter.limUnder (𝓝[≠] z) (iteratedDeriv i (ratAP a d l q r)) =
      ∑ j ∈ range a, ((entryAP a d l j).descFactorial i : ℂ) *
        z ^ (entryAP a d l j-i) := by
  rw [← deriv_poly]
  have cont : Continuous (iteratedDeriv i (polyAP a d l)) := by
    simp_rw [show iteratedDeriv i (polyAP a d l) =
      (fun x => ∑ j ∈ range a, ((entryAP a d l j).descFactorial i : ℂ) *
        x ^ (entryAP a d l j-i)) from funext (deriv_poly _ _ _ _)]
    fun_prop
  have ht : 0 < a+l*d := by omega
  have same : iteratedDeriv i (polyAP a d l) =ᶠ[𝓝[≠] z] iteratedDeriv i (ratAP a d l q r) := by
    filter_upwards [eventually_regular pd z,eventually_regular ht z] with x h1 h2
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have cd : ContinuousAt (fun w : ℂ => w ^ d) x := by fun_prop
    have ct : ContinuousAt (fun w : ℂ => w ^ (a+l*d)) x := by fun_prop
    filter_upwards [cd.eventually_ne h1,ct.eventually_ne h2] with y y1 y2
    exact rational_eq pa hl eq hr y1 y2
  exact ((cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' same).limUnder_eq

theorem power_transform (m s : ℕ) (z : ℂ) :
    (∑ i ∈ range (s+1), (stirling2 s i:ℂ) * z^i *
      ((m.descFactorial i:ℂ) * z^(m-i))) = (m:ℂ)^s * z^m := by
  have id : (m:ℂ)^s = ∑ i ∈ range (s+1), (s.stirlingSecond i:ℂ) * (m.descFactorial i:ℂ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial m s
  rw [id,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [stirling_id]
  by_cases hi : i ≤ m
  · have p : z^i*z^(m-i) = z^m := by rw [← pow_add,Nat.add_sub_of_le hi]
    rw [← p]
    ring
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hi)]

theorem derivative_moment (z : ℂ) (pa : 0 < a) (pd : 0 < d) (hl : 0 < l)
    (eq : a-1 = q*l+r) (hr : r < l) (s : ℕ) :
    (∑ i ∈ range (s+1), (stirling2 s i:ℂ)*z^i *
      Filter.limUnder (𝓝[≠] z) (iteratedDeriv i (ratAP a d l q r))) =
      ∑ j ∈ range a, (entryAP a d l j:ℂ)^s * z^(entryAP a d l j) := by
  simp_rw [deriv_limit z pa pd hl eq hr,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => power_transform _ _ _)

-- Use the general weighted identity (Lemma 2) already proved in this module.
-- Here the initial generator is minimal since d is positive.
theorem ap_weighted (lemma2 : claim_4) : claim_5 := by
  intro a d k q r μ z pa pd gcd hk _ eq hr nz za zd pm
  obtain ⟨m,res,perm⟩ := apery_perm pa gcd hk
  have no : arithSeq a d k ≠ [] := by simp [arithSeq]; omega
  have head : (arithSeq a d k).head! = a := ap_head (by omega)
  have smallest : ∀ x ∈ arithSeq a d k, (arithSeq a d k).head! ≤ x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := (ap_mem _).mp hx
    rw [head]; omega
  have ne : z ≠ 1 := by intro e; subst z; simp at zd
  have e := lemma2 (arithSeq a d k) m z μ no (ap_pos pa) smallest (ap_gcd gcd hk) res
  rw [head] at e
  rw [e nz ne za pm]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  rw [perm (fun i => (i:ℂ)^(μ-n) * z^i)]
  exact (derivative_moment z pa pd (show 0 < k-1 by omega) eq hr _).symm

theorem solution : Audit.A2567.claim_5 := ap_weighted Audit.A2567.prove_claim_4

end Sub.S7619
