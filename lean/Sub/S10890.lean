import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Audit.A4011

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10890

/- Rivoal, Lemme 5. The order-m Taylor coefficient at the point x
   multiplied by d^m will be integral. We first prove closure under products
   by Leibniz, including order zero. -/
open Finset Audit.A4011
open scoped BigOperators

def ZValue (z : ℂ) : Prop := ∃ b : ℤ, z = b

lemma zvalue_one : ZValue 1 := ⟨1,by simp⟩
lemma ZValue.neg {z : ℂ} (h : ZValue z) : ZValue (-z) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨-b,by simp⟩

lemma ZValue.mul {z w : ℂ} (h : ZValue z) (g : ZValue w) : ZValue (z*w) := by
  obtain ⟨b,rfl⟩ := h
  obtain ⟨c,rfl⟩ := g
  exact ⟨b*c,by simp⟩

lemma ZValue.pow {z : ℂ} (h : ZValue z) (i : ℕ) : ZValue (z^i) := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨b^i,by simp⟩

lemma zvalue_sum {α : Type*} {s : Finset α} {f : α → ℂ}
    (h : ∀ i ∈ s, ZValue (f i)) : ZValue (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨a,ha⟩ := h x (mem_insert_self _ _)
    obtain ⟨b,hb⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    exact ⟨a+b,by rw [sum_insert hx,ha,hb,Int.cast_add]⟩

noncomputable def jet (d x : ℂ) (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  d^m * iteratedDeriv m f x / m.factorial

structure GoodJet (d x : ℂ) (f : ℂ → ℂ) : Prop where
  regular : AnalyticAt ℂ f x
  integral : ∀ m, ZValue (jet d x f m)

variable {d x : ℂ} {f g : ℂ → ℂ}

lemma const_jet (d x b : ℂ) (hb : ZValue b) : GoodJet d x (fun _ => b) := by
  refine ⟨analyticAt_const,?_⟩
  rintro (_|m)
  · simpa [jet] using hb
  · exact ⟨0,by simp [jet,iteratedDeriv_const]⟩

lemma jet_leibniz (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (m : ℕ) :
    jet d x (fun t => f t * g t) m =
    ∑ i ∈ range (m+1), jet d x f i * jet d x g (m-i) := by
  unfold jet
  rw [iteratedDeriv_fun_mul (hf.contDiffAt) (hg.contDiffAt),mul_sum,Finset.sum_div]
  refine sum_congr rfl ?_
  intro i hi
  have le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have comb : (m.choose i : ℂ) * i.factorial * (m-i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have dd : d^m = d^i * d^(m-i) := by rw [← pow_add,Nat.add_sub_of_le le]
  have p : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have q : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have r : ((m-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [dd]
  field_simp
  rw [← comb]
  ring

lemma GoodJet.mul (hf : GoodJet d x f) (hg : GoodJet d x g) :
    GoodJet d x (fun t => f t * g t) := by
  refine ⟨hf.regular.mul hg.regular,fun m => ?_⟩
  rw [jet_leibniz hf.regular hg.regular]
  exact zvalue_sum fun i _ => (hf.integral i).mul (hg.integral _)

lemma GoodJet.pow (hf : GoodJet d x f) (m : ℕ) :
    GoodJet d x (fun t => (f t)^m) := by
  induction m with
  | zero => simp only [pow_zero];exact const_jet _ _ _ zvalue_one
  | succ m ih => simp only [pow_succ]; exact ih.mul hf

lemma product_jet {ι : Type*} {s : Finset ι} {u : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, GoodJet d x (u i)) : GoodJet d x (fun t => ∏ i ∈ s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const_jet _ _ _ zvalue_one
  | @insert i s ne ih =>
    simp only [prod_insert ne]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma GoodJet.add (hf : GoodJet d x f) (hg : GoodJet d x g) :
    GoodJet d x (fun t => f t + g t) := by
  refine ⟨hf.regular.add hg.regular,fun m => ?_⟩
  obtain ⟨a,ha⟩ := hf.integral m
  obtain ⟨b,hb⟩ := hg.integral m
  refine ⟨a+b,?_⟩
  unfold jet at *
  change d^m * iteratedDeriv m (f+g) x / _ = _
  rw [iteratedDeriv_add hf.regular.contDiffAt hg.regular.contDiffAt,mul_add,add_div,ha,hb,Int.cast_add]

lemma GoodJet.inv_one (hf : GoodJet d x f) (hx : f x = 1) :
    GoodJet d x (fun t => (f t)⁻¹) := by
  let h := fun t => (f t)⁻¹
  have ne : f x ≠ 0 := by rw [hx]; exact one_ne_zero
  have hn : (fun t => h t * f t) =ᶠ[nhds x] (fun _ => 1) := by
    filter_upwards [hf.regular.continuousAt.eventually_ne ne] with y hy
    exact inv_mul_cancel₀ hy
  have hh : AnalyticAt ℂ h x := hf.regular.inv ne
  refine ⟨hh,?_⟩
  change ∀ m, ZValue (jet d x h m)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _|m
    · simpa [jet,h,hx] using zvalue_one
    have z : jet d x (fun t => h t * f t) (m+1) = 0 := by
      unfold jet
      rw [hn.iteratedDeriv_eq]
      simp [iteratedDeriv_const]
    rw [jet_leibniz hh hf.regular,sum_range_succ,Nat.sub_self,
      show jet d x f 0 = 1 by simp [jet,hx],mul_one] at z
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans z)]
    exact (zvalue_sum fun i hi => (ih i (mem_range.mp hi)).mul (hf.integral _)).neg

lemma GoodJet.sub (hf : GoodJet d x f) (hg : GoodJet d x g) :
    GoodJet d x (fun t => f t - g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    hf.add ((const_jet d x _ zvalue_one.neg).mul hg)

lemma linear_jet {a c : ℂ} (e : x + a = c) (hc : c ≠ 0) (h : ZValue (d/c)) :
    GoodJet d x (fun t => (t + a) / c) := by
  refine ⟨(analyticAt_id.add analyticAt_const).div analyticAt_const hc,?_⟩
  intro m
  unfold jet
  rw [iteratedDeriv_div_const,iteratedDeriv_fun_add (f:= fun z : ℂ => z) (g:= fun _ => a) contDiffAt_id contDiffAt_const,
      iteratedDeriv_fun_id,iteratedDeriv_const]
  match m with
  | 0 => simpa [e, hc] using zvalue_one
  | 1 => simpa [div_eq_mul_inv] using h
  | n+2 => exact ⟨0, by simp⟩

lemma divides_lcm {N k : ℕ} (h : 0 < k) (le : k ≤ N) :
    ZValue ((rivoalLCM N : ℂ)/k) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨z,hz⟩ : k+1 ∣ rivoalLCM N := Finset.dvd_lcm (f:=fun i => i+1)
      (mem_range.mpr (show k < N from le))
    have ne : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact ⟨z,by rw [hz,Nat.cast_mul,mul_div_cancel_left₀ _ ne,Int.cast_natCast]⟩

noncomputable def consecutive (x : ℂ) (m : ℕ) (q : ℤ) (t : ℂ) : ℂ :=
  rising (t-x+q+1) m / m.factorial

lemma consecutive_at_zero {N m : ℕ} (le : m ≤ N) :
    GoodJet (rivoalLCM N) x (consecutive x m 0) := by
  induction m with
  | zero =>
    have e : consecutive x 0 0 = fun _ => 1 := by ext; simp [consecutive,rising]
    rw [e]
    exact const_jet _ _ _ zvalue_one
  | succ m ih =>
    have e : consecutive x (m+1) 0 =
        fun t => consecutive x m 0 t * ((t+(-x+(m+1 : ℕ)))/(m+1 : ℕ)) := by
      funext t
      simp only [consecutive,rising,prod_range_succ,Nat.factorial_succ,Nat.cast_mul,
        Int.cast_zero,add_zero,div_mul_div_comm]
      congr 1 <;> push_cast <;> ring
    rw [e]
    apply (ih (by omega)).mul
    exact linear_jet (by abel) (by exact_mod_cast Nat.succ_ne_zero m)
      (divides_lcm (Nat.succ_pos m) le)

lemma consecutive_diff (x : ℂ) (m : ℕ) (q : ℤ) (t : ℂ) :
    consecutive x (m+1) (q+1) t = consecutive x (m+1) q t + consecutive x m (q+1) t := by
  let s := t-x+(q:ℂ)+1
  have e : rising s (m+1) = rising (s+1) m * s := by
    unfold rising
    rw [prod_range_succ']
    simp only [Nat.cast_zero,add_zero]
    congr 1
    exact prod_congr rfl fun j _ => by push_cast;ring
  have ee : rising (s+1) (m+1) = rising (s+1) m * (s+1+m) := by
    unfold rising
    rw [prod_range_succ]
  have h : t-x+((q+1 : ℤ):ℂ)+1 = s+1 := by unfold s;push_cast;ring
  unfold consecutive
  rw [h,ee,e,Nat.factorial_succ,Nat.cast_mul]
  have p : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have a : ((m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  push_cast
  ring

lemma consecutive_jet {N m : ℕ} (le : m ≤ N) (q : ℤ) :
    GoodJet (rivoalLCM N) x (consecutive x m q) := by
  induction m generalizing q with
  | zero =>
    have e : consecutive x 0 q = fun _ => 1 := by ext; simp [consecutive,rising]
    rw [e]
    exact const_jet _ _ _ zvalue_one
  | succ m ih =>
    have prev := ih (by omega)
    induction q using Int.induction_on with
    | zero => exact consecutive_at_zero le
    | succ i hi =>
      rw [show consecutive x (m+1) (i+1) =
        fun t => consecutive x (m+1) i t + consecutive x m (i+1) t from
        funext (consecutive_diff x m i)]
      exact hi.add (prev _)
    | pred i hi =>
      have e : consecutive x (m+1) (-↑i-1) =
          fun t => consecutive x (m+1) (-↑i) t - consecutive x m (-↑i) t := by
        funext t
        have j := consecutive_diff x m (-↑i-1) t
        rw [sub_add_cancel] at j
        exact (eq_sub_of_add_eq j.symm)
      rw [e]
      exact hi.sub (prev _)

/- Split the two long rising products into blocks of n consecutive factors. -/
lemma long_jet {a : ℂ} (hx : ZValue x) (ha : ZValue a) (N r : ℕ) :
    GoodJet (rivoalLCM N) x (fun t => rising (t+a) (r*N) / (N.factorial:ℂ)^r) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := ha
  induction r with
  | zero =>
    simp only [Nat.zero_mul,rising,range_zero,prod_empty,pow_zero,div_one]
    exact const_jet _ _ _ zvalue_one
  | succ r ih =>
    let q : ℤ := u + v + ↑(r*N) - 1
    have h := consecutive_jet (x:=(u:ℂ)) (le_refl N) q
    have f : (fun t : ℂ => rising (t+v) ((r+1)*N) / (N.factorial:ℂ)^(r+1)) =
        fun t => rising (t+v) (r*N) / (N.factorial:ℂ)^r * consecutive (u:ℂ) N q t := by
      funext t
      simp only [consecutive,rising,Nat.succ_mul,prod_range_add,pow_succ,div_mul_div_comm]
      congr 2
      exact prod_congr rfl fun i _ => by unfold q;push_cast;ring
    rw [f]
    exact ih.mul h

lemma deleted_constant {N j : ℕ} (le : j ≤ N) :
    (∏ l ∈ (range (N+1)).erase j, ((l:ℂ)-j)) =
      (-1 : ℂ)^j * (j.factorial:ℂ) * (N-j).factorial := by
  let f : ℕ → ℂ := fun l => if l ≠ j then (l:ℂ)-j else 1
  rw [← filter_ne',prod_filter]
  change (∏ l ∈ range (N+1), f l) = _
  rw [show N+1 = j+(N-j+1) by omega,prod_range_add]
  congr 1
  · rw [← prod_range_reflect f j,Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    have p : (-1:ℂ)^j = ∏ _l ∈ range j, (-1:ℂ) := by simp
    rw [p,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    have h : ((j-1-i : ℕ) : ℂ) + i + 1 = j := by exact_mod_cast (by omega : j-1-i+i+1=j)
    unfold f
    rw [ite_eq_left (by omega : j-1-i ≠ j)]
    push_cast
    linear_combination h
  · rw [prod_range_succ',show f (j+0) = 1 by simp [f],mul_one,
        Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    unfold f
    rw [ite_eq_left (by omega : j+(i+1) ≠ j)]
    push_cast
    ring

lemma deleted_scaled {N j : ℕ} (le : j ≤ N) :
    ((-1 : ℂ)^j * (N.choose j:ℂ)) * (∏ l ∈ (range (N+1)).erase j, ((l:ℂ)-j))
      = N.factorial := by
  have comb : (N.choose j : ℂ) * j.factorial * (N-j).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have h : (-1:ℂ)^j * (-1:ℂ)^j = 1 := by rw [← mul_pow];simp
  rw [deleted_constant le,← comb]
  linear_combination (N.choose j:ℂ) * j.factorial * (N-j).factorial * h

lemma diff_lcm {N j l : ℕ} (hl : l ≤ N) (hj : j ≤ N) (ne : l ≠ j) :
    ZValue ((rivoalLCM N:ℂ)/((l:ℂ)-j)) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · have p := (divides_lcm (N:=N) (by omega : 0 < j-l) (by omega)).neg
    rw [Nat.cast_sub lt.le,← div_neg,neg_sub] at p
    exact p
  · have p := divides_lcm (N:=N) (by omega : 0 < l-j) (by omega)
    rw [Nat.cast_sub gt.le] at p
    exact p

lemma denominator_jet {N j : ℕ} (le : j ≤ N) :
    GoodJet (rivoalLCM N) (-((j:ℂ)+1))
      (fun t => (N.factorial:ℂ)/(∏ l ∈ (range (N+1)).erase j, (t+l+1))) := by
  let s := (range (N+1)).erase j
  let b := (-1 : ℂ)^j * (N.choose j : ℂ)
  have hz : ZValue b := zvalue_one.neg.pow j |>.mul ⟨N.choose j,by simp⟩
  have split : (fun t : ℂ => (N.factorial:ℂ)/(∏ l ∈ s, (t+l+1))) =
      fun t => b * ∏ l ∈ s, ((t + ((l:ℂ)+1)) / ((l:ℂ)-j))⁻¹ := by
    funext t
    simp only [inv_div,prod_div_distrib,← mul_div_assoc,← add_assoc]
    rw [show b * (∏ l ∈ s, ((l:ℂ)-j)) = N.factorial from deleted_scaled le]
  rw [split]
  apply (const_jet _ _ _ hz).mul
  apply product_jet (u:=fun (l : ℕ) (t : ℂ) => ((t+((l:ℂ)+1))/((l:ℂ)-j))⁻¹)
  intro l hl
  obtain ⟨ne,h⟩ := mem_erase.mp hl
  have eq : -((j : ℂ)+1) + (l+1) = (l:ℂ)-j := by ring
  have nz : (l:ℂ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  exact (linear_jet eq nz (diff_lcm (Nat.le_of_lt_succ (mem_range.mp h)) le ne)).inv_one
    (by rw [eq,div_self nz])

lemma regroup {a r : ℕ} (h : 2*r ≤ a) {u : ℂ} (hu : u ≠ 0) (L R v : ℂ) :
    u^(a-2*r) * L * R / v^a = L / u^r * (R / u^r) * (u/v)^a := by
  have e : u^a = u^r * u^r * u^(a-2*r) := by
    rw [← pow_add,← pow_add,show r+r+(a-2*r) = a by omega]
  rw [div_pow,← mul_div_assoc,e,div_mul_div_comm,← mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu))]
  ring

lemma integer_coeff {a r N j : ℕ} (ar : admissibleRivoal a r) (le : j ≤ N) (i : ℕ) :
    ZValue ((rivoalLCM N:ℂ)^(a-i) * rivoalCoeff a r N i j) := by
  have z : ZValue (-((j:ℂ)+1)) := ⟨-((j:ℤ)+1),by simp⟩
  have l := long_jet z (show ZValue (-((r*N:ℕ):ℂ)+1) from ⟨-↑(r*N)+1,by simp⟩) N r
  have b := long_jet z (show ZValue ((N:ℂ)+2) from ⟨(N:ℤ)+2,by simp⟩) N r
  have t := ((l.mul b).mul ((denominator_jet le).pow a)).integral (a-i)
  have p : (N.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  simp only [jet,← regroup ar.2.le p,← add_assoc] at t
  unfold rivoalCoeff
  rw [← mul_div_assoc]
  simp only [rivoalNumerator,prod_pow,sub_eq_add_neg]
  exact t

/- At z = 1 the extra harmonic factors in the constant term are paid
   for by the remaining i powers of the same least common multiple. -/
lemma constant_summand {a r N j k : ℕ} (ar : admissibleRivoal a r)
    (le : j ≤ N) (lt : k < j) {i : ℕ} (hi : i ≤ a) :
    ZValue ((rivoalLCM N:ℂ)^a * (rivoalCoeff a r N i j * (1/((k:ℂ)+1)^i))) := by
  have h := (integer_coeff ar le i).mul
    ((divides_lcm (Nat.succ_pos k) (show k+1 ≤ N by omega)).pow i)
  rw [Nat.cast_succ,div_pow] at h
  convert h using 1
  rw [show (rivoalLCM N:ℂ)^a = (rivoalLCM N:ℂ)^(a-i) * (rivoalLCM N:ℂ)^i by
      rw [← pow_add,Nat.sub_add_cancel hi]]
  ring

theorem prove_claim_13 : Audit.A4011.claim_13 := by
  intro a r N i ar hi
  change ZValue _
  unfold rivoalP
  by_cases e : i = 0
  · subst i
    simp only [ite_true,Nat.sub_zero,one_pow,mul_neg,Finset.mul_sum]
    apply ZValue.neg
    apply zvalue_sum
    intro l hl
    apply zvalue_sum
    intro j hj
    apply zvalue_sum
    intro k hk
    exact constant_summand ar (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp hl)
  · simp only [ite_eq_right e,one_pow,mul_one,Finset.mul_sum]
    exact zvalue_sum fun j hj => integer_coeff ar (Nat.le_of_lt_succ (mem_range.mp hj)) i

end Sub.S10890
