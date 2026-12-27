import Mathlib
import Audit.A8132

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10366

open Audit.A8132 Finset
open scoped Classical

-- Truncate all generating functions at the requested coefficient. The tail of
-- each arithmetic progression is evaluated by removing its least allowed size.
-- For unrestricted evens, multiplying by the product for multiples of four
-- reduces the signed generating function to that for distinct evens.
abbrev M8 := Multiset ℕ
variable {n : ℕ} {R : Type} [CommRing R] {x : R}

def Good8 (p : M8) := ∀ a ∈ p, 0 < a
noncomputable def U8 (n : ℕ) := (range (n+1)).biUnion fun i =>
  univ.image (Nat.Partition.parts (n:=i))


lemma memU8 {p : M8} : p ∈ U8 n ↔ Good8 p ∧ p.sum ≤ n := by
  simp only [U8,mem_biUnion,mem_image,mem_range,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,q,rfl⟩
    exact ⟨fun a ha => q.parts_pos ha, by rw [q.parts_sum]; omega⟩
  · rintro ⟨h,b⟩
    exact ⟨p.sum,by omega,⟨p,fun {i} a => h i a,rfl⟩,rfl⟩

lemma card8 {p : M8} (h : p ∈ U8 n) : p.card ≤ n := by
  obtain ⟨h1,h2⟩ := memU8.mp h
  refine le_trans ?_ h2
  clear h2 h
  induction p using Multiset.induction_on with
  | empty => simp
  | @cons a p ih =>
    simp only [Good8,Multiset.mem_cons,forall_eq_or_imp] at h1
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have := ih h1.2
    omega

lemma vanish8 (h : x^(n+1) = 0) {m : ℕ} (t : n < m) : x^m = 0 :=
  pow_eq_zero_of_le (Nat.succ_le_of_lt t) h

noncomputable def G8 (n : ℕ) (x : R) (P : M8 → Prop) (w : M8 → ℤ := fun _ => 1) :=
  ∑ p ∈ U8 n with P p, x^p.sum * (w p : R)

noncomputable def GP8 (n : ℕ) (x : R) (P : M8 → M8 → Prop)
    (w : M8 → M8 → ℤ := fun _ _ => 1) :=
  ∑ p ∈ U8 n ×ˢ U8 n with P p.1 p.2, x^(p.1.sum+p.2.sum) * (w p.1 p.2 : R)

lemma prod8 (P Q : M8 → Prop) (w v : M8 → ℤ) :
    G8 n x P w * G8 n x Q v =
      GP8 n x (fun a b => P a ∧ Q b) (fun a b => w a * v b) := by
  unfold G8 GP8
  rw [sum_mul]; simp only [mul_sum]; simp only [sum_filter,sum_product]
  apply sum_congr rfl
  intro a _
  by_cases ha : P a
  · rw [ite_eq_left ha]
    apply sum_congr rfl
    intro b _
    by_cases hb : Q b <;> simp [ha,hb,pow_add]; ring
  simp [ha]

lemma con8 {P Q : M8 → Prop} {w v : M8 → ℤ}
    (h : ∀ p ∈ U8 n, P p ↔ Q p) (e : ∀ p ∈ U8 n, P p → w p = v p) :
    G8 n x P w = G8 n x Q v := by
  unfold G8
  simp only [sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases t : P p
  · rw [ite_eq_left t, ite_eq_left ((h p hp).mp t), e p hp t]
  rw [ite_eq_right t, ite_eq_right (mt (h p hp).mpr t)]

lemma zero8 {P : M8 → Prop} {w : M8 → ℤ} (h : P 0)
    (t : ∀ p ∈ U8 n, P p → p = 0) (e : w 0 = 1) : G8 n x P w = 1 := by
  have eq : (U8 n).filter P = {0} := by
    ext p
    rw [mem_filter,mem_singleton]
    refine ⟨fun a => t p a.1 a.2, ?_⟩
    rintro rfl
    exact ⟨memU8.mpr (by simp [Good8]), h⟩
  simp [G8,eq,e]

lemma split8 {P Q T : M8 → Prop} {w : M8 → ℤ} (h : ∀ p ∈ U8 n, P p ↔ Q p ∨ T p)
    (ex : ∀ p ∈ U8 n, Q p → ¬T p) :
    G8 n x P w = G8 n x Q w + G8 n x T w := by
  unfold G8
  simp only [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  by_cases t : Q p
  · simp [h p hp,t,ex p hp t]
  simp [h p hp,t]

lemma peel8 (h : x^(n+1) = 0) {k : ℕ} (hk : 0 < k)
    {P Q : M8 → Prop} {w v : M8 → ℤ} {c : ℤ}
    (has : ∀ p ∈ U8 n, P p → k ∈ p)
    (iffa : ∀ p ∈ U8 n, P (k ::ₘ p) ↔ Q p)
    (wt : ∀ p ∈ U8 n, Q p → w (k ::ₘ p) = c * v p) :
    G8 n x P w = x^k * (c:R) * G8 n x Q v := by
  unfold G8
  rw [mul_sum]
  symm
  let A := (U8 n).filter Q
  rw [← sum_filter_of_ne (s:=A) (p:=fun a => k + a.sum ≤ n) (by
    intro a ha hx; by_contra! bad
    apply hx
    rw [mul_mul_mul_comm, ←pow_add, vanish8 h bad,zero_mul])]
  apply sum_bij (fun p _ => k ::ₘ p)
  · intro p hp
    obtain ⟨hp,b⟩ := mem_filter.mp hp
    obtain ⟨u,t⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨memU8.mpr ⟨by
      simpa [Good8] using And.intro hk (memU8.mp u).1, by simpa using b⟩,(iffa p u).mpr t⟩
  · intro a ha b hb e; simpa using e
  · intro p hp
    obtain ⟨u,t⟩ := mem_filter.mp hp
    obtain ⟨a,rfl⟩ := Multiset.exists_cons_of_mem (has p u t)
    have z := memU8.mp u
    simp [Good8] at z
    have m : a ∈ U8 n := memU8.mpr ⟨z.1.2,by omega⟩
    exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨m,(iffa a m).mp t⟩,z.2⟩,rfl⟩
  · intro p hp
    obtain ⟨u,t⟩ := mem_filter.mp (mem_filter.mp hp).1
    simp only [Multiset.sum_cons,wt p u t,Int.cast_mul,pow_add]
    ring


lemma shell8 (A : ℕ → M8 → Prop) (B : M8 → Prop) (w : M8 → ℤ)
    (h : ∀ p ∈ U8 n, B p ↔ ∃! j, j ≤ n ∧ A j p) (v : ∀ p ∈ U8 n, ∀ j ≤ n, A j p → B p) :
    G8 n x B w = ∑ j ∈ range (n+1), G8 n x (A j) w := by
  unfold G8
  simp only [sum_filter]
  rw [sum_comm (s:=range _)]
  apply sum_congr rfl
  intro p hp
  by_cases a : B p
  · obtain ⟨j,⟨jl,e⟩,uniq⟩ := (h p hp).mp a
    rw [ite_eq_left a,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [e]
    intro i hi neq
    exact ite_eq_right (fun y => neq (uniq i ⟨by simpa using hi,y⟩))
  rw [ite_eq_right a]
  symm
  exact sum_eq_zero fun i hi => ite_eq_right (fun y => a (v p hp i (by simpa using hi) y))

lemma bot8 (h : x^(n+1) = 0) (u : R) (k : ℕ) (hk : 0 < k) :
    IsUnit (1 - u * x^k) := by
  apply IsNilpotent.isUnit_one_sub
  refine ⟨n+1,?_⟩
  rw [mul_pow,← pow_mul, mul_comm k, pow_mul,h,zero_pow hk.ne',mul_zero]

def step8 (d : Bool) := if d then 1 else 0

-- Parts in an arithmetic progression, at least k. A true flag means distinct parts.
def class8 (a k : ℕ) (d : Bool) (p : M8) :=
  (d = true → p.Nodup) ∧ ∀ i ∈ p, k ≤ i ∧ i%a=k%a

lemma next8 {a k : ℕ} (ha : 0 < a) {d : Bool} {p : M8} :
    class8 a k d p ∧ k ∉ p ↔ class8 a (k+a) d p := by
  simp only [class8,Nat.add_mod_right]
  constructor
  · rintro ⟨⟨nd,u⟩,b⟩
    refine ⟨nd,fun i hi => ⟨?_,(u i hi).2⟩⟩
    have g := u i hi
    have : i ≠ k := by rintro rfl; contradiction
    have v := Nat.mod_add_div i a
    have w := Nat.mod_add_div k a
    have : k / a < i / a := by
      by_contra! e
      have := Nat.mul_le_mul_left a e
      omega
    have := Nat.mul_le_mul_left a this
    rw [Nat.mul_succ] at this
    omega
  rintro ⟨nd,u⟩
  exact ⟨⟨nd,fun i hi => ⟨by have := u i hi; omega,(u i hi).2⟩⟩,
    fun b => by have := u k b; omega⟩

lemma put8 {a k : ℕ} (ha : 0 < a) (d : Bool) (p : M8) :
    class8 a k d (k ::ₘ p) ↔ class8 a (k + a * step8 d) d p := by
  cases d
  · simp [step8,class8]
  simp only [step8,ite_true,mul_one,← next8 ha]
  simp [class8,and_assoc,and_comm]


def max8 (p : M8) := p.toFinset.sup id
lemma high8 {a : ℕ} {p : M8} (h : a ∈ p) : a ≤ max8 p := le_sup (f:=id) (Multiset.mem_toFinset.mpr h)

lemma maxmem8 {p : M8} (h : p ≠ 0) : max8 p ∈ p := by
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨m,hm,e⟩ := exists_mem_eq_sup p.toFinset (f:=id) ⟨_,Multiset.mem_toFinset.mpr hi⟩
  unfold max8
  rw [e]
  exact Multiset.mem_toFinset.mp hm

def sign8 (z : ℤ) (k j : ℕ) (p : M8) :=
  if j = 0 then 1 else z^(max8 p / 2 + 1 + k/2 + j)

def exact8 (d : Bool) (k j : ℕ) (p : M8) := class8 2 k d p ∧ p.card = j

noncomputable def block8 (n : ℕ) (x : R) (d : Bool) (z : ℤ) (k j : ℕ) :=
  G8 n x (exact8 d k j) (sign8 z k j)

noncomputable def D8 (x : R) (z : ℤ) (j : ℕ) :=
  ∏ i ∈ range j, (1-(z:R)*x^(2*(i+1)))
lemma Dunit8 (h : x^(n+1) = 0) (z : ℤ) (j : ℕ) : IsUnit (D8 x z j) :=
  by
    induction j with
    | zero => simp [D8]
    | succ j ih =>
      unfold D8
      rw [prod_range_succ]
      exact ih.mul (bot8 h _ _ (by omega))

def b8 (d : Bool) (k j : ℕ) := k*j + step8 d*j*(j-1)

lemma stepSign8 (k j : ℕ) (d : Bool) (z : ℤ) (u : z = 1 ∨ z = -1 ∧ d = true)
    (p : M8) (hp : exact8 d (k+2*step8 d) j p) :
    sign8 z k (j+1) (k ::ₘ p) = 1 * sign8 z (k+2*step8 d) j p := by
  rcases u with rfl|⟨rfl,rfl⟩
  · simp [sign8]
  cases j with
  | zero =>
    have e : p = 0 := Multiset.card_eq_zero.mp hp.2
    rw [e]
    have eq : k/2 + 1 + k/2 + 1 = 2 * (k/2+1) := by omega
    simp [sign8,max8,eq,pow_mul]
  | succ j =>
    have m := maxmem8 (p:=p) (Multiset.card_pos.mp (by rw [hp.2]; omega))
    have g : k ≤ max8 p := by have := hp.1.2 _ m; omega
    have e : max8 (k ::ₘ p) = max8 p := by
      simp [max8,show k ≤ p.toFinset.sup id from g]
    simp only [sign8, Nat.succ_ne_zero, ite_false, e,one_mul]
    congr 1
    unfold step8
    simp; omega


lemma classSum8 (h : x^(n+1) = 0) (k j : ℕ) (hk : 0 < k) (d : Bool) (z : ℤ)
    (u : z = 1 ∨ z = -1 ∧ d = true) :
    block8 n x d z k (j+1) = x^k * block8 n x d z (k+2*step8 d) j +
    z * block8 n x d z (k+2) (j+1) := by
  let P := exact8 d k (j+1)
  have s : G8 n x P (sign8 z k (j+1)) =
      G8 n x (fun p => P p ∧ k ∈ p) (sign8 z k (j+1)) +
      G8 n x (exact8 d (k+2) (j+1)) (sign8 z k (j+1)) := by
    apply split8
    · intro p _
      simp only [exact8,P,← next8 (a:=2) (by decide)]
      tauto
    intro p _ hp ht
    exact ((next8 (by decide : 0 < 2)).mpr ht.1).2 hp.2
  unfold block8
  rw [s]
  congr 1
  · have eq := peel8 (P:=fun p => P p ∧ k ∈ p)
      (Q:=exact8 d (k+2*step8 d) j) h hk (fun _ _ ht => ht.2)
      (fun p _ => by simp [P,exact8,put8 (by decide : 0 < 2)])
      (fun p _ ht => stepSign8 k j d z u p ht)
    simpa using eq
  unfold G8
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  have ez : sign8 z k (j+1) p = z * sign8 z (k+2) (j+1) p := by
    simp only [sign8,Nat.succ_ne_zero,ite_false, ←pow_succ']
    rw [show max8 p / 2 + 1 + (k+2)/2 + (j+1) + 1 =
      (max8 p / 2 + 1 + k/2 + (j+1)) + 2 by omega, pow_add z _ 2]
    rcases u with rfl|⟨rfl,_⟩ <;> simp
  rw [ez, Int.cast_mul]
  ring

lemma descend8 {P : ℕ → Prop} (b : ∀ k, n < k → P k)
    (r : ∀ k, 0 < k → k ≤ n → P (k+2) → P k) {k : ℕ} (hk : 0 < k) : P k := by
  by_cases a : n < k
  · exact b k a
  exact r k hk (by omega) (descend8 b r (by omega))
termination_by n+1-k

lemma fixed8 (h : x^(n+1) = 0) (k j : ℕ) (hk : 0 < k) (d : Bool) (z : ℤ)
    (u : z = 1 ∨ z = -1 ∧ d = true) :
    D8 x z j * block8 n x d z k j = x^(b8 d k j) := by
  induction j generalizing k with
  | zero =>
    have e : block8 n x d z k 0 = 1 := by
      apply zero8
      · simp [exact8,class8]
      · exact fun _ _ ht => Multiset.card_eq_zero.mp ht.2
      simp [sign8]
    simp [D8,e,b8]
  | succ j ih =>
    revert k
    intro k hk
    refine descend8 (n:=n) (P:=fun k => D8 x z (j+1) * block8 n x d z k (j+1) =
      x^(b8 d k (j+1))) ?_ ?_ hk
    · intro a ha
      have y : block8 n x d z a (j+1) = 0 := by
        apply sum_eq_zero
        intro p hp
        obtain ⟨m,t,v⟩ := mem_filter.mp hp
        obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [v]; omega)
        have := (t.2 i hi).1
        have := Multiset.le_sum_of_mem hi
        have := (memU8.mp m).2
        omega
      rw [y,mul_zero,vanish8 h (by unfold b8;rw [Nat.mul_succ]; omega)]
    intro k hk _ next
    rw [classSum8 h k j hk d z u,mul_add]
    have u1 : D8 x z (j+1) * (x^k * block8 n x d z (k+2*step8 d) j) =
        (1 - (z:R)*x^(2*(j+1))) * (x^k * x^(b8 d (k+2*step8 d) j)) := by
      rw [← ih _ (by omega)]
      unfold D8
      rw [prod_range_succ]
      ring
    have u2 : D8 x z (j+1) * (z * block8 n x d z (k+2) (j+1)) =
        z * x^(b8 d (k+2) (j+1)) := by rw [←next];ring
    rw [u1,u2,←pow_add,show k+b8 d (k+2*step8 d) j = b8 d k (j+1) by
      unfold b8
      cases j <;> simp; ring,
      show b8 d (k+2) (j+1) = 2*(j+1)+b8 d k (j+1) by unfold b8; ring,pow_add x (2*(j+1))]
    ring


def val8 (f : ℕ → ℤ) (p : M8) := (p.map f).prod
noncomputable def tails8 (n : ℕ) (x : R) (a s : ℕ) (d : Bool) (f : ℕ → ℤ) :=
  G8 n x (class8 a (a*(s+1)) d) (val8 f)
noncomputable def P8 (x : R) (a : ℕ) (f : ℕ → ℤ) (j : ℕ) :=
  ∏ i ∈ range j, (1+(f (a*(i+1)):R)*x^(a*(i+1)))

lemma tail_peel8 (h : x^(n+1) = 0) {a : ℕ} (ha : 0 < a) (s : ℕ)
    (d : Bool) (f : ℕ → ℤ) :
    tails8 n x a s d f = tails8 n x a (s+1) d f +
      x^(a*(s+1)) * (f (a*(s+1)):R) * tails8 n x a (s+step8 d) d f := by
  let k := a*(s+1)
  let B := class8 a k d
  have e : G8 n x B (val8 f) = G8 n x (class8 a (k+a) d) (val8 f) +
      G8 n x (fun p => B p ∧ k ∈ p) (val8 f) := by
    apply split8
    · intro p _
      unfold B
      rw [←next8 ha]
      tauto
    intro p _ hl hr
    exact ((next8 ha).mpr hl).2 hr.2
  unfold tails8
  rw [e,show a*(s+1+1) = k+a by dsimp [k];ring,
    show a*(s+step8 d+1) = k+a*step8 d by dsimp [k];ring]
  congr 1
  refine peel8 h (by positivity) (fun _ _ hp => hp.2) ?_ ?_
  · intro p _; simp [B,put8 ha,k]
  intro p _ _
  simp [val8]

lemma stepP8 (x : R) (a : ℕ) (f : ℕ → ℤ) (s : ℕ) :
    P8 x a f (s+1) = P8 x a f s * (1+(f (a*(s+1)):R)*x^(a*(s+1))) :=
  prod_range_succ _ _

lemma tail8 (h : x^(n+1) = 0) {a : ℕ} (ha : 0 < a)
    (d : Bool) (f : ℕ → ℤ) (s : ℕ) (hs : s ≤ n) :
    tails8 n x a s d f * (if d then P8 x a f s else P8 x a (-f) n) =
      if d then P8 x a f n else P8 x a (-f) s := by
  induction hs using Nat.decreasingInduction with
  | self =>
    have u : tails8 n x a n d f = 1 := by
      apply zero8
      · simp [class8]
      · intro p hp ht
        by_contra e
        obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero e
        have := (ht.2 i hi).1
        have := Multiset.le_sum_of_mem hi
        have := (memU8.mp hp).2
        have := Nat.le_mul_of_pos_left (n+1) ha
        omega
      simp [val8]
    simp [u]
  | of_succ s _ ih =>
    have t := tail_peel8 h ha s d f
    cases d
    · simp only [Bool.false_eq_true,ite_false,step8,Nat.add_zero] at ih t ⊢
      rw [stepP8,Pi.neg_apply,Int.cast_neg] at ih
      let v := (f (a*(s+1)):R)
      apply (bot8 h v (a*(s+1)) (by positivity)).mul_right_cancel
      unfold v
      linear_combination ih + P8 x a (-f) n * t
    simp only [ite_true,step8] at ih t ⊢
    unfold P8 at ih ⊢
    rw [prod_range_succ] at ih
    rw [t,←ih]
    ring

def pm8 (s : ℕ) (i : ℕ) : ℤ := if i ≤ 2*s+1 then 1 else -1
noncomputable def T8 (x : R) (n s : ℕ) := P8 x 2 (pm8 s) n
noncomputable def four8 (x : R) (n : ℕ) := P8 x 4 (fun _ => -1) n

lemma fourProd8 : four8 x n = D8 x 1 n * D8 x (-1) n := by
    unfold four8 P8 D8
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [show 4*(i+1) = 2*(i+1)*2 by ring,pow_mul]
    push_cast
    ring

lemma DunitFour8 (h : x^(n+1) = 0) : IsUnit (four8 x n) := by
  rw [fourProd8]
  exact (Dunit8 h 1 n).mul (Dunit8 h (-1) n)

lemma signed8 (h : x^(n+1) = 0) (s : ℕ) (d : Bool) :
    tails8 n x 2 0 d (pm8 s) * (if d then 1 else four8 x n) = T8 x n s := by
  have t := tail8 h (show 0 < 2 by decide) d (pm8 s) 0 (Nat.zero_le n)
  cases d
  · simp only [Bool.false_eq_true,ite_false] at t ⊢
    have e : four8 x n = P8 x 2 (-(pm8 s)) n * T8 x n s := by
      unfold four8 T8 P8
      rw [←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [show 4*(i+1) = 2*(i+1)*2 by ring,pow_mul]
      simp only [Pi.neg_apply, pm8]
      split <;> push_cast <;> ring
    rw [e,←mul_assoc,t]
    simp [P8]
  simpa [P8,T8] using t


lemma adj8 (x : R) (n s : ℕ) :
    T8 x n (s+1) * (1-x^(2*(s+1))) = T8 x n s * (1+x^(2*(s+1))) ∨ n ≤ s := by
  by_cases v : n ≤ s
  · exact Or.inr v
  left
  have hs : s ∈ range n := mem_range.mpr (by omega)
  unfold T8 P8
  rw [←mul_prod_erase _ _ hs,←mul_prod_erase (f:=fun i =>
    1+(pm8 s (2*(i+1)):R)*x^(2*(i+1))) _ hs]
  have t : ∏ i ∈ (range n).erase s, (1+(pm8 (s+1) (2*(i+1)):R)*x^(2*(i+1))) =
      ∏ i ∈ (range n).erase s, (1+(pm8 s (2*(i+1)):R)*x^(2*(i+1))) := by
    apply prod_congr rfl
    intro i hi
    have := (mem_erase.mp hi).1
    rw [show pm8 (s+1) (2*(i+1)) = pm8 s (2*(i+1)) by
      unfold pm8
      split_ifs <;> omega]
  rw [t,show pm8 (s+1) (2*(s+1)) = 1 from ite_eq_left (by omega),
    show pm8 s (2*(s+1)) = -1 from ite_eq_right (by omega)]
  push_cast
  ring

-- Fix the number j of odd parts and sum over the smallest odd part 2s+1.
-- Consecutive factors of T differ in one sign, giving the telescoping relation below.
noncomputable def S8 (n : ℕ) (x : R) (j : ℕ) :=
  ∑ s ∈ range (n+1), x^(2*s*j)*T8 x n s

lemma stepS8 (h : x^(n+1) = 0) (j : ℕ) (hj : 0 < j) :
    (1-x^(2*j))*S8 n x j = (1+x^(2*(j+1)))*S8 n x (j+1) := by
  let A (s : ℕ) := x^(2*s*j)*T8 x n s
  let B (s : ℕ) := x^(2*s*(j+1))*T8 x n s
  have t : ∑ s ∈ range (n+1), (A s - B s) =
      ∑ s ∈ range (n+1), (x^(2*j)*A s + x^(2*(j+1))*B s) := by
    rw [sum_range_succ' (fun s => A s - B s),sum_range_succ]
    have b : x^(2*j)*A n = 0 := by
      unfold A
      rw [←mul_assoc,←pow_add,vanish8 h (by nlinarith),zero_mul]
    have c : x^(2*(j+1))*B n = 0 := by
      unfold B
      rw [←mul_assoc,←pow_add,vanish8 h (by nlinarith),zero_mul]
    rw [b,c,show A 0 = B 0 by simp [A,B],sub_self,add_zero,add_zero,add_zero]
    apply sum_congr rfl
    intro s hs
    have tp := (adj8 x n s).resolve_right (not_le.mpr (mem_range.mp hs))
    unfold A B
    rw [show 2*(s+1)*(j+1) = 2*(s+1)*j+2*(s+1) by ring, pow_add,
      show 2*(s+1)*j = 2*j+2*s*j by ring, pow_add,
      show 2*s*(j+1) = 2*s*j+2*s by ring,pow_add]
    linear_combination x^(2*j) * x^(2*s*j) * tp
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at t
  change S8 n x j - S8 n x (j+1) =
    x^(2*j) * S8 n x j + x^(2*(j+1)) * S8 n x (j+1) at t
  linear_combination t

lemma stepD8 (x : R) (z : ℤ) (j : ℕ) :
    D8 x z (j+1) = D8 x z j * (1-z*x^(2*(j+1))) := prod_range_succ _ _

lemma mainS8 (h : x^(n+1) = 0) (j : ℕ) (hj : j ≤ n) :
    D8 x (-1) (j+1) * S8 n x (j+1) = D8 x 1 j * D8 x (-1) n := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have s : S8 n x (n+1) = D8 x 1 n := by
      unfold S8
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
      · simp only [mul_zero,zero_mul,pow_zero,one_mul]
        unfold T8 P8 D8
        apply prod_congr rfl
        intro i _
        rw [show pm8 0 (2*(i+1)) = -1 from ite_eq_right (by omega)]
        push_cast
        ring
      intro i _ ni
      rw [vanish8 h (by have := Nat.le_mul_of_pos_left (n+1) (show 0 < 2*i by omega);omega), zero_mul]
    rw [s,stepD8,vanish8 h (by omega)]
    ring
  | of_succ j _ ih =>
    rw [stepD8 _ _ (j+1),stepD8 _ 1] at ih
    push_cast at ih
    have e := stepS8 h (j+1) (by omega)
    apply (bot8 h (1:R) (2*(j+1)) (by omega)).mul_right_cancel
    linear_combination ih + D8 x (-1) (j+1) * e


lemma gpSum8 {ι : Type} (I : Finset ι) (P : M8 → M8 → Prop) (w : M8 → M8 → ℤ)
    (C B : ι → M8 → Prop) (v t : ι → M8 → ℤ)
    (e : ∀ a ∈ U8 n, ∀ b ∈ U8 n, P a b → ∃ i ∈ I, C i a ∧ B i b)
    (r : ∀ i ∈ I, ∀ a ∈ U8 n, ∀ b ∈ U8 n, C i a → B i b → P a b ∧ w a b = v i a * t i b)
    (u : ∀ i ∈ I, ∀ j ∈ I, ∀ a b, C i a → B i b → C j a → B j b → i = j) :
    GP8 n x P w = ∑ i ∈ I, G8 n x (C i) (v i) * G8 n x (B i) (t i) := by
  simp only [prod8,GP8,sum_filter]
  rw [sum_comm (s:=I)]
  apply sum_congr rfl
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  by_cases ht : P a b
  · obtain ⟨i,hi,hc,hb'⟩ := e a ha b hb ht
    rw [sum_eq_single_of_mem i hi]
    · simp [ht,hc,hb',(r i hi a ha b hb hc hb').2]
    intro j hj ne
    exact ite_eq_right fun g => ne (u j hj i hi a b g.1 g.2 hc hb')
  rw [ite_eq_right ht]
  symm
  apply sum_eq_zero
  intro i hi
  exact ite_eq_right fun g => ht (r i hi a ha b hb g.1 g.2).1

def even8 (d : Bool) := class8 2 (2*(0+1)) d
def odd8 (o : Bool) (p : M8) := class8 2 1 o p ∧ p ≠ 0
def oo8 (o : Bool) (j s : ℕ) (p : M8) :=
  exact8 o (2*s+1) (j+1) p ∧ 2*s+1 ∈ p
noncomputable def cr8 (a b : M8) : ℤ := signP (a.filter fun i => ∃ k ∈ b, k < i).card

lemma ooHit8 {o : Bool} {p : M8} (h : p ∈ U8 n) (g : odd8 o p) :
    ∃ j ∈ range (n+1), ∃ s ∈ range (n+1), oo8 o j s p := by
  obtain ⟨i,t⟩ := Multiset.exists_mem_of_ne_zero g.2
  let z := p.toFinset
  have e : z.Nonempty := ⟨_,Multiset.mem_toFinset.mpr t⟩
  let k := z.min' e
  have hk : k ∈ p := Multiset.mem_toFinset.mp (min'_mem z e)
  have odd : k = 2*(k/2)+1 := by have := (g.1.2 k hk).2; omega
  have := Multiset.le_sum_of_mem hk
  have := (memU8.mp h).2
  have := card8 h
  have := Multiset.card_pos.mpr g.2
  refine ⟨p.card-1,mem_range.mpr (by omega),k/2,mem_range.mpr (by omega),?_⟩
  unfold oo8
  rw [←odd]
  refine ⟨⟨⟨g.1.1,fun a ha => ⟨min'_le _ _ (Multiset.mem_toFinset.mpr ha),?_⟩⟩,by omega⟩,hk⟩
  exact (g.1.2 a ha).2.trans (g.1.2 k hk).2.symm

lemma ooCr8 {o : Bool} {p : M8} {s j : ℕ} (g : oo8 o j s p) (a : M8) :
    odd8 o p ∧ cr8 a p = val8 (pm8 s) a := by
  refine ⟨⟨⟨g.1.1.1,?_⟩, Multiset.card_pos.mp (by rw [g.1.2]; omega)⟩,?_⟩
  · intro i h; have := g.1.1.2 i h; omega
  have hu (i : ℕ) : (∃ k ∈ p, k < i) ↔ ¬i ≤ 2*s+1 := by
    constructor
    · rintro ⟨k,h,t⟩; have := (g.1.1.2 k h).1; omega
    exact fun e => ⟨_,g.2,by omega⟩
  induction a using Multiset.induction_on with
  | empty => simp [cr8,signP,val8]
  | @cons i a ih =>
    unfold cr8 signP val8 at *
    by_cases t : i ≤ 2*s+1
    · simp [pm8,hu,t] at *
      exact ih
    have lt : 2*s+1 < i := by omega
    simp [pm8,hu,t,lt,pow_succ'] at *
    exact ih

lemma ooG8 (h : x^(n+1) = 0) (o : Bool) (j s : ℕ) :
    D8 x 1 j * G8 n x (oo8 o j s) = x^(b8 o 1 (j+1)) * x^(2*s*(j+1)) := by
  have a : G8 n x (oo8 o j s) = x^(2*s+1) * block8 n x o 1 (2*s+1+2*step8 o) j := by
    have k := peel8 (P:=oo8 o j s) (Q:=exact8 o (2*s+1+2*step8 o) j)
      (w:=fun _ => 1) (c:=1) (v:=sign8 1 (2*s+1+2*step8 o) j) h
      (show 0 < 2*s+1 by omega) (fun _ _ hp => hp.2)
      (fun p _ => by simp [oo8,exact8,put8 (by decide : 0 < 2)])
      (fun p _ _ => by simp [sign8])
    simpa [block8] using k
  rw [a,mul_left_comm, fixed8 h _ j (by omega) _ _ (Or.inl rfl),←pow_add,←pow_add]
  congr 1
  cases j <;> simp [b8] <;> ring

noncomputable def whole8 (n : ℕ) (x : R) (d o : Bool) :=
  GP8 n x (fun a b => even8 d a ∧ odd8 o b) cr8
noncomputable def Z8 (n : ℕ) (x : R) (o : Bool) :=
  ∑ j ∈ range (n+1), x^(b8 o 1 (j+1)) * tails8 n x 2 (j+1) true (fun _ => 1)

lemma expand8 (n : ℕ) (x : R) (d o : Bool) :
    whole8 n x d o = ∑ j ∈ range (n+1), ∑ s ∈ range (n+1),
      tails8 n x 2 0 d (pm8 s) * G8 n x (oo8 o j s) := by
  rw [← sum_product']
  refine gpSum8 (n:=n) (x:=x) (range (n+1) ×ˢ range (n+1))
    (fun a b => even8 d a ∧ odd8 o b) cr8 (fun _ => even8 d) (fun i => oo8 o i.1 i.2)
    (fun i => val8 (pm8 i.2)) (fun _ _ => 1) ?_ ?_ ?_
  · rintro a _ b hb ⟨e,t⟩
    obtain ⟨j,hj,s,hs,g⟩ := ooHit8 hb t
    exact ⟨(j,s),mem_product.mpr ⟨hj,hs⟩,e,g⟩
  · intro i _ a _ b _ g t
    have q := ooCr8 t a
    exact ⟨⟨g,q.1⟩,by simpa only [mul_one] using q.2⟩
  rintro ⟨j,s⟩ _ ⟨k,t⟩ _ a b _ h₁ _ h₂
  have := h₁.1.2
  have := h₂.1.2
  have := (h₁.1.1.2 _ h₂.2).1
  have := (h₂.1.1.2 _ h₁.2).1
  dsimp at *
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)


lemma posTail8 (h : x^(n+1) = 0) (s : ℕ) (hs : s ≤ n+1) :
    tails8 n x 2 s true (fun _ => 1) * D8 x (-1) s = D8 x (-1) n := by
  by_cases u : s ≤ n
  · simpa [P8,D8,sub_neg_eq_add] using tail8 h (by decide : 0 < 2) true (fun _ => 1) s u
  have e : s = n+1 := by omega
  rw [e]
  have t : tails8 n x 2 (n+1) true (fun _ => 1) = 1 := by
    apply zero8
    · simp [class8]
    · intro p hp ht
      by_contra g
      obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero g
      have := (ht.2 i hi).1
      have := Multiset.le_sum_of_mem hi
      have := (memU8.mp hp).2
      omega
    simp [val8]
  rw [t,stepD8,vanish8 h (by omega)]
  ring

lemma transform8 (h : x^(n+1) = 0) (d o : Bool) :
    whole8 n x d o * (if d then 1 else four8 x n) = Z8 n x o := by
  rw [expand8,sum_mul]
  apply sum_congr rfl
  intro j hj
  have u := mainS8 h j (Nat.le_of_lt_succ (mem_range.mp hj))
  have v := posTail8 h (j+1) (mem_range.mp hj)
  apply (Dunit8 h 1 j).mul_left_cancel
  rw [sum_mul,mul_sum]
  have t : D8 x 1 j * S8 n x (j+1) =
      D8 x 1 j * (D8 x 1 j * tails8 n x 2 (j+1) true (fun _ => 1)) := by
    apply (Dunit8 h (-1) (j+1)).mul_left_cancel
    rw [←v] at u
    linear_combination D8 x 1 j * u
  have e := (Dunit8 h 1 j).mul_left_cancel t
  rw [mul_left_comm _ (x^_),←e]
  unfold S8
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [←mul_assoc (x^_) (x^_) (T8 _ _ _),←ooG8 h,←signed8 h s d]
  ring


def ev8 (a : M8) := a.filter (fun i => i%2=0)
def od8 (a : M8) := a.filter (fun i => i%2=1)
lemma pair8 (p : M8) : ev8 p + od8 p = p := by
  have e : (fun x : ℕ => x%2 = 1) = (fun x : ℕ => ¬x%2 = 0) := by
    funext x; apply propext; omega
  unfold ev8 od8
  simp only [e]
  exact Multiset.filter_add_not _ _

lemma onPair8 {a b : M8} (e : ∀ i ∈ a, i%2=0) (o : ∀ i ∈ b, i%2=1) :
    ev8 (a+b) = a ∧ od8 (a+b) = b := by
  constructor
  · unfold ev8
    rw [Multiset.filter_add,Multiset.filter_eq_self.mpr e,
      Multiset.filter_eq_nil.mpr (fun i h => by have := o i h;omega),add_zero]
  unfold od8
  rw [Multiset.filter_add,Multiset.filter_eq_self.mpr o,
      Multiset.filter_eq_nil.mpr (fun i h => by have := e i h;omega),zero_add]

lemma toPairs8 (h : x^(n+1) = 0) (P : M8 → Prop) (w : M8 → ℤ)
    (Q : M8 → M8 → Prop) (v : M8 → M8 → ℤ)
    (s : ∀ p ∈ U8 n, P p ↔ Q (ev8 p) (od8 p))
    (t : ∀ a ∈ U8 n, ∀ b ∈ U8 n, Q a b → (∀ i ∈ a, i%2=0) ∧ (∀ i ∈ b, i%2=1))
    (r : ∀ p ∈ U8 n, P p → w p = v (ev8 p) (od8 p)) :
    G8 n x P w = GP8 n x Q v := by
  unfold G8 GP8
  rw [← sum_filter_of_ne (s:=((U8 n ×ˢ U8 n).filter _))
    (p:=fun ab => ab.1.sum + ab.2.sum ≤ n) (by
      intro b _ hx; by_contra! bad
      apply hx
      rw [vanish8 h bad,zero_mul])]
  apply sum_bij (fun a _ => (ev8 a,od8 a))
  · intro p hp
    obtain ⟨m,y⟩ := mem_filter.mp hp
    have l : (ev8 p).sum + (od8 p).sum ≤ n := by
      rw [← Multiset.sum_add, pair8];exact (memU8.mp m).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,(s p m).mp y⟩,l⟩
    · exact memU8.mpr ⟨fun i hi => (memU8.mp m).1 i (Multiset.mem_filter.mp hi).1,by dsimp;omega⟩
    exact memU8.mpr ⟨fun i hi => (memU8.mp m).1 i (Multiset.mem_filter.mp hi).1,by dsimp;omega⟩
  · intro p _ q _ e
    have z := congrArg (fun ab : M8 × M8 => ab.1+ab.2) e
    simpa [pair8] using z
  · rintro ⟨a,b⟩ ht
    obtain ⟨m,l⟩ := mem_filter.mp ht
    obtain ⟨u,v'⟩ := mem_filter.mp m
    obtain ⟨ha,hb⟩ := mem_product.mp u
    have y := t a ha b hb v'
    obtain ⟨f,g⟩ := onPair8 y.1 y.2
    have hm : a+b ∈ U8 n := by
      refine memU8.mpr ⟨?_,by rw [Multiset.sum_add];exact l⟩
      intro i hi
      exact (Multiset.mem_add.mp hi).elim ((memU8.mp ha).1 i) ((memU8.mp hb).1 i)
    exact ⟨a+b,mem_filter.mpr ⟨hm,(s _ hm).mpr (by rw [f,g];exact v')⟩,Prod.ext f g⟩
  intro p hp
  obtain ⟨u,v'⟩ := mem_filter.mp hp
  dsimp only
  rw [← Multiset.sum_add,pair8,r p u v']


lemma ev_eq8 {p : M8} (h : Good8 p) (d : Bool) :
    even8 d p ↔ (d = true → p.Nodup) ∧ ∀ i ∈ p, i%2 = 0 := by
  unfold even8 class8
  constructor
  · exact fun t => ⟨t.1,fun i hi => (t.2 i hi).2⟩
  rintro ⟨f,g⟩
  exact ⟨f,fun i hi => ⟨by have := h i hi; have := g i hi; omega,g i hi⟩⟩

lemma od_eq8 {p : M8} (o : Bool) :
    odd8 o p ↔ (o = true → p.Nodup) ∧ (∀ i ∈ p, i%2 = 1) ∧ p ≠ 0 := by
  constructor
  · exact fun t => ⟨t.1.1,fun i hi => (t.1.2 i hi).2,t.2⟩
  rintro ⟨d,k,t⟩
  exact ⟨⟨d,fun i hi => ⟨by have := k i hi;omega,k i hi⟩⟩,t⟩

def base8 (d o : Bool) (p : M8) :=
  od8 p ≠ 0 ∧ (d = true → (ev8 p).Nodup) ∧ (o = true → (od8 p).Nodup)
lemma evod8 (h : x^(n+1) = 0) (d o : Bool) (v : M8 → M8 → ℤ) :
    G8 n x (base8 d o) (fun p => v (ev8 p) (od8 p)) =
      GP8 n x (fun a b => even8 d a ∧ odd8 o b) v := by
  apply toPairs8 h
  · intro p hp
    have z : Good8 (ev8 p) := fun i hi => (memU8.mp hp).1 i (Multiset.mem_filter.mp hi).1
    rw [ev_eq8 z,od_eq8]
    have e : ∀ i ∈ ev8 p, i%2=0 := fun _ m => (Multiset.mem_filter.mp m).2
    have t : ∀ i ∈ od8 p, i%2=1 := fun _ m => (Multiset.mem_filter.mp m).2
    unfold base8
    tauto
  · intro a ha b _ y
    exact ⟨((ev_eq8 (memU8.mp ha).1 d).mp y.1).2, ((od_eq8 o).mp y.2).2.1⟩
  exact fun _ _ _ => rfl

lemma simple8 {a : ℕ} {p : M8} (hp : Good8 p) :
    class8 a (a*(0+1)) false p ↔ ∀ i ∈ p, i%a=0 := by
  simp only [class8,zero_add,mul_one,Nat.mod_self,Bool.false_eq_true,false_implies,true_and]
  refine ⟨fun t i hi => (t i hi).2,fun t i hi => ⟨?_,t i hi⟩⟩
  by_contra! e
  have := t i hi
  rw [Nat.mod_eq_of_lt e] at this
  have := hp i hi
  omega


lemma valOne8 : val8 (fun _ => 1) = fun _ => 1 := by
  funext p
  simp [val8]

def last8 (j : ℕ) (p : M8) :=
  ∃ a, p = (j+1) ::ₘ a ∧ a.Nodup ∧ ∀ i ∈ a, i%2=0 ∧ 2*(j+1) < i
def du8 (p : M8) := ∃ j a, p = j ::ₘ a ∧ a.Nodup ∧ ∀ i ∈ a, i%2=0 ∧ 2*j < i

lemma lowLast8 {j : ℕ} {p : M8} (h : last8 j p) :
    j+1 ∈ p ∧ ∀ i ∈ p, j+1 ≤ i := by
  obtain ⟨a,rfl,_,g⟩ := h
  exact ⟨Multiset.mem_cons_self _ _,fun i hi =>
    (Multiset.mem_cons.mp hi).elim (fun e => le_of_eq e.symm) (fun t => by have := g _ t;omega)⟩

lemma duG8 (h : x^(n+1) = 0) : G8 n x du8 = Z8 n x false := by
  have f : G8 n x du8 = ∑ j ∈ range (n+1), G8 n x (last8 j) := by
    apply shell8
    · intro p hp
      have g (j) (t : last8 j p) : du8 p := ⟨_,t⟩
      refine ⟨?_,fun z => g z.choose z.choose_spec.1.2⟩
      rintro ⟨k,a,rfl,nd,t⟩
      have y := memU8.mp hp
      have pos := y.1 k (Multiset.mem_cons_self _ _)
      have := y.2
      rw [Multiset.sum_cons] at this
      obtain _|j := k
      · omega
      have m : last8 j ((j+1) ::ₘ a) := ⟨a,rfl,nd,t⟩
      refine ⟨j,⟨by omega,m⟩,?_⟩
      rintro i ⟨_,u⟩
      have := (lowLast8 u).2 _ (lowLast8 m).1
      have := (lowLast8 m).2 _ (lowLast8 u).1
      omega
    exact fun _ _ _ _ t => ⟨_,t⟩
  rw [f]
  apply sum_congr rfl
  intro j _
  unfold tails8
  rw [valOne8, show b8 false 1 (j+1) = j+1 by simp [b8,step8]]
  have y := peel8 h (P:=last8 j) (Q:=class8 2 (2*(j+1+1)) true)
    (w:=fun _ => 1) (v:=fun _ => 1) (c:=1) (show 0 < j+1 by omega)
    (fun _ _ t => (lowLast8 t).1) (by
      intro p _
      simp only [last8,Multiset.cons_inj_right,exists_eq_left',class8,true_implies]
      constructor
      · rintro ⟨a,g⟩
        exact ⟨a,fun i hi => by have := g i hi;omega⟩
      rintro ⟨a,g⟩
      exact ⟨a,fun i hi => by have := g i hi;omega⟩) (fun _ _ _ => by simp)
  simpa using y


lemma single8 (h : x^(n+1) = 0) {p : M8} (g : Good8 p) :
    G8 n x (fun b => b = p) = x^p.sum := by
  unfold G8
  rw [sum_filter]; simp only [Int.cast_one,mul_one]
  rw [sum_ite_eq' (U8 n) p (fun a => x^a.sum)]
  simp only [memU8,g,true_and]
  split
  · rfl
  next e => exact (vanish8 h (lt_of_not_ge e)).symm

def mask8 (j : ℕ) : M8 := (range j).val.map (fun i => 2*i+1)

lemma maskMem8 (j i : ℕ) : i ∈ mask8 (j+1) ↔ i%2=1 ∧ i ≤ 2*j+1 := by
  simp only [mask8,Multiset.mem_map,mem_val,mem_range]
  constructor
  · rintro ⟨k,h,rfl⟩; omega
  intro t
  exact ⟨i/2,by omega,by omega⟩

lemma maskSum8 (j : ℕ) : (mask8 j).sum = j^2 := by
  induction j with
  | zero => simp [mask8]
  | succ j ih =>
    unfold mask8 at *
    rw [range_add_one, insert_val_of_notMem (by simp),Multiset.map_cons,Multiset.sum_cons,ih]
    ring

def dd8 (p : M8) :=
  p.Nodup ∧ ∃ m ∈ od8 p,
    (∀ i, i%2=1 → (i ∈ p ↔ i ≤ m)) ∧ ∀ a ∈ ev8 p, m+1 < a
def ddP8 (a b : M8) := ∃ j, class8 2 (2*(j+1+1)) true a ∧ b = mask8 (j+1)

lemma ddiff8 (p : M8) : dd8 p ↔ ddP8 (ev8 p) (od8 p) := by
  have h : (ev8 p).Nodup ∧ (od8 p).Nodup ↔ p.Nodup := by
    have f : Disjoint (ev8 p) (od8 p) := by
      rw [Multiset.disjoint_left]
      intro i e o
      have := (Multiset.mem_filter.mp e).2
      have := (Multiset.mem_filter.mp o).2
      omega
    have g := Multiset.nodup_add (s:=ev8 p) (t:=od8 p)
    rwa [pair8, and_iff_left f,iff_comm] at g
  have nd (j : ℕ) : (mask8 (j+1)).Nodup :=
    Multiset.Nodup.map (f:=fun i : ℕ => 2*i+1) (fun _ _ e => by dsimp at e;omega) (range (j+1)).nodup
  constructor
  · rintro ⟨np,m,hm,r,u⟩
    have y := h.mpr np
    have k := (Multiset.mem_filter.mp hm).2
    refine ⟨m/2,⟨fun _ => y.1,?_⟩,(Multiset.Nodup.ext y.2 (nd _)).mpr ?_⟩
    · intro i hi
      have := u i hi
      have := (Multiset.mem_filter.mp hi).2
      omega
    intro i
    rw [maskMem8]
    unfold od8
    rw [Multiset.mem_filter]
    by_cases v : i%2=1
    · rw [r i v];omega
    simp [v]
  rintro ⟨j,e,b⟩
  refine ⟨h.mp ⟨e.1 rfl,b.symm ▸ nd j⟩,2*j+1,?_,?_,?_⟩
  · rw [b,maskMem8];omega
  · intro i hi
    have y : i ∈ od8 p ↔ i ∈ p := by simp [od8,hi]
    rw [←y,b,maskMem8,and_iff_right hi]
  intro i hi; have := e.2 i hi;omega

lemma ddG8 (h : x^(n+1) = 0) : G8 n x dd8 = Z8 n x true := by
  rw [toPairs8 h dd8 (fun _ => 1) ddP8 (fun _ _ => 1) (fun p _ => ddiff8 p) (by
    rintro a _ b _ ⟨j,c,rfl⟩
    exact ⟨fun i hi => by have := c.2 i hi;omega,fun i hi => ((maskMem8 j i).mp hi).1⟩)
    (fun _ _ _ => rfl)]
  rw [gpSum8 (range (n+1)) ddP8 (fun _ _ => 1)
    (fun j => class8 2 (2*(j+1+1)) true) (fun j b => b = mask8 (j+1))
    (fun _ _ => 1) (fun _ _ => 1) (by
      rintro a _ b hb ⟨j,g,rfl⟩
      have := card8 hb
      simp [mask8] at this
      exact ⟨j,mem_range.mpr (by omega),g,rfl⟩)
    (fun j _ _ _ _ _ t u => ⟨⟨j,t,u⟩,by simp⟩)
    (by
      intro i _ j _ a b _ hi _ hj
      have z := congrArg Multiset.card (hi.symm.trans hj)
      simpa [mask8] using z)]
  apply sum_congr rfl
  intro j _
  have g : Good8 (mask8 (j+1)) := by
    intro i hi; have := (maskMem8 j i).mp hi;omega
  rw [single8 h g,maskSum8,mul_comm,show b8 true 1 (j+1) = (j+1)^2 by simp [b8,step8];ring]
  unfold tails8
  rw [valOne8]


-- The odd block in the second component is a non-empty rectangle.
def beta8 (m : ℕ) (p : M8) :=
  (∃ i ∈ p, i%2=1) ∧ (∀ i ∈ p, i%2=0 → i%4=0) ∧ ∀ i ∈ p, i%2=1 → i=2*m+1
def rect8 (m : ℕ) (p : M8) := p ≠ 0 ∧ ∀ i ∈ p, i = 2*m+1

lemma betaG8 (h : x^(n+1) = 0) (m : ℕ) :
    G8 n x (beta8 m) = tails8 n x 4 0 false (fun _ => 1) *
    ∑ j ∈ range (n+1), x^((2*m+1)*(j+1)) := by
  have z : G8 n x (rect8 m) = ∑ j ∈ range (n+1), x^((2*m+1)*(j+1)) := by
    let A (j : ℕ) := Multiset.replicate (j+1) (2*m+1)
    have e : G8 n x (rect8 m) = ∑ j ∈ range (n+1), G8 n x (fun p => p = A j) := by
      apply shell8 (fun j p => p = A j)
      · intro p hp
        simp only [rect8,A,Multiset.eq_replicate]
        constructor
        · rintro ⟨t,u⟩
          have := card8 hp
          have := Multiset.card_pos.mpr t
          exact ⟨p.card-1,⟨by omega,by omega,u⟩,fun _ _ => by omega⟩
        rintro ⟨j,⟨_,b,t⟩,_⟩
        exact ⟨Multiset.card_pos.mp (by omega),t⟩
      intro p hp j _ r
      obtain ⟨t,u⟩ := Multiset.eq_replicate.mp r
      exact ⟨Multiset.card_pos.mp (by omega),u⟩
    rw [e]
    apply sum_congr rfl
    intro j _
    have u : Good8 (A j) := by
      intro i hi
      have := (Multiset.eq_replicate.mp (show A j=Multiset.replicate (j+1) (2*m+1) from rfl)).2 _ hi
      omega
    rw [single8 h u,Multiset.sum_replicate,smul_eq_mul,Nat.mul_comm]
  rw [←z]
  unfold tails8
  rw [valOne8,prod8]
  apply toPairs8 h
  · intro p hp
    have g : Good8 (ev8 p) := fun i hi => (memU8.mp hp).1 i (Multiset.mem_filter.mp hi).1
    rw [simple8 g]
    unfold beta8 rect8 od8 ev8
    simp only [←Multiset.card_pos,Multiset.card_pos_iff_exists_mem,Multiset.mem_filter]
    tauto
  · intro a ha b _ t
    have w := (simple8 (memU8.mp ha).1).mp t.1
    exact ⟨fun i hi => by have := w i hi;omega,fun i hi => by have := t.2.2 i hi;omega⟩
  intro p _ _
  simp

lemma uuFlip8 (h : x^(n+1) = 0) (j m : ℕ) :
    block8 n x true 1 2 m * x^((2*m+1)*(j+1)) =
      x^(b8 false 1 (j+1)) * G8 n x (exact8 true (2*(j+1+1)) m) := by
  have f (k : ℕ) : block8 n x true 1 k m = G8 n x (exact8 true k m) := by
    unfold block8
    have e : sign8 1 k m = fun _ => 1 := by funext p; simp [sign8]
    rw [e]
  rw [←f]
  apply (Dunit8 h 1 m).mul_left_cancel
  rw [←mul_assoc,fixed8 h _ m (by omega) _ _ (Or.inl rfl),mul_left_comm (D8 _ _ _),
    fixed8 h _ m (by omega) _ _ (Or.inl rfl),←pow_add,←pow_add]
  congr 1
  simp [b8,step8]
  ring

lemma uuG8 (h : x^(n+1) = 0) : GP8 n x twoEvens * four8 x n = Z8 n x false := by
  have g : GP8 n x twoEvens = ∑ m ∈ range (n+1), block8 n x true 1 2 m * G8 n x (beta8 m) := by
    refine gpSum8 (n:=n) (x:=x) (range (n+1)) twoEvens (fun _ _ => 1)
      (exact8 true 2) beta8 (sign8 1 2) (fun _ _ => 1) ?_ ?_ ?_
    · rintro a ha b _ ⟨d,e,t⟩
      exact ⟨a.card,mem_range.mpr (by have := card8 ha; omega),
        ⟨(ev_eq8 (memU8.mp ha).1 true).mpr ⟨fun _ => d,e⟩,rfl⟩,t⟩
    · intro m _ a ha b _ u v
      have y := (ev_eq8 (memU8.mp ha).1 true).mp u.1
      refine ⟨⟨y.1 rfl,y.2,?_⟩,by simp [sign8]⟩
      rw [u.2]
      exact v
    intro i _ j _ a _ u _ v _
    exact u.2.symm.trans v.2
  have c : tails8 n x 4 0 false (fun _ => 1) * four8 x n = 1 := by
    simpa [P8,four8] using tail8 h (by decide : 0 < 4) false (fun _ => 1) 0 (Nat.zero_le n)
  have u : GP8 n x twoEvens * four8 x n =
      ∑ m ∈ range (n+1), ∑ j ∈ range (n+1),
        block8 n x true 1 2 m * x^((2*m+1)*(j+1)) := by
    rw [g,sum_mul]
    apply sum_congr rfl
    intro m _
    rw [betaG8 h,←mul_sum,mul_assoc,mul_right_comm (tails8 n x 4 _ _ _),c,one_mul]
  rw [u,sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [uuFlip8 h]
  rw [←mul_sum]
  unfold tails8
  rw [valOne8]
  congr 1
  symm
  apply shell8
  · intro p hp
    constructor
    · intro t
      exact ⟨p.card,⟨card8 hp,t,rfl⟩,fun _ z => z.2.2.symm⟩
    rintro ⟨_,⟨_,t,_⟩,_⟩
    exact t
  exact fun _ _ _ _ y => y.1


def right8 (a b : M8) := even8 false a ∧ odd8 true b
def mark8 (b : M8) := (max8 b+1)/2+b.card

lemma rightTo8 {a b : M8} (ha : Good8 a) (r : ℕ) :
    udPair r a b ↔ right8 a b ∧ mark8 b % 2 = r := by
  unfold udPair right8 mark8
  rw [ev_eq8 ha,od_eq8]
  constructor
  · rintro ⟨e,d,o,m,v,y,k⟩
    have t : b ≠ 0 := Multiset.card_pos.mp (Multiset.card_pos_iff_exists_mem.mpr ⟨_,v⟩)
    have l := y _ (maxmem8 t)
    have j := high8 v
    rw [show max8 b = m by omega]
    exact ⟨⟨⟨by simp,e⟩,fun _ => d,o,t⟩,k⟩
  rintro ⟨⟨⟨_,e⟩,d,o,t⟩,k⟩
  exact ⟨e,d rfl,o,_,maxmem8 t,fun _ y => high8 y,k⟩

lemma oddG8 :
    G8 n x (odd8 true) (fun b => signP (mark8 b)) =
    ∑ j ∈ range (n+1), block8 n x true (-1) 1 (j+1) := by
  let w (b : M8) := signP (mark8 b)
  have e : G8 n x (odd8 true) w =
      ∑ j ∈ range (n+1), G8 n x (exact8 true 1 (j+1)) w := by
    apply shell8 (fun j => exact8 true 1 (j+1))
    · intro p hp
      constructor
      · intro t
        have := card8 hp
        have := Multiset.card_pos.mpr t.2
        exact ⟨p.card-1,⟨by omega,t.1,by omega⟩,fun _ v => by have := v.2.2;omega⟩
      rintro ⟨j,⟨_,t,v⟩,_⟩
      exact ⟨t,Multiset.card_pos.mp (by omega)⟩
    exact fun _ _ _ _ y => ⟨y.1,Multiset.card_pos.mp (by rw [y.2];omega)⟩
  rw [e]
  apply sum_congr rfl
  intro j _
  apply con8 (fun _ _ => Iff.rfl)
  intro p _ t
  have m := (t.1.2 _ (maxmem8 (p:=p) (Multiset.card_pos.mp (by rw [t.2];omega)))).2
  unfold w mark8 signP
  simp only [sign8,Nat.succ_ne_zero,ite_false,t.2]
  congr 1
  omega

lemma udG8 (h : x^(n+1) = 0) :
    GP8 n x right8 (fun _ b => signP (mark8 b)) * four8 x n = Z8 n x true := by
  have e : GP8 n x right8 (fun _ b => signP (mark8 b)) =
      tails8 n x 2 0 false (fun _ => 1) * G8 n x (odd8 true) (fun b => signP (mark8 b)) := by
    unfold tails8
    rw [valOne8,prod8]
    simp only [one_mul];rfl
  have v : tails8 n x 2 0 false (fun _ => 1) * D8 x 1 n = 1 := by
    simpa [P8,D8,sub_eq_add_neg] using tail8 h (by decide : 0 < 2) false (fun _ => 1) 0 (Nat.zero_le n)
  rw [e, fourProd8, mul_mul_mul_comm, v, one_mul,oddG8,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [←posTail8 h (j+1) (mem_range.mp hj)]
  have g := fixed8 h 1 (j+1) (by omega) true (-1) (Or.inr ⟨rfl,rfl⟩)
  linear_combination tails8 n x 2 (j+1) true (fun _ => 1) * g


-- Work modulo X^(n+1), so all coefficient manipulations above are finite.
open Polynomial
noncomputable abbrev cut8 (n : ℕ) : Ideal (Polynomial ℤ) := Ideal.span {X^(n+1)}
noncomputable abbrev ring8 (n : ℕ) := Polynomial ℤ ⧸ cut8 n
noncomputable def x8 (n : ℕ) : ring8 n := Ideal.Quotient.mk (cut8 n) X

lemma nil8 (n : ℕ) : x8 n ^ (n+1) = 0 := by
  rw [x8,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

noncomputable def proj8 (n : ℕ) : ring8 n →+ ℤ :=
  QuotientAddGroup.lift (cut8 n).toAddSubgroup (lcoeff ℤ n).toAddMonoidHom (by
    intro p hp
    change p ∈ cut8 n at hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
    change (X^(n+1)*q).coeff n = 0
    rw [mul_comm,coeff_mul_X_pow']
    simp)

lemma eval8 (n i : ℕ) (z : ℤ) :
    proj8 n (x8 n ^ i * (z:ring8 n)) = if i = n then z else 0 := by
  unfold x8
  rw [← map_pow,←map_intCast (Ideal.Quotient.mk (cut8 n)),←map_mul]
  change (X^i * (z : Polynomial ℤ)).coeff n = _
  have y : (z:Polynomial ℤ) = C z := by simp
  rw [y,coeff_mul_C,coeff_X_pow]
  simp [eq_comm]


lemma projBag8 (n : ℕ) (P : M8 → Prop) (w : M8 → ℤ) :
    proj8 n (G8 n (x8 n) P w) =
      ∑ p : Part n, if P p.parts then w p.parts else 0 := by
  unfold G8
  rw [map_sum]
  simp only [eval8]
  rw [←sum_filter,←sum_filter]
  symm
  apply sum_bij (fun p _ => p.parts)
  · intro p hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨memU8.mpr
      ⟨fun _ h => p.parts_pos h,p.parts_sum.le⟩,(mem_filter.mp hp).2⟩,p.parts_sum⟩
  · exact fun _ _ _ _ e => Nat.Partition.ext e
  · intro p hp
    obtain ⟨m,z⟩ := mem_filter.mp hp
    obtain ⟨u,t⟩ := mem_filter.mp m
    exact ⟨⟨p,fun {_} hi => (memU8.mp u).1 _ hi,z⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩
  exact fun _ _ => rfl

lemma projPair8 (n : ℕ) (P : M8 → M8 → Prop) (w : M8 → M8 → ℤ) :
    proj8 n (GP8 n (x8 n) P w) =
      ∑ i ∈ range (n+1), ∑ p : Part i × Part (n-i),
        if P p.1.parts p.2.parts then w p.1.parts p.2.parts else 0 := by
  unfold GP8
  rw [map_sum]
  simp only [eval8]
  rw [←sum_filter]
  rw [← sum_fiberwise_of_maps_to (t:=range (n+1)) (g:=fun q : M8 × M8 => q.1.sum)
    (by intro p hp; have := (mem_filter.mp hp).2; exact mem_range.mpr (by omega))]
  apply sum_congr rfl
  intro i hi
  rw [←sum_filter]
  symm
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  apply sum_bij (fun p _ => (p.1.parts,p.2.parts))
  · rintro ⟨p,q⟩ hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨memU8.mpr ⟨fun _ h => p.parts_pos h,p.parts_sum.le.trans le⟩,
       memU8.mpr ⟨fun _ h => q.parts_pos h,q.parts_sum.le.trans (Nat.sub_le _ _)⟩⟩,
      (mem_filter.mp hp).2⟩,by dsimp;rw [p.parts_sum,q.parts_sum]; omega⟩,p.parts_sum⟩
  · intro a _ b _ h
    exact Prod.ext (Nat.Partition.ext (congrArg Prod.fst h)) (Nat.Partition.ext (congrArg Prod.snd h))
  · rintro ⟨a,b⟩ hp
    obtain ⟨y,f⟩ := mem_filter.mp hp
    obtain ⟨m,z⟩ := mem_filter.mp y
    obtain ⟨u,t⟩ := mem_filter.mp m
    obtain ⟨ha,hb⟩ := mem_product.mp u
    dsimp at f z
    exact ⟨(⟨a,fun {_} h => (memU8.mp ha).1 _ h,f⟩,
      ⟨b,fun {_} h => (memU8.mp hb).1 _ h,by omega⟩),mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩
  exact fun _ _ => rfl

lemma bagCard8 (n : ℕ) (P : M8 → Prop) :
    proj8 n (G8 n (x8 n) P) = pc (fun p : Part n => P p.parts) := by
  rw [projBag8,sum_boole];rfl

lemma pairCount8 (n : ℕ) (P : M8 → M8 → Prop) :
    proj8 n (GP8 n (x8 n) P) = pairCard n P := by
  rw [projPair8]
  unfold pairCard pc
  simp only [sum_boole]

lemma projEO8 (n : ℕ) (d o : Bool) :
    proj8 n (whole8 n (x8 n) d o) = eo n d o := by
  unfold whole8
  rw [←evod8 (nil8 n),projBag8]
  rfl


lemma parity8 {r : ℕ} (hr : r < 2) (j : ℕ) (P : Prop) :
    2 * (@ite ℤ (P ∧ j%2=r) (Classical.propDecidable _) 1 0) =
      (if P then 1 else 0) + signP r * (if P then signP j else 0) := by
  by_cases t : P
  · have h : signP j = (-1:ℤ)^(j%2) := by
      calc
        signP j = (-1:ℤ)^(j%2+2*(j/2)) := by rw [Nat.mod_add_div];rfl
        _ = _ := by rw [pow_add,pow_mul]; norm_num
    rw [h]
    simp only [t,signP,true_and,ite_true]
    have : j%2 = 0 ∨ j%2 = 1 := by omega
    rcases this with e|e <;> interval_cases r <;> norm_num [e]
  simp [t]

-- [REPAIR] PROOF_COMPLETION L400,L564,L587-595. To deduce each parity count from the signed difference, also prove equality of total counts by splitting into even and odd multisets. The statement is unchanged.
lemma parityG8 (n : ℕ) {r : ℕ} (hr : r < 2) :
    pc (fun p : Part n => sepData false true p ∧ crossingCount p % 2 = r) =
      pairCard n (udPair r) := by
  let x := x8 n
  have h := nil8 n
  have eq : G8 n x (base8 false true) (fun p => cr8 (ev8 p) (od8 p)) =
      GP8 n x right8 (fun _ b => signP (mark8 b)) := by
    rw [evod8 h]
    apply (DunitFour8 h).mul_right_cancel
    exact (transform8 h false true).trans (udG8 h).symm
  have all : G8 n x (base8 false true) = GP8 n x right8 :=
    evod8 h false true (fun _ _ => 1)
  have v := congrArg (proj8 n) eq
  have u := congrArg (proj8 n) all
  let l (p : Part n) := sepData false true p
  have a : 2 * pc (fun p : Part n => l p ∧ crossingCount p % 2 = r) =
      proj8 n (G8 n x (base8 false true)) +
      signP r * proj8 n (G8 n x (base8 false true) (fun p => cr8 (ev8 p) (od8 p))) := by
    unfold x
    rw [projBag8,projBag8, mul_sum,←sum_add_distrib]
    unfold pc
    rw [←sum_boole,mul_sum]
    apply sum_congr rfl
    exact fun p _ => parity8 hr (crossingCount p) (l p)
  have b : 2 * pairCard n (udPair r) =
      proj8 n (GP8 n x right8) +
      signP r * proj8 n (GP8 n x right8 (fun _ b => signP (mark8 b))) := by
    unfold x
    rw [←pairCount8,projPair8,projPair8,projPair8,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [rightTo8 (fun _ hi => p.1.parts_pos hi)]
    exact parity8 hr _ _
  rw [u,v,←b] at a
  exact mul_left_cancel₀ (by norm_num : (2:ℤ) ≠ 0) a

theorem prove_claim_8 : Audit.A8132.claim_8 := by
  intro n _
  have h := nil8 n
  refine ⟨?_,fun r t => parityG8 n t,?_,?_⟩
  · rw [←projEO8,←pairCount8]
    exact congrArg (proj8 n) ((DunitFour8 h).mul_right_cancel
      ((transform8 h false false).trans (uuG8 h).symm))
  · have a := transform8 h true false
    rw [ite_eq_left rfl,mul_one,←duG8 h] at a
    rw [←projEO8,a,bagCard8]
    rfl
  have a := transform8 h true true
  rw [ite_eq_left rfl,mul_one,←ddG8 h] at a
  rw [←projEO8,a,bagCard8]
  rfl

end Sub.S10366
