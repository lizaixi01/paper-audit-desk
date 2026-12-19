import Mathlib
import Audit.A4444

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8046

open Audit.A4444 Finset
open scoped Classical
variable {α : Type} {m n a b s t p q r c i j k : ℕ} {F : ℕ → α}

-- Work on half-open intervals. Finite strings will be padded by none,
-- with a separate bound on every interval where letters are compared.
def Per (F : ℕ → α) (a b p : ℕ) :=
  0 < p ∧ ∀ i, a ≤ i → i+p < b → F i = F (i+p)

theorem Per.clip (h : Per F a b p) (lo : a ≤ s) (hi : t ≤ b) :
    Per F s t p := ⟨h.1,fun i x y => h.2 i (by omega) (by omega)⟩

theorem Per.diff (hp : Per F a b p) (hq : Per F a b q)
    (lt : p < q) (long : a+p+q ≤ b) : Per F a b (q-p) := by
  refine ⟨by omega,?_⟩
  intro i ai ib
  by_cases h : i+q < b
  · have e := hp.2 (i+(q-p)) (by omega) (by omega)
    rw [show i+(q-p)+p=i+q by omega] at e
    exact (hq.2 i ai h).trans e.symm
  · have e := hp.2 (i-p) (by omega) (by omega)
    have d := hq.2 (i-p) (by omega) (by omega)
    rw [show i-p+p=i by omega] at e
    rw [show i-p+q=i+(q-p) by omega] at d
    exact e.symm.trans d

theorem common (hp : Per F a b p) (hq : Per F a b q) (long : a+p+q ≤ b) :
    Per F a b (Nat.gcd p q) := by
  generalize ct : p+q = t
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    have pp := hp.1
    have pq := hq.1
    rcases lt_trichotomy p q with lt|eq|gt
    · rw [←Nat.gcd_sub_self_right (le_of_lt lt)]
      exact ih (p+(q-p)) (by omega) hp (hp.diff hq lt long) (by omega) rfl
    · subst q;simpa using hp
    · rw [←Nat.gcd_sub_self_left (le_of_lt gt)]
      exact ih (p-q+q) (by omega) (hq.diff hp gt (by omega)) hq (by omega) rfl

def pad (S : Fin n → α) (i : ℕ) : Option α := if h : i<n then some (S ⟨i,h⟩) else none

theorem periodIff (S : Fin n → α) : IsPeriod S p ↔ Per (pad S) 0 n p := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i _ hi
    simpa [pad,hi,show i<n by omega] using h.2 i hi
  · intro h
    refine ⟨h.1,?_⟩
    intro i hi
    simpa [pad,hi,show i<n by omega] using h.2 i (Nat.zero_le _) hi

theorem prove_claim_1 : Audit.A4444.claim_1 := by
  intro α n p q S hp hq le
  exact (periodIff S).mpr (common ((periodIff _).mp hp) ((periodIff _).mp hq) (by omega))

theorem Per.rep (h : Per F a b p) (lo : a ≤ s) (hi : t ≤ b)
    (long : s+p ≤ t) (ai : a ≤ i) (ib : i < b) :
    ∃ j, s ≤ j ∧ j < t ∧ F i=F j := by
  have pp := h.1
  generalize eq : (s-i)+(i+1-t) = k
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases l : i < s
    · obtain ⟨j,sj,jt,e⟩ := ih ((s-(i+p))+(i+p+1-t)) (by omega)
        (i:=i+p) (by omega) (by omega) rfl
      exact ⟨j,sj,jt,(h.2 i ai (by omega)).trans e⟩
    by_cases r : t ≤ i
    · obtain ⟨j,sj,jt,e⟩ := ih ((s-(i-p))+(i-p+1-t)) (by omega)
        (i:=i-p) (by omega) (by omega) rfl
      have step := h.2 (i-p) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at step
      exact ⟨j,sj,jt,step.symm.trans e⟩
    exact ⟨i,by omega,by omega,rfl⟩

theorem Per.spread (h : Per F a b p) (sub : Per F s t q)
    (lo : a ≤ s) (hi : t ≤ b) (long : s+p+q ≤ t) : Per F a b q := by
  have pair : Per (fun i => (F i,F (i+q))) a (b-q) p := by
    refine ⟨h.1,?_⟩
    intro i ai ib
    simp only [Prod.mk.injEq]
    rw [show i+p+q=i+q+p by omega]
    exact ⟨h.2 i ai (by omega),h.2 _ (by omega) (by omega)⟩
  refine ⟨sub.1,?_⟩
  intro i ai ib
  obtain ⟨j,sj,jt,e⟩ := pair.rep lo (show t-q ≤ b-q by omega) (by omega) ai (by omega)
  obtain ⟨x,y⟩ := Prod.mk.inj e
  exact x.trans ((sub.2 j sj (by omega)).trans y.symm)

def Least (F : ℕ → α) (a b p : ℕ) := Per F a b p ∧ ∀ q, Per F a b q → p ≤ q

theorem Least.clip (h : Least F a b p) (lo : a ≤ s) (hi : t ≤ b)
    (long : s+2*p ≤ t) : Least F s t p := by
  refine ⟨h.1.clip lo hi,?_⟩
  intro q hq
  by_contra! lt
  exact lt.not_ge (h.2 q (h.1.spread hq lo hi (by omega)))

def Root (F : ℕ → α) (s p : ℕ) := Least F s (s+2*p) p

theorem gap (u : Root F s p) (v : Root F s q) (lt : p < q) :
    Per F s (s+p) (q-p) := by
  refine ⟨by omega,?_⟩
  intro i ai hi
  have e := u.1.2 (i+(q-p)) (by omega) (by omega)
  rw [show i+(q-p)+p=i+q by omega] at e
  exact (v.1.2 i ai (by omega)).trans e.symm

-- Only the case of three squares in the same factor-two range is
-- needed. Two successive differences force a smaller period.
theorem noThree (u : Root F s p) (v : Root F s q) (w : Root F s r)
    (pq : p < q) (qr : q < r) (small : r ≤ 2*p) : False := by
  let d := Nat.gcd (q-p) (r-q)
  let e := Nat.gcd d p
  have d1 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have d2 : d ≤ q-p := Nat.gcd_le_left _ (by omega)
  have e2 : e ≤ d := Nat.gcd_le_left _ d1
  have hq := gap u v pq
  have hr := gap v w qr
  have a : Per F s (s+p) d :=
    common hq (hr.clip le_rfl (by omega)) (by omega)
  have b : Per F s (s+q) d :=
    hr.spread a le_rfl (by omega) (by omega)
  have c : Per F s (s+q) e :=
    common b (u.1.clip le_rfl (by omega)) (by omega)
  have bad := u.2 e (u.1.spread c le_rfl (by omega) (by omega))
  omega

structure MaxRight (F : ℕ → α) (n a b p : ℕ) : Prop where
  least : Least F a b p
  long : a+2*p ≤ b
  bound : b ≤ n
  stop : b=n ∨ ¬Per F a (b+1) p

structure Run (F : ℕ → α) (n a b p : ℕ) : Prop extends MaxRight F n a b p where
  start : a=0 ∨ ¬Per F (a-1) b p

theorem Run.root (h : Run F n a b p) (lo : a ≤ s) (hi : s+2*p ≤ b) :
    Root F s p := h.least.clip lo hi le_rfl

theorem MaxRight.endLe (h : MaxRight F n a b p) (g : MaxRight F n a t p) : t ≤ b := by
  by_contra! lt
  rcases h.stop with e|off
  · have := g.bound;omega
  exact off (g.least.1.clip le_rfl lt)

theorem Run.firstLe (h : Run F n a b p) (g : Run F n s t p) (overlap : a+p ≤ t) :
    a ≤ s := by
  by_contra! lt
  rcases h.start with e|off
  · omega
  apply off
  refine ⟨h.least.1.1,?_⟩
  intro i ai ib
  rcases le_or_gt a i with hi|hi
  · exact h.least.1.2 i hi ib
  · exact g.least.1.2 i (by omega) (by omega)

theorem unique {z : ℕ} (h : Run F n a b p) (g : Run F n s t p)
    (x : a ≤ z) (y : s ≤ z) (u : z+2*p ≤ b) (v : z+2*p ≤ t) : a=s ∧ b=t := by
  have eq := le_antisymm (h.firstLe g (by omega)) (g.firstLe h (by omega))
  subst s
  exact ⟨rfl,le_antisymm (g.endLe h.toMaxRight) (h.endLe g.toMaxRight)⟩

noncomputable def flag (F : ℕ → α) (s L p : ℕ) : Bool :=
  decide (∃ q, L ≤ q ∧ q < p ∧ Root F s q)

theorem noTie (u : Root F s p) (v : Root F s q) (lp : a ≤ p) (top : q ≤ 2*a)
    (same : flag F s a p=flag F s a q) : q ≤ p := by
  by_contra! lt
  have yes : flag F s a q = true := decide_eq_true ⟨p,lp,lt,u⟩
  have before : ∃ k, a ≤ k ∧ k < p ∧ Root F s k := of_decide_eq_true (same.trans yes)
  obtain ⟨k,hk,small,z⟩ := before
  exact noThree z u v small lt (by omega)

noncomputable def code (F : ℕ → α) (s p : ℕ) :=
  (Nat.log 2 p,flag F s (2^Nat.log 2 p) p)

theorem decode (u : Root F s p) (v : Root F s q) (same : code F s p = code F s q) : p=q := by
  obtain ⟨lg,e⟩ := Prod.mk.inj same
  have hp := Nat.pow_log_le_self 2 u.1.1.ne'
  have hq := Nat.pow_log_le_self 2 v.1.1.ne'
  have up := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have uq := Nat.lt_pow_succ_log_self (by decide : 1<2) q
  rw [pow_succ] at up uq
  rw [lg] at hp e up
  exact le_antisymm (noTie v u hq (by omega) e.symm) (noTie u v hp (by omega) e)

theorem logs (hn : 2 ≤ n) :
    ((Nat.log 2 n:ℝ)+1) ≤ (2/Real.log 2)*Real.log n := by
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 n)
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n≠0) : (2:ℝ)^Nat.log 2 n ≤ n)
  rw [Real.log_pow] at h
  have le := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn : (2:ℝ) ≤ n)
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  linarith

theorem sliceIff (S : Fin n → α) (len : a+b ≤ n) :
    SlicePeriod S a b p ↔ Per (pad S) a (a+b) p := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro x ax xb
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ax
    obtain ⟨_,e⟩ := h.2 i (by omega)
    simpa [pad,show a+i < n by omega,show a+i+p < n by omega] using e
  · intro h
    refine ⟨h.1,?_⟩
    intro i hi
    refine ⟨len,?_⟩
    simpa [pad,show a+i < n by omega,show a+i+p < n by omega] using
      h.2 (a+i) (by omega) (by omega)

theorem unwrap {S : Fin n → α} (h : IsRun1 S a b p) : Run (pad S) n a (a+b) p := by
  obtain ⟨per,minimal,long,left,right⟩ := h
  have pos := per.1
  obtain ⟨len,_⟩ := per.2 0 (by omega)
  refine ⟨⟨⟨(sliceIff S len).mp per,fun d hd => minimal d ((sliceIff S len).mpr hd)⟩,
    by omega,len,?_⟩,?_⟩
  · by_cases eq : a+b=n
    · exact Or.inl eq
    have no := right.resolve_left eq
    right;intro h
    apply no
    apply (sliceIff S (by omega)).mpr
    rwa [←add_assoc]
  · by_cases eq : a=0
    · exact Or.inl eq
    have no := left.resolve_left eq
    right;intro h
    apply no
    apply (sliceIff S (by omega)).mpr
    rwa [show a-1+(b+1)=a+b by omega]

abbrev WordIndex (n : ℕ) := Fin n × Fin n × Fin n

noncomputable def starts (S : Fin n → α) (x : WordIndex n) : Finset ℕ :=
  if IsRun1 S x.1.val (x.2.2.val+1) (x.2.1.val+1)
    then range (x.2.2.val+1-2*(x.2.1.val+1)+1) else ∅

noncomputable def tokens (S : Fin n → α) := univ.sigma (starts S)

theorem tokenCount (S : Fin n → α) : (tokens S).card = rho S := by
  rw [tokens,card_sigma,rho]
  refine sum_congr rfl ?_
  intro x _
  unfold starts
  split <;> simp_all

theorem token {S : Fin n → α} {x : WordIndex n} {u : ℕ} (h : u∈starts S x) :
    Run (pad S) n x.1.val (x.1.val+(x.2.2.val+1)) (x.2.1.val+1) ∧
      x.1.val+u+2*(x.2.1.val+1) ≤ x.1.val+(x.2.2.val+1) := by
  unfold starts at h
  split at h
  next g =>
    have len := g.2.2.1
    rw [mem_range] at h
    exact ⟨unwrap g,by omega⟩
  next => simp at h

noncomputable def key (S : Fin n → α) (z : Σ _ : WordIndex n, ℕ) :=
  (z.1.1.val+z.2,code (pad S) (z.1.1.val+z.2) (z.1.2.1.val+1))

theorem rhoBound (S : Fin n → α) : rho S ≤ n*((Nat.log 2 n+1)*2) := by
  let U := range n ×ˢ (range (Nat.log 2 n+1) ×ˢ (univ : Finset Bool))
  have eq : U.card=n*((Nat.log 2 n+1)*2) := by simp [U]
  rw [←tokenCount,←eq]
  apply card_le_card_of_injOn (key S)
  · intro z hz
    obtain ⟨h,u⟩ := token (mem_sigma.mp hz).2
    have b := h.bound
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩⟩
    · unfold key;dsimp only;omega
    · exact Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) (show z.1.2.1.val+1 ≤ n by omega))
  · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
    obtain ⟨hx,hu⟩ := token (x:=x) (u:=u) (S:=S) (mem_sigma.mp hx).2
    obtain ⟨hy,hv⟩ := token (x:=y) (u:=v) (S:=S) (mem_sigma.mp hy).2
    have left := hx.root (Nat.le_add_right _ _) hu
    have right := hy.root (Nat.le_add_right _ _) hv
    unfold key at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨start,e⟩ := e
    rw [start] at left e hu
    have per := decode left right e
    rw [per] at hx hu
    obtain ⟨eqS,eqL⟩ := unique hx hy (z:=y.1.val+v) (by omega) (by omega) hu hv
    have eqX : x=y := Prod.ext (Fin.ext eqS) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    have eqUV : u=v := by omega
    subst x u
    rfl

theorem prove_claim_4 : Audit.A4444.claim_4 := by
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2*(2/Real.log 2),by positivity,2,?_⟩
  intro n hn α S
  have le := Nat.cast_le (α:=ℝ) |>.mpr (rhoBound S)
  push_cast at le
  linarith [mul_le_mul_of_nonneg_left (logs hn) (Nat.cast_nonneg n)]

-- Encode each row (or column) restricted to a fixed strip as a letter.
variable {A : Fin m → Fin n → α}

def cell (A : Fin m → Fin n → α) (i j : ℕ) : Option α :=
  if hi : i < m then if hj : j < n then some (A ⟨i,hi⟩ ⟨j,hj⟩) else none else none

def cols (A : Fin m → Fin n → α) (i r j : ℕ) (x : Fin r) := cell A (i+x.val) j
def rows (A : Fin m → Fin n → α) (j c i : ℕ) (y : Fin c) := cell A i (j+y.val)

theorem horizontal : HPeriodSlice A i j r c p ↔
    i+r ≤ m ∧ j+c ≤ n ∧ Per (cols A i r) j (j+c) p := by
  constructor
  · rintro ⟨hi,hj,pp,e⟩
    refine ⟨hi,hj,pp,?_⟩
    intro z jz zb
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le jz
    funext x
    simpa [cols,cell,show i+x.val < m by omega,show j+y < n by omega,
      show j+y+p < n by omega] using e x y (by omega)
  · rintro ⟨hi,hj,pp,e⟩
    refine ⟨hi,hj,pp,?_⟩
    intro x y hy
    simpa [cols,cell,show i+x.val < m by omega,show j+y < n by omega,
      show j+y+p < n by omega] using congrFun (e (j+y) (by omega) (by omega)) x

theorem vertical : VPeriodSlice A i j r c q ↔
    i+r ≤ m ∧ j+c ≤ n ∧ Per (rows A j c) i (i+r) q := by
  constructor
  · rintro ⟨hi,hj,pq,e⟩
    refine ⟨hi,hj,pq,?_⟩
    intro z iz zb
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le iz
    funext y
    simpa [rows,cell,show i+x < m by omega,show i+x+q < m by omega,
      show j+y.val < n by omega] using e x (by omega) y
  · rintro ⟨hi,hj,pq,e⟩
    refine ⟨hi,hj,pq,?_⟩
    intro x hx y
    simpa [rows,cell,show i+x < m by omega,show i+x+q < m by omega,
      show j+y.val < n by omega] using congrFun (e (i+x) (by omega) (by omega)) y

theorem rectangle (h : Is2DRunWith A i j r c p q) :
    Run (cols A i r) n j (j+c) p ∧ Run (rows A j c) m i (i+r) q := by
  obtain ⟨_,_,⟨hp,leastH⟩,⟨hq,leastV⟩,hw,hh,up,down,left,right⟩ := h
  obtain ⟨hi,hj,pr⟩ := horizontal.mp hp
  have pc := (vertical.mp hq).2.2
  refine ⟨⟨⟨⟨pr,fun d hd => leastH d (horizontal.mpr ⟨hi,hj,hd⟩)⟩,by omega,hj,?_⟩,?_⟩,
    ⟨⟨⟨pc,fun d hd => leastV d (vertical.mpr ⟨hi,hj,hd⟩)⟩,by omega,hi,?_⟩,?_⟩⟩
  · by_cases e : j+c=n
    · exact Or.inl e
    right
    intro longer
    exact (right.resolve_left e) (horizontal.mpr ⟨hi,by omega,by rwa [←add_assoc]⟩)
  · by_cases e : j=0
    · exact Or.inl e
    right
    intro longer
    exact (left.resolve_left e) (horizontal.mpr ⟨hi,by omega,
      by rwa [show j-1+(c+1)=j+c by omega]⟩)
  · by_cases e : i+r = m
    · exact Or.inl e
    right
    intro longer
    exact (down.resolve_left e) (vertical.mpr ⟨by omega,hj,by rwa [←add_assoc]⟩)
  · by_cases e : i=0
    · exact Or.inl e
    right
    intro longer
    exact (up.resolve_left e) (vertical.mpr ⟨by omega,hj,
      by rwa [show i-1+(r+1)=i+r by omega]⟩)

theorem asHorizontal (h : Run (cols A i r) n j (j+c) p) (hr : 0 < r)
    (hi : i+r ≤ m) : IsHRunWith A i j r c p := by
  have hj := h.bound
  have pp := h.least.1.1
  have len := h.long
  refine ⟨hr,by omega,⟨horizontal.mpr ⟨hi,hj,h.least.1⟩,fun d hd =>
    h.least.2 _ (horizontal.mp hd).2.2⟩,by omega,?_,?_⟩
  · by_cases e : j=0
    · exact Or.inl e
    right
    intro g
    have u := (horizontal.mp g).2.2
    rw [show j-1+(c+1)=j+c by omega] at u
    exact h.start.resolve_left e u
  · rcases h.stop with e|off
    · exact Or.inl e
    right
    intro g
    exact off (by rw [add_assoc];exact (horizontal.mp g).2.2)

theorem colIff : Per (cols A i r) a b p ↔
    0 < p ∧ ∀ x, i ≤ x → x < i+r → ∀ y, a ≤ y → y+p < b → cell A x y=cell A x (y+p) := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro x ix xr y ay yb
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le ix
    exact congrFun (h.2 y ay yb) ⟨z,by omega⟩
  · rintro ⟨pp,h⟩
    refine ⟨pp,?_⟩
    intro y ay yb
    funext x
    exact h _ (Nat.le_add_right _ _) (by omega) _ ay yb

theorem strip (pr : Least (cols A i r) j (j+c) p) (pc : Per (rows A j c) i (i+r) q)
    (lo : i ≤ s) (hi : s+t ≤ i+r) (long : q ≤ t) :
    Least (cols A s t) j (j+c) p := by
  have full := colIff.mp pr.1
  refine ⟨colIff.mpr ⟨full.1,fun x a b => full.2 x (by omega) (by omega)⟩,?_⟩
  intro d h
  apply pr.2 d
  rw [colIff] at h ⊢
  refine ⟨h.1,?_⟩
  intro x ix xr y jy yb
  obtain ⟨z,sz,zt,eq⟩ := pc.rep lo hi (by omega) ix xr
  have same (w) (lw : j ≤ w) (uw : w < j+c) : cell A x w = cell A z w := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le lw
    exact congrFun eq ⟨v,by omega⟩
  rw [same y jy (by omega),same (y+d) (by omega) yb]
  exact h.2 z sz zt y jy yb

theorem extendRight (h : Least F a b p) (long : a+2*p ≤ b) (bound : b ≤ n)
    (start : a=0 ∨ ¬Per F (a-1) b p) : ∃ t, b ≤ t ∧ Run F n a t p := by
  let U := (range (n+1)).filter (fun t => Per F a t p)
  have mem : b∈U := mem_filter.mpr ⟨mem_range.mpr (by omega),h.1⟩
  obtain ⟨t,ht,maximal⟩ := exists_max_image U id ⟨b,mem⟩
  have bt : b ≤ t := maximal _ mem
  obtain ⟨le,per⟩ := mem_filter.mp ht
  rw [mem_range] at le
  refine ⟨t,bt,⟨⟨⟨per,fun d hd => h.2 d (hd.clip le_rfl bt)⟩,by omega,by omega,?_⟩,?_⟩⟩
  · by_cases eq : t=n
    · exact Or.inl eq
    right
    intro g
    have e : t+1 ≤ t := maximal (t+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),g⟩)
    omega
  · exact start.imp_right fun no g => no (g.clip le_rfl bt)

theorem anchor (h : Is2DRunWith A i j r c p q) (bin : InBin k r) :
    ∃ s b, (s=i ∨ s+2^k=i+r) ∧ j+c ≤ b ∧ Run (cols A s (2^k)) n j b p := by
  obtain ⟨hr,vr⟩ := rectangle h
  obtain ⟨lo,hi⟩ := bin
  rw [pow_succ] at hi
  have len := vr.long
  let bot := i+r-2^k
  have edge (s) (a : i ≤ s) (b : s+2^k ≤ i+r)
      (side : s=i ∨ s+2^k=i+r)
      (start : j=0 ∨ ¬Per (cols A s (2^k)) (j-1) (j+c) p) :
      ∃ x y, (x=i ∨ x+2^k=i+r) ∧ j+c ≤ y ∧ Run (cols A x (2^k)) n j y p := by
    have least := strip hr.least vr.least.1 a b (by omega)
    obtain ⟨y,long,g⟩ := extendRight least hr.long hr.bound start
    exact ⟨s,y,side,long,g⟩
  by_cases ok : j=0 ∨ ¬Per (cols A i (2^k)) (j-1) (j+c) p
  · exact edge i le_rfl (by omega) (Or.inl rfl) ok
  have top := colIff.mp (not_not.mp (not_or.mp ok).2)
  apply edge bot (by unfold bot;omega) (by unfold bot;omega) (Or.inr (by unfold bot;omega))
  right
  intro yes
  have bottom := colIff.mp yes
  apply hr.start.resolve_left (not_or.mp ok).1
  refine colIff.mpr ⟨top.1,?_⟩
  intro x ix xr
  by_cases first : x < i+2^k
  · exact top.2 x ix first
  · exact bottom.2 x (by unfold bot;omega) (by unfold bot;omega)

theorem prove_claim_3 : Audit.A4444.claim_3 := by
  intro α m n A k i j r c p q h bin
  obtain ⟨s,b,side,len,hr⟩ := anchor h bin
  have bound := (rectangle h).2.bound
  have l := bin.1
  refine ⟨s,j,b-j,asHorizontal ?_ (by positivity) (by omega),rfl,side,by omega⟩
  rwa [Nat.add_sub_of_le (by omega : j ≤ b)]

def rev (F : ℕ → α) (n z : ℕ) := F (n-1-z)

theorem reflect (lo : a ≤ b) (hi : b ≤ n) :
    Per F a b p ↔ Per (rev F n) (n-b) (n-a) p := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro z l r
    have e := h.2 (n-1-(z+p)) (by omega) (by omega)
    unfold rev
    rw [show n-1-(z+p)+p=n-1-z by omega] at e
    exact e.symm
  · intro h
    refine ⟨h.1,?_⟩
    intro z l r
    have e := h.2 (n-1-(z+p)) (by omega) (by omega)
    unfold rev at e
    rw [show n-1-(n-1-(z+p))=z+p by omega,show n-1-(n-1-(z+p)+p)=z by omega] at e
    exact e.symm

theorem Run.reverse (h : Run F n a b p) : MaxRight (rev F n) n (n-b) (n-a) p := by
  have hb := h.bound
  have hl := h.long
  have ab : a ≤ b := by omega
  refine ⟨⟨(reflect ab hb).mp h.least.1,fun d hd => h.least.2 d
    ((reflect ab hb).mpr hd)⟩,by omega,by omega,?_⟩
  by_cases eq : a=0
  · exact Or.inl (by omega)
  right
  intro longer
  apply h.start.resolve_left eq
  apply (reflect (by omega) hb).mpr
  rwa [show n-(a-1)=n-a+1 by omega]

-- At a fixed start and in one height bin, the short periods must
-- coincide. The other periods have at most two possibilities.
noncomputable def vtag (F : ℕ → α) (a d p : ℕ) :=
  (decide (2*p ≤ d), flag F a ((d+1)/2) p)

theorem recover {d : ℕ} (h : MaxRight F n a (a+r) p) (g : MaxRight F n a (a+t) q)
    (lo : d ≤ r) (hi : r < 2*d) (lo' : d ≤ t) (hi' : t < 2*d)
    (eq : vtag F a d p=vtag F a d q) : r=t := by
  obtain ⟨small,e⟩ := Prod.mk.inj eq
  have rp := h.long
  have tq := g.long
  have pq : p=q := by
    by_cases sh : 2*p ≤ d
    · have sq : 2*q ≤ d := of_decide_eq_true (small.symm.trans (decide_eq_true sh))
      have l : Least F a (a+d) p := h.least.clip le_rfl (by omega) (by omega)
      have m : Least F a (a+d) q := g.least.clip le_rfl (by omega) (by omega)
      exact le_antisymm (l.2 _ m.1) (m.2 _ l.1)
    · have sq : ¬ 2*q ≤ d := fun w => sh (of_decide_eq_true (small.trans (decide_eq_true w)))
      have u : Root F a p := h.least.clip le_rfl rp le_rfl
      have v : Root F a q := g.least.clip le_rfl tq le_rfl
      exact le_antisymm (noTie v u (by omega) (by omega) e.symm)
        (noTie u v (by omega) (by omega) e)
  subst q
  have l := h.endLe g
  have u := g.endLe h
  omega

-- The side identifies whether the vertical word is read downwards or
-- upwards. The last horizontal square stores the width without paying
-- another factor of n.
def readFrom (F : ℕ → α) (m : ℕ) (side : Bool) := if side then F else rev F m
def rowStart (m s d : ℕ) (side : Bool) := if side then s else m-(s+d)

structure Frame (A : Fin m → Fin n → α) (i j r c p q s k : ℕ) (side : Bool) : Prop where
  box : Is2DRunWith A i j r c p q
  bin : InBin k r
  pin : if side then s=i else s+2^k=i+r
  line : ∃ b, j+c ≤ b ∧ Run (cols A s (2^k)) n j b p

variable {side : Bool}

theorem Frame.across (x : Frame A i j r c p q s k side) :
    Root (cols A s (2^k)) (j+c-2*p) p ∧ j ≤ j+c-2*p ∧ j+c-2*p < n := by
  obtain ⟨b,hb,run⟩ := x.line
  have long := (rectangle x.box).1.long
  have top := run.bound
  have pp := run.least.1.1
  exact ⟨run.root (by omega) (by omega),by omega,by omega⟩

theorem Frame.along (x : Frame A i j r c p q s k side) :
    MaxRight (readFrom (rows A j c) m side) m (rowStart m s (2^k) side)
      (rowStart m s (2^k) side+r) q := by
  have run := (rectangle x.box).2
  have bound := run.bound
  have pin := x.pin
  cases side
  · simp only [Bool.false_eq_true,ite_false] at pin
    simp only [readFrom,rowStart,Bool.false_eq_true,ite_false,pin]
    rw [show m-(i+r)+r=m-i by omega]
    exact run.reverse
  · simp only [ite_true] at pin
    simpa only [readFrom,rowStart,ite_true,pin] using run.toMaxRight

abbrev Labels := Bool × ℕ × ℕ × ℕ × (ℕ × Bool) × (Bool × Bool)
noncomputable def label (A : Fin m → Fin n → α) (j c p q s k : ℕ) (side : Bool) : Labels :=
  (side,s,k,j+c-2*p,code (cols A s (2^k)) (j+c-2*p) p,
    vtag (readFrom (rows A j c) m side) (rowStart m s (2^k) side) (2^k) q)

theorem labelInj {i' j' r' c' p' q' s' k' : ℕ} {side' : Bool}
    (x : Frame A i j r c p q s k side) (y : Frame A i' j' r' c' p' q' s' k' side')
    (eq : label A j c p q s k side = label A j' c' p' q' s' k' side') :
    i=i' ∧ j=j' ∧ r=r' ∧ c=c' := by
  unfold label at eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj eq
  obtain ⟨rfl,e⟩ := Prod.mk.inj e
  obtain ⟨rfl,e⟩ := Prod.mk.inj e
  obtain ⟨z,e⟩ := Prod.mk.inj e
  obtain ⟨buttons,last⟩ := Prod.mk.inj e
  obtain ⟨rx,lx,_⟩ := x.across
  obtain ⟨ry,ly,_⟩ := y.across
  rw [z] at rx buttons
  have pe := decode rx ry buttons
  subst p'
  obtain ⟨b,bx,u⟩ := x.line
  obtain ⟨b',by',v⟩ := y.line
  have px := (rectangle x.box).1.long
  have py := (rectangle y.box).1.long
  have je := (unique u v (z:=j+c-2*p) lx (by omega) (by omega) (by omega)).1
  subst j'
  have ce : c=c' := by omega
  subst c'
  obtain ⟨l,h⟩ := x.bin
  obtain ⟨l',h'⟩ := y.bin
  rw [pow_succ,mul_comm _ 2] at h h'
  have re := recover x.along y.along l h l' h' last
  have one := x.pin
  have two := y.pin
  cases side <;> simp at one two <;> omega

abbrev ArrayRuns (A : Fin n → Fin n → α) :=
  {x : Fin n × Fin n × Fin n × Fin n //
    Is2DRunAt A x.1.val x.2.1.val (x.2.2.1.val+1) (x.2.2.2.val+1)}

def labelSet (n : ℕ) : Finset Labels :=
  let L := range (Nat.log 2 n+1)
  let B := (univ : Finset Bool)
  B ×ˢ (range n ×ˢ (L ×ˢ (range n ×ˢ ((L ×ˢ B) ×ˢ (B ×ˢ B)))))

theorem hasFrame (A : Fin n → Fin n → α) (x : ArrayRuns A) :
    ∃ p q s k side, Frame A x.val.1.val x.val.2.1.val (x.val.2.2.1.val+1)
      (x.val.2.2.2.val+1) p q s k side := by
  obtain ⟨p,q,h⟩ := x.property
  let r := x.val.2.2.1.val+1
  have hi : InBin (Nat.log 2 r) r := ⟨Nat.pow_log_le_self _ (Nat.succ_ne_zero _),
    Nat.lt_pow_succ_log_self (by decide : 1<2) _⟩
  obtain ⟨s,b,side,len,g⟩ := anchor h hi
  rcases side with l|u
  · exact ⟨p,q,s,_,true,h,hi,l,b,len,g⟩
  · exact ⟨p,q,s,_,false,h,hi,u,b,len,g⟩

theorem labelMem {A : Fin n → Fin n → α} (x : Frame A i j r c p q s k side) :
    label A j c p q s k side ∈ labelSet n := by
  have rh := (rectangle x.box).2.bound
  have pc := (rectangle x.box).1.long
  have cn := (rectangle x.box).1.bound
  have low := x.bin.1
  have pin := x.pin
  have sn : s < n := by
    have l : 0 < (2:ℕ)^k := by positivity
    split at pin <;> omega
  have kn : k ≤ Nat.log 2 n :=
    (Nat.log_pow (by decide : 1<2) k).symm.trans_le (Nat.log_mono_right (by omega))
  have pn : Nat.log 2 p ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  simp only [label,labelSet,code,mem_product,mem_range,mem_univ]
  exact ⟨trivial,sn,Nat.lt_succ_of_le kn,x.across.2.2,
    ⟨Nat.lt_succ_of_le pn,trivial⟩,trivial,trivial⟩

theorem runBound (A : Fin n → Fin n → α) :
    RunCount n n A ≤ 16*n^2*(Nat.log 2 n+1)^2 := by
  choose p q s k side h using hasFrame A
  let f := fun x : ArrayRuns A => (⟨_,labelMem (h x)⟩ : ↥(labelSet n))
  have inj : Function.Injective f := by
    intro x y eq
    obtain ⟨u,v,w,t⟩ := labelInj (h x) (h y) (congrArg Subtype.val eq)
    exact Subtype.ext (Prod.ext (Fin.ext u) (Prod.ext (Fin.ext v)
      (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))))
  apply (Nat.card_le_card_of_injective f inj).trans_eq
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [labelSet]
  ring

theorem prove_claim_5 : Audit.A4444.claim_5 := by
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨16*(2/Real.log 2)^2,by positivity,2,?_⟩
  intro n hn α A
  have le := Nat.cast_le (α:=ℝ) |>.mpr (runBound A)
  push_cast at le
  apply le.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (logs hn) 2) (by positivity))
  exact le_of_eq (by ring)

-- A tiling by the least vertical and horizontal periods. Both divide
-- the corresponding half-size of any quartic.
theorem Per.wrap (h : Per F a b p) {u : ℕ} (hu : a+u < b) :
    F (a+u) = F (a+u%p) := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rcases lt_or_ge u p with small|large
    · rw [Nat.mod_eq_of_lt small]
    have step := h.2 (a+(u-p)) (by omega) (by omega)
    rw [show a+(u-p)+p=a+u by omega] at step
    rw [Nat.mod_eq_sub_mod large]
    exact step.symm.trans (ih (u-p) (by have := h.1;omega) (by omega))

theorem divisor (h : Per F a (a+2*b) b) :
    ∃ p u, 0 < u ∧ b = u*p ∧ Least F a (a+2*b) p := by
  have ex : ∃ p, Per F a (a+2*b) p := ⟨b,h⟩
  let p := Nat.find ex
  have lp : Least F a (a+2*b) p := ⟨Nat.find_spec ex,fun _ w => Nat.find_min' ex w⟩
  have pb := lp.2 _ h
  have le := lp.2 _ (common lp.1 h (by omega))
  have eq := le_antisymm (Nat.gcd_le_left b lp.1.1) le
  have dv : p ∣ b := eq ▸ Nat.gcd_dvd_right p b
  obtain ⟨u,hu⟩ := dv
  refine ⟨p,u,?_,by rw [hu,mul_comm],lp⟩
  have := h.1
  by_contra! bad
  rw [Nat.eq_zero_of_le_zero bad,mul_zero] at hu
  omega

theorem stripRows (pr : Least (rows A j c) i (i+r) p) (pc : Per (cols A i r) j (j+c) q)
    (lo : j ≤ s) (hi : s+t ≤ j+c) (long : q ≤ t) :
    Least (rows A s t) i (i+r) p := by
  have trans (a b : ℕ) : cols (fun v u => A u v) a b = rows A a b := by
    funext x y
    simp only [cols,rows,cell]
    split_ifs <;> rfl
  have trans' : rows (fun v u => A u v) i r = cols A i r := by
    funext x y
    simp only [cols,rows,cell]
    split_ifs <;> rfl
  rw [←trans] at pr ⊢
  rw [←trans'] at pc
  exact strip pr pc lo hi long

structure Tile (A : Fin m → Fin n → α) (i j r c p q : ℕ) : Prop where
  vert : Least (rows A j c) i (i+r) p
  hor : Least (cols A i r) j (j+c) q

theorem Tile.reduce (x : Tile A i j r c p q) {u v : ℕ} (hu : u < r) (hv : v < c) :
    cell A (i+u) (j+v) = cell A (i+u%p) (j+v%q) := by
  have vp := Nat.mod_le u p
  have a := congrFun (x.vert.1.wrap (show i+u < i+r by omega)) ⟨v,hv⟩
  have b := congrFun (x.hor.1.wrap (show j+v < j+c by omega)) ⟨u%p,by omega⟩
  exact a.trans b

theorem Tile.square (x : Tile A i j r c p q) {u v : ℕ}
    (hu : u+2*p ≤ r) (hv : v+2*q ≤ c) :
    Tile A (i+u) (j+v) (2*p) (2*q) p q := by
  have rr := stripRows x.vert x.hor.1 (Nat.le_add_right j v)
    (show j+v+2*q ≤ j+c by omega) (by omega)
  have cc := strip x.hor x.vert.1 (Nat.le_add_right i u)
    (show i+u+2*p ≤ i+r by omega) (by omega)
  exact ⟨rr.clip (by omega) (by omega) le_rfl,cc.clip (by omega) (by omega) le_rfl⟩

abbrev Stamp (α : Type) := ℕ × ℕ × (ℕ → ℕ → Option α)
abbrev Point (α : Type) := (Stamp α × ℕ) × ℕ

def stamp (A : Fin m → Fin n → α) (i j p q : ℕ) : Stamp α :=
  (p,q,fun x y => if x < p ∧ y < q then cell A (i+x) (j+y) else none)

theorem Tile.copy (x : Tile A i j r c p q) {u v : ℕ}
    (hu : u*p+p ≤ r) (hv : v*q+q ≤ c) :
    stamp A (i+u*p) (j+v*q) p q=stamp A i j p q := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext a b
  simp only [stamp]
  split
  next h =>
    have eq := x.reduce (show u*p+a < r by omega) (show v*q+b < c by omega)
    rwa [←add_assoc,←add_assoc,add_comm (u*p) a,add_comm (v*q) b,
      Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h.1,
      Nat.mod_eq_of_lt h.2] at eq
  next => rfl

def scale (p : ℕ) := 2^(Nat.log 2 p+1)

theorem scaleBound (hp : 0 < p) : p ≤ scale p ∧ scale p ≤ 2*p := by
  unfold scale
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1<2) p).le,?_⟩
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 hp.ne'
  omega

noncomputable def pointKey (A : Fin m → Fin n → α) (z : Point α) :=
  let i := z.1.2
  let j := z.2
  let p := z.1.1.1
  let q := z.1.1.2.1
  (i,j,code (rows A j (scale q)) i p,code (cols A i (scale p)) j q)

def marked (A : Fin m → Fin n → α) (z : Point α) :=
  ∃ i j p q, z=((stamp A i j p q,i),j) ∧ i+2*p ≤ m ∧ j+2*q ≤ n ∧
    Tile A i j (2*p) (2*q) p q

theorem Tile.short (x : Tile A i j (2*p) (2*q) p q) :
    Root (rows A j (scale q)) i p ∧ Root (cols A i (scale p)) j q := by
  have r := scaleBound x.vert.1.1
  have c := scaleBound x.hor.1.1
  exact ⟨stripRows x.vert x.hor.1 le_rfl (by omega) c.1,
    strip x.hor x.vert.1 le_rfl (by omega) r.1⟩

theorem pointCount {A : Fin n → Fin n → α} (P : Finset (Point α)) (ok : ∀ z∈P, marked A z) :
    P.card ≤ 4*n^2*(Nat.log 2 n+1)^2 := by
  let L := range (Nat.log 2 n+1) ×ˢ (univ : Finset Bool)
  let U := range n ×ˢ (range n ×ˢ (L ×ˢ L))
  have eq : U.card=4*n^2*(Nat.log 2 n+1)^2 := by simp [U,L];ring
  rw [←eq]
  apply card_le_card_of_injOn (pointKey A)
  · intro z hz
    obtain ⟨i,j,p,q,rfl,hi,hj,x⟩ := ok z hz
    have pp := x.vert.1.1
    have pq := x.hor.1.1
    have pn := Nat.log_mono_right (b:=2) (show p ≤ n by omega)
    have qn := Nat.log_mono_right (b:=2) (show q ≤ n by omega)
    change pointKey A _ ∈ U
    simp only [pointKey,U,L,stamp,code,mem_product,mem_range,mem_univ]
    exact ⟨by omega,by omega,⟨by omega,trivial⟩,by omega,trivial⟩
  · intro z hz w hw same
    obtain ⟨i,j,p,q,rfl,_,_,x⟩ := ok z hz
    obtain ⟨i',j',p',q',rfl,_,_,y⟩ := ok w hw
    simp only [pointKey,stamp] at same
    obtain ⟨rfl,h⟩ := Prod.mk.inj same
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨vx,hx⟩ := Prod.mk.inj h
    have vs : scale p=scale p' := by unfold scale;rw [show Nat.log 2 p=Nat.log 2 p' from congrArg Prod.fst vx]
    have hs : scale q=scale q' := by unfold scale;rw [show Nat.log 2 q=Nat.log 2 q' from congrArg Prod.fst hx]
    obtain ⟨pv,ph⟩ := x.short
    rw [vs] at ph hx
    rw [hs] at pv vx
    have one := decode pv y.short.1 vx
    have two := decode ph y.short.2 hx
    subst p' q'
    rfl

-- For each stamp, compress the occupied columns of each row to
-- consecutive ranks, then interchange the axes. Two passes turn a
-- u-by-v grid of copies into a witness for the pair of sizes (u,v).
noncomputable def compress (P : Finset (Point α)) : Finset (Point α) :=
  (P.image Prod.fst).biUnion fun b =>
    (range (P.filter fun z => z.1=b).card).image fun t => ((b.1,t),b.2)

theorem compression (P : Finset (Point α)) : (compress P).card ≤ P.card := by
  unfold compress
  apply card_biUnion_le.trans
  have eq := card_eq_sum_card_fiberwise
    (s:=P) (t:=P.image Prod.fst) (f:=Prod.fst) (fun z hz => mem_image_of_mem _ hz)
  refine le_trans (sum_le_sum ?_) eq.symm.le
  intro b _
  exact card_image_le.trans (card_range _).le

theorem collect {P : Finset (Point α)} {c : Stamp α} {x y v : ℕ}
    (pv : 0 < v) (pq : 0 < q)
    (copies : ∀ b, b < v → ((c,x),y+b*q)∈P) : ((c,v-1),x)∈compress P := by
  have count : v ≤ (P.filter fun z => z.1=(c,x)).card := by
    rw [←card_range v]
    apply card_le_card_of_injOn (fun b => ((c,x),y+b*q))
    · exact fun b hb => mem_filter.mpr ⟨copies b (mem_range.mp hb),rfl⟩
    · intro a _ b _ h
      exact Nat.mul_right_cancel pq (Nat.add_left_cancel (congrArg Prod.snd h))
  apply mem_biUnion.mpr
  exact ⟨(c,x),mem_image.mpr ⟨_,copies 0 pv,rfl⟩,
    mem_image.mpr ⟨v-1,mem_range.mpr (by omega),rfl⟩⟩

theorem collectGrid {P : Finset (Point α)} {c : Stamp α} {u v : ℕ}
    (pu : 0 < u) (pv : 0 < v) (pp : 0 < p) (pq : 0 < q)
    (copies : ∀ a, a < u → ∀ b, b < v → ((c,i+a*p),j+b*q)∈P) :
    ((c,u-1),v-1)∈compress (compress P) :=
  collect pu pp (y:=i) (fun a ha => collect pv pq (y:=j) (copies a ha))

abbrev Quad (n : ℕ) := Fin n × Fin n × Fin n × Fin n

variable {X : Fin n → Fin n → α} {z : Quad n}
theorem quarticIff : QuarticAt X z ↔
    qRow z+2*qHalfH z ≤ n ∧ qCol z+2*qHalfW z ≤ n ∧
    ∀ a b, a < 2*qHalfH z → b < 2*qHalfW z →
      cell X (qRow z+a) (qCol z+b)=cell X (qRow z+a%qHalfH z) (qCol z+b%qHalfW z) := by
  constructor
  · rintro ⟨hi,hj,h⟩
    refine ⟨hi,hj,?_⟩
    intro a b ra cb
    simpa [cell,show qRow z+a < n by omega,show qCol z+b < n by omega,
      show qRow z+a%qHalfH z < n by have := Nat.mod_le a (qHalfH z);omega,
      show qCol z+b%qHalfW z < n by have := Nat.mod_le b (qHalfW z);omega] using h a b ra cb
  · rintro ⟨hi,hj,h⟩
    refine ⟨hi,hj,?_⟩
    intro a b ra cb
    simpa [cell,show qRow z+a < n by omega,show qCol z+b < n by omega,
      show qRow z+a%qHalfH z < n by have := Nat.mod_le a (qHalfH z);omega,
      show qCol z+b%qHalfW z < n by have := Nat.mod_le b (qHalfW z);omega] using h a b ra cb

theorem thinIsQuartic (h : ThinAt X z) : QuarticAt X z := by
  obtain ⟨p,q,pp,pq,W,u,v,_,_,_,_,_,eqH,eqW,_,_,hi,hj,period⟩ := h
  have H : 2*qHalfH z=2*u*p := by rw [eqH,mul_assoc]
  have B : 2*qHalfW z=2*v*q := by rw [eqW,mul_assoc]
  have eq (a b) (ra : a < 2*qHalfH z) (cb : b < 2*qHalfW z) :
      cell X (qRow z+a) (qCol z+b) =
        some (W ⟨a%p,Nat.mod_lt a pp⟩ ⟨b%q,Nat.mod_lt b pq⟩) := by
    simpa [cell,show qRow z+a < n by omega,show qCol z+b < n by omega]
      using period a b (by omega) (by omega)
  refine quarticIff.mpr ⟨by omega,by omega,?_⟩
  intro a b ra cb
  have ha := Nat.mod_le a (qHalfH z)
  have hb := Nat.mod_le b (qHalfW z)
  rw [eq a b ra cb,eq _ _ (by omega) (by omega)]
  have dv : p ∣ qHalfH z := eqH.symm ▸ dvd_mul_left _ _
  have dh : q ∣ qHalfW z := eqW.symm ▸ dvd_mul_left _ _
  simp [Nat.mod_mod_of_dvd _ dv,Nat.mod_mod_of_dvd _ dh]

structure Shape (X : Fin n → Fin n → α) (z : Quad n) (p q u v : ℕ) : Prop where
  inBox : QuarticAt X z
  pu : 0 < u
  pv : 0 < v
  height : qHalfH z=u*p
  width : qHalfW z=v*q
  tiling : Tile X (qRow z) (qCol z) (2*qHalfH z) (2*qHalfW z) p q

theorem shape (h : QuarticAt X z) : ∃ p q u v, Shape X z p q u v := by
  obtain ⟨_,_,per⟩ := quarticIff.mp h
  have vv : Per (rows X (qCol z) (2*qHalfW z)) (qRow z)
      (qRow z+2*qHalfH z) (qHalfH z) := by
    refine ⟨Nat.succ_pos _,?_⟩
    intro i lo hi
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le lo
    funext y
    unfold rows
    rw [add_assoc,per x y.val (by omega) y.isLt,
      per (x+qHalfH z) y.val (by omega) y.isLt,Nat.add_mod_right]
  have hh : Per (cols X (qRow z) (2*qHalfH z)) (qCol z)
      (qCol z+2*qHalfW z) (qHalfW z) := by
    refine ⟨Nat.succ_pos _,?_⟩
    intro j lo hi
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le lo
    funext x
    unfold cols
    rw [add_assoc,per x.val y x.isLt (by omega),
      per x.val (y+qHalfW z) x.isLt (by omega),Nat.add_mod_right]
  obtain ⟨p,u,pu,height,vert⟩ := divisor vv
  obtain ⟨q,v,pv,width,hor⟩ := divisor hh
  exact ⟨p,q,u,v,h,pu,pv,height,width,vert,hor⟩

noncomputable def pool (X : Fin n → Fin n → α) : Finset (Point α) := by
  let make := fun z : ℕ × ℕ × ℕ × ℕ =>
    ((stamp X z.1 z.2.1 z.2.2.1 z.2.2.2,z.1),z.2.1)
  let all := range n ×ˢ (range n ×ˢ (range (n+1) ×ˢ range (n+1)))
  exact (all.image make).filter (marked X)

theorem poolIff {a : Point α} : a∈pool X ↔ marked X a := by
  unfold pool
  rw [mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨i,j,p,q,rfl,hi,hj,x⟩ := h
  have pp := x.vert.1.1
  have pq := x.hor.1.1
  exact mem_image.mpr ⟨(i,j,p,q),by simp only [mem_product,mem_range];omega,rfl⟩

def record (X : Fin n → Fin n → α) (z : Quad n) (p q u v : ℕ) :=
  ((stamp X (qRow z) (qCol z) p q,u-1),v-1)

variable {u v : ℕ}
theorem saved (x : Shape X z p q u v) : record X z p q u v∈compress (compress (pool X)) := by
  have pp := x.tiling.vert.1.1
  have pq := x.tiling.hor.1.1
  refine collectGrid (i:=qRow z) (j:=qCol z) x.pu x.pv pp pq ?_
  intro a ha b hb
  have h : a*p+2*p ≤ 2*qHalfH z := by
    have e := Nat.mul_le_mul_right p (show a+1 ≤ u from ha)
    rw [add_mul,one_mul,←x.height] at e
    omega
  have w : b*q+2*q ≤ 2*qHalfW z := by
    have e := Nat.mul_le_mul_right q (show b+1 ≤ v from hb)
    rw [add_mul,one_mul,←x.width] at e
    omega
  obtain ⟨hi,hj,_⟩ := quarticIff.mp x.inBox
  have eq := x.tiling.copy (u:=a) (v:=b) (by omega) (by omega)
  exact poolIff.mpr ⟨_,_,p,q,by rw [eq],by omega,by omega,x.tiling.square h w⟩

theorem matchRecord {w : Quad n} {p' q' u' v' : ℕ}
    (x : Shape X z p q u v) (y : Shape X w p' q' u' v')
    (eq : record X z p q u v=record X w p' q' u' v') :
    SameBlockContent X z w := by
  obtain ⟨e,ev⟩ := Prod.mk.inj eq
  obtain ⟨st,eu⟩ := Prod.mk.inj e
  obtain ⟨ep,eq⟩ := Prod.mk.inj st
  obtain ⟨eq,letters⟩ := Prod.mk.inj eq
  subst p' q'
  have eu' : u=u' := by have := x.pu;have := y.pu;omega
  have ev' : v=v' := by have := x.pv;have := y.pv;omega
  subst u' v'
  have eh := x.height.trans y.height.symm
  have ew := x.width.trans y.width.symm
  obtain ⟨zh,zw,_⟩ := quarticIff.mp x.inBox
  obtain ⟨wh,ww,_⟩ := quarticIff.mp y.inBox
  refine ⟨zh,zw,wh,ww,eh,ew,?_⟩
  intro a b ha hb
  have vp := Nat.mod_lt a x.tiling.vert.1.1
  have vq := Nat.mod_lt b x.tiling.hor.1.1
  have same : cell X (qRow z+a) (qCol z+b) = cell X (qRow w+a) (qCol w+b) := by
    rw [x.tiling.reduce ha hb,y.tiling.reduce (u:=a) (v:=b) (by omega) (by omega)]
    simpa [vp,vq] using congrFun (congrFun letters (a%p)) (b%q)
  simpa [cell,show qRow z+a < n by omega,show qCol z+b < n by omega,
    show qRow w+a < n by omega,show qCol w+b < n by omega] using same

theorem firstEq {w : Quad n} (h : SameBlockContent X z w)
    (u : Earlier z w) (v : Earlier w z) : z=w := by
  obtain ⟨_,_,_,_,eqH,eqW,_⟩ := h
  unfold Earlier qRow qCol at u v
  unfold qHalfH at eqH
  unfold qHalfW at eqW
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem distinctBound (X : Fin n → Fin n → α) (T : Quad n → Prop)
    (tiles : ∀ z, T z → QuarticAt X z)
    (first : ∀ z, T z → ∀ w, T w → SameBlockContent X z w → Earlier z w) :
    Nat.card {z : Quad n // T z} ≤ 4*n^2*(Nat.log 2 n+1)^2 := by
  choose p q u v h using fun z : {z : Quad n // T z} => shape (tiles _ z.property)
  let f := fun z : {z : Quad n // T z} =>
    (⟨_,saved (h z)⟩ : ↥(compress (compress (pool X))))
  have inj : Function.Injective f := by
    intro z w e
    have same := matchRecord (h z) (h w) (congrArg Subtype.val e)
    have opp := matchRecord (h w) (h z) (congrArg Subtype.val e.symm)
    exact Subtype.ext (firstEq same (first _ z.property _ w.property same)
      (first _ w.property _ z.property opp))
  apply (Nat.card_le_card_of_injective f inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (compression _).trans ((compression _).trans
    (pointCount (A:=X) _ (fun _ mem => poolIff.mp mem)))

theorem realBound {u : ℕ} (hn : 2 ≤ n) (h : u ≤ 4*n^2*(Nat.log 2 n+1)^2) :
    (u:ℝ) ≤ 4*(2/Real.log 2)^2*((n:ℝ)^2*(Real.log n)^2) := by
  have le := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at le
  apply le.trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (logs hn) 2) (by positivity))
  exact le_of_eq (by ring)

theorem prove_claim_8 : Audit.A4444.claim_8 := by
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4*(2/Real.log 2)^2,by positivity,2,?_⟩
  intro n hn α A
  exact realBound hn (distinctBound A (ThinFirst A)
    (fun _ h => thinIsQuartic h.1) (fun _ h _ g => h.2 _ g.1))

theorem prove_claim_9 : Audit.A4444.claim_9 := by
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4*(2/Real.log 2)^2,by positivity,2,?_⟩
  intro n hn α A
  exact realBound hn (distinctBound A (QuarticFirst A)
    (fun _ h => h.1) (fun _ h _ g => h.2 _ g.1))

end Sub.S8046
