import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8469

open Finset Filter
open scoped Classical Topology
variable {m n r k : ℕ}

-- Colourings of positive integers ignore the value at 0.
abbrev Col (k : ℕ) := ℕ → Fin k
def trip (f : Col k) := ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ f a=f b ∧ f a=f (a^b)
def claim_1 : Prop := ∀ k : ℕ, 0 < k → ∀ f : Col k, trip f
def claim_2 : Prop := ∀ k : ℕ, 0 < k → ∀ f : Col k,
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ f a=f b ∧ f a=f (a*b) ∧ f a=f (a^b)

-- The second component consists of products of independent optional
-- choices from the exponential sets attached to all nonempty tails.
def tailsFE : List ℕ → Set ℕ × Set ℕ
  | [] => (∅,{1})
  | x::l =>
    let (u,p) := tailsFE l
    let e := u ∪ (fun j => x^j) '' p
    (e,{b | ∃ a ∈ insert 1 e, ∃ c ∈ p, b=a*c})

abbrev Tuple (m : ℕ) := Fin m → ℕ
def mono (f : Col k) (A : Set ℕ) := ∃ c, ∀ a ∈ A, f a=c
def FP (x : Tuple m) := {a | ∃ s : Finset (Fin m), s.Nonempty ∧ a=∏ i ∈ s, x i}
def claim_3 : Prop := ∀ m : ℕ, 0 < m → ∀ k : ℕ, 0 < k → ∀ f : Col k,
  ∃ x : Tuple m, (∀ i, 1 < x i) ∧ mono f (FP x ∪ (tailsFE (List.ofFn x)).1)

def FEP (W : Finset ℕ → ℕ) (x : Tuple m) :=
  {a | ∃ B : Finset (Fin m), B.Nonempty ∧ ∃ p : Fin m → Fin m → ℕ,
      (∀ i ∈ B, ∀ j ∉ B, i < j → p i j ≤ W ((Ioi j).image x)) ∧
      a=∏ i ∈ B, x i ^ (∏ j ∈ (Ioi i \ B), x j ^ (p i j))}
def claim_4 : Prop := ∀ m : ℕ, 0 < m → ∀ W : Finset ℕ → ℕ, (∀ s, 0 < W s) →
  ∀ k : ℕ, 0 < k → ∀ f : Col k, ∃ x : Tuple m, (∀ i, 1 < x i) ∧ mono f (FEP W x)

def regular (R : Fin m → Fin m → Prop) := ∀ k : ℕ, 0 < k → ∀ f : Col k,
  ∃ x : Tuple m, (∀ i, 1 < x i) ∧ ∃ c, (∀ i, f (x i)=c) ∧
    ∀ i j, R i j → f (x i ^ x j)=c
def claim_5 : Prop := ∀ m : ℕ, 0 < m → ∀ R : Fin m → Fin m → Prop,
  regular R ↔ ∀ i, ¬Relation.TransGen R i i
def claim_6 : Prop := ∃ k : ℕ, 0 < k ∧ ∃ f : Col k, ∀ x y a b : ℕ,
  0 < x → 0 < y → 0 < a → 0 < b →
  ¬(f x=f y ∧ f x=f (x+y) ∧ f x=f a ∧ f x=f b ∧ f x=f (a^b))

def rich (P : ℕ → Prop) := ∀ L : ℕ, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∀ i ≤ L, P (a+d*i)
def claim_7 : Prop := ∀ r k : ℕ, 0 < r → 0 < k →
  ∀ (F : Fin r → Col k) (c : Fin r → Fin k) (g : Col k),
    rich (fun x => ∀ j, F j x=c j) → ∃ u, rich (fun x => (∀ j, F j x=c j) ∧ g x=u)
def derived (f : Col k) (d x : ℕ) := f (2^(d*2^x))
def limitOf (f g : Col k) := ∃ d : ℕ → ℕ, (∀ i, 0 < d i) ∧ ∀ x : ℕ, 0 < x →
  ∀ᶠ i in atTop, derived f (d i) x=g x
def abundance (f : Col k) (r : ℕ) := ∃ (c : Fin r → Fin k) (F : Fin r → Col k),
  rich (fun x => ∀ j, F j x=c j) ∧ (∀ j, limitOf f (F j)) ∧ Function.Injective c
def claim_8 : Prop := ∀ k : ℕ, 0 < k → ∀ f : Col k, ¬trip f →
  ∀ r : ℕ, 0 < r → abundance f r

abbrev V (n : ℕ) := Fin n → ℕ
def claim_9 : Prop := ∀ n k : ℕ, 0 < n → 0 < k → ∀ (f : V n → Fin k) (L : ℕ),
  ∃ d : ℕ, 0 < d ∧ ∃ s : V n, ∃ c, (∀ i, 0 < s i) ∧ ∀ v : V n, (∀ i, v i ≤ L) →
    f (d • v+s)=c
def claim_10 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → ∃ N : ℕ, 0 < N ∧
  ∀ f : Col k, ∃ x : Tuple m, ∃ c, ∀ S : Finset (Fin m), S.Nonempty →
    let a := ∑ i ∈ S, x i
    0 < a ∧ a ≤ N ∧ f a=c

abbrev Block := Finset ℕ
def ordered (A : Fin m → Block) := (∀ i, (A i).Nonempty) ∧
  ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y
def claim_12 : Prop := ∀ k m : ℕ, 0 < k → 0 < m → ∃ N : ℕ, 0 < N ∧
  ∀ f : Block → Fin k, ∃ A : Fin m → Block, ordered A ∧ (∀ i, A i ⊆ Icc 1 N) ∧
    ∃ c, ∀ S : Finset (Fin m), S.Nonempty → f (S.biUnion A)=c

-- The iterated base-two logarithm bound is written as the equivalent
-- comparison with an exponential tower.
def tower : ℕ → ℕ → ℕ
  | 0,b => b
  | r+1,b => 2^tower r b
def claim_14 : Prop := ∀ r : ℕ, 0 < r → ∃ f : Col (r+3), ∀ a b : ℕ,
    1 < a → 1 < b → a ≤ tower r b → f b ≠ f (a^b)
def claim_15 : Prop := ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x^4+y^4 ≠ z^4

def lacunary (a : ℕ → ℝ) := StrictMono a ∧ (∀ n, 0 < a n) ∧
  ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in atTop, q*a n ≤ a (n+1)
def claim_16 : Prop := ∀ a : ℕ → ℝ, lacunary a →
  ∃ k : ℕ, 0 < k ∧ ∃ f : ℝ → Fin k, ∀ x n, f x ≠ f (x+a n)
def claim_17 : Prop := ∃ k : ℕ, 0 < k ∧ ∃ f : Col k, ∀ s t : ℕ, 0 < s → 0 < t →
  f (2^s) ≠ f ((2^s)^((2^t)^(2^t)))
def claim_18 : Prop := ∃ k : ℕ, 0 < k ∧ ∃ f : Col k, ∀ a b : ℕ, 1 < a → 1 < b →
  f a ≠ f (a^(b^(b^b)))

theorem prove_claim_15 : claim_15 := by
  intro x y z a b _ eq
  apply not_fermat_42 (c:=z^2) a b
  rwa [←pow_mul]

def fourthPower (n : ℕ) := ∃ a : ℕ, n=a^4
noncomputable def pairColour (x : ℕ) : Fin 8 :=
  ⟨x%4 + if fourthPower x then 4 else 0,by split <;> omega⟩

theorem project {a b} (h : pairColour a=pairColour b) :
    a%4=b%4 ∧ (fourthPower a ↔ fourthPower b) := by
  have q := congrArg Fin.val h
  change a%4+(if fourthPower a then 4 else 0)=b%4+(if fourthPower b then 4 else 0) at q
  by_cases u : fourthPower a <;> by_cases v : fourthPower b <;>
    simp [u,v] at q ⊢ <;> omega

theorem prove_claim_6 : claim_6 := by
  refine ⟨8,by decide,pairColour,?_⟩
  rintro x y a b hx hy _ _ ⟨p,q,_,s,t⟩
  have h := (project p).1
  have l := (project q).1
  have w := (project s).1
  have d : 4 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
  have g := (project t).2.mpr (show fourthPower (a^b) from
    ⟨a^(b/4),by rw [←pow_mul,Nat.div_mul_cancel d]⟩)
  obtain ⟨u,i⟩ := g
  obtain ⟨v,j⟩ := (project p).2.mp (show fourthPower x from ⟨u,i⟩)
  obtain ⟨r,e⟩ := (project q).2.mp (show fourthPower x from ⟨u,i⟩)
  have a0 : u ≠ 0 := by rintro rfl;simp at i;omega
  have b0 : v ≠ 0 := by rintro rfl;simp at j;omega
  have c0 : r ≠ 0 := by rintro rfl;simp at e;omega
  rw [i,j] at e
  exact prove_claim_15 u v r (by exact_mod_cast a0) (by exact_mod_cast b0)
    (by exact_mod_cast c0) (by exact_mod_cast e)

theorem prove_claim_9 : claim_9 := by
  intro n k _ _ f L
  let S : Finset (V n) := Fintype.piFinset fun _ => Iic L
  obtain ⟨d,p,b,c,t⟩ := Combinatorics.exists_mono_homothetic_copy S (fun x => f (x+1))
  refine ⟨d,p,b+1,c,fun i => by simp,fun v h => ?_⟩
  rw [←add_assoc]
  exact t v (by simp [S,Fintype.mem_piFinset,h])

theorem subseq {X : Type} [Countable X] (F : ℕ → X → Fin k) :
    ∃ (g : X → Fin k) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ x, ∀ᶠ i in atTop, F (φ i) x=g x := by
  obtain ⟨g,φ,h,v⟩ := SeqCompactSpace.tendsto_subseq F
  refine ⟨g,φ,h,fun x => ?_⟩
  have p := tendsto_pi_nhds.mp v x
  exact p.eventually (show ∀ᶠ a in 𝓝 (g x), a=g x by simp [nhds_discrete])

theorem recurColour {P : ℕ → Fin k → Prop} (existsP : ∀ n, ∃ c, P n c)
    (down : ∀ a b, a ≤ b → ∀ c, P b c → P a c) :
    ∃ c, ∀ n, P n c := by
  choose f h using existsP
  obtain ⟨c,w⟩ := Finite.exists_infinite_fiber f
  have inf : (f ⁻¹' ({c} : Set (Fin k))).Infinite := Set.infinite_coe_iff.mp w
  refine ⟨c,fun n => ?_⟩
  obtain ⟨i,eq,b⟩ := inf.exists_gt n
  change f i=c at eq
  exact down _ _ b.le _ (eq ▸ h i)

theorem extendRich {P : ℕ → Prop} (p : rich P) (f : Col k) :
    ∃ c, rich (fun x => P x ∧ f x=c) := by
  choose a d w b good using p
  obtain ⟨g,φ,v,e⟩ := subseq fun l i => f (a l+d l*i)
  apply recurColour
  · intro L
    obtain ⟨t,h,r,c,m⟩ := Combinatorics.exists_mono_homothetic_copy (range (L+1)) g
    have q : ∀ᶠ i in atTop, ∀ j ∈ range (L+1), f (a (φ i)+d (φ i)*(t*j+r))=g (t*j+r) :=
      (eventually_all_finset _).mpr fun _ _ => e _
    obtain ⟨i,s,u⟩ := (q.and (eventually_ge_atTop (t*L+r))).exists
    refine ⟨c,a (φ i)+d (φ i)*r,d (φ i)*t,by exact Nat.add_pos_left (w _) _,Nat.mul_pos (b _) h,?_⟩
    intro j l
    rw [show a (φ i)+d (φ i)*r+d (φ i)*t*j=a (φ i)+d (φ i)*(t*j+r) by ring]
    have z := mem_range.mpr (Nat.lt_succ_of_le l)
    exact ⟨good _ _ (((Nat.add_le_add_right (Nat.mul_le_mul_left t l) _).trans u).trans (v.id_le i)),
      (s j z).trans (by simpa using m j z)⟩
  rintro j l h c ⟨x,y,a,b,t⟩
  exact ⟨x,y,a,b,fun i k => t i (k.trans h)⟩

theorem prove_claim_7 : claim_7 := by
  intro r k _ _ F c g h
  exact extendRich h g

theorem expId (a b d x : ℕ) :
    (2:ℕ)^(b*2^(a+d*2^x))=(2^(b*2^a))^(2^(d*2^x)) := by
  rw [←pow_mul,pow_add,mul_assoc]

theorem noRepeat {f : Col k} (u : ¬ trip f) {g : Col k} (w : limitOf f g)
    {a d x : ℕ} (ha : 0 < a) (hd : 0 < d) (c : Fin k)
    (p : g a=c) (q : g (a+d*2^x)=c) : derived f d x ≠ c := by
  intro h
  obtain ⟨D,m,b⟩ := w
  obtain ⟨i,l,t⟩ := ((b a ha).and (b (a+d*2^x) (by omega))).exists
  apply u
  have x1 := (l.trans p)
  refine ⟨2^(D i*2^a),2^(d*2^x),one_lt_pow₀ (by decide) (by have := m i;positivity),
    one_lt_pow₀ (by decide) (by positivity),x1.trans h.symm,?_⟩
  rw [← expId]
  exact x1.trans (t.trans q).symm

theorem abundantAll {f : Col k} (u : ¬ trip f) (r : ℕ) : abundance f r := by
  induction r with
  | zero =>
    exact ⟨Fin.elim0,Fin.elim0,fun _ => ⟨1,1,one_pos,one_pos,fun _ _ i => i.elim0⟩,
      fun i => i.elim0,fun {i} => i.elim0⟩
  | succ r ih =>
    obtain ⟨c,F,h,t,z⟩ := ih
    have h0 := h
    choose a d p q w using h0
    obtain ⟨g,φ,v,e⟩ := subseq (fun n => derived f (d n))
    have distinct (j) (x) : g x ≠ c j := by
      obtain ⟨i,b,y⟩ := ((e x).and (eventually_ge_atTop (2^x))).exists
      exact fun r => noRepeat u (t j) (p (φ i)) (q (φ i)) (c j)
        (by simpa using w (φ i) 0 (by omega) j)
        (w (φ i) (2^x) (y.trans (v.id_le i)) j) (b.trans r)
    obtain ⟨k0,l⟩ := extendRich h g
    obtain ⟨b,d0,_,_,m⟩ := l 0
    have dif (j) : k0 ≠ c j := by rw [← (m 0 le_rfl).2];apply distinct
    refine ⟨Fin.cons k0 c,Fin.cons g F,?_,?_,?_⟩
    · intro L
      obtain ⟨b,d0,bp,dp,rw'⟩ := l L
      refine ⟨b,d0,bp,dp,fun i j => ?_⟩
      exact Fin.cases (rw' i j).2 (fun s => (rw' i j).1 s)
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨d ∘ φ,fun _ => q _,fun x _ => e x⟩
      | succ i => exact t i
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun h => False.elim (dif _ h)
    · exact fun h => False.elim (dif _ h.symm)
    · exact fun h => congrArg Fin.succ (z h)

theorem prove_claim_8 : claim_8 := by
  intro k _ f u r _
  exact abundantAll u r

theorem prove_claim_1 : claim_1 := by
  intro k h f
  by_contra u
  obtain ⟨c,_,_,_,e⟩ := prove_claim_8 k h f u (k+1) (by omega)
  have q := Fintype.card_le_of_injective c e
  simp at q

theorem rise (r b : ℕ) : tower r b < tower (r+1) b :=
  Nat.lt_two_pow_self
theorem grow (r b : ℕ) : b+r ≤ tower r b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans_lt (rise r b)
theorem stable (r : ℕ) {a b} (h : a ≤ b) : tower r a ≤ tower r b := by
  induction r with
  | zero => exact h
  | succ i ih =>
    rw [tower,tower]
    exact Nat.pow_le_pow_right (by decide) ih

noncomputable def height (x : ℕ) := sInf {r : ℕ | x ≤ tower r 1}
theorem toTower (x : ℕ) : x ≤ tower (height x) 1 :=
  Nat.sInf_mem (s:={r : ℕ | x ≤ tower r 1}) ⟨x,show x ≤ tower x 1 from
    le_trans (by omega) (grow _ _)⟩
theorem fromTower {x r : ℕ} (h : x ≤ tower r 1) : height x ≤ r :=
  Nat.sInf_le (s:={r : ℕ | x ≤ tower r 1}) h

theorem layerGrows {a b : ℕ} (u : 1 < a) (b0 : b ≠ 0) : height b < height (a^b) := by
  have h := toTower (a^b)
  have y : 2^b ≤ a^b := Nat.pow_le_pow_left u _
  have t : 1 < 2^b := one_lt_pow₀ (by decide) b0
  generalize hx : height (a^b)=j at h ⊢
  cases j with
  | zero => simp only [tower] at h;omega
  | succ j =>
    suffices b ≤ tower j 1 from Nat.lt_succ_of_le (fromTower this)
    rw [tower] at h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (y.trans h)

theorem addTower (r s b : ℕ) : tower r (tower s b)=tower (s+r) b := by
  induction r with
  | zero => rfl
  | succ r ih => rw [tower,ih,Nat.add_succ,tower]

theorem towerSquare (j : ℕ) : tower j 1 * tower j 1 ≤ tower (j+1) 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    change 2^tower j 1 * 2^tower j 1 ≤ 2^(2^tower j 1)
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rcases j with _|j
    · decide
    have h : 2 ≤ tower (j+1) 1 := (show 2 ≤ 1+(j+1) by omega).trans (grow _ _)
    change tower (j+1) 1 * tower (j+1) 1 ≤ 2^tower (j+1) 1 at ih
    nlinarith

theorem layerBound {a b r : ℕ} (ar : a ≤ tower r b) (rp : 0 < r) :
    height (a^b) ≤ height b+r+1 := by
  obtain _|r := r
  · omega
  have t := toTower b
  have z := ar.trans (stable _ t)
  rw [addTower,Nat.add_succ,tower] at z
  apply fromTower
  rw [tower]
  apply (Nat.pow_le_pow_left z b).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_succ]
  have v : b ≤ tower (height b+r) 1 := by
    rw [←addTower]
    exact t.trans (le_trans (by omega) (grow r _))
  exact (Nat.mul_le_mul_left _ v).trans (towerSquare _)

theorem prove_claim_14 : claim_14 := by
  intro r p
  let c (x : ℕ) : Fin (r+3) := ⟨height x%(r+2),lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩
  refine ⟨c,?_⟩
  intro a b ha hb q e
  have lt := layerGrows (b:=b) ha (by omega)
  have le := layerBound q p
  have d : Nat.ModEq (r+2) (height b) (height (a^b)) := congrArg Fin.val e
  have z := (Nat.modEq_iff_dvd' lt.le).mp d
  have u := Nat.le_of_dvd (by omega : 0 < height (a^b)-height b) z
  omega

abbrev Word := FreeMonoid ℕ
def letters (w : Word) : Block := w.toList.toFinset
def good (w : Word) (d : ℕ) :=
  (letters w).Nonempty ∧ (∀ x ∈ w.toList, d < x) ∧ w.toList.Pairwise (· < ·)

theorem building {a : Stream' Word} {w} (h : Hindman.FP a w) :
    ∀ d, (∀ i, a.get i=FreeMonoid.of (i+d+1)) → good w d := by
  induction h with
  | head a =>
    intro d e
    rw [show a.head=a.get 0 from rfl,e]
    simp [good,letters]
  | of_tail a b _ ih =>
    intro d e
    obtain ⟨p,t,s⟩ := ih (d+1) (by intro i;rw [Stream'.get_tail,e];congr 1;omega)
    exact ⟨p,fun x g => lt_trans (by omega) (t x g),s⟩
  | cons a b _ ih =>
    intro d e
    obtain ⟨_,t,s⟩ := ih (d+1) (by intro i;rw [Stream'.get_tail,e];congr 1;omega)
    rw [show a.head=a.get 0 from rfl,e]
    unfold good letters
    simp only [Nat.zero_add,FreeMonoid.toList_mul,FreeMonoid.toList_of,List.singleton_append]
    refine ⟨⟨d+1,by simp⟩,?_,List.pairwise_cons.mpr ⟨t,s⟩⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · omega
    exact lt_trans (by omega : d < d+1) (t i hi)

theorem wordsMono (f : Block → Fin k) : ∃ (c : Fin k) (b : Stream' Word),
    ∀ w, Hindman.FP b w → good w 0 ∧ f (letters w)=c := by
  let a : Stream' Word := fun i => FreeMonoid.of (i+1)
  let S := fun c => {w | good w 0 ∧ f (letters w)=c}
  have cov : ∀ w, Hindman.FP a w → w ∈ ⋃₀ Set.range S := by
    intro w h
    exact Set.mem_sUnion.mpr ⟨_,⟨f (letters w),rfl⟩,building h 0 (by intro;rfl),rfl⟩
  obtain ⟨_,⟨c,rfl⟩,b,u⟩ := Hindman.FP_partition_regular a _ (Set.finite_range S) cov
  exact ⟨c,b,u⟩

theorem selected {b : Stream' Word} (S : Finset (Fin m)) (p : S.Nonempty) :
    ∀ x, (∀ i ∈ S, x ≤ i.val) →
      ∃ w, Hindman.FP (b.drop x) w ∧ letters w=S.biUnion (fun i => letters (b.get i.val)) := by
  induction S using Finset.eraseInduction with
  | H S ih =>
    obtain ⟨i,w,l⟩ := exists_min_image S Fin.val p
    intro x g
    have e : b.drop i.val=(b.drop x).drop (i.val-x) := by
      rw [Stream'.drop_drop,Nat.add_sub_of_le (g i w)]
    have sub : ∀ y, Hindman.FP (b.drop i.val) y → Hindman.FP (b.drop x) y := by
      rw [e]
      exact fun _ h => Hindman.FP_drop_subset_FP _ _ h
    rw [←insert_erase w,biUnion_insert]
    rcases (S.erase i).eq_empty_or_nonempty with t|t
    · refine ⟨(b.drop i.val).head,sub _ (.head _),?_⟩
      simp [t]
    have h (j) (m : j ∈ S.erase i) : i.val+1 ≤ j.val :=
      lt_of_le_of_ne (l j (mem_erase.mp m).2) (fun eq => (mem_erase.mp m).1 (Fin.ext eq.symm))
    obtain ⟨r,q,d⟩ := ih i w t _ h
    have u : b.drop (i.val+1)=(b.drop i.val).tail := by
      rw [Stream'.tail_drop,Stream'.drop_succ]
    rw [u] at q
    refine ⟨_,sub _ (.cons _ _ q),?_⟩
    rw [Stream'.head_drop,←d]
    simp [letters]

theorem unlimited (f : Block → Fin k) (m : ℕ) :
    ∃ A : Fin m → Block, ordered A ∧ (∀ i, ∀ x ∈ A i, 0 < x) ∧
      ∃ c, ∀ S : Finset (Fin m), S.Nonempty → f (S.biUnion A)=c := by
  obtain ⟨c,b,v⟩ := wordsMono f
  let A := fun i : Fin m => letters (b.get i.val)
  have g (i : Fin m) := (v _ (Hindman.FP.singleton b i.val)).1
  refine ⟨A,⟨fun i => (g i).1,?_⟩,fun i x h => (g i).2.1 x (List.mem_toFinset.mp h),c,?_⟩
  · intro i j h x p y q
    have bnd := (v _ (Hindman.FP.mul_two b i.val j.val h)).1.2.2
    rw [FreeMonoid.toList_mul] at bnd
    exact (List.pairwise_append.mp bnd).2.2 x (List.mem_toFinset.mp p) y (List.mem_toFinset.mp q)
  intro S d
  obtain ⟨w,u,e⟩ := selected (b:=b) S d 0 (fun _ _ => Nat.zero_le _)
  simpa only [e,A] using (v w ((Hindman.FP_drop_subset_FP b 0) u)).2

theorem prove_claim_12 : claim_12 := by
  intro k m _ _
  by_contra! no
  choose F h using fun i : ℕ => no (i+1) (Nat.succ_pos _)
  obtain ⟨f,φ,s,g⟩ := subseq F
  obtain ⟨A,a,p,c,v⟩ := unlimited f m
  obtain ⟨r,b⟩ := (univ.biUnion A).finite_toSet.bddAbove
  have e : ∀ᶠ i in atTop, ∀ S : Finset (Fin m), F (φ i) (S.biUnion A)=f (S.biUnion A) :=
    eventually_all.mpr fun _ => g _
  obtain ⟨i,z,u⟩ := (e.and (eventually_ge_atTop r)).exists
  have l (j) : A j ⊆ Icc 1 (φ i+1) := by
    intro x hx
    have t : x ≤ r := b (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)
    exact mem_Icc.mpr ⟨p j x hx,t.trans ((u.trans (s.id_le i)).trans (Nat.le_succ _))⟩
  obtain ⟨S,d,w⟩ := h (φ i) A a l c
  exact w ((z S).trans (v S d))

theorem prove_claim_10 : claim_10 := by
  intro k m p q
  obtain ⟨N,h,u⟩ := prove_claim_12 k m p q
  refine ⟨N,h,fun f => ?_⟩
  obtain ⟨A,v,b,c,e⟩ := u (fun s => f s.card)
  refine ⟨fun i => (A i).card,c,fun S d => ?_⟩
  have dis : Set.PairwiseDisjoint (S : Set (Fin m)) A := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne ne with g|g
    · exact lt_irrefl _ (v.2 i j g x hx x hy)
    exact lt_irrefl _ (v.2 j i g x hy x hx)
  have sub := card_le_card (biUnion_subset.mpr (fun i (_ : i ∈ S) => b i))
  obtain ⟨i,m⟩ := d
  obtain ⟨x,r⟩ := v.1 i
  dsimp only
  rw [←card_biUnion dis]
  exact ⟨card_pos.mpr ⟨x,mem_biUnion.mpr ⟨i,m,r⟩⟩,by simpa [Nat.card_Icc] using sub,
    e S ⟨i,m⟩⟩

-- Intervals whose products with the frequency stay between consecutive
-- integer translates of 1/4 and 3/4.
noncomputable def leftEnd (c x : ℝ) : ℝ := ((⌈c*x-1/4⌉:ℤ)+1/4)/c
noncomputable def width (b : ℝ) : ℝ := 1/(2*b)

theorem insideNext {b c : ℝ} (p : 0 < b) (h : 4*b ≤ c) (x : ℝ) :
    x ≤ leftEnd c x ∧ leftEnd c x+width c ≤ x+width b := by
  have t : 0 < c := by linarith
  have u := Int.le_ceil (c*x-1/4)
  have w := Int.ceil_lt_add_one (c*x-1/4)
  constructor
  · exact (le_div_iff₀ t).mpr (by linarith)
  have g : 2 ≤ width b*c := by
    unfold width
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ t
  rw [add_mul,add_mul,leftEnd,div_mul_cancel₀ _ t.ne']
  have e : width c*c=1/2 := by unfold width;field_simp
  linarith

noncomputable def start (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => leftEnd (b 0) 0
  | i+1 => leftEnd (b (i+1)) (start b i)

theorem scaled (b : ℕ → ℝ) (p : ∀ n, 0 < b n) (h : ∀ n, 4*b n ≤ b (n+1)) :
    ∃ α : ℝ, ∀ n, ∃ j : ℤ, (j:ℝ)+1/4 ≤ b n * α ∧ b n * α ≤ (j:ℝ)+3/4 := by
  let U (i) := start b i+width (b i)
  have l : Monotone (start b) := monotone_nat_of_le_succ fun i =>
    (insideNext (p i) (h i) (start b i)).1
  have u : Antitone U := antitone_nat_of_succ_le fun i =>
    (insideNext (p i) (h i) (start b i)).2
  have sep (m n) : start b m ≤ U n := by
    have e (i) : start b i ≤ U i := le_add_of_nonneg_right
      (by have := p i;unfold width;positivity)
    rcases le_total m n with v|v
    · exact (l v).trans (e n)
    exact (e m).trans (u v)
  let α := sSup (Set.range (start b))
  have bd (n) : ∀ t ∈ Set.range (start b), t ≤ U n := by
    rintro _ ⟨m,rfl⟩;exact sep m n
  refine ⟨α,fun n => ?_⟩
  have d : start b n ≤ α := le_csSup ⟨_,bd n⟩ ⟨_,rfl⟩
  have g : α ≤ U n := csSup_le (Set.range_nonempty _) (bd n)
  have e : ∃ x, start b n=leftEnd (b n) x := by
    cases n with
    | zero => exact ⟨0,rfl⟩
    | succ i => exact ⟨start b i,rfl⟩
  obtain ⟨x,y⟩ := e
  refine ⟨⌈b n*x-1/4⌉,?_⟩
  have a := p n
  have s : b n*start b n = (⌈b n*x-1/4⌉:ℤ)+1/4 := by rw [y,leftEnd];field_simp
  have t : b n*width (b n)=1/2 := by unfold width;field_simp
  unfold U at g
  constructor
  · rw [←s];exact mul_le_mul_of_nonneg_left d a.le
  linarith [mul_le_mul_of_nonneg_left g a.le]

noncomputable def quarter (α x : ℝ) : Fin 4 := ⟨(⌊4*(x*α)⌋%4).toNat,by omega⟩
theorem safeColour {b α : ℝ} {j : ℤ} (u : (j:ℝ)+1/4 ≤ b*α) (v : b*α ≤ (j:ℝ)+3/4)
    (x : ℝ) : quarter α x ≠ quarter α (x+b) := by
  intro e
  have w := congrArg Fin.val e
  let m := ⌊4*(x*α)⌋
  let n := ⌊4*((x+b)*α)⌋
  change (m%4).toNat=(n%4).toNat at w
  have a := Int.floor_le (4*(x*α))
  have b0 := Int.lt_floor_add_one (4*(x*α))
  have c := Int.floor_le (4*((x+b)*α))
  have d := Int.lt_floor_add_one (4*((x+b)*α))
  have g : 4*j < n-m := by
    have l : (4:ℝ)*j < (n:ℝ)-m := by unfold n m;linarith
    exact_mod_cast l
  have r : n-m < 4*j+4 := by
    have l : (n:ℝ)-m < (4:ℝ)*j+4 := by unfold n m;linarith
    exact_mod_cast l
  omega

theorem spread {a : ℕ → ℝ} (u : lacunary a) :
    ∃ l : ℕ, 0 < l ∧ ∀ i, 4*a i ≤ a (i+l) := by
  obtain ⟨s,p,q,v,t⟩ := u
  obtain ⟨r,h⟩ := pow_unbounded_of_one_lt (4:ℝ) v
  obtain ⟨N,b⟩ := eventually_atTop.mp t
  have z : 0 < q := by linarith
  refine ⟨N+r+1,by omega,fun i => ?_⟩
  have k (j : ℕ) : q^j * a (i+N) ≤ a (i+N+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih z.le).trans (b _ (by omega))
  exact (mul_le_mul h.le (s.monotone (by omega : i ≤ i+N)) (p i).le (pow_nonneg z.le r)).trans
    ((k r).trans (s.monotone (by omega)))

theorem prove_claim_16 : claim_16 := by
  intro a u
  obtain ⟨l,p,h⟩ := spread u
  let b (i : Fin l) (j : ℕ) := a (i.val+l*j)
  have d (i : Fin l) (j) : 4*b i j ≤ b i (j+1) := by
    unfold b
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact h _
  choose α e using fun i => scaled (b i) (fun _ => u.2.1 _) (d i)
  let E := Fintype.equivFin (Fin l → Fin 4)
  refine ⟨_,Fintype.card_pos,fun x => E (fun i => quarter (α i) x),?_⟩
  intro x n eq
  let i : Fin l := ⟨n%l,Nat.mod_lt n p⟩
  obtain ⟨j,r,t⟩ := e i (n/l)
  have f := safeColour r t x
  have val : b i (n/l)=a n := by unfold b i;dsimp;rw [Nat.mod_add_div]
  rw [val] at f
  exact f (congrFun (E.injective eq) i)

theorem logShift {a Q : ℕ} (ha : 1 < a) (q : 0 < Q) :
    Real.log (Real.log ((a^Q : ℕ):ℝ))=Real.log (Real.log a)+Real.log Q := by
  have h := Real.log_pos (show (1:ℝ)<a by exact_mod_cast ha)
  rw [Nat.cast_pow,Real.log_pow,mul_comm,Real.log_mul h.ne' (by positivity)]

theorem doubleLog (x d : ℕ → ℕ) (l : ∀ i, 1 < x i) (h : Monotone x)
    (p : ∀ i, 0 < d i) (g : ∀ i, 2*d i ≤ d (i+1)) :
    ∃ k : ℕ, 0 < k ∧ ∃ f : Col k, ∀ a i, 1 < a → f a ≠ f (a^(x i ^ d i)) := by
  let b (i) := (d i:ℝ)*Real.log (x i)
  have w i := Real.log_pos (show (1:ℝ)<x i by exact_mod_cast l i)
  have t (i) : 0 < b i := mul_pos (by exact_mod_cast p i) (w _)
  have u (i) : 2*b i ≤ b (i+1) := by
    unfold b
    rw [←mul_assoc]
    refine mul_le_mul (by exact_mod_cast g i) (Real.log_le_log ?_ ?_) (w _).le (by positivity)
    · exact_mod_cast (show 0 < x i from zero_lt_one.trans (l i))
    exact_mod_cast h (Nat.le_succ i)
  have a : lacunary b := ⟨strictMono_nat_of_lt_succ (fun i => by linarith [u i,t i]),
    t,2,by norm_num,Eventually.of_forall u⟩
  obtain ⟨k,q,f,r⟩ := prove_claim_16 b a
  refine ⟨k,q,fun j => f (Real.log (Real.log j)),?_⟩
  intro a i e
  have x0 := zero_lt_one.trans (l i)
  dsimp only
  rw [logShift e (pow_pos x0 _),Nat.cast_pow,Real.log_pow]
  exact r _ i

theorem prove_claim_17 : claim_17 := by
  let x (i : ℕ) : ℕ := 2^(i+1)
  have p i : 1 < x i := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
  obtain ⟨k,q,f,h⟩ := doubleLog x x p
    (fun i j m => Nat.pow_le_pow_right (by decide) (by omega : i+1 ≤ j+1))
    (fun i => zero_lt_one.trans (p i)) (fun i => by unfold x;exact (pow_succ' (2:ℕ) (i+1)).ge)
  refine ⟨k,q,f,?_⟩
  rintro s (_|t) a b
  · omega
  exact h _ t (one_lt_pow₀ (by decide) a.ne')

theorem prove_claim_18 : claim_18 := by
  let x (i : ℕ) := i+2
  have l (i) : 1 < x i := by unfold x;omega
  have g (i) : 2*x i ^ x i ≤ x (i+1)^x (i+1) := by
    have e : x (i+1)=x i+1 := rfl
    rw [e,pow_succ' (x i+1) (x i)]
    exact Nat.mul_le_mul (show 2 ≤ x i+1 by have := l i;omega) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  obtain ⟨k,q,f,h⟩ := doubleLog x (fun i => x i^x i) l (fun i j m => Nat.add_le_add_right m _)
    (fun i => pow_pos (zero_lt_one.trans (l i)) _) g
  refine ⟨k,q,f,?_⟩
  intro a b d e
  obtain ⟨i,w⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
  rw [w,add_comm 2 i]
  exact h a i d

abbrev Row (n k : ℕ) := V n → ℕ → Fin k
abbrev Grid (n : ℕ) := ℕ × V n
abbrev Arr (J : Type) (n k : ℕ) := J → ℕ → Row n k
def box (n M : ℕ) : Finset (V n) := Fintype.piFinset fun _ => Iic M
def pt (G : Grid n) (v : V n) := G.2+G.1 • v
def aligns (f g : Row n k) (M : ℕ) (G : Grid n) :=
  ∀ v ∈ box n M, ∀ x ∈ box n M, ∀ y ≤ M, f (pt G v+x) y=g x y
def derivative (f g : Row n k) := ∀ M : ℕ, 0 < M →
  ∃ G : Grid n, M < G.1 ∧ aligns f g M G

def chain (F : ℕ → Row n k) (l : ℕ) := ∀ i < l, derivative (F i) (F (i+1))
def fits (F : ℕ → Row n k) (l M : ℕ) (G : Grid n) : Prop :=
  (∀ i, 1 ≤ i → i ≤ l → ∀ v ∈ box n M, ∀ w ∈ box n M,
    ∀ x ∈ box n M, ∀ y ≤ M, F i (pt G v+x) y=F i (pt G w+x) y) ∧
  (∀ i, 1 ≤ i → i < l → aligns (F i) (F (i+1)) M G)

variable {J : Type}
def profile (F : Arr J n k) (l : ℕ) (D : ℕ → Grid n) :=
  (∀ j, chain (F j) l) ∧
  ∀ M, 0 < M → M < (D M).1 ∧ ∀ j, fits (F j) l M (D M)

def claim_11 : Prop := ∀ n m l r k : ℕ, 0 < n → 0 < m → 0 < l → 0 < r → 0 < k →
  (∀ f : Row n k, ∃ F : Arr Unit n k, F () 0=f ∧ ∃ D, profile F l D) ∧
  (∀ A : Arr (Fin r) n k, (∃ D, profile A l D) → ∀ h : Fin m → Row n k,
    ∃ F : Arr (Fin m) n k, (∀ j, F j 0=h j) ∧
      ∃ D, profile A l D ∧ profile F l D) ∧
  (∀ (A : Arr (Fin r) n k) (D : ℕ → Grid n), profile A l D →
    ∀ σ : ℕ → ℕ, StrictMono σ → profile A l (D ∘ σ))

def subgrid (i j : ℕ) (G H : Grid n) := i ≤ j ∧
  ∀ v ∈ box n i, ∃ w ∈ box n j, pt G v=pt H w
abbrev Req (n : ℕ) := ℕ → Grid n → Prop
def stableReq (P : Req n) : Prop :=
  ∀ i j G H, subgrid i j G H → P j H → P i G
def feasible (P : Req n) := ∀ M : ℕ, 0 < M → ∃ G : Grid n, M < G.1 ∧ P M G
theorem boxIff {i} {x : V n} : x ∈ box n i ↔ ∀ j, x j ≤ i := by simp [box,Fintype.mem_piFinset]
theorem boxSub {i j} (e : i ≤ j) : box n i ⊆ box n j := fun _ t =>
  boxIff.mpr fun k => (boxIff.mp t k).trans e

theorem stableAligned (f g : Row n k) : stableReq (aligns f g) := by
  rintro i j G H ⟨e,v⟩ h x m t u y z
  obtain ⟨w,o,r⟩ := v x m
  rw [r]
  exact h w o t (boxSub e u) y (z.trans e)

theorem stableFits (A : Arr J n k) (l) : stableReq (fun M G => ∀ j, fits (A j) l M G) := by
  rintro i j G H q h b
  refine ⟨?_,fun r g t => stableAligned _ _ i j G H q ((h b).2 r g t)⟩
  intro r u t v p w m x a y z
  obtain ⟨v',o,e⟩ := q.2 v p
  obtain ⟨w',o',e'⟩ := q.2 w m
  rw [e,e']
  exact (h b).1 r u t v' o w' o' x (boxSub q.1 a) y (z.trans q.1)

variable {P : Req n}
theorem refineGrid [Finite J] (p : stableReq P) (u : feasible P)
    (f : J → Row n k) (M : ℕ) :
    ∃ (G : Grid n) (b : J → Row n k), M < G.1 ∧ P M G ∧ ∀ j, aligns (f j) (b j) M G := by
  choose D pos old using fun i => u (i+1) (Nat.succ_pos i)
  let T (i : ℕ) (a : V n × J × V n × ℕ) := f a.2.1 (pt (D i) a.1+a.2.2.1) a.2.2.2
  obtain ⟨g,φ,r,l⟩ := subseq T
  let pal (z : V n) := fun j (x : ↥(box n M)) (y : Fin (M+1)) => g (z,j,x.val,y.val)
  obtain ⟨d,h,b,c,t⟩ := Combinatorics.exists_mono_homothetic_copy (box n M) pal
  let step := fun v => d • v+b
  have e : ∀ᶠ i in atTop, ∀ v ∈ box n M, step v ∈ box n (φ i+1) ∧
      ∀ j, ∀ x ∈ box n M, ∀ y ∈ Iic M, T (φ i) (step v,j,x,y)=g (step v,j,x,y) := by
    apply (eventually_all_finset _).mpr
    intro v _
    apply Eventually.and
    · simp only [boxIff]
      refine eventually_all.mpr fun j => ?_
      filter_upwards [eventually_ge_atTop (step v j)] with i q
      exact q.trans ((r.id_le i).trans (Nat.le_succ _))
    exact eventually_all.mpr fun j => (eventually_all_finset _).mpr fun x _ =>
      (eventually_all_finset _).mpr fun y _ => l _
  obtain ⟨i,m,q⟩ := (e.and (eventually_ge_atTop M)).exists
  let H := D (φ i)
  let G : Grid n := (H.1*d,pt H b)
  have a : M ≤ φ i+1 := (q.trans (r.id_le i)).trans (Nat.le_succ _)
  have z (v : V n) : pt G v=pt H (step v) := by
    simp only [G,pt,step,smul_add,mul_smul]
    ac_rfl
  refine ⟨G,fun j x y => g (b,j,x,y),?_,p _ _ G H ⟨a,?_⟩ (old _),?_⟩
  · exact (a.trans_lt (pos _)).trans_le (Nat.le_mul_of_pos_right _ h)
  · intro v w
    exact ⟨step v,(m v w).1,z v⟩
  intro j v w x o y l
  rw [z]
  refine ((m v w).2 j x o y (mem_Iic.mpr l)).trans ?_
  have k : pal (step v)=pal b := by
    rw [show pal (step v)=c from t v w,← t 0 (boxIff.mpr fun _ => Nat.zero_le _)]
    apply congrArg pal
    ext i
    simp
  exact congrFun (congrFun (congrFun k j) ⟨x,o⟩) ⟨y,Nat.lt_succ_of_le l⟩

theorem extendArray [Finite J] (p : stableReq P) (u : feasible P)
    (f : J → Row n k) :
    ∃ b : J → Row n k, feasible (fun M G => P M G ∧ ∀ j, aligns (f j) (b j) M G) := by
  choose D B w g t using refineGrid p u f
  obtain ⟨b,φ,r,h⟩ := subseq fun i (a : J × V n × ℕ) => B i a.1 a.2.1 a.2.2
  refine ⟨fun j x y => b (j,x,y),fun M _ => ?_⟩
  have e : ∀ᶠ i in atTop, ∀ j, ∀ x ∈ box n M, ∀ y ∈ Iic M, B (φ i) j x y=b (j,x,y) :=
    eventually_all.mpr fun j => (eventually_all_finset _).mpr fun x _ =>
      (eventually_all_finset _).mpr fun y _ => h (j,x,y)
  obtain ⟨i,m,z⟩ := (e.and (eventually_ge_atTop M)).exists
  have a := z.trans (r.id_le i)
  have sub : subgrid M (φ i) (D (φ i)) (D (φ i)) := ⟨a,fun v u => ⟨v,boxSub a u,rfl⟩⟩
  refine ⟨D (φ i),a.trans_lt (w _),p _ _ _ _ sub (g _),?_⟩
  intro j v q x d y b
  exact (stableAligned _ _ _ _ _ _ sub (t _ j) v q x d y b).trans (m j x d y (mem_Iic.mpr b))

theorem liftLevels [Finite J] (l : ℕ) (p : stableReq P) (u : feasible P)
    (f : J → Row n k) :
    ∃ A : Arr J n k, (∀ j, A j 0=f j) ∧
    feasible (fun M G => P M G ∧ ∀ j, ∀ i < l, aligns (A j i) (A j (i+1)) M G) := by
  induction l generalizing P f with
  | zero =>
    refine ⟨fun j _ => f j,fun _ => rfl,?_⟩
    intro M h
    obtain ⟨G,a,b⟩ := u M h
    exact ⟨G,a,b,by simp⟩
  | succ l ih =>
    obtain ⟨b,v⟩ := extendArray p u f
    have t : stableReq (fun M G => P M G ∧ ∀ j, aligns (f j) (b j) M G) :=
      fun i j G H q a => ⟨p _ _ _ _ q a.1,fun r => stableAligned _ _ i j G H q (a.2 r)⟩
    obtain ⟨A,w,z⟩ := ih t v b
    refine ⟨fun j i => Nat.casesOn i (f j) (A j),fun _ => rfl,fun M d => ?_⟩
    obtain ⟨G,a,⟨g,h⟩,r⟩ := z M d
    refine ⟨G,a,g,fun j i e => ?_⟩
    cases i with
    | zero =>
      change aligns (f j) (A j 0) M G
      rw [w]
      exact h j
    | succ i => exact r j i (Nat.lt_of_succ_lt_succ e)

theorem attach [Finite J] (l : ℕ) (p : stableReq P) (u : feasible P)
    (f : J → Row n k) :
    ∃ F : Arr J n k, (∀ j, F j 0=f j) ∧
      ∃ D, profile F l D ∧ ∀ M, 0 < M → P M (D M) := by
  obtain ⟨A,w,z⟩ := liftLevels (l+1) p u f
  unfold feasible at z
  choose! D g a r using z
  refine ⟨A,w,D,⟨?_,?_⟩,a⟩
  · intro j i h M t
    exact ⟨D M,g M t,r M t j i (by omega)⟩
  intro M t
  refine ⟨g M t,fun j => ⟨?_,fun i _ b => r M t j i (by omega)⟩⟩
  intro i _ b v q x o y e m h
  have s := r M t j i (by omega)
  exact (s v q y e m h).trans (s x o y e m h).symm

theorem prove_claim_11 : claim_11 := by
  intro n m l r k _ _ _ _ _
  refine ⟨?_,?_,?_⟩
  · intro f
    have s : stableReq (n:=n) (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
    have u : feasible (n:=n) (fun _ _ => True) := fun M _ => ⟨(M+1,0),Nat.lt_succ_self _,trivial⟩
    obtain ⟨F,h,D,p,_⟩ := attach l s u (fun _ : Unit => f)
    exact ⟨F,h (),D,p⟩
  · rintro A ⟨G,t⟩ f
    obtain ⟨F,h,D,p,w⟩ := attach l (stableFits A l) (fun M a => ⟨G M,t.2 M a⟩) f
    exact ⟨F,h,D,⟨t.1,fun M a => ⟨(p.2 M a).1,w M a⟩⟩,p⟩
  intro A D t σ h
  refine ⟨t.1,fun M p => ?_⟩
  have a : M ≤ σ M := h.id_le _
  obtain ⟨w,q⟩ := t.2 (σ M) (p.trans_le a)
  exact ⟨a.trans_lt w,stableFits A l _ _ _ _
    ⟨a,fun x u => ⟨x,boxSub a u,rfl⟩⟩ q⟩

-- Limits are pointwise eventual agreement on every finite window.
-- Keep the printed last summand s_(i,a)(M_r) as a free parameter
-- at levels i below r. All earlier summands use their own indices.
abbrev Index := ℕ → ℕ
abbrev Data (r : ℕ) := ℕ → ℕ → Grid (r+1)
abbrev Sub (r : ℕ) := Finset (Fin (r+1))
def cut (i : ℕ) (S : Sub r) := S.Nonempty ∧ ∀ j ∈ S, j.val ≤ i
def sample (f : Col k) (D : Data r) (S : Sub r) (i : ℕ) (M : Index) : Row (r+1) k :=
  fun x y => f (2^((∑ a ∈ S, (D a.val (M a.val)).1 *
    2^((∑ j ∈ Ioc a.val i, (D j (M (if j=i then r else j))).2 a)+x a))+y))

def successive (C : ℕ → Set ℕ) (F : Index → Row n k) :
    ℕ → Index → Row n k → Prop
  | 0,M,g => F M=g
  | t+1,M,g => ∃ H : ℕ → Row n k,
      (∀ j : ℕ, 0 < j → successive C F t (Function.update M t j) (H j)) ∧
      ∀ x y, ∀ᶠ j : ℕ in atTop, j ∈ C t → H j x y=g x y

def claim_13 : Prop := ∀ k : ℕ, 0 < k → ∀ f : Col k, ∀ l r : ℕ, r ≤ l →
  ∃ (F : Arr (Sub r) (r+1) k) (D : Data r) (C : ℕ → Set ℕ),
    (∀ j : ℕ, 0 < j → (D 0 j).1=1) ∧
    (∀ i ≤ r, (C i).Infinite ∧ 0 ∉ C i) ∧
    (∀ S : Sub r, S.Nonempty → chain (F S) l) ∧
    ∀ i ≤ r,
      (∀ M : ℕ, 0 < M → M < (D (i+1) M).1 ∧
        ∀ S : Sub r, cut i S → (∀ j ∈ S, 0 < j.val) →
          fits (F S) l M (D (i+1) M)) ∧
      ∀ S : Sub r, cut i S → ∀ M : Index, (∀ j, 0 < M j) →
        (∀ t ≤ i, ∃ g, successive C (sample f D S i) (t+1) M g) ∧
        successive C (sample f D S i) (i+1) M (F S (i-S.sup Fin.val))

-- Construct the patterns by successively extending an array. Each
-- bound on the use of a coordinate depends only on later coordinates.
abbrev Idx (n : ℕ) := Finset (Fin n)
abbrev Powers (n : ℕ) := Fin n → V n
def later (a : V n) (j : Fin n) : V n := fun i => if j < i then a i else 0
def usable (U : V n → ℕ) (a : V n) (S : Idx n) (p : Powers n) :=
  ∀ i j, p i j ≤ U (later a j) ∧ (p i j ≠ 0 → i < j ∧ j ∉ S)
def total (a : V n) (S : Idx n) (p : Powers n) (x : V n) :=
  ∑ i ∈ S, a i*2^((∑ j, p i j*a j)+x i)
def plan (g : ℕ → Fin k) (I : Idx n) :=
  ∃ F : Idx n → Row n k, ∀ (U : V n → ℕ) (M : ℕ), ∃ a : V n,
    (∀ i ∈ I, 0 < a i) ∧ (∀ i ∉ I, a i=0) ∧
    ∀ S ⊆ I, ∀ p, usable U a S p → ∀ x ∈ box n M, ∀ y ≤ M,
      g (y+total a S p x)=F S x y

variable {I S : Idx n} {p : Powers n} {a : V n} {U : V n → ℕ} {j : Fin n}
def adjoin (j : Fin n) (G : Grid n) (a : V n) : V n :=
  fun i => if i=j then G.1 else a i*2^G.2 i
def adapt (j : Fin n) (G : Grid n) (p : Powers n) : Powers n :=
  fun i t => if t < j then p i t*2^G.2 t else 0
def allowance (j : Fin n) (G : Grid n) (U : V n → ℕ) (a : V n) :=
  U (adjoin j G a)*2^(univ.sup G.2)
theorem adapted {G : Grid n} (e : usable U (adjoin j G a) S p) :
    usable (allowance j G U) a (S.erase j) (adapt j G p) := by
  intro i t
  by_cases l : t < j
  · have h : later (adjoin j G a) t=adjoin j G (later a t) := by
      funext b
      by_cases w : b=j
      · simp [later,adjoin,w,l]
      simp [later,adjoin,w,ite_mul]
    have d := e i t
    rw [h] at d
    rw [adapt,ite_eq_left l]
    refine ⟨Nat.mul_le_mul d.1 (Nat.pow_le_pow_right (by decide) (le_sup (f:=G.2) (mem_univ t))),?_⟩
    intro b
    have u := d.2 (left_ne_zero_of_mul b)
    exact ⟨u.1,fun m => u.2 (mem_erase.mp m).2⟩
  simp [adapt,l]

theorem splitPow (q : ∀ i ∈ I, i < j) (z : ∀ i ∉ I, a i=0)
    (G : Grid n) (p : Powers n) (i : Fin n) :
    ∑ t, p i t*adjoin j G a t = (∑ t, adapt j G p i t*a t)+G.1*p i j := by
  have h (t : Fin n) : p i t*adjoin j G a t =
      adapt j G p i t*a t+(if t=j then G.1*p i j else 0) := by
    by_cases w : t=j
    · subst t;simp [adjoin,adapt,mul_comm]
    by_cases b : t < j
    · simp [adapt,adjoin,w,b];ring
    simp [adapt,adjoin,w,b,z t (fun m => b (q _ m))]
  simp only [h,sum_add_distrib]
  simp

def moved (j : Fin n) (G : Grid n) (p : Powers n) (x : V n) :=
  pt G (fun i => p i j)+x
def extra (S : Idx n) (j : Fin n) (G : Grid n) (x : V n) :=
  if j ∈ S then G.1*2^x j else 0

theorem shiftTotal (q : ∀ i ∈ I, i < j) (z : ∀ i ∉ I, a i=0)
    (G : Grid n) (e : usable U (adjoin j G a) S p) (x : V n) :
    total (adjoin j G a) S p x=extra S j G x+
      total a (S.erase j) (adapt j G p) (moved j G p x) := by
  let f := fun i => adjoin j G a i*2^((∑ t, p i t*adjoin j G a t)+x i)
  have top : f j=G.1*2^x j := by
    have zero : ∑ t, p j t*adjoin j G a t=0 := by
      refine sum_eq_zero fun t _ => ?_
      by_cases w : p j t=0
      · rw [w,zero_mul]
      have l := ((e _ _).2 w).1
      simp [adjoin,l.ne',z t (fun h => lt_asymm l (q t h))]
    unfold f
    rw [zero,zero_add]
    simp [adjoin]
  have old : ∑ i ∈ S.erase j, f i=total a (S.erase j) (adapt j G p) (moved j G p x) := by
    refine sum_congr rfl fun i h => ?_
    have u := (mem_erase.mp h).1
    unfold f
    rw [splitPow q z]
    simp only [adjoin,ite_eq_right u,moved,pt,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_assoc,←pow_add]
    congr 2
    omega
  rw [←old]
  change ∑ i ∈ S, f i=_
  by_cases b : j ∈ S
  · rw [extra,ite_eq_left b,←top,add_sum_erase S f b]
  simp [extra,b]

theorem noColumn {G : Grid n} (e : usable U (adjoin j G a) S p) (h : j ∈ S) (x : V n) :
    moved j G p x=G.2+x := by
  have w (i) : p i j=0 := by_contra fun b => ((e i j).2 b).2 h
  ext i
  simp [moved,pt,w]

theorem columnBound {G : Grid n} (e : usable U (adjoin j G a) S p)
    (q : ∀ i ∈ I, i < j) (z : ∀ i ∉ I, a i=0) (i) : p i j ≤ U 0 := by
  have d : later (adjoin j G a) j=0 := by
    funext t
    by_cases l : j < t
    · simp [later,l,adjoin,l.ne',z t (fun h => lt_asymm l (q t h))]
    simp [later,l]
  rw [← d]
  exact (e i j).1

def combineRow (F B : Idx n → Row n k) (G : Grid n) (j : Fin n)
    (S : Idx n) (x : V n) (y : ℕ) :=
  if j ∈ S then F (S.erase j) (G.2+x) (y+G.1*2^x j) else B S x y

theorem extendPlan (g : Col k) (v : plan g I) (q : ∀ i ∈ I, i < j) :
    plan g (insert j I) := by
  obtain ⟨F,old⟩ := v
  have s : stableReq (n:=n) (fun _ _ => True) := fun _ _ _ _ _ _ => trivial
  have u : feasible (n:=n) (fun _ _ => True) := fun M _ => ⟨(M+1,0),Nat.lt_succ_self _,trivial⟩
  choose D B r _ d using refineGrid s u F
  let T := fun m (a : Idx n × V n × ℕ) => combineRow F (B m) (D m) j a.1 a.2.1 a.2.2
  obtain ⟨f,φ,w,l⟩ := subseq T
  refine ⟨fun S x y => f (S,x,y),?_⟩
  intro U M
  have e : ∀ᶠ i in atTop, ∀ S, ∀ x ∈ box n M, ∀ y ∈ Iic M, T (φ i) (S,x,y)=f (S,x,y) :=
    eventually_all.mpr fun S => (eventually_all_finset _).mpr fun x _ =>
      (eventually_all_finset _).mpr fun y _ => l (S,x,y)
  obtain ⟨i,E,h,b⟩ := (e.and ((eventually_ge_atTop M).and (eventually_ge_atTop (U 0)))).exists
  let G := D (φ i)
  have mh : M ≤ φ i := h.trans (w.id_le _)
  have ub : U 0 ≤ φ i := b.trans (w.id_le _)
  let R := univ.sup G.2+G.1*φ i+M+G.1*2^M
  obtain ⟨a,p,z,ih⟩ := old (allowance j G U) R
  refine ⟨adjoin j G a,?_,?_,?_⟩
  · intro t m
    rcases mem_insert.mp m with eq|y
    · subst t;simp only [adjoin];exact lt_of_le_of_lt (Nat.zero_le _) (r _)
    simp only [adjoin,ite_eq_right (q t y).ne]
    exact Nat.mul_pos (p t y) (by positivity)
  · intro t m
    simp only [mem_insert,not_or] at m
    simp [adjoin,m.1,z _ m.2]
  intro S sub P ok x X y Y
  have c : S.erase j ⊆ I := fun t m =>
    (mem_insert.mp (sub (mem_erase.mp m).2)).resolve_left (mem_erase.mp m).1
  have f1 : moved j G P x ∈ box n R := by
    refine boxIff.mpr fun t => ?_
    change G.2 t+G.1*P t j+x t ≤ R
    have d1 := le_sup (f:=G.2) (mem_univ t)
    have d2 := Nat.mul_le_mul_left G.1 ((columnBound ok q z t).trans ub)
    have d3 := boxIff.mp X t
    unfold R
    omega
  have f2 : y+extra S j G x ≤ R := by
    have m := Nat.mul_le_mul_left G.1 (Nat.pow_le_pow_right (by decide : 0 < 2) (boxIff.mp X j))
    unfold R extra
    split <;> omega
  rw [shiftTotal q z G ok,←add_assoc,ih _ c _ (adapted ok) _ f1 _ f2]
  refine Eq.trans ?_ (E S x X y (mem_Iic.mpr Y))
  change _=combineRow F (B (φ i)) G j S x y
  by_cases h : j ∈ S
  · rw [combineRow,ite_eq_left h,noColumn ok h,extra,ite_eq_left h]
  rw [combineRow,ite_eq_right h,extra,ite_eq_right h,add_zero,erase_eq_of_notMem h]
  exact d (φ i) S _ (boxIff.mpr fun t => (columnBound ok q z t).trans ub)
    x (boxSub mh X) y (Y.trans mh)

theorem planned (g : Col k) (I : Idx n) : plan g I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|u
    · subst I
      refine ⟨fun _ _ y => g y,fun _ _ => ⟨0,by simp,by simp,?_⟩⟩
      intro S h P _ x _ y _
      simp [total,subset_empty.mp h]
    let j := I.max' u
    have m : j ∈ I := I.max'_mem u
    have b := ih _ (erase_ssubset m)
    rw [←insert_erase m]
    exact extendPlan g b fun t p => lt_of_le_of_ne (le_max' I t (mem_erase.mp p).2) (mem_erase.mp p).1

def sorted (A : Fin m → Idx n) := (∀ i, (A i).Nonempty) ∧
  ∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y

theorem finiteBlocks (p : 0 < k) (t : 0 < m) :
    ∃ n : ℕ, ∀ f : Idx n → Fin k, ∃ A : Fin m → Idx n, sorted A ∧
      ∃ c, ∀ S : Idx m, S.Nonempty → f (S.biUnion A)=c := by
  obtain ⟨N,_,v⟩ := prove_claim_12 k m p t
  refine ⟨N+1,fun f => ?_⟩
  let tr (s : Block) : Idx (N+1) := univ.filter fun i => i.val ∈ s
  obtain ⟨A,q,b,c,u⟩ := v (f ∘ tr)
  refine ⟨tr ∘ A,⟨?_,?_⟩,c,?_⟩
  · intro i
    obtain ⟨x,h⟩ := q.1 i
    exact ⟨⟨x,Nat.lt_succ_of_le (mem_Icc.mp (b i h)).2⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  · intro i j h x a y w
    exact q.2 i j h _ (mem_filter.mp a).2 _ (mem_filter.mp w).2
  intro S d
  have z : S.biUnion (tr ∘ A)=tr (S.biUnion A) := by ext;simp [tr]
  rw [z]
  exact u _ d

variable {A : Fin m → Idx n}
noncomputable def joint (a : V n) (A : Fin m → Idx n) (i : Fin m) : ℕ := 2^(∑ t ∈ A i, a t)
noncomputable def budget (W : Finset ℕ → ℕ) (a : V n) :=
  (Iic (2^(∑ t, a t) : ℕ)).powerset.sup W

theorem boundBlock {W : Finset ℕ → ℕ} (b : sorted A) (a : V n)
    (i : Fin m) (v : Fin n) (w : v ∈ A i) :
    W ((Ioi i).image (joint a A)) ≤ budget W (later a v) := by
  apply le_sup (f:=W)
  apply mem_powerset.mpr
  intro u h
  obtain ⟨j,m,rfl⟩ := mem_image.mp h
  apply mem_Iic.mpr
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (A j)))
  exact sum_le_sum fun t e => le_of_eq (by simp [later,b.2 i j (mem_Ioi.mp m) v w t e])

theorem sepBlocks (b : sorted A) (S : Idx m) : Set.PairwiseDisjoint (S : Set (Fin m)) A := by
  intro i _ j _ d
  apply disjoint_left.mpr
  intro t x y
  rcases lt_or_gt_of_ne d with u|u
  · exact lt_irrefl t (b.2 i j u t x t y)
  exact lt_irrefl t (b.2 j i u t y t x)

theorem owners (p : 0 < m) (b : sorted A) :
    ∃ o : Fin n → Fin m, ∀ i, ∀ v ∈ A i, o v=i := by
  let : Nonempty (Fin m) := ⟨⟨0,p⟩⟩
  classical
  choose! o u using fun t (h : ∃ i, t ∈ A i) => h
  refine ⟨o,fun i t w => ?_⟩
  by_contra d
  exact disjoint_left.mp (sepBlocks b univ (mem_univ _) (mem_univ _) d) (u t ⟨i,w⟩) w

variable {B : Idx m} {o : Fin n → Fin m} {W : Finset ℕ → ℕ}

def allowed (W : Finset ℕ → ℕ) (x : Tuple m) (B : Idx m) (p : Powers m) :=
  ∀ i ∈ B, ∀ j ∉ B, i < j → p i j ≤ W ((Ioi j).image x)
def route (A : Fin m → Idx n) (o : Fin n → Fin m) (B : Idx m) (p : Powers m) :
    Powers n := fun u v =>
  if u ∈ A (o u) ∧ o u ∈ B ∧ v ∈ A (o v) ∧ o u < o v ∧ o v ∉ B then p (o u) (o v) else 0

theorem works (b : sorted A) (h : ∀ i, ∀ v ∈ A i, o v=i) {p : Powers m}
    (z : allowed W (joint a A) B p) :
    usable (budget W) a (B.biUnion A) (route A o B p) := by
  intro u v
  unfold route
  split
  · rename_i q
    obtain ⟨i,l,j,r,d⟩ := q
    refine ⟨(z _ l _ d r).trans (boundBlock b a _ v j),fun _ => ⟨b.2 _ _ r _ i _ j,?_⟩⟩
    intro m
    obtain ⟨t,w,e⟩ := mem_biUnion.mp m
    exact d ((h t v e).symm ▸ w)
  simp

theorem groupExponent (b : sorted A) (h : ∀ i, ∀ v ∈ A i, o v=i)
    (a : V n) (p : Powers m) {i : Fin m} (l : i ∈ B) {u : Fin n} (g : u ∈ A i) :
    (2:ℕ)^(∑ v, route A o B p u v*a v) =
      ∏ j ∈ Ioi i \ B, (joint a A j)^p i j := by
  let S := Ioi i \ B
  have e : ∑ v, route A o B p u v*a v =
      ∑ j ∈ S, (∑ v ∈ A j, a v)*p i j := by
    rw [←sum_subset (subset_univ (S.biUnion A)) (f:=fun v => route A o B p u v*a v) ?_,
      sum_biUnion (sepBlocks b S)]
    · refine sum_congr rfl fun j w => ?_
      obtain ⟨q,r⟩ := mem_sdiff.mp w
      rw [sum_mul]
      refine sum_congr rfl fun v t => ?_
      simp [route,h _ _ g,h _ _ t,g,t,l,mem_Ioi.mp q,r,mul_comm]
    intro v _ d
    unfold route
    rw [h i u g]
    split
    · rename_i x
      exact False.elim (d (mem_biUnion.mpr ⟨o v,mem_sdiff.mpr ⟨mem_Ioi.mpr x.2.2.2.1,x.2.2.2.2⟩,x.2.2.1⟩))
    exact zero_mul _
  rw [e]
  simp only [joint,←pow_mul,prod_pow_eq_pow_sum,S]

theorem regroup (b : sorted A) (h : ∀ i, ∀ v ∈ A i, o v=i)
    (a : V n) (B : Idx m) (p : Powers m) :
    (2:ℕ)^(total a (B.biUnion A) (route A o B p) 0) =
      ∏ i ∈ B, joint a A i ^ (∏ j ∈ Ioi i \ B, (joint a A j)^p i j) := by
  rw [total,sum_biUnion (sepBlocks b B),←prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i w => ?_
  rw [joint,←pow_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun u t => ?_
  rw [Pi.zero_apply,add_zero,groupExponent b h a p w t]

theorem prove_claim_4 : claim_4 := by
  intro m hm W _ k hk f
  obtain ⟨n,b⟩ := finiteBlocks hk hm
  obtain ⟨F,t⟩ := planned (fun u => f (2^u)) (univ : Idx n)
  obtain ⟨A,d,c,w⟩ := b (fun S => F S 0 0)
  obtain ⟨o,h⟩ := owners hm d
  obtain ⟨a,p,_,v⟩ := t (budget W) 0
  refine ⟨joint a A,?_,c,?_⟩
  · intro i
    exact one_lt_pow₀ (by decide) (sum_pos (fun j _ => p j (mem_univ _)) (d.1 i)).ne'
  rintro y ⟨B,u,P,q,rfl⟩
  have z := v (B.biUnion A) (subset_univ _) _ (works (W:=W) (a:=a) d h (p:=P) q)
    0 (boxIff.mpr fun _ => le_rfl) 0 le_rfl
  simp only [Nat.zero_add] at z
  rw [regroup d h] at z
  exact z.trans (w B u)

theorem prove_claim_2 : claim_2 := by
  intro k h f
  obtain ⟨x,l,c,t⟩ := prove_claim_4 2 (by decide) (fun _ => 1) (fun _ => one_pos) k h f
  have both (i : Fin 2) : f (x i)=c := by
    apply t
    exact ⟨{i},singleton_nonempty _,fun _ _ => 0,by simp,by simp⟩
  have mul : f (x 0*x 1)=c := by
    apply t
    exact ⟨univ,univ_nonempty,fun _ _ => 0,by simp,by simp [Fin.prod_univ_two]⟩
  have pw : f (x 0^x 1)=c := by
    apply t
    refine ⟨{0},singleton_nonempty _,fun _ _ => 1,by simp,?_⟩
    rw [prod_singleton,show Ioi (0:Fin 2) \ {0}={1} by decide]
    simp
  exact ⟨x 0,x 1,l _,l _,(both 0).trans (both 1).symm,(both 0).trans mul.symm,
    (both 0).trans pw.symm⟩

theorem prove_claim_5 : claim_5 := by
  intro m t R
  constructor
  · intro e
    obtain ⟨f,h⟩ := prove_claim_14 1 (by decide)
    obtain ⟨x,p,c,q,w⟩ := e 4 (by decide) f
    have edge (i j) (b : R i j) : x j < x i := by
      by_contra! v
      exact h _ _ (p i) (p j) (v.trans (Nat.lt_two_pow_self).le) ((q j).trans (w i j b).symm)
    have walk {i j} (r : Relation.TransGen R i j) : x j < x i := by
      induction r with
      | single h => exact edge _ _ h
      | tail _ b ih => exact (edge _ _ b).trans ih
    exact fun i u => lt_irrefl _ (walk u)
  intro e k s f
  let P := fun i => univ.filter fun j => Relation.TransGen R j i
  have size (i) : (P i).card < m := by
    have z : P i ⊂ univ :=
      ⟨subset_univ _,fun h => e i (mem_filter.mp (h (mem_univ i))).2⟩
    simpa using card_lt_card z
  let r := fun i => (⟨(P i).card,size i⟩ : Fin m)
  have b (i j) (q : R i j) : r i < r j := by
    change (P i).card < (P j).card
    apply card_lt_card
    refine ⟨fun u v => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v).2.tail q⟩,?_⟩
    intro h
    exact e i (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,.single q⟩))).2
  obtain ⟨x,l,c,v⟩ := prove_claim_4 m t (fun _ => 1) (fun _ => one_pos) k s f
  refine ⟨x ∘ r,fun _ => l _,c,?_,?_⟩
  · intro i
    exact v _ ⟨{r i},singleton_nonempty _,fun _ _ => 0,by simp,by simp⟩
  intro i j a
  apply v
  refine ⟨{r i},singleton_nonempty _,fun _ u => if u=r j then 1 else 0,?_,?_⟩
  · intros;dsimp only;split <;> omega
  rw [prod_singleton]
  have h : r j ∈ Ioi (r i) \ {r i} := mem_sdiff.mpr
    ⟨mem_Ioi.mpr (b i j a),by simp [(b i j a).ne']⟩
  simp [prod_ite_eq',h]

theorem decompose {ι : Type} (x : ι → ℕ) (u : List ι) (v : ℕ)
    (p : v ∈ (tailsFE (u.map x)).1) :
    ∃ (l : List ι) (i : ι) (t : List ι) (e : ℕ),
      u=l++i::t ∧ e ∈ (tailsFE (t.map x)).2 ∧ v=x i^e := by
  induction u with
  | nil => simp [tailsFE] at p
  | cons i u ih =>
    simp only [List.map_cons,tailsFE,Set.mem_union,Set.mem_image] at p
    rcases p with p|⟨e,p,rfl⟩
    · obtain ⟨l,j,t,a,w,q,r⟩ := ih p
      exact ⟨i::l,j,t,a,by rw [w];rfl,q,r⟩
    exact ⟨[],i,u,e,rfl,p,rfl⟩

def capFE (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (M+capFE M i+1)^(capFE M i+1)
theorem caps {M : ℕ} (r : ℕ) (l : List ℕ) (q : l.length ≤ r) (b : ∀ x ∈ l, x ≤ M) :
    (∀ v ∈ (tailsFE l).1, v ≤ capFE M r) ∧ (∀ v ∈ (tailsFE l).2, v ≤ capFE M r) ∧
    1 ≤ capFE M r := by
  induction r generalizing l with
  | zero =>
    have h : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp [h,tailsFE,capFE]
  | succ i ih =>
    let c := capFE M i
    let a := M+c+1
    have p : 1 ≤ c := (ih [] (by simp) (by simp)).2.2
    have y : c ≤ a := by unfold a;omega
    have z : 1 ≤ a^c := Nat.one_le_pow _ _ (p.trans y)
    have h : a^c ≤ capFE M (i+1) := by
      change _ ≤ a^(c+1)
      exact Nat.pow_le_pow_right (p.trans y) (by omega)
    cases l with
    | nil => simp [tailsFE,z.trans h]
    | cons x l =>
      obtain ⟨e,u,_⟩ := ih l (by simp at q;exact q) (fun _ m => b _ (List.mem_cons_of_mem _ m))
      have t : ∀ v ∈ (tailsFE (x::l)).1, v ≤ a^c := by
        intro v w
        simp only [tailsFE,Set.mem_union,Set.mem_image] at w
        rcases w with w|⟨j,w,rfl⟩
        · exact ((e v w).trans y).trans (Nat.le_self_pow (by omega : c ≠ 0) _)
        exact (Nat.pow_le_pow_left ((b x (by simp)).trans (by unfold a;omega : M ≤ a)) j).trans
          (Nat.pow_le_pow_right (p.trans y) (u j w))
      refine ⟨fun v w => (t v w).trans h,?_,z.trans h⟩
      rintro _ ⟨f,w,g,w',rfl⟩
      change f*g ≤ a^(c+1)
      rw [pow_succ]
      exact Nat.mul_le_mul (w.elim (fun eq => eq.symm ▸ z) (t f)) ((u g w').trans y)

def allowanceFE (x : Tuple m) (i : Fin m) := capFE (((Ioi i).image x).sup id) m

theorem expRepr (x : Tuple m) (L : List (Fin m)) (h : L.Pairwise (· < ·))
    (d : L.length ≤ m) (J : Idx m) (u : ∀ i ∈ L, i ∈ J) (w : ℕ)
    (e : w ∈ (tailsFE (L.map x)).1) :
    ∃ p : Tuple m, (∀ i, p i ≤ allowanceFE x i) ∧ w=∏ i ∈ J, x i ^p i := by
  obtain ⟨l,i,t,b,rfl,q,rfl⟩ := decompose x L w e
  have k : b ≤ allowanceFE x i := by
    apply (caps m (t.map x) (by simp at d ⊢;omega) ?_).2.1 _ q
    intro v hv
    obtain ⟨j,s,rfl⟩ := List.mem_map.mp hv
    have r := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 j s
    exact le_sup (f:=id) (mem_image.mpr ⟨j,mem_Ioi.mpr r,rfl⟩)
  have m := u i (by simp)
  refine ⟨fun j => if j=i then b else 0,?_,?_⟩
  · intro j
    dsimp only
    split
    · subst j;exact k
    exact Nat.zero_le _
  simp [m,prod_ite_eq']

theorem productRepr (x : Tuple m) (L : List (Fin m)) (h : L.Pairwise (· < ·))
    (d : L.length ≤ m) (J : Idx m) (u : ∀ i ∈ L, i ∈ J) (w : ℕ)
    (e : w ∈ (tailsFE (L.map x)).2) :
    ∃ p : Tuple m, (∀ i, p i ≤ L.length*allowanceFE x i) ∧ w=∏ i ∈ J, x i ^p i := by
  induction L generalizing w with
  | nil =>
    simp [tailsFE] at e
    exact ⟨fun _ => 0,by simp,by simp [e]⟩
  | cons j l ih =>
    obtain ⟨a,g,b,t,rfl⟩ := e
    obtain ⟨p,k,rfl⟩ := ih (List.pairwise_cons.mp h).2
      (by simp at d;omega) (fun i m => u i (List.mem_cons_of_mem _ m)) _ t
    have z : ∃ q : Tuple m, (∀ i, q i ≤ allowanceFE x i) ∧ a=∏ i ∈ J, x i ^q i := by
      rcases g with rfl|g
      · exact ⟨fun _ => 0,by simp,by simp⟩
      exact expRepr x _ h d J u a g
    obtain ⟨q,v,rfl⟩ := z
    refine ⟨fun i => q i+p i,fun i => ?_,?_⟩
    · dsimp only
      rw [List.length_cons,Nat.succ_mul,add_comm (q i)]
      exact Nat.add_le_add (k i) (v i)
    simp [pow_add,prod_mul_distrib]

theorem prove_claim_3 : claim_3 := by
  intro m p k q f
  let W := fun S : Finset ℕ => m * capFE (S.sup id) m+1
  obtain ⟨x,l,c,g⟩ := prove_claim_4 m p W (fun _ => Nat.succ_pos _) k q f
  refine ⟨x,l,c,fun a e => g a ?_⟩
  rcases e with ⟨B,t,rfl⟩|e
  · exact ⟨B,t,fun _ _ => 0,by simp,by simp⟩
  rw [List.ofFn_eq_map] at e
  obtain ⟨L,i,t,b,r,u,rfl⟩ := decompose x _ _ e
  have z := (List.sortedLT_finRange m).pairwise
  have d : (List.finRange m).length=m := List.length_finRange
  rw [r] at z d
  simp at d
  have len : t.length ≤ m := by omega
  have h := List.pairwise_cons.mp (List.pairwise_append.mp z).2.1
  obtain ⟨w,v,bw⟩ := productRepr x t h.2 len (Ioi i \ {i})
    (fun j s => mem_sdiff.mpr ⟨mem_Ioi.mpr (h.1 j s),by simp [(h.1 j s).ne']⟩) b u
  refine ⟨{i},singleton_nonempty _,fun _ => w,?_,?_⟩
  · intro _ _ j _ _
    exact ((v j).trans (Nat.mul_le_mul_right _ len)).trans (Nat.le_succ _)
  rw [prod_singleton,bw]

end Audit.A8469
