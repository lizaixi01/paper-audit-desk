import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8199

open scoped Classical
open Finset

-- A marked part records (value, mark). The list is in descending
-- partition order, so equal copies are marked from right to left.
abbrev Entry := ℕ × ℕ
abbrev Shape := List Entry
def parts (a : Shape) := a.map Prod.fst
def row (a : Shape) (j : ℕ) := (a.filter fun z => z.2 == j).map Prod.fst
def n₂ (a : Shape) := (row a 2).length
def weight (a : Shape) := (parts a).sum
def before (x y : Entry) :=
  y.1 ≤ x.1 ∧ (y.1 = x.1 → x.1%2=0 ∧ y.2 < x.2) ∧
    (x.2 = y.2 → y.1 + 2 + (1 - x.1%2) ≤ x.1)

-- Every smaller mark is blocked by an already processed part.
-- With equal part sizes the lower mark is earlier by 'before'.
structure C (k r : ℕ) (a : Shape) : Prop where
  ordered : a.Pairwise before
  bounds : ∀ z ∈ a, 0 < z.1 ∧ 0 < z.2 ∧ z.2 < k ∧ (z.1 ≤ 2 → z.2 < r)
  least : ∀ z ∈ a, ∀ j : ℕ, 0 < j → j < z.2 →
    ∃ y, (y,j) ∈ a ∧ y ≤ z.1 ∧ z.1 < y + 2 + (1 - z.1%2)

def belowOdd (a : Shape) (b : ℕ) := ∀ z ∈ a, z.1%2 = 1 → z.1 < b
def lastOdd (a : Shape) (t : ℕ) :=
  2*t+1 ∈ parts a ∧ belowOdd a (2*t+2)

-- One-based indexing. Zero acts as positive infinity in comparisons
-- at the left, and a missing final entry lies below every positive size.
def val₂ (a : Shape) (i : ℕ) := ((row a 2)[i-1]?).getD 0
def at₂ (a : Shape) (i b : ℕ) := 0 < i ∧ i ≤ n₂ a ∧ val₂ a i = b
def aboveAt (a : Shape) (i b : ℕ) := i=0 ∨ b ≤ val₂ a i

-- Starting type and its matched one-marked value (Section 2.2).
-- A negative first component denotes s_{-1}.
noncomputable def start (a : Shape) : ℕ → ℤ × ℕ
  | 0 => (-1,0)
  | i+1 =>
    let x := val₂ a (i+1)
    if ¬belowOdd a x then (-1,0)
    else if (x,1) ∈ a then (3,x)
    else if (x+2,1) ∈ a ∧ (start a i).2 ≠ x+2 then (2,x+2)
    else if (x-1,1) ∈ a then (0,x-1)
    else (1,x-2)

noncomputable def tag (a : Shape) (i : ℕ) := (start a i).1
def low (a : Shape) (i : ℕ) := tag a i = 0 ∨ tag a i = 1
def high (a : Shape) (i : ℕ) := tag a i = 2 ∨ tag a i = 3
def hasType (a : Shape) (b : ℕ) (d : ℤ) :=
  ∃ i, at₂ a i b ∧ tag a i = d

structure Small (k r p t : ℕ) (a : Shape) : Prop where
  valid : C k r a
  odd : belowOdd a (2*t+1)
  limit : p ≤ n₂ a
  left : aboveAt a p (2*t+2)
  right : val₂ a (p+1) < 2*t+1
  up : at₂ a p (2*t+2) → high a p
  down : at₂ a (p+1) (2*t) → low a (p+1)

def chainAt (a : Shape) (i j : ℕ) :=
  0 < i ∧ i ≤ j ∧ j ≤ n₂ a ∧ val₂ a i = val₂ a j + 4*(j-i)

structure EqualC (k r p t : ℕ) (a : Shape) : Prop where
  valid : C k r a
  largest : lastOdd a t
  mark : ∀ d, (2*t+1,d) ∈ a → d ≤ 2
  limit : p ≤ n₂ a
  left : aboveAt a p (2*t+2)
  right : val₂ a (p+1) ≤ 2*t+2
  zero : hasType a (2*t+2) 0 → at₂ a (p+1) (2*t+2) ∧
    ∃ i, chainAt a i (p+1) ∧ (parts a).count (val₂ a i) = 1
  two : hasType a (2*t+2) 2 → at₂ a p (2*t+2)
  missing : 2*t+2 ∈ parts a → (2*t+2,2) ∉ a → at₂ a p (2*t+4) ∧
    tag a p = 3 ∧ ∃ i, chainAt a i p ∧ val₂ a i + 2 ∉ parts a

def parameters (k r : ℕ) := 3 ≤ r ∧ r ≤ k
def stepMap (A B : Shape → Prop) (m : ℕ) (f : Shape → Shape) :=
  Set.BijOn f {a | A a} {a | B a} ∧
  ∀ a, A a → weight (f a) = weight a + m ∧ (f a).length = a.length + 1

def claim_1 : Prop :=
  ∀ k r, parameters k r → ∀ p t, ∃ f,
    stepMap (Small k r p t) (EqualC k r p t) (2*p+2*t+1) f

-- Direct unmarked count from Definition 1.1 with (η,k,r)=(2,3,3).
def b33 (a : List ℕ) :=
  (∀ z ∈ a, 0 < z) ∧ a.Pairwise (fun x y => y ≤ x ∧ (x=y → x%2=0)) ∧
  (∀ i, ∀ h : i+2 < a.length, a[i+2] + 2 + (1-a[i]%2) ≤ a[i]) ∧
  (a.filter (· ≤ 2)).length ≤ 2

noncomputable def counts (l n : ℕ) :=
  Nat.card {a : List ℕ // b33 a ∧ a.length=l ∧ a.sum=n}
noncomputable def evenFac (q : ℂ) (m : ℕ) :=
  ∏ i ∈ range m, (1-q^(2*(i+1)))

-- Index the RHS by (N₁-N₂,N₂). The two series have a common
-- sum and all the infinite products converge to the indicated factors.
def claim_2 : Prop :=
  ∀ x q : ℂ, ‖q‖ < 1 → ∃ (z : ℂ) (P : ℕ → ℂ),
    (∀ b, HasProd (fun i : ℕ => 1+x*q^(1+2*b+2*i)) (P b)) ∧
    HasSum (fun w : ℕ × ℕ => (counts w.1 w.2:ℂ)*x^w.1*q^w.2) z ∧
    HasSum (fun w : ℕ × ℕ =>
      q^(2*((w.1+w.2)^2+w.2^2))*P w.2*x^(w.1+2*w.2) /
       (evenFac q w.1 * evenFac q w.2)) z

def claim_3 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a → n₂ a ≤ p+t

def atMost (a : Shape) (x d : ℕ) := ∀ j, (x,j) ∈ a → j ≤ d
def claim_4 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a → aboveAt a p (2*t+6) →
    atMost a (2*t+2) 1 ∧ atMost a (2*t+4) 1
def claim_5 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a → aboveAt a p (2*t+6) →
    ¬(2*t+2 ∈ parts a ∧ 2*t+4 ∈ parts a)

def cluster (a : Shape) (p i : ℕ) :=
  chainAt a i p ∧ ∀ j, i ≤ j → j ≤ p → tag a j = tag a p
noncomputable def firstCl (a : Shape) (p : ℕ) := sInf {i | cluster a p i}
def claim_6 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a →
    at₂ a p (2*t+2) → tag a p = 3 → (parts a).count (val₂ a (firstCl a p)+4) ≤ 1

def claim_7 : Prop :=
  ∀ k r, parameters k r → ∀ a, C k r a → ∀ t u v,
    (2*t+1,u) ∈ a → (2*t+2,v) ∈ a → u < v
def claim_8 : Prop :=
  ∀ k r, parameters k r → ∀ a, C k r a → ∀ t, lastOdd a t →
    (∀ i, at₂ a i (2*t+2) → tag a i = 0 ∨ tag a i = 2) ∧
    (∀ i, at₂ a i (2*t+4) → tag a i = 3)
def claim_9 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, EqualC k r p t a → at₂ a (p+1) (2*t+2) →
    ∀ s, IsLeast {i | chainAt a i (p+1) ∧ low a i} s →
      val₂ a s + 2 ∉ parts a ∧ ∀ i, i < s → chainAt a i (p+1) → tag a i = 3

def NoOdd (a : Shape) := ∀ z ∈ a, z.1%2 = 0
def OddTail (n : ℕ) (z : List ℕ) :=
  z.Pairwise (· > ·) ∧ ∀ u ∈ z, u%2 = 1 ∧ 2*n+1 ≤ u
def paired (w : Shape × List ℕ) :=
  C 3 3 w.1 ∧ NoOdd w.1 ∧ OddTail (n₂ w.1) w.2

def claim_10 : Prop :=
  ∃ f : Shape × List ℕ → Shape, Set.BijOn f {w | paired w} {a | C 3 3 a} ∧
    ∀ w, paired w → weight (f w) = weight w.1 + w.2.sum ∧
      (f w).length = w.1.length + w.2.length

def unionM (A : ℕ → ℕ → Shape → Prop) (m : ℕ) (a : Shape) :=
  ∃ p t, p+t=m ∧ A p t a
def claim_11 : Prop :=
  ∀ k r, parameters k r → ∀ m a p t p' t', p+t=m → p'+t'=m →
    Small k r p t a → Small k r p' t' a → p=p' ∧ t=t'
def claim_12 : Prop :=
  ∀ k r, parameters k r → ∀ a, C k r a → NoOdd a → ∀ m,
    unionM (Small k r) m a ↔ n₂ a ≤ m
def claim_13 : Prop :=
  ∀ k r, parameters k r → ∀ m a, unionM (EqualC k r) m a →
    ∃! w : ℕ × ℕ, w.1+w.2=m ∧ EqualC k r w.1 w.2 a
def claim_14 : Prop :=
  ∀ a, C 3 3 a → (∃ z ∈ a, z.1%2=1) → ∃! m, unionM (EqualC 3 3) m a

-- The maps in §5.2 are obtained by gluing the maps of Theorem 1.5,
-- so the assertions quantify over any such family and its inverse.
def localMaps (k r : ℕ) (F : ℕ → ℕ → Shape → Shape) :=
  ∀ p t, stepMap (Small k r p t) (EqualC k r p t) (2*p+2*t+1) (F p t)
def agrees (k r m : ℕ) (F : ℕ → ℕ → Shape → Shape) (f : Shape → Shape) :=
  ∀ p t, p+t=m → ∀ a, Small k r p t a → f a = F p t a

def claim_15 : Prop :=
  ∀ k r, parameters k r → ∀ F, localMaps k r F → ∀ m,
    ∃ f, agrees k r m F f ∧ stepMap (unionM (Small k r) m) (unionM (EqualC k r) m) (2*m+1) f
def claim_16 : Prop :=
  ∀ k r, parameters k r → ∀ F, localMaps k r F → ∀ m (g : Shape → Shape),
    (∀ p t, p+t=m → ∀ a, Small k r p t a → g (F p t a) = a) →
    ∀ b, unionM (EqualC k r) m b → unionM (Small k r) m (g b) ∧
      weight (g b) = weight b - (2*m+1) ∧ (g b).length = b.length - 1
def claim_17 : Prop :=
  ∀ k r, parameters k r → ∀ m a, unionM (EqualC k r) m a → ∀ n,
    unionM (Small k r) n a ↔ m < n

variable {k r p t i j n m u v d : ℕ} {a : Shape}

theorem inParts : u ∈ parts a ↔ ∃ v, (u,v) ∈ a := by
  simp [parts,Prod.exists]

theorem inRow : u ∈ row a d ↔ (u,d) ∈ a := by
  simp [row,Prod.exists]

theorem separated (c : C k r a) (x : (u,d) ∈ a) (y : (v,d) ∈ a) (h : v < u) :
    v + 2 + (1-u%2) ≤ u := by
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp x
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp y
  have ord := List.pairwise_iff_getElem.mp c.ordered
  rcases lt_trichotomy i j with l | l | l
  · have z := ord i j hi hj l
    rw [ei,ej] at z
    exact z.2.2 rfl
  · subst j
    rw [ei] at ej
    exact False.elim (h.ne (congrArg Prod.fst ej).symm)
  have z := ord j i hj hi l
  rw [ei,ej] at z
  exact False.elim (h.not_ge z.1)

theorem valGet (hi : 0 < i) (hx : i ≤ n₂ a) :
    val₂ a i = (row a 2)[i-1]'(by unfold n₂ at hx; omega) := by
  unfold n₂ at hx
  rw [val₂,List.getElem?_eq_getElem (by omega)]
  rfl

theorem valMem (hi : 0 < i) (hx : i ≤ n₂ a) : (val₂ a i,2) ∈ a := by
  rw [valGet hi hx,←inRow]
  apply List.getElem_mem

theorem valOut (h : n₂ a < i) : val₂ a i = 0 := by
  unfold n₂ at h
  rw [val₂,List.getElem?_eq_none (by omega)]
  rfl

theorem atMem (h : at₂ a i u) : (u,2) ∈ a := h.2.2 ▸ valMem h.1 h.2.1

theorem findVal (h : (u,2) ∈ a) : ∃ i, at₂ a i u := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (inRow.mpr h)
  have hh : i+1 ≤ n₂ a := hi
  refine ⟨i+1,Nat.succ_pos _,hh,?_⟩
  rw [valGet (Nat.succ_pos _) hh]
  exact e

theorem rowGap (c : C k r a) (hi : 0 < i) (h : i < j) (hj : j ≤ n₂ a) :
    val₂ a j + 2 + (1-val₂ a i%2) ≤ val₂ a i := by
  have pw : (row a 2).Pairwise (fun x y => y+2+(1-x%2) ≤ x) := by
    rw [row,List.pairwise_map]
    apply (c.ordered.filter _).imp_of_mem
    intro x y hx hy e
    have a1 := beq_iff_eq.mp (List.mem_filter.mp hx).2
    have a2 := beq_iff_eq.mp (List.mem_filter.mp hy).2
    exact e.2.2 (a1.trans a2.symm)
  rw [valGet hi (h.le.trans hj),valGet (hi.trans h) hj]
  exact List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)

theorem spanGap (c : C k r a) (hi : 0 < i) (h : i ≤ j) (hj : j ≤ n₂ a) :
    val₂ a j + 2*(j-i) ≤ val₂ a i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have p := rowGap c (hi.trans_le h) (show j < j+1 by omega) hj
    have q := ih (by omega)
    omega

theorem prove_claim_3 : claim_3 := by
  intro k r _ p t a h
  by_cases hp : p < n₂ a
  · have r := spanGap h.valid (show 0 < p+1 by omega) hp le_rfl
    have pos := (h.valid.bounds _ (valMem (by omega) (le_refl (n₂ a)))).1
    change 0 < val₂ a (n₂ a) at pos
    have := h.right
    omega
  omega

theorem prove_claim_7 : claim_7 := by
  intro k r _ a c t u v x y
  have hv : 0 < v := (c.bounds _ y).2.1
  rcases lt_trichotomy u v with lt | e | gt
  · exact lt
  · subst v
    have := separated c y x (by omega)
    omega
  obtain ⟨z,zmem,m,n⟩ := c.least _ x v hv gt
  change z ≤ 2*t+1 at m
  change 2*t+1 < z+2+(1-(2*t+1)%2) at n
  have := separated c y zmem (by omega)
  omega

theorem prove_claim_8 : claim_8 := by
  intro k r par a c t h
  obtain ⟨u,hu⟩ := inParts.mp h.1
  have pu : 0 < u := (c.bounds _ hu).2.1
  have no : (2*t+2,1) ∉ a := fun h1 => (prove_claim_7 k r par a c t u 1 hu h1).not_ge pu
  constructor
  · rintro (_|i) f
    · exact False.elim ((Nat.lt_irrefl 0) f.1)
    have z := prove_claim_7 k r par a c t u 2 hu (atMem f)
    have e : u=1 := by omega
    subst u
    have b : belowOdd a (2*t+2) := h.2
    simp only [tag,start,f.2.2,b,not_true_eq_false,ite_false,no,
      show 2*t+2-1=2*t+1 by omega,hu,ite_true]
    split <;> simp
  rintro (_|i) f
  · exact False.elim ((Nat.lt_irrefl 0) f.1)
  obtain ⟨z,m,l,b⟩ := c.least _ (atMem f) 1 (by decide) (by change 1 < 2;decide)
  change z ≤ 2*t+4 at l
  change 2*t+4 < z + 2 + (1-(2*t+4)%2) at b
  have ne : z ≠ 2*t+3 := by
    rintro rfl'
    have lo : z < 2*t+2 := h.2 (z,1) m (by change z%2=1;omega)
    omega
  have ne' : z ≠ 2*t+2 := by rintro rfl;exact no m
  have hz : z = 2*t+4 := by omega
  rw [hz] at m
  have bd : belowOdd a (2*t+4) := fun w hw e => (h.2 w hw e).trans (by omega)
  simp [tag,start,f.2.2,m,bd]

theorem strictLevel {q s : ℕ} (h : Small k r p t a) (g : Small k r q s a)
    (lt : q < p) (e : p+t=q+s) : False := by
  have hl := h.left
  unfold aboveAt at hl
  have gr := g.right
  have lim := h.limit
  have gap := spanGap h.valid (show 0 < q+1 by omega) lt lim
  have left : val₂ a p = 2*t+2 := by omega
  have right : val₂ a (q+1) = 2*s := by omega
  have eq : p = q+1 := by
    by_contra ne
    have strong := rowGap h.valid (show 0 < q+1 by omega)
      (show q+1 < q+2 by omega) (by omega)
    have rest := spanGap h.valid (show 0 < q+2 by omega) (by omega) lim
    omega
  subst p
  have hi := h.up ⟨by omega,lim,left⟩
  have lo := g.down ⟨by omega,lim,right⟩
  unfold high at hi
  unfold low at lo
  omega

theorem prove_claim_11 : claim_11 := by
  intro k r _ m a p t q s e f h g
  rcases lt_trichotomy p q with lt|eq|gt
  · exact (strictLevel g h lt (f.trans e.symm)).elim
  · omega
  exact (strictLevel h g gt (e.trans f.symm)).elim

theorem largestUnique (x : lastOdd a t) (y : lastOdd a u) : t = u := by
  obtain ⟨d,hd⟩ := inParts.mp x.1
  obtain ⟨e,he⟩ := inParts.mp y.1
  have m : 2*t+1 < 2*u+2 := y.2 _ hd (by dsimp;omega)
  have n : 2*u+1 < 2*t+2 := x.2 _ he (by dsimp;omega)
  omega

theorem prove_claim_13 : claim_13 := by
  rintro k r _ m a ⟨p,t,e,h⟩
  refine ⟨(p,t),⟨e,h⟩,?_⟩
  rintro ⟨q,s⟩ ⟨f,g⟩
  change q+s=m at f
  have eq : s=t := largestUnique g.largest h.largest
  exact Prod.ext (show q=p by omega) eq

theorem prove_claim_15 : claim_15 := by
  intro k r par F h m
  let result (a b : Shape) := ∃ p t, p+t=m ∧ Small k r p t a ∧ b=F p t a
  have total (a : Shape) : ∃ b, unionM (Small k r) m a → result a b := by
    by_cases ha : unionM (Small k r) m a
    · obtain ⟨p,t,e,g⟩ := ha
      exact ⟨F p t a,fun _ => ⟨p,t,e,g,rfl⟩⟩
    exact ⟨a,fun y => (ha y).elim⟩
  choose f hf using total
  have hf' : agrees k r m F f := by
    intro p t e a g
    obtain ⟨q,s,d,l,b⟩ := hf a ⟨p,t,e,g⟩
    obtain ⟨rfl,rfl⟩ := prove_claim_11 k r par m a p t q s e d g l
    exact b
  refine ⟨f,hf',⟨?_,?_,?_⟩,?_⟩
  · rintro a ⟨p,t,e,g⟩
    exact ⟨p,t,e,by rw [hf' p t e a g];exact (h p t).1.1 g⟩
  · rintro a ⟨p,t,e,g⟩ b ⟨q,s,d,l⟩ eq
    rw [hf' p t e a g,hf' q s d b l] at eq
    have a1 : EqualC k r p t (F p t a) := (h p t).1.1 g
    have b1 : EqualC k r q s (F q s b) := (h q s).1.1 l
    rw [eq] at a1
    have st : t=s := largestUnique a1.largest b1.largest
    have pq : p=q := by omega
    subst q s
    exact (h p t).1.2.1 g l eq
  · rintro b ⟨p,t,e,g⟩
    obtain ⟨a,y,eq⟩ := (h p t).1.2.2 g
    exact ⟨a,⟨p,t,e,y⟩,(hf' p t e a y).trans eq⟩
  rintro a ⟨p,t,e,g⟩
  rw [hf' p t e a g, show 2*m+1=2*p+2*t+1 by omega]
  exact (h p t).2 a g

theorem prove_claim_16 : claim_16 := by
  rintro k r _ F h m g inv b ⟨p,t,e,y⟩
  obtain ⟨a,z,rfl⟩ := (h p t).1.2.2 y
  rw [inv p t e a z]
  obtain ⟨w,l⟩ := (h p t).2 a z
  exact ⟨⟨p,t,e,z⟩,by omega,by omega⟩

theorem disjointTags (l : low a i) (h : high a i) : False := by
  unfold low at l
  unfold high at h
  omega

theorem typeEither (h : at₂ a i u) (lo : belowOdd a u) : low a i ∨ high a i := by
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl 0) h.1)
  | succ i =>
    simp only [low,high,tag,start,h.2.2,lo,not_true_eq_false,ite_false]
    split_ifs <;> norm_num

theorem chooseGap (c : C k r a) (lm : p ≤ n₂ a) (mp : p ≤ m)
    (od : belowOdd a (2*(m-p)+1))
    (last : val₂ a (p+1) < 2*(m-p)+1)
    (edge : at₂ a (p+1) (2*(m-p)) → low a (p+1)) :
    unionM (Small k r) m a := by
  let P := fun i => aboveAt a i (2*(m-i)+2)
  have ex : ∃ i ≤ p, P i := ⟨0,Nat.zero_le _,Or.inl rfl⟩
  let j := Nat.findGreatest P p
  have hj : j ≤ p := Nat.findGreatest_le _
  have bj : aboveAt a j (2*(m-j)+2) := Nat.findGreatest_spec ex.choose_spec.1 ex.choose_spec.2
  have bd : belowOdd a (2*(m-j)+1) :=
    fun z hz e => lt_of_lt_of_le (od z hz e) (by omega)
  have right : val₂ a (j+1) < 2*(m-j)+1 ∧
      (at₂ a (j+1) (2*(m-j)) → low a (j+1)) := by
    by_cases eq : j=p
    · rw [eq];exact ⟨last,edge⟩
    have fail : ¬P (j+1) := Nat.findGreatest_is_greatest
      (show j < j+1 by omega) (by omega)
    have lt : val₂ a (j+1) < 2*(m-(j+1))+2 := lt_of_not_ge (fun b => fail (Or.inr b))
    exact ⟨by omega,fun z => False.elim (by have := z.2.2;omega)⟩
  by_cases hi : at₂ a j (2*(m-j)+2) → high a j
  · exact ⟨j,m-j,by omega,c,bd,by omega,bj,right.1,hi,right.2⟩
  obtain ⟨e,no⟩ := not_imp.mp hi
  have lowj := (typeEither e (fun z hz g => (bd z hz g).trans (by omega))).resolve_right no
  have pos := e.1
  have vv := e.2.2
  have next : j-1 = 0 ∨ 2*(m-j+1)+2 < val₂ a (j-1) := by
    by_cases z : j-1=0
    · exact Or.inl z
    have gap := rowGap c (show 0 < j-1 by omega) (show j-1<j by omega) e.2.1
    exact Or.inr (by omega)
  refine ⟨j-1,m-j+1,by omega,c,fun z hz g => (bd z hz g).trans (by omega),by omega,
    ?_,?_,?_,?_⟩
  · unfold aboveAt
    omega
  · rw [Nat.sub_add_cancel pos]
    omega
  · intro eq
    have := eq.1
    have := eq.2.2
    exfalso
    omega
  intro _
  rwa [Nat.sub_add_cancel pos]

theorem prove_claim_12 : claim_12 := by
  intro k r par a c h m
  constructor
  · rintro ⟨p,t,rfl,x⟩
    exact prove_claim_3 k r par p t a x
  intro lt
  apply chooseGap c (le_refl (n₂ a)) lt
  · intro z hz odd
    have := h z hz
    omega
  · rw [valOut (by omega)]
    omega
  intro e
  exact (Nat.not_succ_le_self _ e.2.1).elim

theorem edgeTag (par : parameters k r) (h : EqualC k r p t a)
    (l : at₂ a p (2*t+2)) : high a p := by
  rcases (prove_claim_8 k r par a h.valid t h.largest).1 p l with z | z
  · obtain ⟨w,_⟩ := h.zero ⟨p,l,z⟩
    have := rowGap h.valid l.1 (show p < p+1 by omega) w.2.1
    rw [l.2.2,w.2.2] at this
    omega
  exact Or.inl z

theorem prove_claim_17 : claim_17 := by
  rintro k r par m a ⟨p,t,rfl,h⟩ n
  constructor
  · rintro ⟨q,s,rfl,g⟩
    obtain ⟨u,hu⟩ := inParts.mp h.largest.1
    have big : 2*t+1 < 2*s+1 := g.odd _ hu (by dsimp;omega)
    by_cases l : p ≤ q
    · omega
    have hl := h.left
    unfold aboveAt at hl
    have gr := g.right
    have lim := h.limit
    have gap := spanGap h.valid (show 0 < q+1 by omega) (by omega) lim
    by_contra bad
    have left : val₂ a p = 2*t+2 := by omega
    have right : val₂ a (q+1) = 2*s := by omega
    have eq : p = q+1 := by
      by_contra ne
      have strong := rowGap h.valid (show 0 < q+1 by omega)
        (show q+1 < q+2 by omega) (by omega)
      have rest := spanGap h.valid (show 0 < q+2 by omega) (by omega) lim
      omega
    subst p
    exact disjointTags (g.down ⟨by omega,lim,right⟩)
      (edgeTag par h ⟨by omega,lim,left⟩)
  intro gt
  have rgt := h.right
  refine chooseGap h.valid h.limit (by omega) ?_ (by omega) ?_
  · intro z hz e
    have := h.largest.2 z hz e
    omega
  intro e
  have ee := e.2.2
  have f : at₂ a (p+1) (2*t+2) := ⟨e.1,e.2.1,by omega⟩
  rcases (prove_claim_8 k r par a h.valid t h.largest).1 (p+1) f with z | z
  · exact Or.inl z
  have w := h.two ⟨_,f,z⟩
  have := rowGap h.valid w.1 (show p < p+1 by omega) f.2.1
  rw [w.2.2,f.2.2] at this
  omega

theorem oneCopy (o : a.Pairwise before)
    (only : ∀ b, (u,b) ∈ a → b=d) : (parts a).count u ≤ 1 := by
  induction a with
  | nil => simp [parts]
  | cons x a ih =>
    obtain ⟨v,m⟩ := x
    obtain ⟨l,r⟩ := List.pairwise_cons.mp o
    by_cases eq : v=u
    · subst v
      have no : u ∉ parts a := by
        intro h
        obtain ⟨b,hb⟩ := inParts.mp h
        have lt : b < m := ((l _ hb).2.1 rfl).2
        have := only m (by simp)
        have := only b (List.mem_cons_of_mem _ hb)
        omega
      change List.count u (u :: parts a) ≤ 1
      simp [List.count_eq_zero_of_not_mem no]
    change List.count u (v :: parts a) ≤ 1
    simpa [List.count_cons,eq] using ih r (fun b hb => only b (List.mem_cons_of_mem _ hb))

theorem oddMaximum (h : ∃ z ∈ a, z.1%2=1) : ∃ t, lastOdd a t := by
  let S := (parts a).toFinset.filter (fun n => n%2=1)
  have ne : S.Nonempty := by
    obtain ⟨⟨x,d⟩,hx,f⟩ := h
    exact ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr (inParts.mpr ⟨d,hx⟩),f⟩⟩
  have hi := mem_filter.mp (S.max'_mem ne)
  let t := S.max' ne / 2
  have e : 2*t+1=S.max' ne := by
    have := hi.2
    unfold t
    omega
  refine ⟨t,e.symm ▸ List.mem_toFinset.mp hi.1,?_⟩
  rintro ⟨u,d⟩ hu f
  have b : u ∈ S := mem_filter.mpr ⟨List.mem_toFinset.mpr (inParts.mpr ⟨d,hu⟩),f⟩
  change u < 2*t+2
  have := S.le_max' u b
  omega

theorem uniqueAtIndex (c : C k r a) (l : at₂ a i u) (h : at₂ a j u) : i=j := by
  rcases lt_trichotomy i j with lt | e | gt
  · have := rowGap c l.1 lt h.2.1
    rw [l.2.2,h.2.2] at this
    omega
  · exact e
  have := rowGap c h.1 gt l.2.1
  rw [l.2.2,h.2.2] at this
  omega

theorem equalExists (c : C 3 3 a) (h : lastOdd a t) : ∃ p, EqualC 3 3 p t a := by
  have par : parameters 3 3 := ⟨le_rfl,le_rfl⟩
  have marks (v d : ℕ) (hv : (v,d) ∈ a) : d ≤ 2 := by
    have : d < 3 := (c.bounds _ hv).2.2.1
    omega
  have only (d : ℕ) (hd : (2*t+2,d) ∈ a) : d=2 := by
    obtain ⟨u,hu⟩ := inParts.mp h.1
    have lb := prove_claim_7 3 3 par a c t u d hu hd
    have pos : 0 < u := (c.bounds _ hu).2.1
    have := marks _ _ hd
    omega
  have two (z : 2*t+2 ∈ parts a) : (2*t+2,2) ∈ a := by
    obtain ⟨d,hd⟩ := inParts.mp z
    rwa [only d hd] at hd -- the mark is forced
  by_cases hit : ∃ i, at₂ a i (2*t+2)
  · obtain ⟨i,l⟩ := hit
    have lim := l.2.1
    have pos := l.1
    have same (s : ℤ) (hs : hasType a (2*t+2) s) : tag a i=s := by
      obtain ⟨j,w,z⟩ := hs
      rwa [uniqueAtIndex c l w]
    rcases (prove_claim_8 3 3 par a c t h).1 i l with z|z
    · refine ⟨i-1,c,h,marks _,by omega,?_,?_,?_,?_,fun g ng => (ng (two g)).elim⟩
      · by_cases n : i-1=0
        · exact Or.inl n
        have := rowGap c (show 0 < i-1 by omega) (show i-1 < i by omega) lim
        rw [l.2.2] at this
        exact Or.inr (by omega)
      · rw [Nat.sub_add_cancel pos,l.2.2]
      · intro _
        rw [Nat.sub_add_cancel pos]
        refine ⟨l,i,⟨pos,le_rfl,lim,by simp⟩,?_⟩
        rw [l.2.2]
        have x := oneCopy c.ordered only
        have y := List.count_pos_iff.mpr (inParts.mpr ⟨2,atMem l⟩)
        omega
      intro g
      have := same _ g
      omega
    refine ⟨i,c,h,marks _,lim,Or.inr l.2.2.ge,?_,?_,fun _ => l,fun g ng => (ng (two g)).elim⟩
    · by_cases le : i+1 ≤ n₂ a
      · have := rowGap c pos (show i < i+1 by omega) le
        rw [l.2.2] at this
        omega
      rw [valOut (by omega)]
      omega
    intro g
    have := same _ g
    omega
  let P := fun p => aboveAt a p (2*t+2)
  let p := Nat.findGreatest P (n₂ a)
  have le : p ≤ n₂ a := Nat.findGreatest_le _
  have b : P p := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from Or.inl rfl)
  have never (s : ℤ) (g : hasType a (2*t+2) s) : False :=
    hit (by obtain ⟨i,hi,_⟩ := g;exact ⟨i,hi⟩)
  refine ⟨p,c,h,marks _,le,b,?_,fun y => (never 0 y).elim,fun y => (never 2 y).elim,
    fun g ng => (ng (two g)).elim⟩
  by_cases w : p+1 ≤ n₂ a
  · have no : ¬P (p+1) := Nat.findGreatest_is_greatest (show p < p+1 by omega) w
    exact le_of_not_gt (fun f => no (Or.inr f.le))
  rw [valOut (by omega)]
  omega

theorem prove_claim_14 : claim_14 := by
  intro a c h
  obtain ⟨t,ht⟩ := oddMaximum h
  obtain ⟨p,hp⟩ := equalExists c ht
  have par : parameters 3 3 := ⟨le_rfl,le_rfl⟩
  have src : unionM (EqualC 3 3) (p+t) a := ⟨p,t,rfl,hp⟩
  refine ⟨p+t,src,?_⟩
  intro n dst
  have a1 := prove_claim_17 3 3 par _ a src
  have a2 := prove_claim_17 3 3 par _ a dst
  exact le_antisymm
    (le_of_not_gt fun lt => lt_irrefl _ ((a2 n).mp ((a1 n).mpr lt)))
    (le_of_not_gt fun lt => lt_irrefl _ ((a1 (p+t)).mp ((a2 (p+t)).mpr lt)))

theorem noTwo (h : Small k r p t a) (l : aboveAt a p (2*t+6))
    (y : (u,2) ∈ a) (hi : u < 2*t+6) : u ≤ 2*t := by
  obtain ⟨i,z,b,rfl⟩ := findVal y
  rcases le_or_gt i p with f|f
  · have := spanGap h.valid z f h.limit
    unfold aboveAt at l
    omega
  have := spanGap h.valid (show 0 < p+1 by omega) f b
  have := h.right
  omega

theorem atNext (h : Small k r p t a) (l : aboveAt a p (2*t+6))
    (y : (2*t,2) ∈ a) : at₂ a (p+1) (2*t) := by
  obtain ⟨i,g⟩ := findVal y
  have z := g.1
  have b := g.2.1
  have e := g.2.2
  rcases le_or_gt i p with f|f
  · have := spanGap h.valid z f h.limit
    unfold aboveAt at l
    omega
  have := spanGap h.valid (show 0 < p+1 by omega) f b
  have := h.right
  have : i=p+1 := by omega
  rwa [←this]

theorem matchRange (z : 0 < i) (lo : belowOdd a (val₂ a i)) :
    val₂ a i ≤ (start a i).2+2 ∧
    (val₂ a i = (start a i).2+2 → tag a i = 1) := by
  cases i with
  | zero => omega
  | succ i =>
    simp only [tag,start,lo,not_true_eq_false,ite_false]
    split_ifs <;> simp <;> omega

theorem selfTag (f : at₂ a i u) (lo : belowOdd a u) :
    tag a i = 3 ↔ (u,1) ∈ a := by
  cases i with
  | zero => exact False.elim ((Nat.lt_irrefl 0) f.1)
  | succ i =>
    simp only [tag,start,f.2.2,lo,not_true_eq_false,ite_false]
    split_ifs <;> simp_all

theorem upTag (lo : belowOdd a (val₂ a (i+1)))
    (plus : (val₂ a (i+1)+2,1) ∈ a) (free : (start a i).2 ≠ val₂ a (i+1)+2) :
    high a (i+1) := by
  simp only [high,tag,start,lo,not_true_eq_false,ite_false,plus,true_and]
  split <;> norm_num

theorem prove_claim_4 : claim_4 := by
  intro k r _ p t a h l
  have c := h.valid
  constructor
  · intro d hd
    by_contra bad
    have gt : 2 < d := by
      by_cases e : d=2
      · subst d
        have := noTwo h l hd (by omega)
        omega
      omega
    obtain ⟨x,hx,m,b⟩ := c.least _ hd 2 (by decide) gt
    change x ≤ 2*t+2 at m
    change 2*t+2 < x+2+(1-(2*t+2)%2) at b
    have := noTwo h l hx (by omega)
    have ex : x=2*t := by omega
    subst x
    have atn := atNext h l hx
    have lowN := h.down atn
    have below : belowOdd a (2*t) := by
      intro z hz ho
      have := h.odd z hz ho
      omega
    obtain ⟨y,hy,by₁,by₂⟩ := c.least _ hd 1 (by decide) (show 1 < d by omega)
    change y ≤ 2*t+2 at by₁
    change 2*t+2 < y+2+(1-(2*t+2)%2) at by₂
    have ne : y ≠ 2*t+1 := by
      intro e
      have : y < 2*t+1 := h.odd _ hy (by dsimp;omega)
      omega
    apply disjointTags lowN
    by_cases bot : y=2*t
    · rw [bot] at hy
      exact Or.inr ((selfTag atn below).mpr hy)
    have top : y=2*t+2 := by omega
    rw [top] at hy
    apply upTag
    · rwa [atn.2.2]
    · rwa [atn.2.2]
    rw [atn.2.2]
    rcases l with rfl|u
    · simp [start]
    by_cases z : p=0
    · subst p
      simp [start]
    have := (matchRange (show 0 < p by omega)
      (show belowOdd a (val₂ a p) from fun w hw e => (h.odd w hw e).trans_le (by omega))).1
    omega
  intro d hd
  by_contra bad
  by_cases e : d=2
  · subst d
    have := noTwo h l hd (by omega)
    omega
  obtain ⟨y,hy,m,b⟩ := c.least _ hd 2 (by decide) (show 2 < d by omega)
  change y ≤ 2*t+4 at m
  change 2*t+4 < y+2+(1-(2*t+4)%2) at b
  have := noTwo h l hy (by omega)
  omega

theorem prove_claim_5 : claim_5 := by
  rintro k r par p t a h l ⟨u,v⟩
  obtain ⟨d,hd⟩ := inParts.mp u
  obtain ⟨e,he⟩ := inParts.mp v
  obtain ⟨x,y⟩ := prove_claim_4 k r par p t a h l
  have ld : 0 < d := (h.valid.bounds _ hd).2.1
  have le : 0 < e := (h.valid.bounds _ he).2.1
  have := x d hd
  have := y e he
  have eq : e=d := by omega
  subst e
  have := separated h.valid he hd (by omega)
  omega

-- Above all odd parts, consecutive values in row two are separated by four.
theorem strideFour (c : C k r a) (z : 0 < i) (lt : i < j) (b : j ≤ n₂ a)
    (lo : belowOdd a (val₂ a j)) : val₂ a j + 4 ≤ val₂ a i := by
  have e : val₂ a j % 2 = 0 := by
    by_contra g
    have t : val₂ a j < val₂ a j := lo _ (valMem (by omega) b) (by dsimp;omega)
    omega
  have g := rowGap c z lt b
  have f : val₂ a i % 2 = 0 := by
    by_contra u
    have t : val₂ a i < val₂ a j := lo _ (valMem z (lt.le.trans b)) (by dsimp;omega)
    omega
  omega

theorem consecutive (c : C k r a) (x : at₂ a i (u+4)) (y : at₂ a j u)
    (lo : belowOdd a u) : i+1=j := by
  have hx := x.1
  have hy := y.1
  have xi := x.2.2
  have yj := y.2.2
  have ey : belowOdd a (val₂ a j) := yj.symm ▸ lo
  by_cases le : j ≤ i
  · have := spanGap c hy le x.2.1
    omega
  by_contra ne
  have := strideFour c (show 0 < i+1 by omega) (show i+1 < j by omega) y.2.1 ey
  have := rowGap c hx (show i < i+1 by omega) (by have := y.2.1;omega)
  omega

theorem blockFour (c : C k r a) (lo : belowOdd a (u+1)) (eu : u%2=0)
    (no : (u+2,d) ∉ a) (f : (u+4,v) ∈ a) (pd : 0 < d) (b : d < v) :
    (u+4,d) ∈ a := by
  obtain ⟨y,m,r,l⟩ := c.least _ f d pd b
  change y ≤ u+4 at r
  change u+4 < y+2+(1-(u+4)%2) at l
  have ne : y ≠ u+2 := fun e => no (e ▸ m)
  have od : y ≠ u+3 := by
    intro g
    have : y < u+1 := lo _ m (by dsimp;omega)
    omega
  have : y=u+4 := by omega
  rwa [this] at m

theorem prove_claim_6 : claim_6 := by
  intro k r _ p t a h y z
  let s := firstCl a p
  have cl : cluster a p s := by
    have non : {i | cluster a p i}.Nonempty :=
      ⟨p,⟨y.1,le_rfl,y.2.1,by simp⟩,fun j l u => by rw [le_antisymm u l]⟩
    exact Nat.sInf_mem non
  obtain ⟨⟨pos,lim,b,v⟩,tags⟩ := cl
  have e := y.2.2
  have m : s ≤ n₂ a := lim.trans b
  have below : belowOdd a (val₂ a s) := fun w hw f => (h.odd _ hw f).trans_le (by omega)
  have lo : belowOdd a (val₂ a s + 1) := fun w hw f => (below _ hw f).trans (by omega)
  have x1 : (val₂ a s,1) ∈ a :=
    (selfTag ⟨pos,m,rfl⟩ below).mp ((tags s le_rfl lim).trans z)
  have x2 := valMem pos m
  have c := h.valid
  have no (d) (u : (val₂ a s,d) ∈ a) : (val₂ a s+2,d) ∉ a := by
    intro w
    have := separated c w u (by omega)
    omega
  apply oneCopy (d := 1) c.ordered
  intro d hd
  change (val₂ a s+4,d) ∈ a at hd
  have pd : 0 < d := (c.bounds _ hd).2.1
  by_contra ne
  have n1 := blockFour c lo (by omega) (no 1 x1) hd (by decide) (by omega)
  have n2 : (val₂ a s+4,2) ∈ a := by
    by_cases eq : d=2
    · rwa [eq] at hd
    exact blockFour c lo (by omega) (no 2 x2) hd (by decide) (by omega)
  obtain ⟨i,w⟩ := findVal n2
  have succ := consecutive c w ⟨pos,m,rfl⟩ below
  have newTag : tag a i=3 :=
    (selfTag w (fun q hq h' => (below _ hq h').trans (by omega))).mpr n1
  have old : cluster a p i := by
    refine ⟨⟨w.1,by omega,b,?_⟩,?_⟩
    · rw [w.2.2]
      omega
    intro j le hj
    by_cases f : j=i
    · rw [f,newTag,z]
    exact tags j (by omega) hj
  have mn : s ≤ i := Nat.sInf_le (s := {i | cluster a p i}) old
  omega

theorem gapTotal (c : C k r a) (z : 0 < i) (l : i ≤ j) (b : j ≤ n₂ a)
    (lo : belowOdd a (val₂ a j)) : val₂ a j + 4*(j-i) ≤ val₂ a i := by
  induction j, l using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    have g := strideFour c (z.trans_le l) (show j < j+1 by omega) b lo
    have o : belowOdd a (val₂ a j) := fun w hw e => (lo w hw e).trans_le (by omega)
    have := ih (by omega) o
    omega

theorem chainNext (c : C k r a) (h : chainAt a i j)
    (lo : belowOdd a (val₂ a j)) (lt : i < j) :
    chainAt a (i+1) j ∧ val₂ a i = val₂ a (i+1)+4 := by
  obtain ⟨z,_,b,e⟩ := h
  have g := gapTotal c (show 0 < i+1 by omega) lt b lo
  have o : belowOdd a (val₂ a (i+1)) := fun w hw f => (lo w hw f).trans_le (by omega)
  have := strideFour c z (show i < i+1 by omega) (by omega) o
  exact ⟨⟨by omega,lt,b,by omega⟩,by omega⟩

theorem prove_claim_9 : claim_9 := by
  intro k r _ p t a h y s f
  have c := h.valid
  obtain ⟨⟨z,b,l,x⟩,lowS⟩ := f.1
  have e := y.2.2
  have lo : belowOdd a (val₂ a s) := fun w hw g => (h.largest.2 w hw g).trans_le (by omega)
  have hno : (val₂ a s,1) ∉ a :=
    fun hs => disjointTags lowS (Or.inr ((selfTag ⟨z,b.trans l,rfl⟩ lo).mpr hs))
  have no : val₂ a s + 2 ∉ parts a := by
    intro eq
    obtain ⟨d,hd⟩ := inParts.mp eq
    have pu : 0 < d := (c.bounds _ hd).2.1
    have one : (val₂ a s+2,1) ∈ a := by
      by_cases ed : d=1
      · rwa [ed] at hd
      obtain ⟨u,hu,le,r⟩ := c.least _ hd 1 (by decide) (show 1 < d by omega)
      change u ≤ val₂ a s+2 at le
      change val₂ a s+2 < u+2+(1-(val₂ a s+2)%2) at r
      have ne : u ≠ val₂ a s := fun e => hno (e ▸ hu)
      have ne' : u ≠ val₂ a s+1 := by
        intro g
        have : u < val₂ a s := lo _ hu (by dsimp;omega)
        omega
      have : u=val₂ a s+2 := by omega
      rwa [this] at hu
    have used : (start a (s-1)).2 = val₂ a s+2 := by
      by_contra ne
      apply disjointTags lowS
      have back : s-1+1=s := Nat.sub_add_cancel z
      have hl := upTag (a:=a) (i:=s-1) (by rwa [back]) (by rwa [back]) (by rwa [back])
      rwa [back] at hl
    have positive : 0 < s-1 := by
      by_contra bad
      rw [show s-1=0 by omega] at used
      simp [start] at used
    have gap := strideFour c positive (show s-1 < s by omega) (b.trans l) lo
    have bounds := matchRange positive
      (show belowOdd a (val₂ a (s-1)) from fun w hw g => (lo w hw g).trans_le (by omega))
    have prev : val₂ a (s-1) = val₂ a s+4 := by omega
    have tg : tag a (s-1)=1 := bounds.2 (by omega)
    have : s ≤ s-1 := f.2 (show chainAt a (s-1) (p+1) ∧ low a (s-1)
      from ⟨⟨positive,by omega,l,by omega⟩,Or.inr tg⟩)
    omega
  refine ⟨no,?_⟩
  have base : belowOdd a (val₂ a (p+1)) := by rw [e];exact h.largest.2
  intro i hi ci
  have induct (m : ℕ) (u : ℕ) (d : s=u+m) (w : chainAt a u (p+1)) :
      (val₂ a u+2,1) ∉ a ∧ (u<s → tag a u=3) := by
    induction m generalizing u with
    | zero =>
      have : u=s := by omega
      subst u
      exact ⟨fun hx => no (inParts.mpr ⟨1,hx⟩),fun le => (lt_irrefl _ le).elim⟩
    | succ m ih =>
      have pu := w.1
      obtain ⟨nxt,ex⟩ := chainNext c w base (by omega)
      have nm := (ih (u+1) (by omega) nxt).1
      have ev := nxt.2.2.2
      have old : (val₂ a (u+1)+4,2) ∈ a := by
        rw [←ex]
        exact valMem pu (by omega)
      have a1 := blockFour c (show belowOdd a (val₂ a (u+1)+1)
        from fun x hx g => (h.largest.2 x hx g).trans_le (by omega))
        (by omega) nm old (by decide) (by decide)
      rw [←ex] at a1
      constructor
      · intro up
        have := separated c up a1 (by omega)
        omega
      intro _
      exact (selfTag ⟨pu,by omega,rfl⟩
        (fun x hx g => (h.largest.2 x hx g).trans_le (by omega))).mpr a1
  exact (induct (s-i) i (by omega) ci).2 hi

-- §§2.3–2.4. Index all twelve pieces with the printed numbers.
def many (a : Shape) (v : ℕ) := ∃ d, 2 < d ∧ (v,d) ∈ a
def occurs (a : Shape) (i : ℕ) := val₂ a i + 2 ∈ parts a
def singleAt (a : Shape) (i : ℕ) := (parts a).count (val₂ a i) = 1
noncomputable def secondCl (a : Shape) (p : ℕ) := firstCl a (firstCl a p - 1)
def smallCase (p t : ℕ) (a : Shape) (j : ℕ) : Prop :=
  let b := 2*t+2
  let s := firstCl a p
  let x := val₂ a s
  let P := at₂ a p
  let T := tag a p
  match j with
  | 1 => aboveAt a p (b+4) ∧ (P (b+4) → high a p ∧ ¬many a (b+4))
  | 2 => P (b+4) ∧ b ∉ parts a ∧ (high a p → many a (b+4))
  | 3 => P (b+4) ∧ T=3 ∧ b ∈ parts a ∧ many a (b+4)
  | 4 => P (b+2) ∧ T=3 ∧ ¬many a (b+2)
  | 5 => P (b+2) ∧ T=3 ∧ many a (b+2)
  | 6 => P (b+2) ∧ T=1
  | 7 => P (b+2) ∧ T=2
  | 8 => P b ∧ T=2
  | 9 => P b ∧ T=3 ∧ x+4 ∉ parts a
  | 10 => P b ∧ T=3 ∧ x+4 ∈ parts a ∧ x+6 ∉ parts a
  | 11 => P b ∧ T=3 ∧ at₂ a (s-1) (x+6) ∧ tag a (s-1)=1
  | 12 => P b ∧ T=3 ∧ at₂ a (s-1) (x+6) ∧ tag a (s-1)=2
  | _ => False

noncomputable def insIdx (p t : ℕ) (a : Shape) (j : ℕ) :=
  if j ≤ 5 then 2*t+2 else
  if j ≤ 10 then val₂ a (firstCl a p) + (if j=6 then 0 else if j=10 then 4 else 2)
  else val₂ a (secondCl a p) + (if j=11 then 0 else 2)

def chain (a : Shape) (p i : ℕ) := chainAt a i p
def shifted (a : Shape) (p i : ℕ) :=
  0 < i ∧ i ≤ p ∧ p ≤ n₂ a ∧ val₂ a i = val₂ a p + 4*(p-i)+2
def onceIn (a : Shape) (p i : ℕ) := chain a p i ∧ singleAt a i
def hole (a : Shape) (p i : ℕ) := chain a p i ∧ ¬occurs a i
noncomputable def runStart (a : Shape) (p : ℕ) := sInf {i | chain a p i}
noncomputable def singleStart (a : Shape) (p : ℕ) := sInf {i | onceIn a p i}

def equalCase (p t : ℕ) (a : Shape) (j : ℕ) : Prop :=
  let b := 2*t+2
  let P := at₂ a p
  let Q := at₂ a (p+1) b
  let R := val₂ a (p+1) < b
  let T := tag a p
  let A := fun i => tag a i=3 ∧ occurs a i
  let B := ∃ i, hole a p i
  match j with
  | 1 => aboveAt a p (b+6)
  | 2 => P (b+4) ∧ high a p ∧ R ∧ (T=2 → ∀ i, chain a p i →
      2 ≤ (parts a).count (val₂ a i+2))
  | 3 => P (b+4) ∧ T=3 ∧ Q ∧ ∀ i, chain a p i → occurs a i
  | 4 => P (b+4) ∧ (T=1 ∨ T=2) ∧ R ∧
      (T=2 → ∃ i, chain a p i ∧ (parts a).count (val₂ a i+2)=1)
  | 5 => P (b+2) ∧ T=3 ∧ ∀ i, chain a p i → occurs a i
  | 6 => P (b+2) ∧ T=3 ∧ (2*t+1,1) ∈ a ∧ B
  | 7 => P (b+4) ∧ Q ∧ IsLeast {i | onceIn a (p+1) i} (p+1) ∧
      ∃ i, i < p+1 ∧ hole a (p+1) i
  | 8 => P (b+2) ∧ T=3 ∧ (2*t+1,2) ∈ a ∧ B
  | 9 => P b ∧ ∀ i, i < runStart a p → shifted a p i → A i
  | 10 => P (b+4) ∧ Q ∧ (∃ s, onceIn a p s) ∧
      ∀ i, i < singleStart a p → chain a p i → A i
  | 11 => P b ∧ ∃ i, i < runStart a p ∧ shifted a p i ∧ tag a i=3 ∧ ¬occurs a i
  | 12 => P (b+4) ∧ Q ∧ (∃ s, onceIn a p s) ∧
      ∃ i, i < singleStart a p ∧ hole a p i
  | _ => False

noncomputable def divIdx (p t : ℕ) (a : Shape) (j : ℕ) :=
  if j ≤ 5 then 2*t+2 else
  if j=9 then val₂ a (runStart a p)+2 else
  if j=10 then val₂ a (singleStart a p) else
  if j=11 then val₂ a (sInf {i | shifted a p i ∧ ¬occurs a i})
  else val₂ a (sInf {i | hole a p i})

def indexLaw (t j d : ℕ) (a : Shape) (equal : Bool) :=
  ¬(d ∈ parts a ∧ d+2 ∈ parts a) ∧
  (j ≤ 3 → (∀ v, (2*t+2,v) ∈ a → v = (if equal then 2 else 1)) ∧
    (∀ v, (2*t+4,v) ∈ a → v = 1) ∧ ¬(2*t+2 ∈ parts a ∧ 2*t+4 ∈ parts a)) ∧
  (4 ≤ j → j ≤ 5 → 2*t+2 ∉ parts a) ∧ (6 ≤ j → d+2 ∉ parts a)

def validCase (j : ℕ) := 1 ≤ j ∧ j ≤ 12

def claim_18 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a →
    (∃ j, validCase j ∧ smallCase p t a j) ∧
    ∀ j, validCase j → smallCase p t a j → indexLaw t j (insIdx p t a j) a false

def claim_19 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, EqualC k r p t a →
    (∃ j, validCase j ∧ equalCase p t a j) ∧
    ∀ j, validCase j → equalCase p t a j → indexLaw t j (divIdx p t a j) a true

-- Sections 2.5 and 3.1. Codes 1,2,3,4,5 stand for A₁,A₂,A₃,B,C.
def intervalAll (i j : ℕ) (P : ℕ → Prop) := ∀ b, i ≤ b → b ≤ j → P b
def blockKind (up : Bool) (a : Shape) (i j d : ℕ) :=
  let all := intervalAll i j
  let same := fun v => all fun h => tag a h=v
  let x := val₂ a i
  let y := val₂ a j
  chainAt a i j ∧
  if up then
    match d with
    | 1 => all fun h => tag a h=3 ∧ many a (val₂ a h)
    | 2 => same 1
    | 3 => same 2 ∧ singleAt a j
    | 4 => all fun h => tag a h=2 ∧ 2 ≤ (parts a).count (val₂ a h)
    | 5 => same 3 ∧ (parts a).count y=2
    | _ => False
  else
    match d with
    | 1 => all fun h => tag a h=3 ∧ occurs a h
    | 2 => same 3 ∧ ¬occurs a i ∧ (y-4,1) ∉ a
    | 3 => same 3 ∧ ¬occurs a i ∧ (y-4,1) ∈ a
    | 4 => all fun h => tag a h=2 ∧ 2 ≤ (parts a).count (val₂ a h+2)
    | 5 => (all fun h => tag a h=1 ∨ tag a h=2) ∧ (parts a).count (x+2) ≤ 1
    | _ => False

-- Each entry specifies both endpoints of its block and the type.
-- Greedy extension is toward index 1 for dilation, toward l for reduction.
abbrev Blocks := ℕ → ℕ × ℕ × ℕ
def layout (up : Bool) (a : Shape) (l : ℕ) (B : Blocks) :=
  ∀ h, 1 ≤ h → h ≤ l →
    ∃ i j d, B h = (i,j,d) ∧ i ≤ h ∧ h ≤ j ∧ j ≤ l ∧ blockKind up a i j d ∧
      (intervalAll i j fun r => B r = (i,j,d)) ∧
      if up then ∀ u v, blockKind up a u j v → i ≤ u
      else ∀ u v, u ≤ l → blockKind up a i u v → u ≤ j

def kindAt (up : Bool) (a : Shape) (l i d : ℕ) :=
  0 < i ∧ i ≤ l ∧ ∃ B, layout up a l B ∧ (B i).2.2=d
def lastKind (up : Bool) (a : Shape) (l d : ℕ) := kindAt up a l l d
def height (a : Shape) (x : ℕ) := ((row a 2).filter (x < ·)).length
noncomputable def I (p t : ℕ) (a : Shape) :=
  insIdx p t a (sInf {j | smallCase p t a j})
noncomputable def D (p t : ℕ) (a : Shape) :=
  divIdx p t a (sInf {j | equalCase p t a j})
noncomputable def cutI (p t : ℕ) (a : Shape) := height a (I p t a)
noncomputable def cutD (p t : ℕ) (a : Shape) := height a (D p t a)
def midCase (p t : ℕ) (a : Shape) (j : ℕ) : Prop :=
  let b := 2*t+2
  let L := cutI p t a
  let r := kindAt false a L p
  match j with
  | 1 => aboveAt a p (b+6)
  | 2 => at₂ a p (b+4) ∧ (r 1 ∨ r 2 ∨ r 4) ∧ b ∉ parts a
  | 3 => at₂ a p (b+4) ∧ r 1 ∧ b ∈ parts a
  | 4 => at₂ a p (b+4) ∧ r 5 ∧ b ∉ parts a
  | 5 => at₂ a p (b+2) ∧ r 1
  | _ => 6 ≤ j ∧ j ≤ 12 ∧ smallCase p t a j ∧ (at₂ a L (I p t a+4) → lastKind false a L 1)
def Mid (k r p t : ℕ) (a : Shape) :=
  Small k r p t a ∧ ∃ j, validCase j ∧ midCase p t a j

def claim_20 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a →
    let M := midCase p t a
    let S := smallCase p t a
    (∀ j, 1 ≤ j → j ≤ 5 → M j → Small k r p t a) ∧
    (M 1 → S 1) ∧ (M 2 → S 1 ∨ S 2) ∧ (M 3 → S 1 ∨ S 3) ∧
    (M 4 → S 1 ∨ S 2) ∧ (M 5 → S 4 ∨ S 5)

def claim_21 : Prop :=
  ∀ k r, parameters k r → ∀ p t, ∃ f : Shape → Shape,
    Set.BijOn f {a | Small k r p t a} {a | Mid k r p t a} ∧
    ∀ a, Small k r p t a → weight (f a) = weight a + 2*cutI p t a ∧ (f a).length = a.length

def incSize (p t : ℕ) (a b : Shape) :=
  weight b + 2*cutI p t a = weight a + 2*p+2*t+1 ∧ b.length=a.length+1
def decSize (p t : ℕ) (a b : Shape) :=
  weight b + 2*p+2*t+1 = weight a + 2*cutD p t a ∧ b.length+1=a.length

def claim_22 : Prop :=
  ∀ k r, parameters k r → ∀ p t, ∃ f : Shape → Shape,
    Set.BijOn f {a | Mid k r p t a} {a | EqualC k r p t a} ∧
    ∀ a, Mid k r p t a → incSize p t a (f a)

def claim_23 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Small k r p t a →
    let l := cutI p t a
    let d := I p t a
    let K := lastKind true a l
    let E := at₂ a l
    let S := smallCase p t a
    (E (d+2) ∨ E (d+4)) →
      (S 1 → E (2*t+6) ∧ (K 3 ∨ K 5)) ∧ (S 2 → E (2*t+6) ∧ (K 1 ∨ K 2 ∨ K 4)) ∧
      (S 3 → E (2*t+6) ∧ K 1) ∧ (S 4 → E (2*t+4) ∧ K 5) ∧
      (S 5 → E (2*t+4) ∧ K 1) ∧ (∀ j, 6 ≤ j → j ≤ 12 → S j → E (d+4) ∧ (K 1 ∨ K 5))

-- Forgetting the temporary marks and bars, every move replaces one
-- copy of each listed source by the corresponding target, then the
-- result is put in partition order with its own greedy marking.
def exchange (a b : Shape) (src dst : List ℕ) :=
  ∃ rest, (parts a).Perm (src ++ rest) ∧ (parts b).Perm (dst ++ rest)

def segment (f : ℕ → ℕ) (i j : ℕ) := (List.range' i (j+1-i)).map f

def dilation (a b : Shape) (l : ℕ) :=
  ∃ B, layout true a l B ∧
    let src := segment (fun i => if (B i).2.2=2 then val₂ a i-2 else val₂ a i) 1 l
    exchange a b src (src.map (· + 2))

def reduction (a b : Shape) (l : ℕ) :=
  ∃ B, layout false a l B ∧
    let dst := segment (fun i => if (B i).2.2=1 ∨ (B i).2.2=4 then val₂ a i else val₂ a i-2) 1 l
    exchange a b (dst.map (· + 2)) dst

def claim_24 : Prop :=
  ∀ k r, parameters k r → ∀ p t j, validCase j → ∀ a, Small k r p t a →
    smallCase p t a j → ∃ b, dilation a b (cutI p t a) ∧ Small k r p t b ∧
      midCase p t b j ∧ weight b = weight a + 2*cutI p t a ∧ b.length=a.length
def claim_25 : Prop :=
  ∀ k r, parameters k r → ∀ p t j, validCase j → ∀ a, Small k r p t a →
    midCase p t a j → ∃ b, reduction a b (cutI p t a) ∧ Small k r p t b ∧
      smallCase p t b j ∧ weight b + 2*cutI p t a = weight a ∧ b.length=a.length

def claim_26 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Mid k r p t a → (2*t,1) ∈ a → (2*t,2) ∉ a

-- All the changed even parts move by two. Marks distinguish copies
-- of the same size but do not change the output multiset.
noncomputable def insertSources (p j : ℕ) (a : Shape) :=
  let x := val₂ a
  let s := firstCl a p
  let q := secondCl a p
  let y := fun i => x i-2
  if j ≤ 5 then [] else
  if j=6 then segment y s p else
  if j ≤ 10 then segment x s p else
    segment x s p ++ segment (if j=11 then y else x) q (s-1)

noncomputable def sepTargets (p t j : ℕ) (a : Shape) :=
  let x := val₂ a
  let l := cutD p t a
  let y := fun i => x i-2
  let s := if j=11 then runStart a p else singleStart a p
  if j ≤ 5 then [] else
  if j ≤ 8 then segment y (l+1) p else
  if j=9 then segment x (l+1) p else
  if j=10 then segment x (l+2) (p+1) else
  if j=11 then segment x s p ++ segment y (l+1) (s-1)
  else segment x (s+1) (p+1) ++ segment y (l+1) (s-1)

def insertOdd (p t j : ℕ) (a b : Shape) :=
  let src := insertSources p j a
  exchange a b src ((2*t+1) :: src.map (· + 2))
def separateOdd (p t j : ℕ) (a b : Shape) :=
  let dst := sepTargets p t j a
  exchange a b ((2*t+1) :: dst.map (· + 2)) dst

def claim_27 : Prop :=
  ∀ k r, parameters k r → ∀ p t j, 1 ≤ j → j ≤ 5 →
    ∀ a, Small k r p t a → midCase p t a j →
      ∃ b, insertOdd p t j a b ∧ EqualC k r p t b ∧ equalCase p t b j ∧
        weight b = weight a + 2*t+1 ∧ b.length=a.length+1
def claim_28 : Prop :=
  ∀ k r, parameters k r → ∀ p t j, 6 ≤ j → j ≤ 12 →
    ∀ a, Small k r p t a → midCase p t a j →
      ∃ b, insertOdd p t j a b ∧ EqualC k r p t b ∧ equalCase p t b j ∧
        D p t b = I p t a ∧ incSize p t a b
def claim_29 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, Mid k r p t a →
    ∃ b, (∃ j, validCase j ∧ midCase p t a j ∧ insertOdd p t j a b) ∧
      EqualC k r p t b ∧ D p t b = I p t a ∧ incSize p t a b
def claim_30 : Prop :=
  ∀ k r, parameters k r → ∀ p t j, 1 ≤ j → j ≤ 5 →
    ∀ a, EqualC k r p t a → equalCase p t a j →
      ∃ b, separateOdd p t j a b ∧ Small k r p t b ∧ midCase p t b j ∧
        weight b + 2*t+1 = weight a ∧ b.length+1=a.length
def claim_31 : Prop :=
  ∀ k r, parameters k r → ∀ p t j, 6 ≤ j → j ≤ 12 →
    ∀ a, EqualC k r p t a → equalCase p t a j →
      ∃ b, separateOdd p t j a b ∧ Small k r p t b ∧ midCase p t b j ∧
        I p t b = D p t a ∧ decSize p t a b
def claim_32 : Prop :=
  ∀ k r, parameters k r → ∀ p t a, EqualC k r p t a →
    ∃ b, (∃ j, validCase j ∧ equalCase p t a j ∧ separateOdd p t j a b) ∧
      Mid k r p t b ∧ I p t b = D p t a ∧ decSize p t a b

theorem taggedA {l : ℕ} (r : kindAt false a l p 1) : tag a p = 3 := by
  obtain ⟨z,b,B,h,e⟩ := r
  obtain ⟨u,v,d,f,i,j,_,t,_⟩ := h p z b
  rw [f] at e
  change d=1 at e
  subst d
  have block : intervalAll u v (fun q => tag a q=3 ∧ occurs a q) := t.2
  exact (block p i j).1

theorem prove_claim_20 : claim_20 := by
  intro k r _ p t a h
  have either (e : at₂ a p (2*t+6)) (n : 2*t+2 ∉ parts a) :
      smallCase p t a 1 ∨ smallCase p t a 2 := by
    by_cases same : high a p ∧ ¬many a (2*t+6)
    · exact Or.inl ⟨Or.inr e.2.2.ge,fun _ => same⟩
    exact Or.inr ⟨e,n,fun high => Classical.byContradiction fun no => same ⟨high,no⟩⟩
  refine ⟨fun _ _ _ _ => h,?_,?_,?_,?_,?_⟩
  · intro z
    change aboveAt a p (2*t+8) at z
    unfold aboveAt at z
    constructor
    · change p=0 ∨ 2*t+6 ≤ val₂ a p
      omega
    intro e
    have := e.1
    have := e.2.2
    exfalso
    omega
  · rintro ⟨e,_,n⟩
    exact either e n
  · rintro ⟨e,r,w⟩
    by_cases large : many a (2*t+6)
    · exact Or.inr ⟨e,taggedA r,w,large⟩
    exact Or.inl ⟨Or.inr e.2.2.ge,fun _ => ⟨Or.inr (taggedA r),large⟩⟩
  · rintro ⟨e,_,n⟩
    exact either e n
  rintro ⟨e,r⟩
  by_cases large : many a (2*t+4)
  · exact Or.inr ⟨e,taggedA r,large⟩
  exact Or.inl ⟨e,taggedA r,large⟩

theorem prove_claim_26 : claim_26 := by
  rintro k r _ p t a ⟨h,_⟩ x y
  obtain ⟨i,f⟩ := findVal y
  have pos := f.1
  have e := f.2.2
  have l := h.left
  unfold aboveAt at l
  have eq : i=p+1 := by
    rcases le_or_gt i p with le|gt
    · have := spanGap h.valid pos le h.limit
      omega
    have := spanGap h.valid (show 0 < p+1 by omega) gt f.2.1
    have := h.right
    omega
  subst i
  have b : belowOdd a (2*t) := by
    intro w hw g
    have := h.odd w hw g
    omega
  exact disjointTags (h.down f) (Or.inr ((selfTag f b).mpr x))

end Audit.A8199
