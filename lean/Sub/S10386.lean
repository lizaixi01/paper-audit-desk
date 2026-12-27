import Mathlib
import Audit.A8255

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10386

open Audit.A8255 Finset PowerSeries Filter
open scoped Classical


-- The floor is at height zero. A tree admitted at height h has
-- h + abscissa strictly positive at every node. In particular the
-- series for left ternary trees is the one at height one.
variable {n m h : ℕ} {T U : Tree} {u v : Word} {i : Slot}

theorem trailBound28 (c : closed T) (hu : u ∈ T) : u.length < T.card := by
  suffices (range (u.length+1)).card ≤ T.card by simpa using this
  apply card_le_card_of_injOn (fun j => u.take j)
  · intro j _
    exact c (u.take j) (u.drop j) (by simpa using hu)
  intro i hi j hj e
  have ai := Nat.le_of_lt_succ (mem_range.mp hi)
  have aj := Nat.le_of_lt_succ (mem_range.mp hj)
  simpa [List.length_take, min_eq_left ai,min_eq_left aj] using congrArg List.length e

theorem alphaBound28 (u : Word) : -(u.length:ℤ) ≤ αx u := by
  induction u with
  | nil => simp [αx]
  | cons i u ih =>
    change -(u.length:ℤ) ≤ (List.map inc u).sum at ih
    cases i <;> simp [αx,inc] <;> omega

noncomputable def forest28 (n : ℕ) : Finset Tree := by
  letI : Fintype Slot := ⟨{.L,.M,.R},by intro x; cases x <;> simp⟩
  exact (List.finite_length_lt Slot n).toFinset.powerset.filter (fun T => T ∈ trees n)

theorem inForest28 : T ∈ forest28 n ↔ T ∈ trees n := by
  unfold forest28
  rw [mem_filter,and_iff_right_iff_imp]
  intro ht
  apply mem_powerset.mpr
  intro u hu
  rw [Set.Finite.mem_toFinset]
  change u.length < n
  rw [← ht.2]
  exact trailBound28 ht.1 hu

def high28 (h : ℕ) (T : Tree) := ∀ w ∈ T, 0 < (h:ℤ) + αx w
noncomputable def row28 (h n : ℕ) := (forest28 n).filter (high28 h)
theorem inRow28 : T ∈ row28 h n ↔ T ∈ trees n ∧ high28 h T := by
  rw [row28,mem_filter,inForest28]

theorem root28 (c : closed T) (k : 0 < T.card) : [] ∈ T := by
  obtain ⟨x,hx⟩ := card_pos.mp k
  exact c [] x hx

theorem emptyRow28 (h : ℕ) : row28 h 0 = {∅} := by
  ext T
  simp [inRow28,trees,closed,high28]
  aesop

theorem wall28 (n : ℕ) : row28 0 (n+1) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro T j
  obtain ⟨⟨ct,sz⟩,hi⟩ := inRow28.mp j
  have := hi [] (root28 ct (by omega))
  simp [αx] at this

theorem leftRow28 (n : ℕ) : (↑(row28 1 n) : Set Tree) = leftTrees n := by
  ext T
  change T ∈ row28 1 n ↔ T ∈ trees n ∧ noRight T
  rw [inRow28]
  apply and_congr_right
  intro _
  unfold high28 noRight
  simp only [Nat.cast_one]
  exact forall_congr' fun _ => forall_congr' fun _ => by omega

theorem stableRow28 (k : n ≤ h) : row28 h n = forest28 n := by
  ext T
  rw [inRow28,inForest28,and_iff_left_iff_imp]
  intro ht u hu
  have := trailBound28 ht.1 hu
  have := ht.2
  have := alphaBound28 u
  omega


-- Split just below the root. Tuples are in the order right, middle, left.
abbrev Three28 := Tree × Tree × Tree
def node28 (p : Three28) : Tree :=
  insert [] (p.1.image (List.cons .R) ∪
    (p.2.1.image (List.cons .M) ∪ p.2.2.image (List.cons .L)))
def child28 (p : Three28) : Slot → Tree
  | .R => p.1
  | .M => p.2.1
  | .L => p.2.2

theorem childMem28 (p : Three28) : i::u ∈ node28 p ↔ u ∈ child28 p i := by
  cases i <;> simp [node28,child28]

theorem inSub28 : u ∈ subT T i ↔ i::u ∈ T := by
  rw [subT,mem_image]
  constructor
  · rintro ⟨w,m,rfl⟩
    obtain ⟨h,k⟩ := mem_filter.mp m
    cases w with
    | nil => simp at k
    | cons j v =>
      simp at k
      subst i
      exact h
  exact fun j => ⟨_,mem_filter.mpr ⟨j,rfl⟩,rfl⟩

theorem rebuild28 (m : [] ∈ T) :
    node28 (subT T .R,subT T .M,subT T .L) = T := by
  ext w
  cases w with
  | nil => simp [node28,m]
  | cons i u => cases i <;> simp [childMem28,child28,inSub28]

theorem nodeInj28 : Function.Injective node28 := by
  have atChild (p : Three28) (i : Slot) : subT (node28 p) i = child28 p i := by
    ext w; rw [inSub28,childMem28]
  intro p t e
  have r (i : Slot) : child28 p i = child28 t i := by
    rw [← atChild,← atChild,e]
  exact Prod.ext (r .R) (Prod.ext (r .M) (r .L))

theorem sumNode28 (p : Three28) (f : Word → ℚ) :
    ∑ w ∈ node28 p, f w =
       f [] + ((∑ w ∈ p.1, f (.R::w)) +
         ((∑ w ∈ p.2.1, f (.M::w)) + ∑ w ∈ p.2.2, f (.L::w))) := by
  have dis (A B : Tree) (a b : Slot) (ne : a ≠ b) :
      Disjoint (A.image (List.cons a)) (B.image (List.cons b)) := by
    rw [disjoint_left]
    intro w x y
    obtain ⟨u,_,rfl⟩ := mem_image.mp x
    obtain ⟨v,_,h⟩ := mem_image.mp y
    exact ne (List.cons.inj h).1.symm
  have inj (a : Slot) : Function.Injective (List.cons (α:=Slot) a) :=
    fun _ _ t => (List.cons.inj t).2
  unfold node28
  rw [sum_insert (by simp),sum_union (disjoint_union_right.mpr
    ⟨dis _ _ _ _ (by decide),dis _ _ _ _ (by decide)⟩),sum_union (dis _ _ _ _ (by decide)),
    sum_image (inj _).injOn,sum_image (inj _).injOn,sum_image (inj _).injOn]

theorem nodeCard28 (p : Three28) : (node28 p).card = 1 + (p.1.card+(p.2.1.card+p.2.2.card)) := by
  have h := sumNode28 p (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

def qualified28 (h : ℕ) (T : Tree) := closed T ∧ high28 h T

theorem childQual28 (p : Three28) :
    qualified28 (h+1) (node28 p) ↔
      qualified28 h p.1 ∧ qualified28 (h+1) p.2.1 ∧ qualified28 (h+2) p.2.2 := by
  have dec : qualified28 (h+1) (node28 p) ↔
      ∀ i : Slot, ∀ u ∈ child28 p i,
        (∀ v w, u=v++w → v ∈ child28 p i) ∧ 0 < (h+1:ℕ) + αx (i::u) := by
    constructor
    · rintro ⟨c,b⟩ i u t
      have j := (childMem28 p).mpr t
      refine ⟨?_,b _ j⟩
      rintro v w rfl
      exact (childMem28 p).mp (c (i::v) w j)
    intro z
    constructor
    · intro v w j
      cases v with
      | nil => simp [node28]
      | cons i v =>
        exact (childMem28 p).mpr ((z i _ ((childMem28 p).mp j)).1 v w rfl)
    intro u j
    cases u with
    | nil => simp [αx]
    | cons i v => exact (z i _ ((childMem28 p).mp j)).2
  rw [dec]
  have step (a : ℕ) (j : Slot) (eq : (h:ℤ)+1+inc j = a) (W : Tree) :
      (∀ u ∈ W, (∀ v w, u=v++w → v ∈ W) ∧ 0 < (h+1:ℕ) + αx (j::u)) ↔ qualified28 a W := by
    have same (v : Word) : (h+1:ℕ) + αx (j::v) = (a:ℤ) + αx v := by
      simp only [αx,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]
      omega
    simp only [same]
    constructor
    · intro q
      exact ⟨fun u v k => (q _ k).1 u v rfl,fun u k => (q _ k).2⟩
    rintro ⟨c,b⟩ u m
    exact ⟨fun v w d => c v w (d ▸ m),b u m⟩
  have R := step h .R (by simp [inc]) p.1
  have M := step (h+1) .M (by simp [inc]) p.2.1
  have L := step (h+2) .L (by simp [inc]; omega) p.2.2
  exact ⟨fun o => ⟨R.mp (o .R),M.mp (o .M),L.mp (o .L)⟩,fun t i =>
    by cases i; exact L.mpr t.2.2; exact M.mpr t.2.1; exact R.mpr t.1⟩


-- Sum weights over ordered pairs, indexed by total size.
noncomputable def cut28 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (n : ℕ) : Finset (A × B) :=
  (antidiagonal n).biUnion (fun k => a k.1 ×ˢ b k.2)
def exactSize28 {A : Type} (a : ℕ → Finset A) := ∀ i j : ℕ, ∀ u, u ∈ a i → u ∈ a j → i=j
theorem exactRow28 (h : ℕ) : exactSize28 (row28 h) := by
  intro i j u x y
  exact (inRow28.mp x).1.2.symm.trans (inRow28.mp y).1.2

noncomputable def gen28 {A : Type} (a : ℕ → Finset A) (f : A → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ t ∈ a n, f t

theorem genPair28 {A B : Type} (a : ℕ → Finset A) (b : ℕ → Finset B)
    (ok : exactSize28 a) (f : A → ℚ) (g : B → ℚ) :
    gen28 (cut28 a b) (fun t => f t.1 * g t.2) = gen28 a f * gen28 b g := by
  apply PowerSeries.ext
  intro n
  have dis : (↑(antidiagonal n) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun k => a k.1 ×ˢ b k.2) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    have t := ok _ _ _ (mem_product.mp hx).1 (mem_product.mp hy).1
    have p := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    have q := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    exact ne (Prod.ext t (by omega))
  simp only [gen28,cut28,coeff_mul,coeff_mk,sum_biUnion dis,sum_product]
  exact sum_congr rfl (fun i _ => by rw [sum_mul]; simp only [mul_sum])

theorem inCut28 {A B : Type} {a : ℕ → Finset A} {b : ℕ → Finset B} {p : A × B} :
    p ∈ cut28 a b n ↔ ∃ i j : ℕ, i+j=n ∧ p.1 ∈ a i ∧ p.2 ∈ b j := by
  simp [cut28,mem_biUnion,Prod.exists,Finset.HasAntidiagonal.mem_antidiagonal]

noncomputable def triple28 (h : ℕ) :=
  cut28 (row28 h) (cut28 (row28 (h+1)) (row28 (h+2)))

theorem tripleGen28 (h : ℕ) (f g k : Tree → ℚ) :
    gen28 (triple28 h) (fun p => f p.1 * (g p.2.1 * k p.2.2)) =
      gen28 (row28 h) f * (gen28 (row28 (h+1)) g * gen28 (row28 (h+2)) k) := by
  rw [← genPair28 _ _ (exactRow28 (h+1)),← genPair28 _ _ (exactRow28 h)]
  rfl

theorem nodeMem28 (p : Three28) :
    node28 p ∈ row28 (h+1) (n+1) ↔ p ∈ triple28 h n := by
  rw [triple28,inCut28,inRow28]
  constructor
  · rintro ⟨⟨cl,sz⟩,hi⟩
    rw [nodeCard28] at sz
    obtain ⟨⟨cr,hr⟩,⟨cm,hm⟩,⟨cl,hl⟩⟩ := (childQual28 p).mp ⟨cl,hi⟩
    exact ⟨p.1.card,p.2.1.card+p.2.2.card,by omega,inRow28.mpr ⟨⟨cr,rfl⟩,hr⟩,
      inCut28.mpr ⟨_,_,rfl,inRow28.mpr ⟨⟨cm,rfl⟩,hm⟩,inRow28.mpr ⟨⟨cl,rfl⟩,hl⟩⟩⟩
  rintro ⟨i,j,e,w,y⟩
  obtain ⟨k,l,eq,t,u⟩ := inCut28.mp y
  obtain ⟨⟨cr,sr⟩,hr⟩ := inRow28.mp w
  obtain ⟨⟨cm,sm⟩,hm⟩ := inRow28.mp t
  obtain ⟨⟨cl,sl⟩,hl⟩ := inRow28.mp u
  obtain ⟨c,h⟩ := (childQual28 p).mpr ⟨⟨cr,hr⟩,⟨cm,hm⟩,⟨cl,hl⟩⟩
  exact ⟨⟨c,by rw [nodeCard28]; omega⟩,h⟩

theorem rowSucc28 (h n : ℕ) : row28 (h+1) (n+1) = (triple28 h n).image node28 := by
  ext T
  rw [mem_image]
  constructor
  · intro t
    obtain ⟨⟨c,s⟩,_⟩ := inRow28.mp t
    have b := rebuild28 (root28 c (by omega))
    exact ⟨_,(nodeMem28 _).mp (by rw [b]; exact t),b⟩
  rintro ⟨p,g,rfl⟩
  exact (nodeMem28 _).mpr g


-- Weights +1 and -1 on even and odd abscissas. Both outer child
-- subtrees reverse signs. Middle edges keep the weight unchanged.
def weight28 (w : Word) : ℚ := if αx w % 2 = 0 then 1 else -1
def balance28 (T : Tree) := ∑ w ∈ T, weight28 w

theorem balanceNode28 (p : Three28) :
    balance28 (node28 p) = 1 - balance28 p.1 + balance28 p.2.1 - balance28 p.2.2 := by
  have outer (d : Slot) (nd : d ≠ .M) (w : Word) :
      weight28 (d::w) = -weight28 w := by
    have h : αx (d::w) = inc d + αx w := by simp [αx]
    have ne : inc d = 1 ∨ inc d = -1 := by cases d <;> simp_all [inc]
    unfold weight28
    split_ifs <;> first | omega | norm_num
  have middle (w : Word) : weight28 (.M::w) = weight28 w := by simp [weight28,αx,inc]
  have root : weight28 [] = 1 := by simp [weight28,αx]
  unfold balance28
  rw [sumNode28]
  simp only [root,outer .L (by decide),outer .R (by decide),middle,sum_neg_distrib]
  ring

noncomputable def mass28 (h : ℕ) := gen28 (row28 h) (fun _ => 1)
noncomputable def delta28 (h : ℕ) := gen28 (row28 h) balance28
noncomputable def allMass28 := gen28 forest28 (fun _ => 1)
noncomputable def allDelta28 := gen28 forest28 balance28

theorem rowSeries28 (h : ℕ) (f : Tree → ℚ) :
    gen28 (row28 (h+1)) f = C (f ∅) + X * gen28 (triple28 h) (fun p => f (node28 p)) := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp [gen28,emptyRow28]
  simp only [gen28,map_add,coeff_C,coeff_succ_X_mul,coeff_mk,rowSucc28,
    sum_image nodeInj28.injOn,Nat.succ_ne_zero,ite_false,zero_add]

theorem wallSeries28 : mass28 0 = 1 ∧ delta28 0 = 0 := by
  constructor <;> apply PowerSeries.ext <;> rintro (_|n) <;>
    simp [mass28,delta28,gen28,emptyRow28,wall28,balance28]

theorem massRec28 (h : ℕ) :
    mass28 (h+1) = 1 + X * (mass28 h * (mass28 (h+1) * mass28 (h+2))) := by
  unfold mass28
  rw [← tripleGen28,rowSeries28]
  simp

theorem deltaRec28 (h : ℕ) :
    delta28 (h+1) = X * (mass28 h * (mass28 (h+1) * mass28 (h+2))
      - delta28 h * (mass28 (h+1) * mass28 (h+2))
      + mass28 h * (delta28 (h+1) * mass28 (h+2))
      - mass28 h * (mass28 (h+1) * delta28 (h+2))) := by
  unfold mass28 delta28
  rw [← tripleGen28,← tripleGen28,← tripleGen28,← tripleGen28,rowSeries28]
  have e : balance28 ∅ = 0 := by simp [balance28]
  rw [e,map_zero,zero_add]
  congr 1
  apply PowerSeries.ext
  intro n
  simp only [gen28,map_sub,map_add,coeff_mk,balanceNode28,
    sum_sub_distrib,sum_add_distrib,one_mul,mul_one]


-- Coefficient agreement through degree n can be checked at any
-- height at least n. No analytic convergence hypothesis is needed.
def same28 (n : ℕ) (f g : PowerSeries ℚ) := ∀ i ≤ n, coeff i f = coeff i g

variable {p q t s : PowerSeries ℚ}
theorem keep28 (n : ℕ) (p : PowerSeries ℚ) : same28 n p p := fun _ _ => rfl
theorem same28.add (h : same28 n p q) (k : same28 n t s) : same28 n (p+t) (q+s) := by
  intro i j
  rw [map_add,map_add,h i j,k i j]
theorem same28.sub (h : same28 n p q) (k : same28 n t s) : same28 n (p-t) (q-s) := by
  intro i j
  rw [map_sub,map_sub,h i j,k i j]
theorem same28.mul (h : same28 n p q) (k : same28 n t s) : same28 n (p*t) (q*s) := by
  intro i j
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro r hr
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
  rw [h r.1 (by omega),k r.2 (by omega)]

theorem massSame28 (d : n ≤ h) : same28 n (mass28 h) allMass28 := by
  intro i j
  simp only [mass28,gen28,allMass28,coeff_mk,stableRow28 (j.trans d)]

theorem deltaSame28 (d : n ≤ h) : same28 n (delta28 h) allDelta28 := by
  intro i j
  simp only [delta28,gen28,allDelta28,coeff_mk,stableRow28 (j.trans d)]

theorem forestRec28 :
    allMass28 = 1 + X * (allMass28 * (allMass28 * allMass28)) := by
  apply PowerSeries.ext
  intro n
  have a := massSame28 (le_refl n)
  have b := massSame28 (show n ≤ n+1 by omega)
  have c := massSame28 (show n ≤ n+2 by omega)
  rw [← b n le_rfl,massRec28 n]
  exact ((keep28 n 1).add ((keep28 n X).mul (a.mul (b.mul c)))) n le_rfl

-- The first expression is invariant under a shift in height. The
-- analogous signed first variation changes sign at each shift.
noncomputable def first28 (a b c : PowerSeries ℚ) := b + a - (a-1)*c
noncomputable def second28 (a b c i j k : PowerSeries ℚ) :=
  j-b-i+a-(a-1-i)*c+(a-1)*k

noncomputable def invariant28 (h : ℕ) :=
  first28 (mass28 h) (mass28 (h+1)) (mass28 (h+2))
noncomputable def alternating28 (h : ℕ) :=
  second28 (mass28 h) (mass28 (h+1)) (mass28 (h+2))
    (delta28 h) (delta28 (h+1)) (delta28 (h+2))

theorem fixed28 (h : ℕ) : invariant28 0 = invariant28 h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [ih]
    unfold invariant28 first28
    linear_combination mass28 (h+3) * massRec28 h - mass28 h * massRec28 (h+1)

theorem shift28 (h : ℕ) : alternating28 h + alternating28 (h+1) = 0 := by
  unfold alternating28 second28
  linear_combination (delta28 h-mass28 h) * massRec28 (h+1) +
    mass28 h * deltaRec28 (h+1) + (delta28 (h+3)-mass28 (h+3)) * massRec28 h +
    mass28 (h+3) * deltaRec28 h

theorem sameSecond28 (nh : n ≤ h) :
    same28 n (alternating28 h)
      (second28 allMass28 allMass28 allMass28 allDelta28 allDelta28 allDelta28) := by
  have a := massSame28 nh
  have b := massSame28 (show n ≤ h+1 by omega)
  have c := massSame28 (show n ≤ h+2 by omega)
  have i := deltaSame28 nh
  have j := deltaSame28 (show n ≤ h+1 by omega)
  have k := deltaSame28 (show n ≤ h+2 by omega)
  have l := a.sub (keep28 n 1)
  exact (((((j.sub b).sub i).add a).sub ((l.sub i).mul c)).add (l.mul k))

theorem alternatingZero28 : alternating28 0 = 0 := by
  apply PowerSeries.ext
  intro n
  have vanish (h : ℕ) : coeff n (alternating28 h) = 0 → coeff n (alternating28 0) = 0 := by
    induction h with
    | zero => exact id
    | succ h ih =>
      intro e
      apply ih
      have z := congrArg (coeff (R:=ℚ) n) (shift28 h)
      rwa [map_add,e,add_zero,map_zero] at z
  rw [map_zero]
  apply vanish n
  have same := ((sameSecond28 (le_refl n)) n le_rfl).trans
    ((sameSecond28 (show n ≤ n+1 by omega)) n le_rfl).symm
  have z := congrArg (coeff (R:=ℚ) n) (shift28 n)
  rw [map_add,map_zero] at z
  linarith

theorem balanceSeries28 : delta28 1 = mass28 1 - 1 := by
  have z := alternatingZero28
  unfold alternating28 second28 at z
  rw [wallSeries28.1,wallSeries28.2] at z
  linear_combination z

theorem leftSeries28 : mass28 1 = allMass28 + allMass28 - (allMass28-1)*allMass28 - 1 := by
  have eq : invariant28 0 = first28 allMass28 allMass28 allMass28 := by
    apply PowerSeries.ext
    intro n
    rw [fixed28 n]
    have a := massSame28 (le_refl n)
    have b := massSame28 (show n ≤ n+1 by omega)
    have c := massSame28 (show n ≤ n+2 by omega)
    exact ((b.add a).sub ((a.sub (keep28 n 1)).mul c)) n le_rfl
  unfold invariant28 first28 at eq
  rw [wallSeries28.1] at eq
  linear_combination eq


-- One more than the number of ways to point a left tree accounts
-- for two copies of the class of all trees, in every positive size.
theorem pointingSeries28 :
    X * PowerSeries.derivative (mass28 1) + mass28 1 + 1 = allMass28 + allMass28 := by
  have d := congrArg PowerSeries.derivative forestRec28
  rw [leftSeries28]
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,PowerSeries.derivative_one,
    PowerSeries.derivative_X] at d ⊢
  linear_combination X * allMass28 * d -
    (3 * X * PowerSeries.derivative allMass28 + allMass28) * forestRec28

theorem ratio28 (n : ℕ) (hn : 1 ≤ n) :
    ((n:ℚ)+1)*(row28 1 n).card = 2*(forest28 n).card := by
  cases n with
  | zero => omega
  | succ k =>
    have r := congrArg (coeff (R:=ℚ) (k+1)) pointingSeries28
    simp only [map_add,coeff_succ_X_mul,coeff_derivative,coeff_one,Nat.succ_ne_zero,ite_false,
      mass28,allMass28,gen28,coeff_mk,sum_const,nsmul_eq_mul,mul_one] at r
    push_cast
    linarith

theorem difference28 (n : ℕ) (hn : 1 ≤ n) :
    ∑ T ∈ row28 1 n, balance28 T = ((row28 1 n).card:ℚ) := by
  have b := congrArg (coeff (R:=ℚ) n) balanceSeries28
  simpa [map_sub,coeff_one,show n ≠ 0 by omega,delta28,mass28,gen28] using b


noncomputable def color28 (p : ℕ) (T : Tree) := T.filter (fun w => αx w % 2 = (p:ℤ))
noncomputable def points28 (n p : ℕ) :=
  (row28 1 n).biUnion (fun T => ({T} : Finset Tree) ×ˢ color28 p T)

theorem pointSet28 (n p : ℕ) :
    (↑(points28 n p) : Set (Tree × Word)) = pointedLeft n p := by
  ext ⟨T,w⟩
  change (T,w) ∈ points28 n p ↔ T ∈ leftTrees n ∧ w ∈ T ∧ αx w % 2 = (p:ℤ)
  rw [← leftRow28]
  simp [points28,color28,and_assoc]

theorem pointCard28 (n p : ℕ) :
    (points28 n p).card = ∑ T ∈ row28 1 n, (color28 p T).card := by
  unfold points28
  rw [card_biUnion]
  · simp
  intro T _ U _ ne
  apply disjoint_left.mpr
  rintro ⟨t,u⟩ j k
  exact ne ((mem_singleton.mp (mem_product.mp j).1).symm.trans
    (mem_singleton.mp (mem_product.mp k).1))

theorem colors28 (T : Tree) :
    (color28 0 T).card + (color28 1 T).card = T.card ∧
    balance28 T = ((color28 0 T).card:ℚ) - (color28 1 T).card := by
  constructor
  · have same : color28 1 T = T.filter (fun w => ¬ αx w % 2 = (↑(0:ℕ):ℤ)) := by
      ext w
      simp only [color28,mem_filter,Nat.cast_zero,Nat.cast_one]
      apply and_congr_right
      intro _
      omega
    rw [same]
    exact card_filter_add_card_filter_not _
  unfold color28 balance28
  rw [card_filter,card_filter]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold weight28
  split_ifs <;> first | omega | norm_num

theorem pointSum28 (n : ℕ) :
    (points28 n 0).card + (points28 n 1).card = n * (row28 1 n).card := by
  rw [pointCard28,pointCard28,← sum_add_distrib]
  have c : ∀ T ∈ row28 1 n, (color28 0 T).card + (color28 1 T).card = n :=
    fun T m => (colors28 T).1.trans (inRow28.mp m).1.2
  rw [sum_congr rfl c]
  simp [mul_comm]

theorem pointDiff28 (n : ℕ) (hn : 1 ≤ n) :
    (points28 n 0).card = (points28 n 1).card + (row28 1 n).card := by
  apply Nat.cast_injective (R:=ℚ)
  rw [pointCard28,pointCard28,Nat.cast_add,← sub_eq_iff_eq_add',
    ← difference28 n hn,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun T _ => (colors28 T).2.symm)

theorem prove_claim_28 : Audit.A8255.claim_28 := by
  intro n hn
  have fc : (↑(forest28 n) : Set Tree) = trees n := Set.ext fun _ => inForest28
  have incl : row28 1 n ⊆ forest28 n := filter_subset _ _
  have sum := pointSum28 n
  have diff := pointDiff28 n hn
  have ratio : (n+1)*(row28 1 n).card = 2*(forest28 n).card := by
    exact_mod_cast ratio28 n hn
  have total := card_sdiff_add_card_eq_card incl
  rw [← pointSet28,← pointSet28,← leftRow28,← fc,← coe_sdiff]
  refine ⟨⟨equivOfCardEq ?_⟩,⟨equivOfCardEq ?_⟩,?_⟩
  · rw [add_mul,one_mul] at ratio
    omega
  · rw [add_mul,one_mul] at ratio
    omega
  simp only [Nat.card_coe_set_eq,Set.ncard_coe_finset]
  exact ratio

end Sub.S10386
