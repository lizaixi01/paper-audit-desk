import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8132

open Finset Filter
open scoped Classical

abbrev Part := Nat.Partition
abbrev FlagSet := Finset ℕ
abbrev Marked (n : ℕ) := Σ _ : Part n, FlagSet
variable {n : ℕ}

-- A choice of sizes to overline determines the overpartition uniquely.
-- Exactly one copy of each chosen size receives the mark.
def supportP (p : Part n) := p.parts.toFinset
noncomputable def allMarked (n : ℕ) : Finset (Marked n) :=
  univ.sigma fun p => (supportP p).powerset
def copies (p : Part n) (s : FlagSet) (x : ℕ) := p.parts.count x - if x ∈ s then 1 else 0
def plain (p : Part n) (s : FlagSet) := (supportP p).filter fun x => 0 < copies p s x

-- true counts towards larger sizes (threshold = minimum of the other kind).
-- false counts towards smaller sizes (threshold = maximum).
-- The empty comparison class qualifies every part, as prescribed by the
-- respective conventions of zero and positive infinity.
def precedes (up : Bool) (x y : ℕ) := if up then x ≤ y else y ≤ x
def meets (up strict : Bool) (s : FlagSet) (y : ℕ) :=
  s = ∅ ∨ ∃ x ∈ s, precedes up x y ∧ (strict = true → x ≠ y)
noncomputable def nStat (up strict : Bool) (z : Marked n) :=
  ∑ y ∈ supportP z.1, if meets up strict z.2 y then copies z.1 z.2 y else 0
noncomputable def oStat (up strict : Bool) (z : Marked n) :=
  (z.2.filter (meets up strict (plain z.1 z.2))).card
def hasN (z : Marked n) := (plain z.1 z.2).Nonempty
def hasO (z : Marked n) := z.2.Nonempty
def signP (i : ℕ) : ℤ := (-1)^i
noncomputable def pc {α : Type} [Fintype α] (P : α → Prop) : ℤ :=
  ((univ.filter P).card:ℤ)
noncomputable def mc (n : ℕ) (P : Marked n → Prop) : ℤ :=
  (((allMarked n).filter P).card:ℤ)

-- A signed sum is the number with even statistic minus the number with odd.
-- The last parameter restricts to overpartitions with the other kind present.
noncomputable def nDiff (n : ℕ) (up strict restrict : Bool) : ℤ :=
  ∑ z ∈ allMarked n, if restrict = true → hasO z then signP (nStat up strict z) else 0
noncomputable def oDiff (n : ℕ) (up strict restrict : Bool) : ℤ :=
  ∑ z ∈ allMarked n, if restrict = true → hasN z then signP (oStat up strict z) else 0

def edgeSize (up : Bool) (p : Part n) (a : ℕ) :=
  a ∈ supportP p ∧ ∀ x ∈ supportP p, precedes up x a
def edgeCount (up : Bool) (p : Part n) (r : ℕ) :=
  ∃ a, edgeSize up p a ∧ p.parts.count a % 2 = r
def mixedEnd (p : Part n) (i j : ℕ) :=
  ∃ a b, edgeSize true p a ∧ edgeSize false p b ∧ a%2=i ∧ b%2=j
def doubleCount (p : Part n) (i : ℕ) :=
  ∃ a, edgeSize false p a ∧ p.parts.count a % 2 = i ∧
    (p.parts.card - p.parts.count a)%2 = 1
-- All ordinary parts have one common extreme size; the other parts
-- may include another marked copy of this same size.
def specialH (up : Bool) (z : Marked n) :=
  ∃ a, edgeSize up z.1 a ∧ plain z.1 z.2 = {a}

noncomputable def partNum (n : ℕ) : ℤ := Fintype.card (Part n)
noncomputable def evenNum (n : ℕ) := pc (fun p : Part n => p.parts.card % 2 = 0)
noncomputable def distinctNum (n : ℕ) := pc (fun p : Part n => p.parts.Nodup)
noncomputable def distinctEven (n : ℕ) :=
  pc (fun p : Part n => p.parts.Nodup ∧ p.parts.card % 2 = 0)

def selected (p : Part n) (r : ℕ) := p.parts.filter fun x => x%2 = r
def sepData (de do' : Bool) (p : Part n) :=
  (selected p 1) ≠ 0 ∧ (de = true → (selected p 0).Nodup) ∧
    (do' = true → (selected p 1).Nodup)
noncomputable def sepNum (de do' : Bool) (n : ℕ) :=
  pc (fun p : Part n => sepData de do' p ∧ ∀ x ∈ selected p 0, ∀ y ∈ selected p 1, x < y)

-- Analytic q-series. Products start at j=0. In (1.3) we combine the
-- two powers of q, including the removable value at the origin.
noncomputable def pochTerm (a q : ℂ) (j : ℕ) := 1-a*q^j
noncomputable def gf (de do' : Bool) (q : ℂ) (n : ℕ) :=
  (sepNum de do' (n+1) : ℂ) * q^(n+1)
noncomputable def duTerm (q : ℂ) (j : ℕ) :=
  let m := j+1
  (∑ i ∈ Icc 1 m, q^(m^2+m-i^2)) / ∏ i ∈ Icc 1 m, (1-q^(2*i))

def claim_1 : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → ∃ (D O E A B : ℂ),
    HasProd (pochTerm (q^2) (q^2)) D ∧ D ≠ 0 ∧
    HasProd (pochTerm (-q) (q^2)) O ∧ HasProd (pochTerm (-(q^2)) (q^2)) E ∧
    HasSum (fun i : ℕ => q^((i+1)^2)) A ∧ HasSum (duTerm q) B ∧
    HasSum (gf false false q) (q / ((1-q)*D)) ∧
    HasSum (gf false true q) (A/D) ∧
    HasSum (gf true false q) B ∧
    HasSum (gf true true q) ((O-E)/(1-q))

def claim_2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    nDiff n true false false = 2*(pc (fun p : Part n => mixedEnd p 0 1) -
      pc (fun p : Part n => mixedEnd p 1 0)) ∧
    nDiff n true true false = 2*evenNum n ∧
    oDiff n true false true = distinctNum n ∧
    oDiff n true true true = mc n (specialH true)

def claim_3 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    nDiff n true false true =
      pc (fun p : Part n => edgeCount true p 1) - pc (fun p : Part n => edgeCount true p 0) ∧
    nDiff n true true true = partNum n ∧
    oDiff n true false false = 2*distinctEven n ∧
    oDiff n true true false = 2*mc n (fun z => specialH true z ∧ z.2.card%2=1)

def claim_4 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (0 ≤ nDiff n true false true ∧ (n≠2 → 0 < nDiff n true false true)) ∧
    0 < nDiff n true true true ∧
    (0 ≤ oDiff n true false false ∧ (3 ≤ n → 0 < oDiff n true false false)) ∧
    (0 ≤ oDiff n true true false ∧ (2 ≤ n → 0 < oDiff n true true false))

def claim_5 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    oDiff n false false false = 2*distinctEven n ∧
    oDiff n false false true = distinctNum n ∧
    oDiff n false true false = 2*mc n (fun z => specialH false z ∧ z.2.card%2=1) ∧
    oDiff n false true true = mc n (specialH false) ∧
    nDiff n false false false = 2*(pc (fun p : Part n => doubleCount p 1) -
      pc (fun p : Part n => doubleCount p 0)) ∧
    nDiff n false false true =
      pc (fun p : Part n => edgeCount false p 1) - pc (fun p : Part n => edgeCount false p 0) ∧
    nDiff n false true false = 2*evenNum n ∧
    nDiff n false true true = partNum n

def parityMatch (n : ℕ) (s : Marked n → Prop) (f g : Marked n → ℕ) :=
  ∀ i : ℕ, i < 2 → mc n (fun z => s z ∧ f z % 2 = i) = mc n (fun z => s z ∧ g z % 2 = i)

def claim_6 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    parityMatch n (fun _ => True) (oStat true false) (oStat false false) ∧
    parityMatch n hasN (oStat true false) (oStat false false)

def claim_7 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    parityMatch n (fun _ => True) (nStat true true) (nStat false true) ∧
    parityMatch n hasO (nStat true true) (nStat false true)

-- The statistic in Theorem 1.8 uses the smallest odd part. Unlike the
-- separated classes, even parts need not lie below that part.
noncomputable def crossingCount (p : Part n) :=
  ((selected p 0).filter fun x => ∃ y ∈ selected p 1, y < x).card
noncomputable def eo (n : ℕ) (de do' : Bool) : ℤ :=
  ∑ p : Part n, if sepData de do' p then signP (crossingCount p) else 0
noncomputable def pairCard (n : ℕ) (P : Multiset ℕ → Multiset ℕ → Prop) : ℤ :=
  ∑ i ∈ range (n+1), pc (fun ab : Part i × Part (n-i) => P ab.1.parts ab.2.parts)
def twoEvens (a b : Multiset ℕ) :=
  a.Nodup ∧ (∀ x ∈ a, x%2=0) ∧ (∃ y ∈ b, y%2=1) ∧
    (∀ y ∈ b, y%2=0 → y%4=0) ∧ ∀ y ∈ b, y%2=1 → y=2*a.card+1
def udPair (r : ℕ) (a b : Multiset ℕ) :=
  (∀ x ∈ a, x%2=0) ∧ b.Nodup ∧ (∀ y ∈ b, y%2=1) ∧
  ∃ m ∈ b, (∀ j ∈ b, j ≤ m) ∧ ((m+1)/2+b.card)%2=r
def duLast (p : Part n) :=
  ∃ j a, p.parts = j ::ₘ a ∧ a.Nodup ∧ ∀ x ∈ a, x%2=0 ∧ 2*j < x
def allOdds (p : Part n) :=
  p.parts.Nodup ∧ ∃ m ∈ selected p 1,
    (∀ x, x%2=1 → (x ∈ p.parts ↔ x ≤ m)) ∧ ∀ y ∈ selected p 0, m+1 < y

def claim_8 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    eo n false false = pairCard n twoEvens ∧
    (∀ r : ℕ, r < 2 → pc (fun p : Part n => sepData false true p ∧ crossingCount p % 2 = r)
      = pairCard n (udPair r)) ∧
    eo n true false = pc (fun p : Part n => duLast p) ∧
    eo n true true = pc (fun p : Part n => allOdds p)

def claim_9 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ φ : Marked n → Marked n,
    (∀ z ∈ allMarked n, φ z ∈ allMarked n ∧ φ (φ z) = z) ∧
    (∀ z ∈ allMarked n, hasN z → hasN (φ z)) ∧
    ∀ z ∈ allMarked n, oStat false false (φ z) % 2 = oStat true false z % 2

variable {p : Part n} {s : FlagSet} {a x y : ℕ} {up strict : Bool}

theorem hasPart (hn : 1 ≤ n) (p : Part n) : (supportP p).Nonempty := by
  have nn : p.parts ≠ 0 := by
    intro e
    have z := p.parts_sum
    rw [e,Multiset.sum_zero] at z
    omega
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero nn
  exact ⟨i,Multiset.mem_toFinset.mpr hi⟩

theorem extreme (hn : 1 ≤ n) (p : Part n) (up : Bool) : ∃ a, edgeSize up p a := by
  have h := hasPart hn p
  cases up
  · exact ⟨_,min'_mem _ h,fun x hx => min'_le _ x hx⟩
  exact ⟨_,max'_mem _ h,fun x hx => le_max' _ x hx⟩

theorem uniqueEdge (h : edgeSize up p a) (k : edgeSize up p x) : a = x := by
  have l := h.2 x k.1
  have r := k.2 a h.1
  cases up <;> simp [precedes] at l r <;> omega

theorem cntPositive (h : x ∈ supportP p) : 0 < p.parts.count x :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)

theorem pairMarks (h : a ∈ supportP p) (F : FlagSet → ℤ) :
    ∑ s ∈ (supportP p).powerset, F s =
    ∑ s ∈ ((supportP p).erase a).powerset, (F s + F (insert a s)) := by
  have eq := sum_powerset_insert (notMem_erase a (supportP p)) F
  rwa [insert_erase h,← sum_add_distrib] at eq

theorem edgeBefore (edge : edgeSize up p a) (hx : x ∈ supportP p) (neq : x ≠ a) :
    precedes up x a ∧ ¬ precedes up a x := by
  have := edge.2 x hx
  cases up <;> simp [precedes] at * <;> omega

theorem signNext (i) : signP (i+1) = -signP i := by simp [signP,pow_succ]

theorem signBy (i) : signP i = if i%2=0 then 1 else -1 := by
  unfold signP
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one i with a|a <;> simp [a]

theorem topQualified (edge : edgeSize up p a) (sub : s ⊆ (supportP p).erase a)
    (strict : Bool) : meets up strict s a := by
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · exact Or.inl h
  obtain ⟨ne,mem⟩ := mem_erase.mp (sub hx)
  exact Or.inr ⟨x,hx,edge.2 x mem,fun _ => ne⟩

theorem nCancel (edge : edgeSize up p a) (sub : s ⊆ (supportP p).erase a)
    (non : s.Nonempty) (strict : Bool) :
    nStat up strict (n:=n) ⟨p,s⟩ = nStat up strict (n:=n) ⟨p,insert a s⟩ + 1 := by
  have e (x) (hx : x ∈ supportP p) : meets up strict (insert a s) x ↔ meets up strict s x := by
    constructor
    · rintro (emp|⟨y,hy,r,t⟩)
      · simp at emp
      rcases mem_insert.mp hy with rfl|m
      · by_cases eq : x=y
        · subst x;exact topQualified edge sub strict
        exact False.elim ((edgeBefore edge hx eq).2 r)
      exact Or.inr ⟨y,m,r,t⟩
    rintro (emp|⟨y,hy,r,t⟩)
    · exact (non.ne_empty emp).elim
    exact Or.inr ⟨y,mem_insert_of_mem hy,r,t⟩
  have sum : (∑ x ∈ supportP p, if x = a then (1:ℕ) else 0) = 1 := by simp [edge.1]
  unfold nStat
  rw [← sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases eq : x = a
  · subst x
    have out : a ∉ s := fun h => notMem_erase _ _ (sub h)
    have qa := topQualified edge sub strict
    have qb := (e a hx).mpr qa
    have pos := cntPositive edge.1
    simp [qa,qb,copies,out]
    omega
  simp [e x hx,copies,eq]

theorem nEmpty (p : Part n) (up strict : Bool) :
    nStat up strict (n:=n) ⟨p,∅⟩ = p.parts.card := by
  simp [nStat,meets,copies,supportP]

theorem nSingle (e : edgeSize up p a) (strict : Bool) :
    nStat up strict (n:=n) ⟨p,{a}⟩ = if strict then 0 else p.parts.count a - 1 := by
  unfold nStat
  rw [sum_eq_single_of_mem a e.1]
  · cases strict <;> simp [meets,precedes,copies]
  intro x hx ne
  have no := (edgeBefore e hx ne).2
  simp [meets,no]

theorem sumN (e : edgeSize up p a) (strict r : Bool) :
    (∑ s ∈ (supportP p).powerset,
      if r = true → hasO (n:=n) ⟨p,s⟩ then signP (nStat up strict (n:=n) ⟨p,s⟩) else 0) =
      (if r then 0 else signP p.parts.card) +
        (if strict then 1 else signP (p.parts.count a - 1)) := by
  rw [pairMarks e.1,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · cases r <;> cases strict <;> simp [hasO,nEmpty,nSingle e,signP]
  intro s hs ne
  have pos := nonempty_iff_ne_empty.mpr ne
  have next := nCancel e (mem_powerset.mp hs) pos strict
  simp [hasO,pos,next,signNext]

theorem nContrib (hn : 1 ≤ n) (up strict r : Bool) :
    nDiff n up strict r =
      ∑ p : Part n, ((if r then 0 else signP p.parts.card) +
        (if strict then (1:ℤ) else if edgeCount up p 1 then 1 else -1)) := by
  rw [nDiff,allMarked,sum_sigma]
  apply sum_congr rfl
  intro p _
  obtain ⟨a,e⟩ := extreme hn p up
  have h : edgeCount up p 1 ↔ p.parts.count a % 2 = 1 := by
    refine ⟨?_,fun z => ⟨a,e,z⟩⟩
    rintro ⟨b,w,z⟩
    rwa [uniqueEdge w e] at z
  have z := cntPositive e.1
  rw [sumN e,h,signBy (p.parts.count a-1)]
  congr 2
  split_ifs <;> omega

theorem pcSum {A : Type} [Fintype A] (P : A → Prop) :
    pc P = ∑ p : A, if P p then (1:ℤ) else 0 := (sum_boole _ _).symm

theorem nStrict (hn : 1 ≤ n) (up : Bool) :
    nDiff n up true true = partNum n ∧ nDiff n up true false = 2*evenNum n := by
  constructor
  · rw [nContrib hn];simp [partNum]
  rw [nContrib hn,evenNum,pcSum,mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [signBy,ite_true,Bool.false_eq_true,ite_false]
  split_ifs <;> norm_num

theorem nWeak (hn : 1 ≤ n) (up : Bool) :
    nDiff n up false true =
      pc (fun p : Part n => edgeCount up p 1) - pc (fun p : Part n => edgeCount up p 0) := by
  rw [nContrib hn,pcSum,pcSum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  obtain ⟨a,h⟩ := extreme hn p up
  have iff (k) : edgeCount up p k ↔ p.parts.count a % 2 = k := by
    refine ⟨?_,fun z => ⟨a,h,z⟩⟩
    rintro ⟨b,w,z⟩
    rwa [uniqueEdge w h] at z
  simp only [iff,ite_true,Bool.false_eq_true,ite_false,zero_add]
  split_ifs <;> omega

theorem doubleDiff (hn : 1 ≤ n) : nDiff n false false false =
    2*(pc (fun p : Part n => doubleCount p 1) - pc (fun p : Part n => doubleCount p 0)) := by
  rw [nContrib hn,pcSum,pcSum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro p _
  obtain ⟨a,h⟩ := extreme hn p false
  have iff (k) : edgeCount false p k ↔ p.parts.count a % 2 = k := by
    refine ⟨?_,fun z => ⟨a,h,z⟩⟩
    rintro ⟨b,w,z⟩
    rwa [uniqueEdge w h] at z
  have dc (k) : doubleCount p k ↔
      p.parts.count a % 2 = k ∧ (p.parts.card - p.parts.count a)%2=1 := by
    refine ⟨?_,fun z => ⟨a,h,z⟩⟩
    rintro ⟨b,w,z⟩
    rwa [uniqueEdge w h] at z
  have le := Multiset.count_le_card (a:=a) (s:=p.parts)
  simp only [signBy,iff,dc,Bool.false_eq_true,ite_false]
  split_ifs <;> omega

theorem plainBefore (e : edgeSize up p a) (s : FlagSet) (ha : a ∉ s) :
    a ∈ plain p s := by
  exact mem_filter.mpr ⟨e.1,by simpa [copies,ha] using cntPositive e.1⟩

theorem unaffected (p : Part n) (s : FlagSet) (ne : x ≠ a) :
    x ∈ plain p (insert a s) ↔ x ∈ plain p s := by simp [plain,copies,ne]

theorem hAt (e : edgeSize up p a) (s : FlagSet) :
    specialH up (n:=n) ⟨p,s⟩ ↔ plain p s = {a} := by
  refine ⟨?_,fun h => ⟨a,e,h⟩⟩
  rintro ⟨b,x,y⟩
  rw [uniqueEdge e x]
  exact y

theorem sideCancel (e : edgeSize up p a) (sub : s ⊆ (supportP p).erase a)
    (ex : ∃ x ∈ plain p s, x ≠ a) (r : Bool) :
    oStat up r (n:=n) ⟨p,insert a s⟩ = oStat up r (n:=n) ⟨p,s⟩+1 := by
  obtain ⟨x,hx,ne⟩ := ex
  have other := (unaffected p s ne).mpr hx
  have ha : a ∉ s := fun h => notMem_erase _ _ (sub h)
  have qualifies : meets up r (plain p (insert a s)) a :=
    Or.inr ⟨x,other,e.2 x (mem_filter.mp hx).1,fun _ => ne⟩
  have iff (y) (hy : y ∈ s) :
      meets up r (plain p (insert a s)) y ↔ meets up r (plain p s) y := by
    have no := (edgeBefore e (mem_erase.mp (sub hy)).2 (mem_erase.mp (sub hy)).1).2
    constructor
    · rintro (empty|⟨t,ht,pred,strict⟩)
      · exact False.elim ((nonempty_iff_ne_empty.mp ⟨x,other⟩) empty)
      have neq : t ≠ a := by rintro rfl;contradiction
      exact Or.inr ⟨t,(unaffected p s neq).mp ht,pred,strict⟩
    rintro (empty|⟨t,ht,pred,strict⟩)
    · exact False.elim ((nonempty_iff_ne_empty.mp ⟨x,hx⟩) empty)
    have neq : t ≠ a := by rintro rfl;contradiction
    exact Or.inr ⟨t,(unaffected p s neq).mpr ht,pred,strict⟩
  change ((insert a s).filter (meets up r (plain p (insert a s)))).card =
    (s.filter (meets up r (plain p s))).card+1
  rw [filter_insert,ite_eq_left qualifies,card_insert_of_notMem (by simp [ha]),filter_congr iff]

-- If no other ordinary size occurs, every other size has been marked
-- and it occurred just once.
theorem exceptionData (e : edgeSize up p a) (sub : s ⊆ (supportP p).erase a)
    (no : ¬∃ x ∈ plain p s, x ≠ a) :
    plain p s = {a} ∧ s = (supportP p).erase a ∧
    (p.parts.Nodup ↔ p.parts.count a = 1) ∧
    plain p (insert a s) = (if p.parts.Nodup then ∅ else {a}) := by
  have ha := plainBefore e s (fun h => notMem_erase _ _ (sub h))
  have each (x) (hx : x ∈ supportP p) (ne : x ≠ a) : x ∈ s ∧ p.parts.count x = 1 := by
    have h := cntPositive hx
    have le : ¬0 < copies p s x := fun u => no ⟨x,mem_filter.mpr ⟨hx,u⟩,ne⟩
    unfold copies at le
    split at le <;> first | exact ⟨by assumption,by omega⟩ | omega
  have nodup : p.parts.Nodup ↔ p.parts.count a = 1 := by
    rw [Multiset.nodup_iff_count_le_one]
    constructor
    · intro all
      have := cntPositive e.1
      exact le_antisymm (all a) this
    intro h x
    by_cases eq : x=a
    · rw [eq,h]
    by_cases mem : x ∈ supportP p
    · exact (each x mem eq).2.le
    have z : ¬0 < p.parts.count x := fun pos => mem (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp pos))
    omega
  refine ⟨?_,Subset.antisymm sub ?_,nodup,?_⟩
  · ext x
    rw [mem_singleton]
    exact ⟨fun hx => by_contra (fun ne => no ⟨_,hx,ne⟩),by rintro rfl;exact ha⟩
  · intro x hx
    exact (each x (mem_erase.mp hx).2 (mem_erase.mp hx).1).1
  ext x
  by_cases same : x = a
  · subst x
    have pos := cntPositive e.1
    rw [plain,mem_filter,show (a ∈ supportP p) = True from propext (iff_true_intro e.1),true_and]
    simp only [copies,mem_insert_self,ite_true,nodup]
    split_ifs <;> simp <;> omega
  have absent : x ∉ plain p s := fun h => no ⟨_,h,same⟩
  rw [unaffected p s same]
  split <;> simp [absent,same]

noncomputable def weightO (up strict r : Bool) (z : Marked n) :=
  if r = true → hasN z then signP (oStat up strict z) else (0:ℤ)
noncomputable def hit (up strict r : Bool) (z : Marked n) : ℤ :=
  if strict then
    if r then (if specialH up z then 1 else 0)
    else 2 * (if specialH up z ∧ z.2.card%2=1 then 1 else 0)
  else 0
noncomputable def bonus (strict r : Bool) (p : Part n) : ℤ :=
  if strict then 0
  else if r then (if p.parts.Nodup then 1 else 0)
  else 2 * (if p.parts.Nodup ∧ p.parts.card % 2 = 0 then 1 else 0)

theorem markedPair (e : edgeSize up p a) (sub : s ⊆ (supportP p).erase a) (strict r : Bool) :
    weightO up strict r (n:=n) ⟨p,s⟩ + weightO up strict r (n:=n) ⟨p,insert a s⟩ =
    hit up strict r (n:=n) ⟨p,s⟩ + hit up strict r (n:=n) ⟨p,insert a s⟩ +
      (if s = (supportP p).erase a then bonus strict r p else 0) := by
  have out : a ∉ s := fun ha => notMem_erase _ _ (sub ha)
  have ha := plainBefore e s out
  by_cases other : ∃ x ∈ plain p s, x ≠ a
  · have flip := sideCancel e sub other strict
    obtain ⟨x,hx,ne⟩ := other
    have more := (unaffected p s ne).mpr hx
    have noHit : ¬specialH up (n:=n) ⟨p,s⟩ :=
      fun h => ne (mem_singleton.mp ((hAt e _).mp h ▸ hx))
    have noHit' : ¬specialH up (n:=n) ⟨p,insert a s⟩ :=
      fun h => ne (mem_singleton.mp ((hAt e _).mp h ▸ more))
    have zero : (if s = (supportP p).erase a then bonus strict r p else 0) = 0 := by
      split
      next eq =>
        have nd : ¬p.parts.Nodup := by
          intro h
          obtain ⟨mem,cnt⟩ := mem_filter.mp hx
          have xs : x ∈ s := eq.symm ▸ mem_erase.mpr ⟨ne,mem⟩
          rw [copies,ite_eq_left xs] at cnt
          have := Multiset.nodup_iff_count_le_one.mp h x
          omega
        simp [bonus,nd]
      rfl
    have yes : hasN (n:=n) ⟨p,s⟩ := ⟨x,hx⟩
    have yes' : hasN (n:=n) ⟨p,insert a s⟩ := ⟨x,more⟩
    rw [zero]
    simp [weightO,yes,yes',hit,noHit,noHit',flip,signNext]
  obtain ⟨base,eq,nd,last⟩ := exceptionData e sub other
  have few : s.filter (meets up strict {a}) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp (sub hx)
    have no := (edgeBefore e mem ne).2
    simp [meets,no]
  have w0 : oStat up strict (n:=n) ⟨p,s⟩ = 0 := by
    change (s.filter (meets up strict (plain p s))).card = 0
    rw [base,few,card_empty]
  have yes : hasN (n:=n) ⟨p,s⟩ := ⟨a,ha⟩
  have full : insert a s = supportP p := by rw [eq,insert_erase e.1]
  have lens : (insert a s).card = s.card+1 := card_insert_of_notMem out
  rw [ite_eq_left eq]
  by_cases dist : p.parts.Nodup
  · have size : p.parts.card = s.card+1 := by
      rw [← lens,full];exact (Multiset.toFinset_card_of_nodup dist).symm
    rw [ite_eq_left dist] at last
    have w1 : oStat up strict (n:=n) ⟨p,insert a s⟩ = s.card+1 := by
      change ((insert a s).filter (meets up strict (plain p (insert a s)))).card = _
      rw [last]
      rw [← lens]
      exact congrArg card (filter_true_of_mem (fun _ _ => Or.inl rfl))
    have no : ¬hasN (n:=n) ⟨p,insert a s⟩ := by simp [hasN,last]
    cases strict <;> cases r <;>
      simp [weightO,w0,w1,yes,no,hit,hAt e,base,last,bonus,dist,size,signBy] <;>
        split_ifs <;> omega
  rw [ite_eq_right dist] at last
  have w1 : oStat up strict (n:=n) ⟨p,insert a s⟩ = if strict then 0 else 1 := by
    change ((insert a s).filter (meets up strict (plain p (insert a s)))).card = _
    rw [last,filter_insert,few]
    cases strict <;> simp [meets,precedes]
  have yes' : hasN (n:=n) ⟨p,insert a s⟩ := by simp [hasN,last]
  cases strict <;> cases r <;>
    simp [weightO,w0,w1,yes,yes',hit,hAt e,base,last,bonus,dist,lens,signBy]
  split_ifs <;> omega

theorem overSum (n : ℕ) (P : Marked n → Prop) :
    mc n P = ∑ z ∈ allMarked n, if P z then (1:ℤ) else 0 := (sum_boole _ _).symm

theorem collectO (hn : 1 ≤ n) (u t r : Bool) :
    oDiff n u t r = (∑ z ∈ allMarked n, hit u t r z) + ∑ p : Part n, bonus t r p := by
  change (∑ z ∈ allMarked n, weightO u t r z) = _
  rw [allMarked,sum_sigma,sum_sigma,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro p _
  obtain ⟨a,e⟩ := extreme hn p u
  rw [pairMarks e.1,pairMarks e.1]
  have h := sum_congr (s₁:=((supportP p).erase a).powerset) rfl
    (fun s hs => markedPair e (mem_powerset.mp hs) t r)
  rw [h,sum_add_distrib]
  simp

theorem weakO (hn : 1 ≤ n) (u : Bool) :
    oDiff n u false false = 2*distinctEven n ∧
    oDiff n u false true = distinctNum n := by
  constructor
  · rw [collectO hn,distinctEven,pcSum,mul_sum]
    simp [hit,bonus]
  rw [collectO hn,distinctNum]
  simp [hit,bonus,pc]
  congr 1
  ext p
  simp

theorem strictO (hn : 1 ≤ n) (u : Bool) :
    oDiff n u true false = 2*mc n (fun z => specialH u z ∧ z.2.card%2=1) ∧
    oDiff n u true true = mc n (specialH u) := by
  constructor
  · rw [collectO hn,overSum,mul_sum]
    simp [hit,bonus]
  rw [collectO hn,overSum]
  simp [hit,bonus]

theorem prove_claim_3 : claim_3 := by
  intro n hn
  exact ⟨nWeak hn _,(nStrict hn _).1,(weakO hn _).1,(strictO hn _).1⟩

theorem prove_claim_5 : claim_5 := by
  intro n hn
  exact ⟨(weakO hn _).1,(weakO hn _).2,(strictO hn _).1,(strictO hn _).2,
    doubleDiff hn,nWeak hn _,(nStrict hn _).2,(nStrict hn _).1⟩

theorem parityCount (S : Marked n → Prop) (f : Marked n → ℕ) :
    (∑ z ∈ allMarked n, if S z then signP (f z) else 0) =
      2 * mc n (fun z => S z ∧ f z%2=0) - mc n S := by
  rw [overSum,overSum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [signBy]
  by_cases h : S z
  · by_cases r : f z%2=0 <;> norm_num [h,r]
  simp [h]

theorem signedPair (S : Marked n → Prop) (f g : Marked n → ℕ)
    (eq : (∑ z ∈ allMarked n, if S z then signP (f z) else (0:ℤ)) =
      ∑ z ∈ allMarked n, if S z then signP (g z) else 0) : parityMatch n S f g := by
  rw [parityCount,parityCount] at eq
  have total (F : Marked n → ℕ) : mc n (fun z => S z ∧ F z%2=0) +
      mc n (fun z => S z ∧ F z%2=1) = mc n S := by
    rw [overSum,overSum,overSum,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rcases Nat.mod_two_eq_zero_or_one (F z) with h|h <;> simp [h]
  intro i hi
  have := total f
  have := total g
  interval_cases i <;> omega

theorem prove_claim_6 : claim_6 := by
  intro n hn
  have matched (r : Bool) : parityMatch n (fun z => r = true → hasN z)
      (oStat true false) (oStat false false) := by
    apply signedPair
    have adjust (u : Bool) :
        (∑ z ∈ allMarked n, @ite ℤ (r=true → hasN z) (Classical.propDecidable _)
          (signP (oStat u false z)) 0) = oDiff n u false r := by
      unfold oDiff
      apply sum_congr rfl
      intro z _
      by_cases h : r=true → hasN z <;> simp [h]
    rw [adjust,adjust]
    cases r
    · exact (weakO hn true).1.trans (weakO hn false).1.symm
    exact (weakO hn true).2.trans (weakO hn false).2.symm
  exact ⟨by simpa using matched false,by simpa using matched true⟩

theorem prove_claim_7 : claim_7 := by
  intro n hn
  have matched (r : Bool) : parityMatch n (fun z => r = true → hasO z)
      (nStat true true) (nStat false true) := by
    apply signedPair
    have adjust (u : Bool) :
        (∑ z ∈ allMarked n, @ite ℤ (r=true → hasO z) (Classical.propDecidable _)
          (signP (nStat u true z)) 0) = nDiff n u true r := by
      unfold nDiff
      apply sum_congr rfl
      intro z _
      by_cases h : r=true → hasO z <;> simp [h]
    rw [adjust,adjust]
    cases r
    · exact (nStrict hn true).2.trans (nStrict hn false).2.symm
    exact (nStrict hn true).1.trans (nStrict hn false).1.symm
  exact ⟨by simpa using matched false,by simpa using matched true⟩

open YoungDiagram

theorem rowParts (p : Part n) :
    ((ofPartition p).rowLens : Multiset ℕ) = p.parts := by
  rw [rowLens_ofPartition_eq_sort_parts,Multiset.sort_eq]

theorem fromRows (p : Part n) (x : ℕ) : x ∈ supportP p ↔
    ∃ i < (ofPartition p).colLen 0, (ofPartition p).rowLen i = x := by
  rw [supportP,Multiset.mem_toFinset,← rowParts p,Multiset.mem_coe,rowLens,List.mem_map]
  simp [List.mem_range]

theorem colZero (p : Part n) : (ofPartition p).colLen 0 = p.parts.card := by
  rw [← length_rowLens,← Multiset.coe_card, rowParts]

theorem rowCount (f : ℕ → ℕ) (m a : ℕ) :
    ((List.range m).map f).count a = ∑ i ∈ range m, if f i = a then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ,List.map_append,List.count_append,ih,sum_range_succ];simp [List.count_singleton]

theorem maxMultiplicity (μ : YoungDiagram) (w : 0 < μ.rowLen 0) :
    μ.rowLens.count (μ.rowLen 0) = μ.colLen (μ.rowLen 0-1) := by
  rw [rowLens,rowCount,sum_boole,Nat.cast_id]
  let a := μ.rowLen 0-1
  suffices (range (μ.colLen 0)).filter (fun i => μ.rowLen i = μ.rowLen 0) = range (μ.colLen a) by
    rw [this,card_range]
  ext i
  rw [mem_filter,mem_range,mem_range]
  have eq : i < μ.colLen a ↔ a < μ.rowLen i := mem_iff_lt_colLen.symm.trans mem_iff_lt_rowLen
  have bound := μ.rowLen_anti 0 i (Nat.zero_le _)
  have ub := μ.colLen_anti 0 a (Nat.zero_le _)
  unfold a at *
  omega

-- The largest row repeats exactly as often as the height of the
-- rightmost column, i.e. the smallest part after conjugation.
theorem endData (p : Part n) (hn : 1 ≤ n) :
    edgeSize true p ((ofPartition p).rowLen 0) ∧
    edgeSize true p.conjugate p.parts.card ∧
    edgeSize false p.conjugate (p.parts.count ((ofPartition p).rowLen 0)) := by
  let μ := ofPartition p
  have hz : 0 < μ.colLen 0 := by
    obtain ⟨x,hx⟩ := hasPart hn p
    obtain ⟨i,hi,_⟩ := (fromRows _ _).mp hx
    exact (Nat.zero_le i).trans_lt hi
  have hw : 0 < μ.rowLen 0 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hz)
  have cols (x) : x ∈ supportP p.conjugate ↔ ∃ j < μ.rowLen 0, μ.colLen j = x := by
    rw [fromRows,Nat.Partition.conjugate,ofPartition_toPartition,colLen_transpose]
    simp only [rowLen_transpose]
    rfl
  have size : p.parts.count (μ.rowLen 0) = μ.colLen (μ.rowLen 0-1) := by
    rw [← rowParts p,Multiset.coe_count]
    exact maxMultiplicity μ hw
  refine ⟨⟨(fromRows _ _).mpr ⟨0,hz,rfl⟩,?_⟩,
    ⟨(cols _).mpr ⟨0,hw,colZero _⟩,?_⟩,⟨(cols _).mpr ⟨μ.rowLen 0-1,by omega,size.symm⟩,?_⟩⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (fromRows p _).mp hx
    exact μ.rowLen_anti _ _ (Nat.zero_le i)
  · intro x hx
    obtain ⟨j,_,rfl⟩ := (cols _).mp hx
    exact (μ.colLen_anti 0 j (Nat.zero_le _)).trans_eq (colZero p)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := (cols _).mp hx
  exact size.le.trans (μ.colLen_anti _ _ (by omega))

theorem mixedChar (a b : ℕ) (A : edgeSize true p a) (B : edgeSize false p b)
    (i j : ℕ) : mixedEnd p i j ↔ a%2=i ∧ b%2=j := by
  refine ⟨?_,fun h => ⟨a,b,A,B,h⟩⟩
  rintro ⟨x,y,h,k,w⟩
  rwa [uniqueEdge h A,uniqueEdge k B] at w

theorem upperMixed (hn : 1 ≤ n) : nDiff n true false false =
    2*(pc (fun p : Part n => mixedEnd p 0 1) - pc (fun p : Part n => mixedEnd p 1 0)) := by
  rw [nContrib hn,pcSum,pcSum,← sum_sub_distrib,mul_sum]
  refine sum_bij (fun p _ => p.conjugate) (fun _ _ => mem_univ _)
    (fun a _ b _ eq => by simpa using congrArg Nat.Partition.conjugate eq)
    (fun p _ => ⟨_,mem_univ _,p.conjugate_conjugate⟩) ?_
  intro p _
  obtain ⟨e,l,s⟩ := endData p hn
  have char : edgeCount true p 1 ↔ p.parts.count ((ofPartition p).rowLen 0)%2 = 1 := by
    refine ⟨?_,fun h => ⟨_,e,h⟩⟩
    rintro ⟨i,hi,x⟩
    rwa [uniqueEdge hi e] at x
  simp only [mixedChar _ _ l s,char,signBy,Bool.false_eq_true,ite_false]
  split_ifs <;> omega

theorem prove_claim_2 : claim_2 := by
  intro n h
  exact ⟨upperMixed h,(nStrict h _).2,(weakO h _).2,(strictO h _).2⟩

-- Move two equal largest parts a,a to a+1,a-1, dropping a zero.
-- An output has a unique largest part, and its size recovers a.
def shifted (p q : Part n) :=
  ∃ (a : ℕ) (r : Multiset ℕ), 1 ≤ a ∧ edgeSize true q (a+1) ∧
    p.parts = a ::ₘ a ::ₘ r ∧
    q.parts = (a+1) ::ₘ (if a=1 then r else (a-1) ::ₘ r)

theorem shiftExists (h : edgeCount true p 0) :
    ∃ q, edgeCount true q 1 ∧ shifted p q := by
  obtain ⟨a,e,even⟩ := h
  have ha := Multiset.mem_toFinset.mp e.1
  have pos := p.parts_pos ha
  obtain ⟨w,eq⟩ := Multiset.exists_cons_of_mem ha
  rw [eq,Multiset.count_cons_self] at even
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem
    (Multiset.count_pos.mp (by omega : 0 < w.count a))
  let t := if a = 1 then r else (a-1) ::ₘ r
  have bound {x} (hx : x ∈ t) : 0 < x ∧ x ≤ a := by
    have fromR (hr : x ∈ r) : 0 < x ∧ x ≤ a := by
      have mem : x ∈ p.parts := by rw [eq];simp [hr]
      exact ⟨p.parts_pos mem,e.2 _ (Multiset.mem_toFinset.mpr mem)⟩
    unfold t at hx
    split at hx
    · exact fromR hx
    rcases Multiset.mem_cons.mp hx with rfl|hr
    · omega
    exact fromR hr
  have total : ((a+1)::ₘt).sum = n := by
    have old := p.parts_sum
    rw [eq,Multiset.sum_cons,Multiset.sum_cons] at old
    unfold t
    split <;> simp only [Multiset.sum_cons] <;> omega
  have ok {x} (hx : x ∈ (a+1)::ₘt) : 0 < x := by
    rcases Multiset.mem_cons.mp hx with h|h
    · omega
    exact (bound h).1
  let q : Part n := ⟨(a+1)::ₘt,ok,total⟩
  have maxQ : edgeSize true q (a+1) := by
    refine ⟨Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _),?_⟩
    intro x hx
    rcases Multiset.mem_cons.mp (Multiset.mem_toFinset.mp hx) with h|h
    · exact le_of_eq h
    exact (bound h).2.trans (Nat.le_succ _)
  have none : a+1 ∉ t := fun mem => (Nat.lt_succ_self _).not_ge (bound mem).2
  refine ⟨q,⟨_,maxQ,?_⟩,a,r,pos,maxQ,eq,rfl⟩
  change Multiset.count _ ((a+1)::ₘt) % 2 = 1
  rw [Multiset.count_cons_self,Multiset.count_eq_zero.mpr none]

theorem shiftUnique {q u : Part n} (a : shifted p q) (b : shifted u q) : p = u := by
  obtain ⟨x,v,hx,top,hp,hq⟩ := a
  obtain ⟨y,w,hy,bot,hu,hr⟩ := b
  have eq := Nat.succ.inj (uniqueEdge top bot)
  subst y
  have same := (Multiset.cons_inj_right _).mp (hq.symm.trans hr)
  have vw : v = w := by
    by_cases one : x=1 <;> simpa [one] using same
  exact Nat.Partition.ext (by rw [hp,hu,vw])

theorem moreOdd (hn : 1 ≤ n) :
    0 ≤ nDiff n true false true ∧ (n ≠ 2 → 0 < nDiff n true false true) := by
  let A := univ.filter fun p : Part n => edgeCount true p 0
  let B := univ.filter fun p : Part n => edgeCount true p 1
  choose f hf using fun p : A => shiftExists (mem_filter.mp p.property).2
  have inj : Function.Injective f := fun i j eq => Subtype.ext (shiftUnique (hf i).2
    (by rw [eq];exact (hf j).2))
  have sub : A.attach.image f ⊆ B := by
    intro q h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(hf p).1⟩
  have card : (A.attach.image f).card = A.card := by rw [card_image_of_injective _ inj,card_attach]
  have e : nDiff n true false true = (B.card:ℤ) - A.card := nWeak hn true
  rw [e,← card]
  refine ⟨by have := card_le_card sub;omega,fun ne => ?_⟩
  let q := Nat.Partition.indiscrete n
  have one : q.parts = {n} := Nat.Partition.indiscrete_parts (by omega)
  have top : edgeSize true q n := by simp [edgeSize,supportP,one,precedes]
  have mem : q ∈ B := mem_filter.mpr ⟨mem_univ _,n,top,by simp [one]⟩
  have missed : q ∉ A.attach.image f := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    obtain ⟨a,r,pos,hi,hp,_⟩ := (hf i).2
    rw [eq] at hi
    have := uniqueEdge hi top
    have t := i.val.parts_sum
    rw [hp,Multiset.sum_cons,Multiset.sum_cons] at t
    omega
  have := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨q,mem,missed⟩)
  omega

def twoPart (hn : 2 ≤ n) : Part n where
  parts := (n-1) ::ₘ (1 : ℕ) ::ₘ 0
  parts_pos := by
    intro i hi
    simp at hi
    omega
  parts_sum := by simp;omega

theorem someCount {α : Type} (S : Finset α) (P : α → Prop)
    (x : α) (m : x ∈ S) (h : P x) : 0 < ((S.filter P).card:ℤ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x,mem_filter.mpr ⟨m,h⟩⟩)

theorem goodH (hn : 2 ≤ n) :
    0 < mc n (fun z => specialH true z ∧ z.2.card%2=1) := by
  let p := twoPart hn
  have mem : (1:ℕ) ∈ supportP p := by simp [supportP,p,twoPart]
  have edge : edgeSize true p (n-1) := by
    simp [edgeSize,precedes,supportP,p,twoPart]
    omega
  have one : plain p {1} = {n-1} := by
    ext i
    by_cases h : n-1=1
    · by_cases u : i=1 <;> simp [plain,copies,p,twoPart,supportP,h,u,Multiset.count_cons,
        Multiset.count_singleton]
    by_cases u : i=1
    · subst i;simp [plain,copies,p,twoPart,supportP,Ne.symm h,h,Multiset.count_cons]
    by_cases j : i=n-1 <;> simp [plain,copies,p,twoPart,supportP,h,u,j,Multiset.count_cons]
  unfold mc
  have h : (⟨p,{1}⟩ : Marked n) ∈ allMarked n := by
    simp [allMarked,mem]
  exact someCount _ _ _ h ⟨(hAt edge _).mpr one,rfl⟩

theorem prove_claim_4 : claim_4 := by
  intro n hn
  obtain ⟨_,t,u,v⟩ := prove_claim_3 n hn
  rw [t,u,v]
  refine ⟨moreOdd hn,?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have : Nonempty (Part n) := ⟨Nat.Partition.indiscrete n⟩
    unfold partNum
    exact_mod_cast (Fintype.card_pos (α:=Part n))
  · unfold distinctEven pc;positivity
  · intro h
    have pos : 0 < distinctEven n := by
      unfold distinctEven pc
      apply someCount _ _ (twoPart (show 2 ≤ n by omega)) (mem_univ _)
      simp [twoPart,show n-1≠1 by omega]
    omega
  · unfold mc;positivity
  intro h
  exact mul_pos (by decide) (goodH h)

-- Pair precisely the two mismatch classes by an equivalence.
-- Every fully overlined partition already has equal statistics.
theorem prove_claim_9 : claim_9 := by
  intro n hn
  let S := allMarked n
  let f := fun z : Marked n => oStat true false z % 2
  let g := fun z : Marked n => oStat false false z % 2
  let A := S.filter fun z => hasN z ∧ f z = 0
  let B := S.filter fun z => hasN z ∧ g z = 0
  have eq : A.card = B.card := by
    have e := (prove_claim_6 n hn).2 0 (by decide)
    have count (u : Bool) : mc n (fun z => hasN z ∧ oStat u false z % 2 = 0) =
        ((S.filter fun z => hasN z ∧ oStat u false z % 2 = 0).card:ℤ) := by
      unfold mc
      congr 2
      ext z
      simp [S]
    rw [count,count] at e
    exact Int.ofNat_inj.mp e
  let L := A \ B
  let R := B \ A
  let E : L ≃ R := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe];exact card_sdiff_comm eq)
  let φ (z : Marked n) := if h : z ∈ L then (E ⟨z,h⟩).val
    else if h : z ∈ R then (E.symm ⟨z,h⟩).val else z
  have dis (z : Marked n) (l : z ∈ L) (r : z ∈ R) : False :=
    (mem_sdiff.mp l).2 (mem_sdiff.mp r).1
  have left (z : Marked n) (h : z ∈ L) : z ∈ S ∧ hasN z ∧ f z = 0 ∧ g z = 1 := by
    obtain ⟨l,r⟩ := mem_sdiff.mp h
    obtain ⟨mem,plain,lo⟩ := mem_filter.mp l
    have ne : g z ≠ 0 := fun w => r (mem_filter.mpr ⟨mem,plain,w⟩)
    exact ⟨mem,plain,lo,(Nat.mod_two_eq_zero_or_one _).resolve_left ne⟩
  have right (z : Marked n) (h : z ∈ R) : z ∈ S ∧ hasN z ∧ f z = 1 ∧ g z = 0 := by
    obtain ⟨l,r⟩ := mem_sdiff.mp h
    obtain ⟨mem,plain,lo⟩ := mem_filter.mp l
    have ne : f z ≠ 0 := fun w => r (mem_filter.mpr ⟨mem,plain,w⟩)
    exact ⟨mem,plain,(Nat.mod_two_eq_zero_or_one _).resolve_left ne,lo⟩
  have result (z : Marked n) (hz : z ∈ S) :
      φ z ∈ S ∧ φ (φ z) = z ∧ (hasN z → hasN (φ z)) ∧ g (φ z) = f z := by
    by_cases l : z ∈ L
    · have r : φ z ∈ R := by
        rw [show φ z = (E ⟨z,l⟩).val by simp [φ,l]]
        exact (E ⟨z,l⟩).property
      obtain ⟨mem,p,_,zero⟩ := right _ r
      refine ⟨mem,?_,fun _ => p,zero.trans (left _ l).2.2.1.symm⟩
      have a : (⟨φ z,r⟩ : R) = E ⟨z,l⟩ := Subtype.ext (by simp [φ,l])
      calc
        φ (φ z) = (E.symm ⟨φ z,r⟩).val := by
          have no : φ z ∉ L := fun v => dis _ v r
          show (if i : φ z ∈ L then (E ⟨φ z,i⟩).val else
            if i : φ z ∈ R then (E.symm ⟨φ z,i⟩).val else φ z) = _
          rw [dite_eq_right no,dite_eq_left r]
        _ = z := by rw [a,E.symm_apply_apply]
    by_cases r : z ∈ R
    · have h : φ z ∈ L := by
        rw [show φ z = (E.symm ⟨z,r⟩).val by simp [φ,l,r]]
        exact (E.symm ⟨z,r⟩).property
      obtain ⟨mem,p,_,one⟩ := left _ h
      refine ⟨mem,?_,fun _ => p,one.trans (right _ r).2.2.1.symm⟩
      have a : (⟨φ z,h⟩ : L) = E.symm ⟨z,r⟩ := Subtype.ext (by simp [φ,l,r])
      calc
        φ (φ z) = (E ⟨φ z,h⟩).val := by
          change (if i : φ z ∈ L then (E ⟨φ z,i⟩).val else _) = _
          rw [dite_eq_left h]
        _ = z := by rw [a,E.apply_symm_apply]
    have fixed : φ z = z := by simp [φ,l,r]
    rw [fixed]
    refine ⟨hz,fixed,id,?_⟩
    by_cases p : hasN z
    · have iff : g z = 0 ↔ f z = 0 := by
        constructor
        · intro g0
          have mem : z ∈ B := mem_filter.mpr ⟨hz,p,g0⟩
          have known : z ∈ A := by_contra (fun no => r (mem_sdiff.mpr ⟨mem,no⟩))
          exact (mem_filter.mp known).2.2
        intro f0
        have mem : z ∈ A := mem_filter.mpr ⟨hz,p,f0⟩
        have known : z ∈ B := by_contra (fun no => l (mem_sdiff.mpr ⟨mem,no⟩))
        exact (mem_filter.mp known).2.2
      unfold f g at iff ⊢
      omega
    have none : plain z.1 z.2 = ∅ := not_nonempty_iff_eq_empty.mp p
    have all (u : Bool) : oStat u false z = z.2.card := by
      unfold oStat
      exact congrArg card (filter_true_of_mem (fun _ _ => Or.inl none))
    simp [g,f,all]
  exact ⟨φ,fun z hz => ⟨(result z hz).1,(result z hz).2.1⟩,
    fun z hz => (result z hz).2.2.1,fun z hz => (result z hz).2.2.2⟩

end Audit.A8132
