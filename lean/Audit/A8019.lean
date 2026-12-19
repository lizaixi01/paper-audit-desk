import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8019

open Finset Filter
open scoped Classical

abbrev Bits := List Bool
abbrev Code := List Bits

def ones (n : ℕ) : Bits := List.replicate n true
def zeros (n : ℕ) : Bits := List.replicate n false

def run (b : Bool) : Bits → ℕ
  | [] => 0
  | x::w => if x = b then run b w + 1 else 0

-- Check the length of each 1-run at its leftmost position.
def avoid (q : ℕ) : Bits → Prop
  | [] => True
  | b::w => avoid q w ∧ run true (b::w) ≤ q

-- Read the word from right to left. A run of b ones with a positive
-- adjacent run of a zeros to its right in this reading requires b < qa.
-- Checking all suffixes includes the maximal run, and adds only weaker tests.
def backOK (q : ℕ) : Bits → Prop
  | [] => True
  | b::w =>
    let u := b::w
    let j := run true u
    let a := run false (u.drop j)
    backOK q w ∧ (a = 0 ∨ j < q*a)
def decreasing (q : ℕ) (w : Bits) := backOK q w.reverse

def family (P : Bits → Prop) (n : ℕ) : Set Bits := {w | w.length = n ∧ P w}
def Bset (n : ℕ) := {w : Bits | w.length = n}
def Fset (n q : ℕ) := family (avoid q) n
def Wset (n q : ℕ) := family (decreasing q) n

-- Insert at the last zero using the reversed word.
def ins (q : ℕ) : Bits → Bits
  | [] => ones (q+1)
  | true::w => true :: ins q w
  | false::w => ones q ++ false :: false :: w
def psi (q : ℕ) (w : Bits) := (ins q w.reverse).reverse

-- The output accumulator is reversed. i is the number of leading
-- ones already read. On the stated domain it never exceeds q.
def addBlock (q i : ℕ) (u : Bits) : Bits :=
  if i = q then ins q u else ones i ++ false :: u
def encode (q i : ℕ) : Bits → Bits
  | [] => ones i
  | true::w => encode q (i+1) w
  | false::w => addBlock q i (encode q 0 w)
def phi (q : ℕ) (w : Bits) := (encode q 0 w).reverse

def pool : ℕ → Finset Bits
  | 0 => {[]}
  | n+1 => (pool n).image (false :: ·) ∪ (pool n).image (true :: ·)
noncomputable def members (P : Bits → Prop) (n : ℕ) := (pool n).filter P

def primeBlock (q : ℕ) (w : Bits) := ∃ b : ℕ, w = zeros (b/q+1) ++ ones b

-- Formal identities, after multiplication by the printed denominators.
-- X is the length variable. Coefficients are polynomials in the mark Y.
noncomputable def seriesW {K : Type} [CommRing K] (P : Bits → Prop) (a b : K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ w ∈ members P n, a^(w.count false)*b^(w.count true)
abbrev BI := PowerSeries (Polynomial ℤ)
noncomputable def Y : BI := PowerSeries.C Polynomial.X
noncomputable def bi (P : Bits → Prop) : BI := seriesW P 1 Polynomial.X
noncomputable def number (P : Bits → Prop) (n : ℕ) := (members P n).card
noncomputable def popularity (P : Bits → Prop) (b : Bool) (n : ℕ) :=
  ∑ w ∈ members P n, w.count b
noncomputable def popGen (P : Bits → Prop) (b : Bool) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (popularity P b n : ℤ)
noncomputable def freq (P : Bits → Prop) (n : ℕ) :=
  (popularity P true n:ℝ) / ((n:ℝ)*number P n)
def gfib (k n : ℕ) : ℕ :=
  if k = 0 ∨ n+1 < k then 0 else if n+1 = k then 1 else
    ∑ i ∈ range k, gfib k (n-(i+1))
termination_by n
decreasing_by omega

open PowerSeries

def claim_1 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (Y-X*Y^2-X*Y+(X*Y)^(q+2))*bi (avoid q) = Y*(1-(X*Y)^(q+1))

def claim_2 : Prop :=
  ∀ n q : ℕ, 1 ≤ q → Set.MapsTo (psi q) (Bset n) (Bset (n+q+1)) ∧
    Set.InjOn (psi q) (Bset n)

def claim_3 : Prop :=
  ∀ n q : ℕ, 1 ≤ q → psi q '' Wset n q =
    {w ∈ Wset (n+q+1) q | q ≤ run true w.reverse}

def claim_4 : Prop :=
  ∀ n q : ℕ, 1 ≤ q → Set.BijOn (phi q) (Fset n q) (Wset n q)

def claim_5 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ((X*Y-1)*(X^(q+1)*Y^q-1))*bi (primeBlock q) = X*(1-(X*Y)^q)

def claim_6 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (1-X*Y-X+X^(q+2)*Y^(q+1))*bi (decreasing q) = 1-X^(q+1)*Y^q

def claim_7 : Prop :=
  ∀ n q : ℕ, 1 ≤ q →
    let A := members (decreasing q) n
    |(((A.filter fun w => w.count true % 2 = 0).card:ℤ) -
      ((A.filter fun w => w.count true % 2 = 1).card:ℤ))| ≤ 1

def claim_8 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (1-2*X+X^(q+2)) * (PowerSeries.mk fun n => (number (decreasing q) n:ℤ)) = 1-X^(q+1)

def claim_9 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    (1-2*X+X^(q+2))^2 * popGen (decreasing q) true =
      X*(1-(q:PowerSeries ℤ)*X^q+(q:PowerSeries ℤ)*X^(q+1)-2*X^(q+1)+X^(2*q+2)) ∧
    (1-2*X+X^(q+2))^2 * popGen (decreasing q) false = X*(1-X^q)

def claim_10 : Prop :=
  let g := (1+Real.sqrt 5)/2
  Tendsto (freq (decreasing 1)) atTop (nhds ((2-g)/(3-g))) ∧
  Tendsto (freq (avoid 1)) atTop (nhds ((2-g)/(3-g)))

def claim_11 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    Tendsto (fun n : ℕ => ((popularity (decreasing q) true n:ℝ) - popularity (avoid q) true n) /
      ((n:ℝ)*gfib (q+1) (n+q+1))) atTop (nhds 0)

def hdist : Bits → Bits → ℕ
  | [], v => v.length
  | u, [] => u.length
  | a::u, b::v => (if a = b then 0 else 1) + hdist u v

def lists (S : Set Bits) (L : Code) := L.Nodup ∧ ∀ w, w ∈ L ↔ w ∈ S
def gray (k : ℕ) (S : Set Bits) (L : Code) :=
  lists S L ∧ L.IsChain (fun u v => hdist u v ≤ k)
def withEnds (S : Set Bits) (L : Code) (a b : Bits) :=
  gray 1 S L ∧ L.head? = some a ∧ L.getLast? = some b
def possible (S : Set Bits) (a b : Bits) := ∃ L, withEnds S L a b

def reflected : ℕ → Code
  | 0 => [[]]
  | n+1 => (reflected n).map (false :: ·) ++ (reflected n).reverse.map (true :: ·)

def claim_12 : Prop :=
  ∀ n q : ℕ, 1 ≤ q →
    gray 3 (Wset n q) ((reflected n).filter fun w => decide (decreasing q w))

def star001 (n : ℕ) : Bits := (List.range n).map (fun i => decide (i%3=2))
def initial : ℕ → Bits
  | 0 => []
  | n+1 => false :: star001 n

def Zset (n : ℕ) := {w ∈ Wset n 1 | n = 0 ∨ w.head? = some false}
def zSpec (k : ℕ) (L : Code) := withEnds (Zset k) L (initial k) (star001 k)
def prevZ (n : ℕ) (Z : ℕ → Code) :=
  Z 0 = [[]] ∧ ∀ k, 1 ≤ k → k < n → zSpec k (Z k)

def chunk (i j : ℕ) := zeros i ++ ones j
def cellSet (n i j : ℕ) : Set Bits :=
  (fun w => chunk i j ++ w) '' (Zset (n-i-j))
def cell (Z : ℕ → Code) (n i j : ℕ) : Code :=
  (Z (n-i-j)).map (fun w => chunk i j ++ w)
def diagonal (n r : ℕ) : Set Bits :=
  {w | ∃ j, 1 ≤ j ∧ j ≤ (r-1)/2 ∧ w ∈ cellSet n (r-j) j}

-- Lemma 3 includes the explicit short lists on the boundary.
def claim_13 : Prop :=
  ∀ (n : ℕ) (Z : ℕ → Code), prevZ n Z → ∀ i j, 1 ≤ j → j < i → i ≤ n →
    3 ≤ i+j → i+j ≤ n →
    let d := n-i-j
    let A := cell Z n i j
    let B := cell Z n i (j+1)
    let D := cell Z n (i-1) (j+1)
    let a := chunk i j
    let b := chunk i (j+1)
    let e := chunk (i-1) (j+1)
    let S := cellSet n i j
    let T := cellSet n i (j+1)
    let U := cellSet n (i-1) (j+1)
    (i+j < n → withEnds S A (a ++ initial d) (a ++ star001 d)) ∧
    (i+j = n → A = [a]) ∧
    (i+j < n-1 → withEnds (T ∪ S) (B++A) (b ++ initial (d-1)) (a ++ star001 d)) ∧
    (i+j+1 = n → B++A = [b,a++[false]]) ∧
    (i+j < n → withEnds (S ∪ U) (A++D.reverse) (a ++ initial d) (e ++ initial d)) ∧
    (i+j = n → A++D.reverse = [a,e]) ∧
    withEnds (S ∪ U) (A.reverse++D) (a ++ star001 d) (e ++ star001 d)

def claim_14 : Prop :=
  ∀ n r : ℕ, r % 4 = 1 → 3 ≤ r → r ≤ n → ∀ Z, prevZ n Z →
    (r ≠ n-1 → possible (diagonal n r ∪ diagonal n (r-1))
      (chunk (r-2) 1 ++ star001 (n-r+1)) (chunk (r-1) 1 ++ star001 (n-r))) ∧
    (r = n-1 → possible (diagonal n n ∪ diagonal n (n-1) ∪ diagonal n (n-2))
      (chunk (n-3) 1 ++ zeros 2) (chunk (n-1) 1))

-- Each 'if' is an implication. The hypotheses printed for (ii),(iii)
-- do not exclude the overlap with (i).
def claim_15 : Prop :=
  ∀ n r : ℕ, r % 4 = 3 → 3 < n → 3 ≤ r → r ≤ n → ∀ Z, prevZ n Z →
    (r = 3 → possible (diagonal n 3)
      ([false,false,true,false] ++ star001 (n-4)) (star001 n)) ∧
    (r = n-2 → possible (diagonal n (n-2) ∪ diagonal n (n-3))
      (chunk (n-4) 1 ++ zeros 3) (chunk (n-3) 1 ++ zeros 2)) ∧
    (r = n-1 → possible
      ((diagonal n n ∪ diagonal n (n-1) ∪ diagonal n (n-2)) \ {chunk (n-1) 1})
      (chunk (n-3) 1 ++ zeros 2) (chunk (n-2) 1 ++ [false])) ∧
    (r = n → possible (diagonal n n ∪ diagonal n (n-1))
      (chunk (n-2) 1 ++ [false]) (chunk (n-1) 1)) ∧
    (r ∉ ({3,n-2,n-1,n} : Finset ℕ) → possible (diagonal n r ∪ diagonal n (r-1))
      (chunk (r-1) 1 ++ initial (n-r)) (chunk (r-1) 1 ++ star001 (n-r)))

def claim_16 : Prop := ∀ n, ∃ L, zSpec n L

def wOrder (Z : ℕ → Code) : ℕ → Code
  | 0 => [[]]
  | n+1 => (wOrder Z n).map (true :: ·) ++ Z (n+1)

def claim_17 : Prop :=
  ∀ (Z : ℕ → Code), (∀ k, zSpec k (Z k)) →
    ∀ n : ℕ, 1 ≤ n → withEnds (Wset n 1) (wOrder Z n) (ones n) (star001 n)

-- In the forward reading of run-constrained words a run of ones must
-- have a longer zero-run after it. Forbid an unpaired terminal one.
def runVertex (n : ℕ) : Set Bits :=
  {w | w.length = n+2 ∧ w.getLast? = some false ∧ backOK 1 w}

def claim_18 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ L, lists (runVertex n) L ∧ L.IsChain (fun u v => hdist u v = 1)

variable {q n i j d k : ℕ} {u v w : Bits}

def hd0 (i : ℕ) (w : Bits) := ones i ++ false :: w

theorem splitBits (w : Bits) : (∃ i, w = ones i) ∨ ∃ i u, w = hd0 i u := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    cases b with
    | false => exact Or.inr ⟨0,w,rfl⟩
    | true =>
      rcases ih with ⟨i,rfl⟩|⟨i,u,rfl⟩
      · exact Or.inl ⟨i+1,by simp [ones,List.replicate_succ]⟩
      exact Or.inr ⟨i+1,u,by simp [hd0,ones,List.replicate_succ]⟩

theorem onesLen (i) : (ones i).length = i := by simp [ones]
theorem hdLen (i w) : (hd0 i w).length = i+1+w.length := by simp [hd0,ones];omega
theorem hdMore (i w) : hd0 (i+1) w = true :: hd0 i w := by
  simp [hd0,ones,List.replicate_succ]
theorem runHd (i w) : run true (hd0 i w) = i := by
  induction i with
  | zero => simp [hd0,ones,run]
  | succ i ih => simp [hdMore,run,ih]
theorem runOne (i) : run true (ones i) = i := by
  induction i with
  | zero => simp [ones,run]
  | succ i ih =>
    change run true (true :: ones i) = i+1
    simp [run,ih]
theorem dropHd (i w) : (hd0 i w).drop i = false::w := by
  simp [hd0,ones]
theorem splitUniq (h : hd0 i u = hd0 j v) : i = j ∧ u = v := by
  have e := congrArg (run true) h
  rw [runHd,runHd] at e
  subst j
  exact ⟨rfl,by simpa [hd0] using h⟩
theorem notOne : hd0 i u ≠ ones j := by
  intro eq
  have a := congrArg (run true) eq
  have b := congrArg List.length eq
  rw [runHd,runOne] at a
  rw [hdLen,onesLen] at b
  omega

theorem okOnes (q i : ℕ) : backOK q (ones i) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    rw [show ones (i+1) = true :: ones i from rfl,backOK]
    refine ⟨ih,Or.inl ?_⟩
    rw [← show ones (i+1) = true :: ones i from rfl,runOne]
    simp [ones,run]

theorem okHd (hq : 0 < q) (i w) :
    backOK q (hd0 i w) ↔ backOK q w ∧ i < q*(run false w+1) := by
  have bound : 0 < q*(run false w+1) := by positivity
  induction i with
  | zero =>
    change backOK q (false::w) ↔ _
    simp [backOK,run,bound]
  | succ i ih =>
    rw [hdMore,backOK]
    change (backOK q (hd0 i w) ∧
      (run false ((hd0 (i+1) w).drop (run true (hd0 (i+1) w))) = 0 ∨
       run true (hd0 (i+1) w) < q * run false ((hd0 (i+1) w).drop (run true (hd0 (i+1) w))))) ↔ _
    rw [runHd,dropHd]
    simp only [run,ite_true,Nat.succ_ne_zero,false_or]
    exact ⟨fun h => ⟨(ih.mp h.1).1,h.2⟩,fun h => ⟨ih.mpr ⟨h.1,by have := h.2; omega⟩,h.2⟩⟩

theorem avoidOnes (q i : ℕ) : avoid q (ones i) ↔ i ≤ q := by
  induction i with
  | zero => simp [ones,avoid]
  | succ i ih =>
    rw [show ones (i+1) = true :: ones i from rfl,avoid,ih,
      ← show ones (i+1) = true :: ones i from rfl,runOne]
    omega

theorem avoidHd (q i w) : avoid q (hd0 i w) ↔ avoid q w ∧ i ≤ q := by
  induction i with
  | zero => simp [hd0,ones,avoid,run]
  | succ i ih =>
    rw [hdMore,avoid,ih,← hdMore,runHd]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by have := h.2; omega⟩,h.2⟩⟩

theorem insOne (q i : ℕ) : ins q (ones i) = ones (i+q+1) := by
  induction i with
  | zero => simp [ones,ins]
  | succ i ih =>
    rw [show ones (i+1) = true :: ones i from rfl,ins,ih,show i+1+q+1=i+q+1+1 by omega]
    rfl

theorem insHd (q i w) : ins q (hd0 i w) = hd0 (i+q) (false::w) := by
  induction i with
  | zero => simp [hd0,ones,ins]
  | succ i ih => rw [hdMore,ins,ih,show i+1+q=i+q+1 by omega,hdMore]

theorem insLen (q w) : (ins q w).length = w.length+q+1 := by
  rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
  · rw [insOne,onesLen,onesLen]
  rw [insHd,hdLen,hdLen,List.length_cons]
  omega

theorem insInj (q) : Function.Injective (ins q) := by
  intro a b e
  rcases splitBits a with ⟨i,rfl⟩|⟨i,u,rfl⟩ <;>
    rcases splitBits b with ⟨j,rfl⟩|⟨j,v,rfl⟩ <;> simp only [insHd,insOne] at e
  · have z := congrArg (run true) e
    rw [runOne,runOne] at z
    rw [show i=j by omega]
  · exact False.elim (notOne e.symm)
  · exact False.elim (notOne e)
  obtain ⟨h,g⟩ := splitUniq e
  rw [show i=j by omega,(List.cons.inj g).2]

theorem insOk (hq : 0 < q) (w) :
    (backOK q (ins q w) ↔ backOK q w) ∧ q ≤ run true (ins q w) := by
  rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
  · simp [insOne,okOnes,runOne];omega
  rw [insHd,runHd,okHd hq,okHd hq]
  have z : backOK q (false::u) ↔ backOK q u := by
    have p : 0 < q*(run false u+1) := by positivity
    simpa [p,hd0,ones] using okHd hq 0 u
  rw [z,show run false (false::u) = run false u+1 by simp [run],mul_add q _ 1,mul_one]
  simp

theorem preIns (hq : 0 < q) (h : backOK q w) (long : q ≤ run true w)
    (size : q+1 ≤ w.length) : ∃ u, backOK q u ∧ ins q u = w := by
  suffices ∃ u, ins q u = w by
    obtain ⟨u,rfl⟩ := this
    exact ⟨u,(insOk hq _).1.mp h,rfl⟩
  rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
  · rw [onesLen] at size
    exact ⟨ones (i-(q+1)),by rw [insOne,show i-(q+1)+q+1=i by omega]⟩
  rw [runHd] at long
  have z := (okHd hq i u).mp h
  rcases u with _|⟨b,v⟩
  · simp [run] at z;omega
  cases b with
  | true => simp [run] at z;omega
  | false => exact ⟨hd0 (i-q) v,by rw [insHd,Nat.sub_add_cancel long]⟩

theorem prove_claim_2 : claim_2 := by
  intro n q _
  constructor
  · intro w hw
    change w.length = n at hw
    simp [Bset,psi,insLen,hw]
  intro w _ v _ eq
  exact List.reverse_injective (insInj q (List.reverse_injective eq))

theorem prove_claim_3 : claim_3 := by
  intro n q hq
  ext w
  constructor
  · rintro ⟨v,⟨len,h⟩,rfl⟩
    obtain ⟨a,b⟩ := insOk hq v.reverse
    refine ⟨⟨(prove_claim_2 n q hq).1 len,?_⟩,?_⟩
    · simpa only [decreasing,psi,List.reverse_reverse] using a.mpr h
    simpa only [psi,List.reverse_reverse] using b
  rintro ⟨⟨len,h⟩,long⟩
  obtain ⟨u,ok,eq⟩ := preIns hq h long (by rw [List.length_reverse,len];omega)
  have le := congrArg List.length eq
  rw [insLen,List.length_reverse,len] at le
  exact ⟨u.reverse,⟨by rw [List.length_reverse];omega,
    by simpa only [decreasing,List.reverse_reverse] using ok⟩,by simp [psi,eq]⟩

theorem blockLen (q i : ℕ) (v) : (addBlock q i v).length = i+1+v.length := by
  unfold addBlock
  split
  · rw [insLen];omega
  rw [show ones i ++ false::v = hd0 i v from rfl,hdLen]

theorem blockOk (hq : 0 < q) (hi : i ≤ q) (h : backOK q w) :
    backOK q (addBlock q i w) := by
  rcases hi.eq_or_lt with eq|lt
  · subst i;simpa [addBlock] using (insOk hq w).1.mpr h
  rw [addBlock,ite_eq_right lt.ne]
  exact (okHd hq i _).mpr ⟨h,lt.trans_le (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem marker (hq : 0 < q) (hi : i ≤ q) (w) :
    min q (run true (addBlock q i w)) = i := by
  rcases hi.eq_or_lt with eq|lt
  · subst i
    simpa [addBlock] using min_eq_left (insOk hq w).2
  rw [addBlock,ite_eq_right lt.ne]
  exact (congrArg (min q) (runHd i w)).trans (min_eq_right hi)

theorem blockInj (hq : 0 < q) (hi : i ≤ q) (hj : j ≤ q)
    (e : addBlock q i u = addBlock q j v) : i = j ∧ u = v := by
  have eq : i = j := by rw [← marker hq hi u,e,marker hq hj]
  subst j
  refine ⟨rfl,?_⟩
  by_cases same : i = q
  · exact insInj q (by simpa [addBlock,same] using e)
  simpa [addBlock,same] using e

theorem shortVsBlock (hi : i ≤ q) : addBlock q j u ≠ ones i := by
  intro e
  by_cases eq : j = q
  · have z := congrArg List.length e
    rw [blockLen,onesLen] at z
    omega
  rw [addBlock,ite_eq_right eq] at e
  exact notOne e

theorem encodeOne (q b i) : encode q b (ones i) = ones (b+i) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih =>
    rw [show ones (i+1) = true::ones i from rfl,encode,ih,show b+1+i=b+(i+1) by omega]

theorem encodeHd (q b i w) :
    encode q b (hd0 i w) = addBlock q (b+i) (encode q 0 w) := by
  induction i generalizing b with
  | zero => rfl
  | succ i ih => rw [hdMore,encode,ih,show b+1+i=b+(i+1) by omega]

theorem coding (hq : 0 < q) (h : avoid q w) :
    (encode q 0 w).length = w.length ∧ backOK q (encode q 0 w) := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    rcases splitBits w with ⟨i,rfl⟩|⟨i,v,rfl⟩
    · simp [encodeOne,okOnes]
    obtain ⟨hv,hi⟩ := (avoidHd _ _ _).mp h
    obtain ⟨len,ok⟩ := ih v (show v.length < (hd0 i v).length by rw [hdLen];omega) hv
    rw [encodeHd,zero_add,blockLen,len,hdLen]
    exact ⟨rfl,blockOk hq hi ok⟩

theorem codingInjective (hq : 0 < q) (hu : avoid q u) (hv : avoid q v)
    (e : encode q 0 u = encode q 0 v) : u = v := by
  induction u using WellFounded.induction (measure List.length).wf generalizing v with
  | h u ih =>
    rcases splitBits u with ⟨i,rfl⟩|⟨i,a,rfl⟩ <;>
      rcases splitBits v with ⟨j,rfl⟩|⟨j,b,rfl⟩ <;>
      simp only [encodeHd,encodeOne,zero_add,avoidOnes,avoidHd] at e hu hv
    · exact e
    · exact False.elim (shortVsBlock hu e.symm)
    · exact False.elim (shortVsBlock hv e)
    obtain ⟨same,eq⟩ := blockInj hq hu.2 hv.2 e
    have ok := ih a (show a.length < (hd0 i a).length by rw [hdLen];omega) hu.1 hv.1 eq
    rw [same,ok]

theorem codingOnto (hq : 0 < q) (h : backOK q w) :
    ∃ v, avoid q v ∧ encode q 0 v = w := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases big : q ≤ run true w ∧ q+1 ≤ w.length
    · obtain ⟨u,ok,rfl⟩ := preIns hq h big.1 big.2
      obtain ⟨v,hv,rfl⟩ := ih u
        (show u.length < (ins q u).length by rw [insLen];omega) ok
      exact ⟨hd0 q v,(avoidHd _ _ _).mpr ⟨hv,le_rfl⟩,by simp [encodeHd,addBlock]⟩
    rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
    · rw [runOne,onesLen] at big
      exact ⟨ones i,(avoidOnes _ _).mpr (by omega),by simp [encodeOne]⟩
    rw [runHd,hdLen] at big
    have lt : i < q := by omega
    obtain ⟨v,hv,rfl⟩ := ih u
      (show u.length < (hd0 i u).length by rw [hdLen];omega) ((okHd hq _ _).mp h).1
    exact ⟨hd0 i v,(avoidHd _ _ _).mpr ⟨hv,lt.le⟩,by rw [encodeHd,zero_add,addBlock,ite_eq_right lt.ne];rfl⟩

theorem prove_claim_4 : claim_4 := by
  intro n q hq
  refine ⟨?_,?_,?_⟩
  · rintro w ⟨h,hv⟩
    obtain ⟨a,b⟩ := coding hq hv
    exact ⟨List.length_reverse.trans (a.trans h),by simpa [decreasing,phi] using b⟩
  · intro u hu v hv eq
    exact codingInjective hq hu.2 hv.2 (List.reverse_injective eq)
  rintro w ⟨hw,h⟩
  obtain ⟨v,hv,eq⟩ := codingOnto hq h
  have len := (coding hq hv).1.symm
  rw [eq,List.length_reverse,hw] at len
  exact ⟨v,⟨len,hv⟩,by simp [phi,eq]⟩

theorem poolIff (w : Bits) (n : ℕ) : w ∈ pool n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [pool]
  | succ n ih =>
    cases w with
    | nil => simp [pool]
    | cons b w => cases b <;> simp [pool,ih]

theorem memberIff (P : Bits → Prop) (w : Bits) (n : ℕ) :
    w ∈ members P n ↔ w.length = n ∧ P w := by
  simp [members,poolIff]

theorem sameSize (hq : 1 ≤ q) (n) :
    number (decreasing q) n = number (avoid q) n := by
  have e := prove_claim_4 n q hq
  symm
  refine card_bij (fun w _ => phi q w) ?_ ?_ ?_
  · intro w hw
    exact (memberIff _ _ _).mpr (e.1 ((memberIff _ _ _).mp hw))
  · intro a ha b hb same
    exact e.2.1 ((memberIff _ _ _).mp ha) ((memberIff _ _ _).mp hb) same
  intro v hv
  obtain ⟨u,hu,eq⟩ := e.2.2 ((memberIff _ _ _).mp hv)
  exact ⟨u,(memberIff _ _ _).mpr hu,eq⟩

variable {K : Type} [CommRing K] {P Q T : Bits → Prop}

-- A weight-preserving word map, with fixed increments in both counts.
theorem massMap (a b : K) (i j : ℕ) (f : Bits → Bits) (inj : Function.Injective f)
    (surj : ∀ v, Q v ↔ ∃ u, P u ∧ f u = v)
    (inc : ∀ u, P u → (f u).length = u.length + (i+j) ∧
      (f u).count false = u.count false + i ∧ (f u).count true = u.count true + j) :
    seriesW Q a b = (X*C a)^i * (X*C b)^j * seriesW P a b := by
  rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,← map_pow,← map_pow,← map_mul,mul_assoc]
  ext n
  rw [coeff_X_pow_mul']
  unfold seriesW
  rw [coeff_mk]
  split_ifs with fit
  · rw [coeff_C_mul,coeff_mk,mul_sum]
    symm
    refine sum_bij (fun u _ => f u) ?_ (fun _ _ _ _ e => inj e) ?_ ?_
    · intro u hu
      obtain ⟨len,h⟩ := (memberIff _ _ _).mp hu
      exact (memberIff _ _ _).mpr ⟨by rw [(inc _ h).1,len];omega,(surj _).mpr ⟨u,h,rfl⟩⟩
    · intro v hv
      obtain ⟨len,h⟩ := (memberIff _ _ _).mp hv
      obtain ⟨u,ok,rfl⟩ := (surj _).mp h
      rw [(inc u ok).1] at len
      exact ⟨u,(memberIff _ _ _).mpr ⟨by omega,ok⟩,rfl⟩
    · intro u hu
      obtain ⟨_,s,t⟩ := inc u ((memberIff _ _ _).mp hu).2
      rw [s,t,pow_add,pow_add]
      ring
  apply sum_eq_zero
  intro v hv
  obtain ⟨len,h⟩ := (memberIff _ _ _).mp hv
  obtain ⟨u,ok,rfl⟩ := (surj _).mp h
  rw [(inc _ ok).1] at len
  omega

theorem massSplit (a b : K) (split : ∀ w, P w ↔ Q w ∨ T w)
    (dis : ∀ w, Q w → T w → False) :
    seriesW P a b = seriesW Q a b + seriesW T a b := by
  ext n
  simp only [seriesW,coeff_mk,map_add]
  have eq : members P n = members Q n ∪ members T n := by
    ext w
    simp only [memberIff,mem_union,split,and_or_left]
  rw [eq]
  exact sum_union (disjoint_left.mpr fun w u v =>
    dis w ((memberIff _ _ _).mp u).2 ((memberIff _ _ _).mp v).2)

theorem massReverse (a b : K) (P : Bits → Prop) :
    seriesW (fun u => P u.reverse) a b = seriesW P a b := by
  have eq := massMap (P:=P) (Q:=fun u => P u.reverse) a b 0 0 List.reverse
    List.reverse_injective (by
      intro w
      exact ⟨fun h => ⟨_,h,List.reverse_reverse w⟩,by rintro ⟨v,h,rfl⟩;simpa⟩)
    (fun w _ => by simp)
  simpa using eq

theorem massUnit (a b : K) : seriesW (fun u => u = []) a b = 1 := by
  ext n
  rw [seriesW,coeff_mk,coeff_one]
  cases n with
  | zero => simp [members,pool,filter_singleton]
  | succ n =>
    have eq : members (fun u => u = []) (n+1) = ∅ := by
      ext w
      simp [memberIff]
      rintro _ rfl
      simp_all
    simp [eq]

theorem massZero (a b : K) (none : ∀ w, ¬P w) : seriesW P a b = 0 := by
  ext n
  have eq : members P n = ∅ := by ext w;simp [memberIff,none]
  simp [seriesW,eq]

def front (P : Bits → Prop) (w : Bits) := P w ∧ run true w = 0
def low (P : Bits → Prop) (r : ℕ) (w : Bits) := P w ∧ run true w < r

theorem massFalse (a b : K) (rule : ∀ w, Q w ↔ ∃ u, P u ∧ false::u = w) :
    seriesW Q a b = X*C a * seriesW P a b := by
  simpa using massMap a b 1 0 (false :: ·) (fun _ _ h => (List.cons.inj h).2)
    rule (fun w _ => by simp)

theorem massTrue (a b : K) (rule : ∀ w, Q w ↔ ∃ u, P u ∧ true::u = w) :
    seriesW Q a b = X*C b * seriesW P a b := by
  simpa using massMap a b 0 1 (true :: ·) (fun _ _ h => (List.cons.inj h).2)
    rule (fun w _ => by simp)

theorem massLow (a b : K) (q : ℕ)
    (rule : ∀ v, run true v+1 < q → (P (true::v) ↔ P v)) :
    (1-X*C b)*seriesW (low P q) a b = (1-(X*C b)^q)*seriesW (front P) a b := by
  induction q with
  | zero => rw [massZero a b (P:=low P 0) (by simp [low])];simp
  | succ q ih =>
    let T (w : Bits) := ∃ v, low P q v ∧ true::v = w
    have split (w : Bits) : low P (q+1) w ↔ front P w ∨ T w := by
      cases w with
      | nil => simp [T,low,front,run]
      | cons c w =>
        cases c with
        | false => simp [T,low,front,run]
        | true =>
          simp only [T,low,front,List.cons.injEq,true_and,exists_eq_right,run,ite_true,
            Nat.succ_ne_zero,and_false,false_or,Nat.succ_lt_succ_iff]
          by_cases h : run true w < q
          · rw [rule w (by omega)]
          simp [h]
    have dis : ∀ w, front P w → T w → False := by
      rintro _ u ⟨w,_,rfl⟩
      simpa [run] using u.2
    rw [massSplit a b split dis,massTrue (Q:=T) (P:=low P q) a b (fun _ => Iff.rfl),pow_succ]
    have e := ih (fun w h => rule w (by omega))
    linear_combination X*C b * e

theorem massFront (a b : K) (nil : P []) (tail : ∀ u, P (false::u) ↔ Q u) :
    seriesW (front P) a b = 1 + X*C a*seriesW Q a b := by
  let T (w : Bits) := ∃ u, Q u ∧ false::u = w
  have split (w : Bits) : front P w ↔ w = [] ∨ T w := by
    cases w with
    | nil => simp [front,run,nil]
    | cons c w => cases c <;> simp [front,T,run,tail]
  rw [massSplit a b split (by rintro _ rfl;simp [T]),massUnit,
    massFalse (Q:=T) (P:=Q) a b (fun _ => Iff.rfl)]

theorem binaryF (a b : K) (q : ℕ) :
    (1-X*C b-X*C a+X*C a*(X*C b)^(q+1))*seriesW (avoid q) a b = 1-(X*C b)^(q+1) := by
  have iden : low (avoid q) (q+1) = avoid q := by
    funext w
    apply propext
    refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
    cases w with
    | nil => simp [run]
    | cons c w => rw [avoid] at h;exact Nat.lt_succ_of_le h.2
  have rule (v) (h : run true v+1 < q+1) : avoid q (true :: v) ↔ avoid q v := by
    simp [avoid,run,show run true v + 1 ≤ q by omega]
  have e := massLow a b (q+1) rule
  rw [iden,massFront (Q:=avoid q) a b (by trivial) (by intro;simp [avoid,run])] at e
  linear_combination e

theorem prove_claim_1 : claim_1 := by
  intro q _
  have e := binaryF (1:Polynomial ℤ) Polynomial.X q
  rw [map_one,mul_one] at e
  unfold bi Y
  rw [show q+2=q+1+1 from rfl,pow_succ _ (q+1)]
  linear_combination (C Polynomial.X) * e

-- A nonempty block language. For fewer than q initial ones, removing
-- those ones and a zero leaves Q. Longer runs come from the insertion.
theorem cycleMass (P Q : Bits → Prop) (q : ℕ) (hq : 0 < q)
    (notAll : ∀ i, ¬P (ones i))
    (small : ∀ i w, i < q → (P (hd0 i w) ↔ Q w))
    (big : ∀ i w, P (hd0 (i+q) w) ↔ ∃ u, w = false::u ∧ P (hd0 i u))
    (a b : K) :
    (1-X*C b)*(1-X*C a*(X*C b)^q)*seriesW P a b =
      (1-(X*C b)^q)*(X*C a*seriesW Q a b) := by
  have rule (v) (lt : run true v+1 < q) : P (true::v) ↔ P v := by
    rcases splitBits v with ⟨i,rfl⟩|⟨i,w,rfl⟩
    · exact iff_of_false (notAll (i+1)) (notAll i)
    rw [runHd] at lt
    rw [← hdMore,small _ _ lt,small i w (by omega)]
  have head : seriesW (front P) a b = X*C a * seriesW Q a b := by
    apply massFalse
    intro w
    cases w with
    | nil => simp [front,show ¬P [] from notAll 0]
    | cons c v =>
      cases c with
      | false => simpa [front,hd0,ones,run] using small 0 v hq
      | true => simp [front,run]
  let T (w) := P w ∧ q ≤ run true w
  have long : seriesW T a b = X*C a*(X*C b)^q*seriesW P a b := by
    rw [← pow_one (X*C a)]
    apply massMap a b 1 q (ins q) (insInj q)
    · intro w
      constructor
      · rintro ⟨ok,ge⟩
        rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
        · exact False.elim (notAll _ ok)
        rw [runHd] at ge
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ge
        obtain ⟨v,rfl,hv⟩ := (big j u).mp ok
        exact ⟨_,hv,insHd _ _ _⟩
      rintro ⟨w,h,rfl⟩
      rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
      · exact False.elim (notAll _ h)
      unfold T
      rw [insHd,runHd]
      exact ⟨(big _ _).mpr ⟨u,rfl,h⟩,by omega⟩
    · intro w h
      rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
      · exact False.elim (notAll _ h)
      refine ⟨by rw [insLen];omega,?_⟩
      rw [insHd]
      simp [hd0,ones,List.count_replicate]
      omega
  have split (w) : P w ↔ low P q w ∨ T w := by
    rcases lt_or_ge (run true w) q with a|a
    · simp [low,T,a,a.not_ge]
    simp [low,T,a,a.not_gt]
  have dis (w) (l : low P q w) (r : T w) := l.2.not_ge r.2
  have eq := massSplit a b split dis
  rw [long] at eq
  have lowEq := massLow a b q rule
  rw [head] at lowEq
  linear_combination (1-X*C b) * eq + lowEq

def pBack (q : ℕ) (w : Bits) := ∃ b, w = hd0 b (zeros (b/q))

theorem pBackEq (q : ℕ) : primeBlock q = fun w => pBack q w.reverse := by
  funext w
  apply propext
  unfold primeBlock pBack
  apply exists_congr
  intro b
  rw [← List.reverse_inj (xs:=w)]
  simp only [List.reverse_append,zeros,ones,List.reverse_replicate,hd0]
  rw [List.replicate_succ]

theorem pHead (q i w) : pBack q (hd0 i w) ↔ w = zeros (i/q) := by
  constructor
  · rintro ⟨b,eq⟩
    obtain ⟨rfl,rfl⟩ := splitUniq eq
    rfl
  rintro rfl
  exact ⟨i,rfl⟩

theorem prove_claim_5 : claim_5 := by
  intro q hq
  have none (i) : ¬ pBack q (ones i) := by rintro ⟨_,eq⟩;exact notOne eq.symm
  have sm (i w) (h : i < q) : pBack q (hd0 i w) ↔ w = [] := by rw [pHead,Nat.div_eq_of_lt h];rfl
  have bg (i w) :
      pBack q (hd0 (i+q) w) ↔ ∃ u, w = false::u ∧ pBack q (hd0 i u) := by
    simp [pHead,Nat.add_div_right i hq,zeros,List.replicate_succ]
  have e := cycleMass _ _ q hq none sm bg (1:Polynomial ℤ) Polynomial.X
  rw [massUnit,map_one,mul_one,mul_one,mul_pow _ _ q] at e
  unfold bi Y
  rw [pBackEq,massReverse,pow_succ X q]
  linear_combination e

def allTrue (w : Bits) := false ∉ w
def hasBlock (q : ℕ) (w : Bits) := backOK q w ∧ false ∈ w

theorem pureEq (a b : K) : (1-X*C b)*seriesW allTrue a b = 1 := by
  let T (w) := ∃ u, allTrue u ∧ true::u = w
  have split (w) : allTrue w ↔ w = [] ∨ T w := by
    cases w with
    | nil => simp [allTrue]
    | cons c w => cases c <;> simp [T,allTrue]
  have eq := massSplit a b split (by rintro _ rfl;simp [T])
  rw [massUnit,massTrue (P:=allTrue) (Q:=T) a b (fun _ => Iff.rfl)] at eq
  linear_combination eq

theorem backCycle (hq : 0 < q) (a b : K) :
    (1-X*C b)*(1-X*C a*(X*C b)^q)*seriesW (hasBlock q) a b =
      (1-(X*C b)^q)*(X*C a*seriesW (backOK q) a b) := by
  apply cycleMass _ _ _ hq
  · intro i;simp [hasBlock,ones]
  · intro i w lt
    have lo := lt.trans_le (Nat.le_mul_of_pos_right q (show 0 < run false w+1 by omega))
    have yes : false ∈ hd0 i w := by simp [hd0]
    simp [hasBlock,okHd hq i w,lo,yes]
  intro i w
  have yes (j u) : hasBlock q (hd0 j u) ↔ backOK q (hd0 j u) :=
    and_iff_left (by simp [hd0])
  constructor
  · intro h
    obtain ⟨u,hu,e⟩ := preIns hq h.1 (by rw [runHd];omega) (by rw [hdLen];omega)
    rcases splitBits u with ⟨j,rfl⟩|⟨j,v,rfl⟩
    · rw [insOne] at e
      exact False.elim (notOne e.symm)
    rw [insHd] at e
    obtain ⟨le,rfl⟩ := splitUniq e
    rw [show i=j by omega]
    exact ⟨v,rfl,(yes _ _).mpr hu⟩
  rintro ⟨u,rfl,hu⟩
  rw [yes,← insHd]
  exact (insOk hq _).1.mpr hu.1

theorem decGF (hq : 0 < q) (a b : K) :
    (1-X*C b-X*C a+X*C a*(X*C b)^(q+1))*seriesW (decreasing q) a b = 1-X*C a*(X*C b)^q := by
  have split (w) : backOK q w ↔ allTrue w ∨ hasBlock q w := by
    rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
    · simp [allTrue,ones];exact okOnes _ _
    have z : false ∈ hd0 i u := by simp [hd0]
    simp [allTrue,hasBlock,z]
  have tot := massSplit a b split (fun _ p h => p h.2)
  unfold decreasing
  rw [massReverse,pow_succ _ q]
  linear_combination backCycle hq a b + (1-X*C a*(X*C b)^q)*pureEq a b +
    (1-X*C b)*(1-X*C a*(X*C b)^q)*tot

theorem prove_claim_6 : claim_6 := by
  intro q hq
  have e := decGF hq (1:Polynomial ℤ) Polynomial.X
  rw [map_one,mul_one,mul_pow _ _ (q+1),mul_pow _ _ q] at e
  unfold bi Y
  rw [pow_succ X (q+1)]
  linear_combination e

theorem prove_claim_8 : claim_8 := by
  intro q hq
  have e := decGF hq (1:ℤ) 1
  have iden : seriesW (decreasing q) (1:ℤ) 1 = PowerSeries.mk (fun n => (number (decreasing q) n:ℤ)) := by
    ext n
    simp [seriesW,number]
  rw [iden,map_one,mul_one] at e
  rw [pow_succ X (q+1)]
  linear_combination e

theorem signedCounts (P : Bits → Prop) (n) :
    coeff n (seriesW P 1 (-1:ℤ)) =
      (((members P n).filter fun w => w.count true % 2 = 0).card:ℤ)
        - (((members P n).filter fun w => w.count true % 2 = 1).card:ℤ) := by
  rw [seriesW,coeff_mk,← sum_boole,← sum_boole,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (w.count true) with eq|eq <;> simp [eq]

theorem prove_claim_7 : claim_7 := by
  intro n q hq
  dsimp only
  rw [← signedCounts]
  let z : ℤ := (-1)^q
  let F := seriesW (decreasing q) 1 (-1:ℤ)
  have gen : (1-C z*X^(q+2))*F = 1-C z*X^(q+1) := by
    have e := decGF hq (1:ℤ) (-1)
    rw [map_one,mul_one,mul_pow _ _ (q+1),mul_pow _ _ q,pow_succ (C (-1:ℤ)) q] at e
    unfold z F
    rw [map_pow,pow_succ X (q+1),pow_succ X q]
    rw [map_neg,map_one] at e ⊢
    linear_combination e
  change |coeff n F| ≤ 1
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [sub_mul,one_mul,mul_assoc] at gen
    have eq := congrArg (coeff n) gen
    simp only [map_sub,coeff_one,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul'] at eq
    have absz : |z| = 1 := by simp [z,abs_pow]
    by_cases big : q+2 ≤ n
    · rw [ite_eq_left big,ite_eq_right (show n ≠ 0 by omega),
        ite_eq_right (show n ≠ q+1 by omega),mul_zero,sub_zero] at eq
      rw [sub_eq_zero.mp eq,abs_mul,absz,one_mul]
      exact ih _ (by omega)
    rw [ite_eq_right big,mul_zero,sub_zero] at eq
    rw [eq]
    by_cases no : n = 0
    · subst n;simp
    rw [ite_eq_right no]
    split_ifs <;> simp [absz]

-- First-order marks for the two popularities.
abbrev DScalar := DualNumber ℤ
abbrev ZSeries := PowerSeries ℤ
abbrev DSeries := DualNumber ZSeries
def pairD {R : Type} (x y : R) : DualNumber R := ⟨x,y⟩

theorem fp {R : Type} (x y : R) : (pairD x y).fst = x := rfl
theorem sp {R : Type} (x y : R) : (pairD x y).snd = y := rfl

noncomputable def unpack (F : PowerSeries DScalar) : DSeries :=
  ⟨PowerSeries.mk fun n => (coeff n F).fst,PowerSeries.mk fun n => (coeff n F).snd⟩

noncomputable def jet : PowerSeries DScalar →+* DSeries where
  toFun := unpack
  map_zero' := by apply TrivSqZeroExt.ext <;> ext n <;> simp [unpack]
  map_one' := by
    apply TrivSqZeroExt.ext <;> ext n <;> simp [unpack,coeff_one] <;> split <;> simp
  map_add' := by
    intro f g
    apply TrivSqZeroExt.ext
    · change (unpack (f+g)).fst = (unpack f).fst + (unpack g).fst
      ext n;simp [unpack]
    change (unpack (f+g)).snd = (unpack f).snd + (unpack g).snd
    ext n;simp [unpack]
  map_mul' := by
    intro f g
    apply TrivSqZeroExt.ext
    · change (unpack (f*g)).fst = (unpack f).fst * (unpack g).fst
      ext n;simp [unpack,coeff_mul,TrivSqZeroExt.fst_sum]
    change (unpack (f*g)).snd =
      (unpack f).fst * (unpack g).snd + (unpack f).snd * (unpack g).fst
    ext n;simp [unpack,coeff_mul,sum_add_distrib,TrivSqZeroExt.snd_sum]

theorem jetX : jet X = pairD X 0 := by
  change unpack _ = _
  apply TrivSqZeroExt.ext <;> ext n <;> simp [unpack,coeff_X,fp,sp] <;> split <;> simp

theorem jetC (a : DScalar) : jet (C a) = pairD (C a.fst) (C a.snd) := by
  change unpack _ = _
  apply TrivSqZeroExt.ext <;> ext n <;> simp only [unpack,fp,sp,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk,coeff_mk,coeff_C] <;> split <;> simp

noncomputable def countSeries (P : Bits → Prop) : ZSeries := PowerSeries.mk fun n => (number P n:ℤ)
def marked (b c : Bool) : DScalar := pairD 1 (if b = c then 1 else 0)

theorem markPow (z : ℤ) (n : ℕ) :
    (pairD 1 z)^n = pairD 1 ((n:ℤ)*z) := by
  induction n with
  | zero => rw [pow_zero];simp;rfl
  | succ n ih =>
    rw [pow_succ,ih]
    apply TrivSqZeroExt.ext
    · exact one_mul _
    change 1*z+(n:ℤ)*z*1=(↑(n+1):ℤ)*z
    push_cast;ring

theorem jetSeries (P : Bits → Prop) (b : Bool) :
    jet (seriesW P (marked b false) (marked b true)) = pairD (countSeries P) (popGen P b) := by
  change unpack _ = _
  apply TrivSqZeroExt.ext <;> ext n <;> cases b <;>
    simp [unpack,countSeries,number,popGen,popularity,seriesW,marked,
      markPow,fp,sp,TrivSqZeroExt.fst_sum,TrivSqZeroExt.snd_sum]

theorem popEq (hq : 0 < q) (b : Bool) :
    (1-2*X+X^(q+2))*popGen (decreasing q) b +
      (-X+(if b then (↑q+1:ZSeries) else 1)*X^(q+2))*countSeries (decreasing q)
      = -(if b then (q:ZSeries) else 1)*X^(q+1) := by
  have eq := congrArg jet (decGF hq (marked b false) (marked b true))
  simp only [map_sub,map_add,map_mul,map_pow,map_one,jetSeries,jetX,jetC] at eq
  have s := congrArg TrivSqZeroExt.snd eq
  cases b <;>
    simp [marked,fp,sp,TrivSqZeroExt.snd_pow,TrivSqZeroExt.fst_pow,smul_eq_mul,nsmul_eq_mul] at s
  · simp
    linear_combination s
  rw [← pow_succ X (q-1),Nat.sub_add_cancel hq] at s
  simp
  linear_combination s

theorem prove_claim_9 : claim_9 := by
  intro q hq
  have cnt : (1-2*X+X^(q+2))*countSeries (decreasing q) = 1-X^(q+1) :=
    prove_claim_8 q hq
  have one := popEq hq true
  have zero := popEq hq false
  simp only [ite_true,Bool.false_eq_true,ite_false] at one zero
  constructor
  · linear_combination (1-2*X+X^(q+2))*one - (-X+((q:ZSeries)+1)*X^(q+2))*cnt
  linear_combination (1-2*X+X^(q+2))*zero - (-X+X^(q+2))*cnt

variable {A B : Set Bits} {L M : Code} {a b c e : Bits} {Z : ℕ → Code}

theorem hsymm (u v : Bits) : hdist u v = hdist v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [hdist]
  | cons a u ih =>
    cases v with
    | nil => simp [hdist]
    | cons b v => simp [hdist,ih v,eq_comm]

theorem hself (u : Bits) : hdist u u = 0 := by
  induction u <;> simp_all [hdist]

theorem hdrop (w u v : Bits) : hdist (w++u) (w++v) = hdist u v := by
  induction w <;> simp_all [hdist]

theorem hflip (w u : Bits) :
    hdist (w ++ true::u) (w ++ false::u) = 1 := by rw [hdrop];simp [hdist,hself]

theorem prepend (w : Bits) (h : withEnds A L a b) :
    withEnds ((fun v => w++v) '' A) (L.map (fun v => w++v)) (w++a) (w++b) := by
  obtain ⟨⟨⟨nd,mem⟩,adj⟩,first,last⟩ := h
  refine ⟨⟨⟨nd.map (fun _ _ eq => List.append_cancel_left eq),?_⟩,?_⟩,?_,?_⟩
  · intro u
    simp [Set.mem_image,mem]
  · exact (List.isChain_map _).mpr (adj.imp (fun _ _ e => by simpa only [hdrop] using e))
  · rw [List.head?_map,first];rfl
  rw [List.getLast?_map,last];rfl

theorem reversed (h : withEnds A L a b) : withEnds A L.reverse b a := by
  obtain ⟨⟨⟨nd,mem⟩,adj⟩,first,last⟩ := h
  exact ⟨⟨⟨List.nodup_reverse.mpr nd,fun w => by simpa using mem w⟩,
    List.isChain_reverse.mpr (adj.imp (fun x y e => by rw [hsymm];exact e))⟩,
    List.head?_reverse.trans last,List.getLast?_reverse.trans first⟩

theorem combineCodes (h : withEnds A L a b) (g : withEnds B M c e)
    (dis : Disjoint A B) (join : hdist b c = 1) : withEnds (A ∪ B) (L++M) a e := by
  obtain ⟨⟨⟨nd,mem⟩,adj⟩,first,last⟩ := h
  obtain ⟨⟨⟨nd',mem'⟩,adj'⟩,first',last'⟩ := g
  refine ⟨⟨⟨nd.append nd' ?_,?_⟩,adj.append adj' ?_⟩,?_,?_⟩
  · exact fun w hw hw' => Set.disjoint_left.mp dis ((mem w).mp hw) ((mem' w).mp hw')
  · intro u;simp [mem,mem']
  · rw [last,first'];simpa using join.le
  · rw [List.head?_append,first];rfl
  rw [List.getLast?_append,last'];rfl

theorem previous (h : prevZ n Z) (lt : k < n) : zSpec k (Z k) := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · rw [h.1]
    refine ⟨⟨⟨by simp,fun w => ?_⟩,by simp⟩,rfl,rfl⟩
    simp [Zset,Wset,family,decreasing]
    rintro rfl;trivial
  exact h.2 k pos lt

theorem cellEnds (h : prevZ n Z) (jpos : 0 < j) (fit : i+j ≤ n) :
    withEnds (cellSet n i j) (cell Z n i j)
      (chunk i j ++ initial (n-i-j)) (chunk i j ++ star001 (n-i-j)) :=
  prepend _ (previous h (by omega : n-i-j < n))

theorem chunkMore (i j : ℕ) : chunk i (j+1) = chunk i j ++ [true] := by
  simp only [chunk,ones,List.replicate_add,List.append_assoc]
  rfl

theorem lineDis (i j n : ℕ) :
    Disjoint (cellSet n (i+1) j) (cellSet n i (j+1)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,_,rfl⟩ ⟨v,_,eq⟩
  simp only [chunk,zeros,ones,List.replicate_add,List.append_assoc] at eq
  cases j <;> simp [List.replicate_succ] at eq

theorem lineStep (i j : ℕ) (w : Bits) :
    hdist (chunk (i+1) j ++ w) (chunk i (j+1) ++ w) = 1 := by
  rw [show chunk (i+1) j ++ w = zeros i ++ false :: (ones j ++ w) by
        simp [chunk,zeros,List.replicate_add],
      show chunk i (j+1) ++ w = zeros i ++ true :: (ones j ++ w) by
        simp [chunk,ones,List.replicate_succ],hsymm,hflip]

theorem columnDis (lt : i+j < n) :
    Disjoint (cellSet n i (j+1)) (cellSet n i j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,_,rfl⟩ ⟨v,hv,e⟩
  change chunk i j ++ v = chunk i (j+1) ++ u at e
  rw [chunkMore,List.append_assoc] at e
  have z := List.append_cancel_left e
  have head := hv.2.resolve_left (by omega)
  simp [z] at head

theorem columnStep (i j : ℕ) (r : ℕ) :
    hdist (chunk i (j+1) ++ star001 r) (chunk i j ++ initial (r+1)) = 1 := by
  rw [chunkMore,List.append_assoc,initial]
  exact hflip _ _

theorem prove_claim_13 : claim_13 := by
  intro n Z prev i j hj ji hi _ fit
  dsimp only
  have a := cellEnds (i:=i) prev hj fit
  have e := cellEnds (i:=i-1) (j:=j+1) prev (by omega) (by omega)
  rw [show n-(i-1)-(j+1) = n-i-j by omega] at e
  have dis := lineDis (i-1) j n
  have flip := lineStep (i-1) j
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at dis flip
  refine ⟨fun _ => a,?_,?_,?_,fun _ => combineCodes a (reversed e) dis (flip _),?_,
    combineCodes (reversed a) e dis (flip _)⟩
  · intro eq
    simp [cell,show n-i-j=0 by omega,prev.1]
  · intro lt
    have b := cellEnds (i:=i) (j:=j+1) prev (by omega) (by omega)
    rw [show n-i-(j+1)=n-i-j-1 by omega] at b
    apply combineCodes b a (columnDis (by omega))
    have eq := columnStep i j (n-i-j-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ n-i-j by omega)] at eq
  · intro eq
    have one := (previous (k:=1) prev (by omega))
    have val : Z 1 = [[false]] := by
      obtain ⟨L,le⟩ := List.head?_eq_some_iff.mp one.2.1
      have nd := one.1.1.1
      rw [le] at nd
      have empty : L = [] := by
        cases L with
        | nil => rfl
        | cons b t =>
          have mem := (one.1.1.2 b).mp (by simp [le])
          have h := mem.2.resolve_left (by decide)
          obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp h
          have len := mem.1.1
          simp at len
          subst u
          exact ((List.nodup_cons.mp nd).1 (by exact List.mem_cons_self)).elim
      rw [le,empty];rfl
    simp [cell,show n-i-(j+1)=0 by omega,show n-i-j=1 by omega,prev.1,val]
  intro eq
  simp [cell,show n-i-j=0 by omega,show n-(i-1)-(j+1)=0 by omega,prev.1]

theorem runZero (u : Bits) : run false (u ++ [true]) = run false u := by
  induction u with
  | nil => simp [run]
  | cons b u ih => cases b <;> simp [run,ih]

theorem endOne (hq : 0 < q) (w : Bits) : backOK q (w++[true]) ↔ backOK q w := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    rcases splitBits w with ⟨i,rfl⟩|⟨i,u,rfl⟩
    · have eq : ones i ++ [true] = ones (i+1) := by rw [ones,ones,List.replicate_add];rfl
      simp [eq,okOnes]
    have eq : hd0 i u ++ [true] = hd0 i (u++[true]) := by simp [hd0]
    rw [eq,okHd hq,okHd hq,runZero]
    exact and_congr_left' (ih u (show u.length < (hd0 i u).length by rw [hdLen];omega))

theorem true_dec (hq : 0 < q) (w : Bits) : decreasing q (true::w) ↔ decreasing q w := by
  simp only [decreasing,List.reverse_cons,endOne hq]

theorem Wsplit (n : ℕ) :
    Wset (n+1) 1 = (fun w => [true]++w) '' Wset n 1 ∪ Zset (n+1) := by
  ext w
  cases w with
  | nil => simp [Zset,Wset,family]
  | cons b v =>
    cases b <;> simp [Zset,Wset,family,true_dec (by decide : 0<1)]

theorem allW (h : ∀ k, zSpec k (Z k)) (n : ℕ) :
    withEnds (Wset n 1) (wOrder Z n) (ones n) (star001 n) := by
  induction n with
  | zero =>
    refine ⟨⟨⟨by simp [wOrder],fun w => ?_⟩,by simp [wOrder]⟩,rfl,rfl⟩
    simp [wOrder,Wset,family,decreasing]
    rintro rfl;trivial
  | succ n ih =>
    have dis : Disjoint ((fun v => [true]++v) '' Wset n 1) (Zset (n+1)) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨v,_,rfl⟩ h
      simp at h
      exact (by simpa using h.2 : False)
    rw [Wsplit,wOrder]
    exact combineCodes (prepend [true] ih) (h (n+1)) dis (hflip [] (star001 n))

theorem prove_claim_17 : claim_17 := by
  intro Z spec n _
  exact allW spec n

def absorbing (P : Bits → Prop) :=
  ∀ u v : Bits, P (u++v) → P (u++zeros v.length)

theorem absorbsD (hq : 0 < q) : absorbing (decreasing q) := by
  have tail (v u : Bits) (h : backOK q (v++u)) : backOK q u := by
    induction v with
    | nil => exact h
    | cons b v ih =>
      rw [List.cons_append,backOK] at h
      exact ih h.1
  have pad (n : ℕ) (v : Bits) (hv : backOK q v) : backOK q (zeros n++v) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      have pos : 0 < q*(run false (zeros n++v)+1) := by positivity
      exact (okHd hq 0 (zeros n++v)).mpr ⟨ih,pos⟩
  intro u v h
  simp only [decreasing,List.reverse_append] at h ⊢
  rw [zeros,List.reverse_replicate]
  exact pad _ _ (tail _ _ h)

theorem reflectLists (n : ℕ) : lists (Bset n) (reflected n) := by
  induction n with
  | zero => simp [lists,Bset,reflected]
  | succ n ih =>
    obtain ⟨nd,mem⟩ := ih
    rw [reflected]
    constructor
    · rw [List.nodup_append]
      refine ⟨nd.map (by intro a b h;exact (List.cons.inj h).2),
        (List.nodup_reverse.mpr nd).map (by intro a b h;exact (List.cons.inj h).2),?_⟩
      intro a ha b hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
      simp
    intro w
    cases w with
    | nil => simp [Bset]
    | cons b u => cases b <;> simp [mem,Bset]

noncomputable def kept (P : Bits → Prop) (n : ℕ) := (reflected n).filter (fun w => decide (P w))

theorem keptLists (P : Bits → Prop) (n) : lists (family P n) (kept P n) := by
  obtain ⟨nd,mem⟩ := reflectLists n
  exact ⟨nd.filter _,fun w => by simp [kept,mem,family,Bset]⟩

theorem keepSplit (P : Bits → Prop) (n) :
    kept P (n+1) = (kept (fun v => P (false::v)) n).map (false :: ·) ++
      (kept (fun v => P (true::v)) n).reverse.map (true :: ·) := by
  simp [kept,reflected,List.filter_map,List.filter_reverse,Function.comp_def]

theorem bitMismatch (u v : Bits) (eq : u.length = v.length) :
    hdist u v ≤ u.count true + v.count true := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [hdist]
  | cons b u ih =>
    cases v with
    | nil => simp at eq
    | cons a v =>
      have := ih v (by simpa using eq)
      cases a <;> cases b <;> simp [hdist] <;> omega

variable {P : Bits → Prop}

theorem reduced (h : absorbing P) (b : Bool) : absorbing (fun w => P (b::w)) :=
  fun u v z => h (b::u) v z

theorem keptZero (h : absorbing P) (ne : kept P n ≠ []) : P (zeros n) := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨len,p⟩ := ((keptLists _ _).2 u).mp hu
  rw [← len]
  exact h [] u p

theorem firstZero (h : P (zeros n)) : (kept P n).head? = some (zeros n) := by
  induction n generalizing P with
  | zero => simpa [kept,reflected,zeros] using h
  | succ n ih =>
    have prev := ih (P:=fun v => P (false::v)) h
    rw [keepSplit,List.head?_append,List.head?_map,prev]
    rfl

theorem lastLight (h : absorbing P) (n : ℕ) {w} (e : (kept P n).getLast? = some w) :
    w.count true ≤ 1 := by
  induction n generalizing P w with
  | zero =>
    have mem := ((keptLists _ _).2 w).mp (List.mem_of_mem_getLast? e)
    have empty : w = [] := List.eq_nil_of_length_eq_zero mem.1
    simp [empty]
  | succ n ih =>
    rw [keepSplit,List.getLast?_append,List.getLast?_map,List.getLast?_reverse] at e
    by_cases no : kept (fun v => P (true::v)) n = []
    · rw [no] at e
      change ((kept (fun v => P (false::v)) n).map (false :: ·)).getLast? = some w at e
      rw [List.getLast?_map] at e
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
      simpa using ih (reduced h false) hv
    rw [firstZero (keptZero (reduced h true) no)] at e
    have z : true::zeros n = w := Option.some.inj e
    rw [← z]
    simp [zeros,List.count_replicate]

theorem keptClose (h : absorbing P) (n : ℕ) :
    (kept P n).IsChain (fun u v => hdist u v ≤ 3) := by
  induction n generalizing P with
  | zero =>
    unfold kept
    rw [reflected]
    by_cases z : P []
    · simp [z]
    simp [z]
  | succ n ih =>
    rw [keepSplit]
    apply List.IsChain.append
    · apply (List.isChain_map _).mpr
      exact (ih (reduced h false)).imp (fun _ _ e => by simpa [hdist] using e)
    · apply (List.isChain_map _).mpr
      apply List.isChain_reverse.mpr
      exact (ih (reduced h true)).imp (fun _ _ e => by simpa [hdist,hsymm] using e)
    rw [List.getLast?_map,List.head?_map,List.head?_reverse]
    intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hv
    have a := lastLight (reduced h false) n hx
    have b := lastLight (reduced h true) n hy
    have left := ((keptLists (fun v => P (false::v)) n).2 x).mp (List.mem_of_mem_getLast? hx)
    have right := ((keptLists (fun v => P (true::v)) n).2 y).mp (List.mem_of_mem_getLast? hy)
    have e := bitMismatch x y (left.1.trans right.1.symm)
    simp [hdist]
    omega

theorem prove_claim_12 : claim_12 := by
  intro n q hq
  exact ⟨keptLists _ _,keptClose (absorbsD hq) n⟩

def zSmall : ℕ → Code
  | 0 => [[]]
  | 1 => [[false]]
  | 2 => [[false,false]]
  | 3 => [[false,false,false],[false,false,true]]
  | _ => []

theorem zSmallSpec : prevZ 4 zSmall := by
  refine ⟨rfl,?_⟩
  intro k hk lt
  have valid : ∀ w, w ∈ zSmall k ↔ w ∈ Zset k := by
    intro w
    interval_cases k <;>
      simp only [zSmall,Zset,Wset,family,Set.mem_ofPred_eq,decreasing]
    · cases w with
      | nil => simp
      | cons b u =>
        cases u with
        | nil => cases b <;> simp [backOK,run]
        | cons => simp
    · cases w with
      | nil => simp
      | cons b u =>
        cases u with
        | nil => simp
        | cons a u =>
          cases u with
          | nil => cases b <;> cases a <;> simp [backOK,run]
          | cons => simp
    cases w with
    | nil => simp
    | cons b u =>
      cases u with
      | nil => simp
      | cons a u =>
        cases u with
        | nil => simp
        | cons t u =>
          cases u with
          | nil => cases b <;> cases a <;> cases t <;> simp [backOK,run]
          | cons => simp
  refine ⟨⟨⟨?_,valid⟩,?_⟩,?_,?_⟩ <;> interval_cases k <;> decide

-- v2 Lemma 5(iii), taken literally. For n=4, r=3 is also case (i).
-- No element of the union can begin 01. This is only an overlap of
-- boundary cases, not a counterexample to the Hamiltonian path result.
theorem refute_claim_15 : ¬ claim_15 := by
  intro all
  obtain ⟨L,good,head,_⟩ :=
    (all 4 3 (by decide) (by decide) (by decide) (by decide) zSmall zSmallSpec).2.2.1 rfl
  let w : Bits := [false,true,false,false]
  have hw : w ∈ L := List.mem_of_mem_head? head
  have starts (r) (hr : 2 ≤ r) (lr : r ≤ 4) : w ∉ diagonal 4 r := by
    rintro ⟨j,hj,le,s,_,e⟩
    have a : j=1 := by omega
    subst j
    have lo : 3 ≤ r := by omega
    interval_cases r <;> simp [chunk,zeros,ones,w] at e
  have bad := ((good.1.2 w).mp hw).1
  rcases bad with (h|h)|h
  · exact starts 4 (by decide) (by decide) h
  · exact starts 3 (by decide) (by decide) h
  exact starts 2 (by decide) (by decide) h

end Audit.A8019
