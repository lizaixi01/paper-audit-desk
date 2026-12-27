import Mathlib
import Audit.A8019

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10341

open Audit.A8019

-- A maximal zero-run and the one-run after it. r is their total length.
def block (r j : ℕ) (u : Bits) := zeros (r-j) ++ (ones j ++ u)

-- Parse the word from the left. Each complete pair has r-j > j > 0.
-- An all-zero suffix, possibly empty, is allowed.
inductive Zword : ℕ → Bits → Prop
  | plain (n) : Zword n (zeros n)
  | cons {n r j u} : 0 < j → 2*j < r → r ≤ n → Zword (n-r) u →
    Zword n (block r j u)

-- [REPAIR] Star convention: fill the available suffix with the first bits of
-- 001001... as forced by the lengths, Z₁,Z₂,Z₃ (L858–60) and L1479.
def cyclicSuffix : ℕ → Bits
  | 0 => []
  | 1 => [false]
  | 2 => [false,false]
  | n+3 => false :: false :: true :: cyclicSuffix n

def startSuffix : ℕ → Bits
  | 0 => []
  | n+1 => false :: cyclicSuffix n

def builtSpec (k : ℕ) (L : Code) := withEnds {w | Zword k w} L (startSuffix k) (cyclicSuffix k)
def indSpec (n : ℕ) (Z : ℕ → Code) := Z 0 = [[]] ∧ ∀ k, 1 ≤ k → k < n → builtSpec k (Z k)

variable {n k r i j t p : ℕ} {u v w : Bits}
variable {A B : Set Bits} {L M : Code} {a b c e : Bits} {Z : ℕ → Code}

theorem lengthZ (h : Zword n w) : w.length = n := by
  induction h with
  | plain => simp [zeros]
  | cons _ _ _ _ ih => simp [block,ones,zeros,ih]; omega

theorem headZ (h : Zword n w) : w = [] ∨ ∃ v, w = false :: v := by
  cases h with
  | plain n => cases n <;> simp [zeros,List.replicate_succ]
  | @cons n r j u _ _ _ _ =>
    rw [block, show r-j=r-j-1+1 by omega]
    simp [zeros,List.replicate_succ]

def peel (b : Bool) : Bits → ℕ × Bits
  | [] => (0,[])
  | c :: w => if c = b then ((peel b w).1+1,(peel b w).2) else (0,c::w)

theorem peelRun (b : Bool) (j : ℕ) (h : peel b w = (0,w)) :
    peel b (List.replicate j b ++ w) = (j,w) := by
  induction j with
  | zero => exact h
  | succ j ih => simp [List.replicate_succ,peel,ih]

-- Row 0 stands for the singleton 0^n. All other rows are diagonals.
def valid (n r j : ℕ) (u : Bits) :=
  (r = 0 ∧ j = 0 ∧ u = []) ∨ (0 < j ∧ 2*j < r ∧ r ≤ n ∧ Zword (n-r) u)
def render (n r j : ℕ) (u : Bits) := if r = 0 then zeros n else block r j u

def decode (w : Bits) : ℕ × ℕ × Bits :=
  let z := peel false w
  let o := peel true z.2
  (if o.1 = 0 then 0 else z.1 + o.1, o)

theorem readBack (h : valid n r j u) : decode (render n r j u) = (r,j,u) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨hj,hr,_,hu⟩
  · have e : peel false (zeros n) = (n,[]) := by
      simpa [zeros] using peelRun false n (w:=[]) rfl
    simp [decode,render,e,peel]
  have hz : peel false (ones j ++ u) = (0,ones j ++ u) := by
    cases j with
    | zero => omega
    | succ => simp [ones,List.replicate_succ,peel]
  have ho : peel true u = (0,u) := by
    rcases headZ hu with rfl|⟨v,rfl⟩ <;> rfl
  simp only [render,ite_eq_right (show r ≠ 0 by omega),block,decode,zeros,peelRun false (r-j) hz]
  simp only [ones,peelRun true j ho,ite_eq_right (show j ≠ 0 by omega),Nat.sub_add_cancel (show j ≤ r by omega)]

abbrev Mask := ℕ → ℕ → Bits → Prop
variable {P Q : Mask}

def cover (n : ℕ) (P : Mask) : Set Bits :=
  {w | ∃ r j u, valid n r j u ∧ P r j u ∧ render n r j u = w}
def route (n : ℕ) (P : Mask) := withEnds (cover n P)

theorem sameCover (h : ∀ r j u, valid n r j u → (P r j u ↔ Q r j u)) :
    cover n P = cover n Q := by
  ext w
  constructor <;> rintro ⟨r,j,u,vp,hp,rfl⟩
  · exact ⟨r,j,u,vp,(h r j u vp).mp hp,rfl⟩
  exact ⟨r,j,u,vp,(h r j u vp).mpr hp,rfl⟩

theorem changeRoute (h : route n P L a b)
    (eq : ∀ r j u, valid n r j u → (P r j u ↔ Q r j u)) : route n Q L a b := by
  unfold route
  rw [← sameCover eq]
  exact h

theorem coverUnion (n : ℕ) (P Q : Mask) :
    cover n (fun r j u => P r j u ∨ Q r j u) = cover n P ∪ cover n Q := by
  ext w
  constructor
  · rintro ⟨r,j,u,vp,hp|hq,rfl⟩
    · exact .inl ⟨r,j,u,vp,hp,rfl⟩
    exact .inr ⟨r,j,u,vp,hq,rfl⟩
  rintro (⟨r,j,u,vp,hp,rfl⟩|⟨r,j,u,vp,hp,rfl⟩)
  · exact ⟨r,j,u,vp,.inl hp,rfl⟩
  exact ⟨r,j,u,vp,.inr hp,rfl⟩

theorem merge (h : route n P L a b) (g : route n Q M c e) (link : hdist b c = 1)
    (sep : ∀ r j u, P r j u → Q r j u → False) :
    route n (fun r j u => P r j u ∨ Q r j u) (L ++ M) a e := by
  unfold route
  rw [coverUnion]
  apply combineCodes h g _ link
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,y,z,vp,hp,rfl⟩ ⟨r,j,u,vq,hq,eq⟩
  have eq' := (readBack vq).symm.trans ((congrArg decode eq).trans (readBack vp))
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq' |>.imp_right Prod.mk.inj
  exact sep _ _ _ hp hq

theorem unitRoute (vld : valid n r j u) :
    route n (fun x y z => x=r ∧ y=j ∧ z=u) [render n r j u] (render n r j u) (render n r j u) := by
  refine ⟨⟨⟨by simp,fun w => ?_⟩,by simp⟩,rfl,rfl⟩
  constructor
  · rintro hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨_,_,_,vld,⟨rfl,rfl,rfl⟩,rfl⟩
  rintro ⟨x,y,z,_,⟨rfl,rfl,rfl⟩,rfl⟩
  simp

theorem zeroRoute (n) :
    route n (fun r _ _ => r = 0) [zeros n] (zeros n) (zeros n) := by
  apply changeRoute (unitRoute (n:=n) (r:=0) (j:=0) (u:=[]) (.inl ⟨rfl,rfl,rfl⟩))
  rintro x y z (⟨rfl,rfl,rfl⟩|⟨_,_,_,_⟩)
  · simp
  omega

theorem blockRoute (r j : ℕ) (hj : 0 < j) (fit : 2*j < r) (le : r ≤ n)
    (h : withEnds {u | Zword (n-r) u ∧ P r j u} L a b) :
    route n (fun x y z => x = r ∧ y = j ∧ P r j z)
      (L.map (block r j)) (block r j a) (block r j b) := by
  have eq : cover n (fun x y z => x = r ∧ y = j ∧ P r j z) =
      (fun v => zeros (r-j) ++ ones j ++ v) '' {u | Zword (n-r) u ∧ P r j u} := by
    ext w
    constructor
    · rintro ⟨x,y,z,vp,⟨rfl,rfl,hp⟩,rfl⟩
      exact ⟨z,⟨(vp.resolve_left (by omega)).2.2.2,hp⟩,
        by simp [render,block,show x ≠ 0 by omega]⟩
    rintro ⟨z,⟨hz,hp⟩,rfl⟩
    exact ⟨r,j,z,.inr ⟨hj,fit,le,hz⟩,⟨rfl,rfl,hp⟩,
      by simp [render,block,show r ≠ 0 by omega]⟩
  unfold route
  rw [eq]
  simpa only [List.append_assoc,block] using! prepend (zeros (r-j) ++ ones j) h

theorem rowStep (j : ℕ) (fit : j < r) (u : Bits) :
    hdist (block r j u) (block r (j+1) u) = 1 := by
  rw [block,block, show r-j=r-(j+1)+1 by omega]
  rw [show zeros (r-(j+1)+1) = zeros (r-(j+1)) ++ [false] by
        simp [zeros,List.replicate_add],
      show ones (j+1) = true :: ones j by simp [ones,List.replicate_succ],
      List.append_assoc,hsymm]
  exact hflip _ _

theorem colStep (r j : ℕ) (u : Bits) :
    hdist (block (r+1) (j+1) u) (block r j (false :: u)) = 1 := by
  simp only [block,Nat.add_sub_add_right,hdrop]
  rw [show ones (j+1) = ones j ++ [true] by simp [ones,List.replicate_add],
      List.append_assoc]
  exact hflip _ _

-- Consecutive units run in alternating directions. p is the parity to reverse.
def snake (p : ℕ) (F : ℕ → Code) : ℕ → Code
  | 0 => []
  | k+1 => snake p F k ++ if (k+1)%2 = p then (F (k+1)).reverse else F (k+1)

theorem snakeRoute {F : ℕ → Code} {S : ℕ → Mask} {f g : ℕ → Bits}
    (p : ℕ) (hp : p ≤ 1) (ht : 1 ≤ t)
    (units : ∀ i, 1 ≤ i → i ≤ t → route n (S i) (F i) (f i) (g i))
    (fs : ∀ i, 1 ≤ i → i < t → hdist (f i) (f (i+1)) = 1)
    (gs : ∀ i, 1 ≤ i → i < t → hdist (g i) (g (i+1)) = 1)
    (apart : ∀ i k, 1 ≤ i → i < k → k ≤ t → ∀ x y z, S i x y z → S k x y z → False) :
    route n (fun x y z => ∃ i, 1 ≤ i ∧ i ≤ t ∧ S i x y z) (snake p F t)
      (if 1 = p then g 1 else f 1) (if t%2 = p then f t else g t) := by
  induction t,ht using Nat.le_induction with
  | base =>
    simp only [snake,List.nil_append,show 1%2=1 by rfl]
    split
    · apply changeRoute (reversed (units 1 le_rfl le_rfl))
      intro x y z _
      exact ⟨fun h => ⟨1,le_rfl,le_rfl,h⟩,fun ⟨i,hi,hi',h⟩ => by rwa [le_antisymm hi' hi] at h⟩
    apply changeRoute (units 1 le_rfl le_rfl)
    intro x y z _
    exact ⟨fun h => ⟨1,le_rfl,le_rfl,h⟩,fun ⟨i,hi,hi',h⟩ => by rwa [le_antisymm hi' hi] at h⟩
  | succ t ht ih =>
    have h := ih (fun i hi h => units i hi (by omega)) (fun i hi h => fs i hi (by omega))
      (fun i hi h => gs i hi (by omega)) (fun i k hi h hk => apart i k hi h (by omega))
    have u := units (t+1) (by omega) le_rfl
    have last : route n (S (t+1))
        (if (t+1)%2=p then (F (t+1)).reverse else F (t+1))
        (if (t+1)%2=p then g (t+1) else f (t+1))
        (if (t+1)%2=p then f (t+1) else g (t+1)) := by
      split
      · exact reversed u
      exact u
    rw [snake]
    refine changeRoute (merge h last ?_ ?_) ?_
    · split_ifs <;> first | omega | exact gs t ht (by omega) | exact fs t ht (by omega)
    · rintro x y z ⟨k,hk,le,h'⟩
      exact apart k _ hk (by omega) le_rfl x y z h'
    intro x y z _
    constructor
    · rintro (⟨k,hk,le,h'⟩|h')
      · exact ⟨k,hk,by omega,h'⟩
      exact ⟨t+1,by omega,le_rfl,h'⟩
    rintro ⟨k,hk,le,h'⟩
    rcases lt_or_eq_of_le le with lt|rfl
    · exact .inl ⟨k,hk,by omega,h'⟩
    exact .inr h'

def row (p r t : ℕ) (L : Code) := snake p (fun j => L.map (block r j)) t
theorem rowRoute (hp : p ≤ 1) (ht : 1 ≤ t) (fit : 2*t < r) (le : r ≤ n)
    {D : Bits → Prop} (h : withEnds {u | Zword (n-r) u ∧ D u} L a b) :
    route n (fun x y z => x=r ∧ 1 ≤ y ∧ y ≤ t ∧ D z) (row p r t L)
      (block r 1 (if 1=p then b else a)) (block r t (if t%2=p then a else b)) := by
  rw [apply_ite (block r 1),apply_ite (block r t)]
  apply changeRoute (snakeRoute (F:=fun j => L.map (block r j))
    (S:=fun i x y z => x=r ∧ y=i ∧ D z) (f:=fun j => block r j a) (g:=fun j => block r j b)
    p hp ht (fun i hi le' => blockRoute (P:=fun _ _ z => D z) _ _ hi (by omega) le h)
    (fun i _ _ => rowStep _ (by omega) _) (fun i _ _ => rowStep _ (by omega) _)
    (by intros; omega))
  intro x y z _
  constructor
  · rintro ⟨i,hi,le,hx,rfl,hz⟩
    exact ⟨hx,hi,le,hz⟩
  rintro ⟨hx,hi,le,hz⟩
  exact ⟨y,hi,le,hx,rfl,hz⟩

theorem earlier (h : indSpec n Z) (lt : k < n) : builtSpec k (Z k) := by
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · rw [h.1]
    refine ⟨⟨⟨by simp,fun w => ?_⟩,by simp⟩,rfl,rfl⟩
    constructor
    · intro hw
      obtain rfl := List.mem_singleton.mp hw
      exact .plain 0
    intro hw
    have eq := lengthZ hw
    simp_all
  exact h.2 k pos lt

theorem wholeRow (h : indSpec n Z) (hp : p ≤ 1) (ht : 1 ≤ t) (fit : 2*t < r) (le : r ≤ n) :
    route n (fun x y _ => x=r ∧ y ≤ t) (row p r t (Z (n-r)))
      (block r 1 (if 1=p then cyclicSuffix (n-r) else startSuffix (n-r)))
      (block r t (if t%2=p then startSuffix (n-r) else cyclicSuffix (n-r))) := by
  apply changeRoute (rowRoute hp ht fit le (D:=fun _ => True) (by
    simp only [and_true]
    exact earlier h (by omega : n-r < n)))
  intro x y z hv
  unfold valid at hv
  simp only [and_true]
  omega

def twoRows (Z : ℕ → Code) (n r : ℕ) :=
  let t := (r-3)/2
  row (t%2) (r-1) t (Z (n-(r-1))) ++ (row 1 r (t+1) (Z (n-r))).reverse

-- Lemma 4(i), Lemma 5(ii) and (iv) share the same traversal:
-- the lower row ends with startSuffix(d+1), the upper one enters at cyclicSuffix(d).
theorem twoRowsOK (h : indSpec n Z) (odd : r%2=1) (hr : 5 ≤ r) (le : r ≤ n)
    (tip : (r-3)/2%2=1 ∨ startSuffix (n-r) = cyclicSuffix (n-r)) :
    route n (fun x _ _ => x=r ∨ x=r-1) (twoRows Z n r)
      (block (r-1) 1 (if 1=(r-3)/2%2 then cyclicSuffix (n-(r-1)) else startSuffix (n-(r-1))))
      (block r 1 (cyclicSuffix (n-r))) := by
  let t := (r-3)/2
  have lo := wholeRow h (p:=t%2) (t:=t) (r:=r-1) (by omega) (by omega) (by omega) (by omega)
  have hi := wholeRow h (p:=1) (t:=t+1) (r:=r) le_rfl (by omega) (by omega) le
  rw [ite_eq_left rfl] at lo hi
  have finish : (if (t+1)%2=1 then startSuffix (n-r) else cyclicSuffix (n-r)) = cyclicSuffix (n-r) := by
    split <;> grind
  rw [finish] at hi
  refine changeRoute (merge lo (reversed hi) ?_ ?_) ?_
  · rw [hsymm,show n-(r-1)=n-r+1 by omega,startSuffix]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using colStep (r-1) t (cyclicSuffix (n-r))
  · intros; omega
  intro x y z hv
  unfold valid at hv
  omega

def third (Z : ℕ → Code) (n : ℕ) := (Z (n-3)).map (block 3 1)

theorem thirdOK (h : indSpec n Z) (hn : 3 ≤ n) :
    route n (fun x _ _ => x=3) (third Z n) (block 3 1 (startSuffix (n-3))) (cyclicSuffix n) := by
  have e : cyclicSuffix n = block 3 1 (cyclicSuffix (n-3)) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel,cyclicSuffix];rfl
  rw [e]
  apply changeRoute (blockRoute 3 1 (P:=fun _ _ _ => True) (by omega) (by omega) hn (by
    simp only [and_true]
    exact earlier h (by omega : n-3 < n)))
  intro x y z hv
  unfold valid at hv
  simp only [and_true]
  omega

def pairStrip (n i : ℕ) : Code := [block n (i+1) [],block (n-1) i [false]]

theorem lastUnit (hn : 2*j < n) (hj : 1 ≤ j) :
    route n (fun x y _ => x=n ∧ y=j) [block n j []] (block n j []) (block n j []) := by
  have h := unitRoute (n:=n) (j:=j) (r:=n) (u:=[]) (.inr ⟨hj,hn,le_rfl,by
    rw [Nat.sub_self];exact .plain 0⟩)
  rw [render,ite_eq_right (by omega)] at h
  apply changeRoute h
  rintro x y z hv
  refine ⟨fun ⟨hx,hy,_⟩ => ⟨hx,hy⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  have e := lengthZ (hv.resolve_left (by omega)).2.2.2
  simp_all

theorem penultUnit (hn : 2*j < n-1) (hj : 1 ≤ j) :
    route n (fun x y _ => x=n-1 ∧ y=j) [block (n-1) j [false]]
      (block (n-1) j [false]) (block (n-1) j [false]) := by
  have h := unitRoute (n:=n) (j:=j) (r:=n-1) (u:=[false]) (.inr ⟨hj,hn,by omega,by
    rw [show n-(n-1)=1 by omega];exact .plain 1⟩)
  rw [render,ite_eq_right (by omega)] at h
  apply changeRoute h
  rintro x y z hv
  refine ⟨fun ⟨hx,hy,_⟩ => ⟨hx,hy⟩,?_⟩
  rintro ⟨rfl,rfl⟩
  have ez := (hv.resolve_left (by omega)).2.2.2
  have e := lengthZ ez
  refine ⟨rfl,rfl,?_⟩
  rcases headZ ez with rfl|⟨v,rfl⟩
  · simp at e;omega
  simp at e ⊢
  exact List.length_eq_zero_iff.mp (by omega)

theorem pairRoute (hn : 2*(i+1) < n) (hi : 1 ≤ i) :
    route n (fun x y _ => (x=n ∧ y=i+1) ∨ (x=n-1 ∧ y=i))
      (pairStrip n i) (block n (i+1) []) (block (n-1) i [false]) := by
  apply merge (lastUnit hn (by omega)) (penultUnit (by omega) hi) _ (by intros; omega)
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using colStep (n-1) i []

-- The common part of Lemma 4(ii) and Lemma 5(iii). For n ≡ 0 (mod 4)
-- it leaves out (n,1); for n ≡ 2 it leaves the same slot for the final append.
def threeCore (Z : ℕ → Code) (n : ℕ) :=
  let t := (n-4)/2
  row 0 (n-2) t (Z (n-(n-2))) ++ [block (n-1) (t+1) [false]] ++
    (snake ((t+1)%2) (pairStrip n) t).reverse

theorem threeCoreOK (h : indSpec n Z) (hn : 6 ≤ n) (even : n%2=0) :
    route n (fun x y _ => n-2 ≤ x ∧ ¬(x=n ∧ y=1)) (threeCore Z n)
      (block (n-2) 1 (zeros 2))
      (if n%4=0 then block (n-1) 1 [false] else block n 2 []) := by
  let t := (n-4)/2
  have lo := wholeRow h (p:=0) (t:=t) (r:=n-2) (by omega) (by omega) (by omega) (by omega)
  rw [show n-(n-2)=2 by omega] at lo
  have mid := penultUnit (j:=t+1) (n:=n) (by omega) (by omega)
  have first := merge lo mid (by
    rw [show (if t%2=0 then startSuffix 2 else cyclicSuffix 2) = [false,false] by split <;> rfl]
    rw [hsymm]
    simpa only [show n-2+1=n-1 by omega] using colStep (n-2) t [false])
    (by intros; omega)
  have hi := snakeRoute (F:=pairStrip n)
    (S:=fun i x y _ => (x=n ∧ y=i+1) ∨ (x=n-1 ∧ y=i))
    (f:=fun i => block n (i+1) []) (g:=fun i => block (n-1) i [false])
    ((t+1)%2) (by omega) (by omega : 1 ≤ t)
    (fun i hi le' => pairRoute (by omega) hi)
    (fun i _ _ => rowStep _ (by omega) _) (fun i _ _ => rowStep _ (by omega) _)
    (by intros; omega)
  simp only [ite_eq_right (show t%2 ≠ (t+1)%2 by omega),
    show (1=(t+1)%2) = (n%4=0) by apply propext;omega] at hi
  unfold threeCore
  dsimp only
  rw [show n-(n-2)=2 by omega]
  refine changeRoute (merge first (reversed hi) ?_ ?_) ?_
  · rw [hsymm];exact rowStep _ (by omega) _
  · rintro x y z hp ⟨i,hi,le,hq⟩
    omega
  intro x y z hv
  unfold valid at hv
  constructor
  · rintro (h'|⟨i,hi,le,h'⟩) <;> omega
  intro h'
  by_cases e : x=n
  · right;exact ⟨y-1,by omega,by omega,by omega⟩
  by_cases e' : x=n-1 ∧ y ≤ t
  · right;exact ⟨y,by omega,by omega,by omega⟩
  left;omega

theorem distanceZero (u v : Bits) (h : hdist u v = 0) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [hdist]
  | cons b u ih =>
    cases v with
    | nil => simp [hdist] at h
    | cons c v =>
      simp [hdist] at h
      rw [h.1,ih v h.2]

theorem splitFirst (h : withEnds A L a b) (ne : a ≠ b) :
    ∃ c, withEnds (A \ {a}) L.tail c b ∧ hdist a c = 1 := by
  obtain ⟨⟨⟨nd,mem⟩,adj⟩,first,last⟩ := h
  obtain ⟨M,rfl⟩ := List.head?_eq_some_iff.mp first
  cases M with
  | nil => simp_all
  | cons c M =>
    have ac : a ≠ c := by
      intro e
      exact (List.nodup_cons.mp nd).1 (by simp [e])
    have hd := (List.isChain_cons_cons.mp adj).1
    refine ⟨c,⟨⟨⟨(List.nodup_cons.mp nd).2,?_⟩,(List.isChain_cons_cons.mp adj).2⟩,rfl,?_⟩,
      le_antisymm hd (Nat.pos_of_ne_zero (fun e => ac (distanceZero _ _ e)))⟩
    · intro u
      rw [Set.mem_sdiff,← mem]
      simp only [List.tail_cons,Set.mem_singleton_iff,List.mem_cons]
      have := (List.nodup_cons.mp nd).1
      grind
    simpa using last

-- In (v) d=n-r ≥ 3, so the first and last suffixes differ at position three.
theorem firstDiff (h : 3 ≤ k) : startSuffix k ≠ cyclicSuffix k := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h
  cases i with
  | zero => decide
  | succ i =>
    rw [show i.succ+3=i+3+1 by omega,startSuffix,cyclicSuffix,cyclicSuffix]
    simp

def frontRow (n r : ℕ) :=
  row 0 r ((r-3)/2+1) [startSuffix (n-r)]
-- [REPAIR] The hat deletes the first entry, per L266–67 and L1077;
-- the illustrative example L271 instead dropped the last.
def strip (Z : ℕ → Code) (n r i : ℕ) :=
  (Z (n-r)).tail.map (block r (i+1)) ++ (Z (n-(r-1))).map (block (r-1) i)
def ladder (Z : ℕ → Code) (n r : ℕ) :=
  frontRow n r ++ (snake 0 (strip Z n r) ((r-3)/2)).reverse ++
    (Z (n-r)).tail.map (block r 1)

theorem ladderOK (h : indSpec n Z) (mod : r%4=3) (hr : 7 ≤ r) (le : r+3 ≤ n) :
    route n (fun x _ _ => x=r ∨ x=r-1) (ladder Z n r)
      (block r 1 (startSuffix (n-r))) (block r 1 (cyclicSuffix (n-r))) := by
  let t := (r-3)/2
  let a := startSuffix (n-r)
  have spec := earlier h (by omega : n-r < n)
  obtain ⟨c,rest,dist⟩ := splitFirst spec (firstDiff (by omega))
  have first : withEnds {u | Zword (n-r) u ∧ u=a} [a] a a := by
    refine ⟨⟨⟨by simp,?_⟩,by simp⟩,rfl,rfl⟩
    have ha := (spec.1.1.2 a).mp (List.head?_eq_some_iff.mp spec.2.1 |>.elim
      (fun _ eq => by simp [eq,a]))
    simp [show Zword (n-r) a from ha]
  have tops : route n (fun x y z => x=r ∧ 1 ≤ y ∧ y ≤ t+1 ∧ z=a)
      (frontRow n r) (block r 1 a) (block r (t+1) a) := by
    simpa only [ite_self] using! rowRoute (p:=0) (D:=fun z => z=a) (by omega) (r:=r) (n:=n)
      (by omega : 1 ≤ t+1) (by omega) (by omega) first
  have tailRow (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ t+1) :
      route n (fun x y z => x=r ∧ y=i ∧ z≠a)
        ((Z (n-r)).tail.map (block r i)) (block r i c) (block r i (cyclicSuffix (n-r))) :=
    blockRoute _ _ hi (by omega) (by omega) (P:=fun _ _ z => z ≠ a) rest
  have units (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ t) :
      route n (fun x y z => (x=r ∧ y=i+1 ∧ z≠a) ∨ (x=r-1 ∧ y=i))
        (strip Z n r i) (block r (i+1) c) (block (r-1) i (cyclicSuffix (n-(r-1)))) := by
    have low := blockRoute (n:=n) (r-1) i hi (by omega) (by omega) (P:=fun _ _ _ => True)
      (L:=Z (n-(r-1))) (a:=startSuffix (n-(r-1))) (b:=cyclicSuffix (n-(r-1)))
      (by simp only [and_true];exact earlier h (by omega))
    simp only [and_true] at low
    apply merge (tailRow (i+1) (by omega) (by omega)) low _ (by intros;omega)
    rw [show n-(r-1)=n-r+1 by omega,startSuffix]
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using colStep (r-1) i (cyclicSuffix (n-r))
  have middle := snakeRoute (F:=strip Z n r)
    (S:=fun i x y z => (x=r ∧ y=i+1 ∧ z≠a) ∨ (x=r-1 ∧ y=i))
    (f:=fun i => block r (i+1) c) (g:=fun i => block (r-1) i (cyclicSuffix (n-(r-1))))
    0 (by omega) (by omega : 1 ≤ t) units
    (fun i _ _ => rowStep _ (by omega) _) (fun i _ _ => rowStep _ (by omega) _)
    (by intros;omega)
  rw [ite_eq_right (show 1≠0 by omega),ite_eq_left (by omega)] at middle
  have main := merge tops (reversed middle) (by simp only [block,hdrop];exact dist)
    (by rintro x y z ⟨hx,_,_,rfl⟩ ⟨i,_,_,hp|hp⟩; exact hp.2.2 rfl;omega)
  refine changeRoute (merge main (tailRow 1 le_rfl (by omega)) ?_ ?_) ?_
  · rw [hsymm];exact rowStep 1 (by omega) _
  · rintro x y z (⟨_,_,_,rfl⟩|⟨i,hi,_,hp⟩) ⟨hx,hy,hz⟩
    · exact hz rfl
    omega
  intro x y z hv
  unfold valid at hv
  constructor
  · rintro ((h'|⟨i,_,_,h'⟩)|h') <;> omega
  rintro (rfl|e)
  · by_cases eq : z=a
    · exact .inl (.inl ⟨rfl,by omega,by omega,eq⟩)
    by_cases hy : y=1
    · exact .inr ⟨rfl,hy,eq⟩
    exact .inl (.inr ⟨y-1,by omega,by omega,.inl ⟨rfl,by omega,eq⟩⟩)
  exact .inl (.inr ⟨y,by omega,by omega,.inr ⟨e,rfl⟩⟩)

-- Read the four lines L1251–69 from the two ends inwards. For r ≡ 1 (mod 4)
-- wrap Δ^r and Δ^(r+2) around the as-yet-untreated rows. Only the central
-- part depends on n mod 4.
def centre (Z : ℕ → Code) (n r : ℕ) : Code :=
  if n ≤ r then twoRows Z n r ++ [zeros n]
  else if n = r+1 then threeCore Z n ++ [block n 1 []] ++ [zeros n]
  else if n = r+2 then twoRows Z n r ++ ([zeros n] ++ twoRows Z n n)
  else if n = r+3 then
    twoRows Z n r ++ ([block n 1 [], zeros n] ++ threeCore Z n)
  else twoRows Z n r ++ (centre Z n (r+4) ++
    if n = r+4 then twoRows Z n (r+2) else ladder Z n (r+2))
termination_by n-r
decreasing_by omega

-- [REPAIR] In constructing this witness, the diagonal index begins at 3
-- (L854). Use Δ³ once even when n=4,5. For n divisible by 4 the singleton
-- 0^(n-1)1 is outside the full three-row portion (L1047–49, L1267).
def assemble (Z : ℕ → Code) (n : ℕ) : Code :=
  if n < 3 then [zeros n]
  else if n = 3 then [zeros 3,block 3 1 []]
  else if n = 4 then [block 4 1 [],zeros 4] ++ third Z n
  else centre Z n 5 ++ third Z n

-- The table after k steps stores exactly the entries with index < k.
def tableZ : ℕ → ℕ → Code
  | 0 => fun _ => [[]]
  | k+1 => fun i => if i=k then assemble (tableZ k) k else tableZ k i
def paperZ (n : ℕ) := assemble (tableZ n) n

theorem stepToZero (i j : ℕ) :
    hdist (block (i+1) 1 (zeros j)) (zeros (i+1+j)) = 1 := by
  rw [show zeros (i+1+j) = zeros i ++ false :: zeros j by
    simp [zeros,add_assoc,List.replicate_add]]
  simpa only [block,Nat.add_sub_cancel] using! hflip (zeros i) (zeros j)

theorem skipThree (i : ℕ) (u : Bits) :
    hdist (block (i+1) 1 (false :: false :: true :: u)) (block (i+4) 1 u) = 1 := by
  have e : block (i+4) 1 u = zeros i ++ false :: false :: false :: true :: u := by
    rw [block,show i+4-1=i+3 by omega,zeros,List.replicate_add,List.append_assoc]
    rfl
  rw [e]
  exact hflip (zeros i) _

theorem coreLeft (h : indSpec n Z) (mod : r%4=1) (hr : 5 ≤ r) (le : r ≤ n) :
    route n (fun x _ _ => x=r ∨ x=r-1) (twoRows Z n r)
      (block (r-1) 1 (cyclicSuffix (n-(r-1)))) (block r 1 (cyclicSuffix (n-r))) := by
  have lo := twoRowsOK h (by omega : r%2=1) hr le (.inl (by omega))
  rwa [ite_eq_left (by omega)] at lo

theorem rightInner (h : indSpec n Z) (mod : r%4=1) (hr : 5 ≤ r) (le : r+4 ≤ n) :
    route n (fun x _ _ => x=r+2 ∨ x=r+1)
      (if n = r+4 then twoRows Z n (r+2) else ladder Z n (r+2))
      (if n = r+4 then block (r+1) 1 (zeros 3) else block (r+2) 1 (startSuffix (n-(r+2))))
      (block (r+2) 1 (cyclicSuffix (n-(r+2)))) := by
  split
  · have lo := twoRowsOK h (by omega : (r+2)%2=1) (by omega) (by omega)
      (.inr (by rw [show n-(r+2)=2 by omega];rfl))
    rw [ite_eq_right (by omega),show r+2-1=r+1 by omega,show n-(r+1)=3 by omega] at lo
    exact lo
  exact ladderOK h (by omega) (by omega) (by omega)

def arc (n r : ℕ) := zeros (r-1) ++ cyclicSuffix (n-(r-1))

theorem arcNext (pos : 1 ≤ r) (le : r+2 ≤ n) :
    arc n r = block (r+2) 1 (cyclicSuffix (n-(r+2))) := by
  rw [arc,show n-(r-1)=n-(r+2)+3 by omega,cyclicSuffix,block,show r+2-1=r-1+2 by omega,
      zeros,zeros,List.replicate_add,List.append_assoc]
  rfl

theorem linkLeft (hr : 5 ≤ r) (le : r+4 ≤ n) :
    hdist (block r 1 (cyclicSuffix (n-r))) (block (r+4-1) 1 (cyclicSuffix (n-(r+4-1)))) = 1 := by
  rw [show n-r=n-(r+4-1)+3 by omega,cyclicSuffix]
  simpa only [show r-1+1=r by omega, show r-1+4=r+4-1 by omega] using
    skipThree (r-1) (cyclicSuffix (n-(r+4-1)))

theorem linkRight (le : r+4 ≤ n) :
    hdist (arc n (r+4))
      (if n = r+4 then block (r+1) 1 (zeros 3) else block (r+2) 1 (startSuffix (n-(r+2)))) = 1 := by
  split
  · rw [arc,show r+4-1=r+3 by omega,show n-(r+3)=1 by omega,hsymm]
    have e : zeros (r+3) ++ cyclicSuffix 1 = zeros (r+1+3) := by
      rw [show r+1+3=r+3+1 by omega,zeros,zeros,List.replicate_add (r+3) 1];rfl
    rw [e];exact stepToZero _ _
  rw [arc,show r+4-1=r+1+2 by omega,show n-(r+2)=n-(r+1+2)+1 by omega,startSuffix,hsymm]
  rw [zeros,List.replicate_add,List.append_assoc]
  exact hflip (zeros (r+1)) _

theorem centreOK {r : ℕ} (h : indSpec n Z) (mod : r%4=1) (hr : 5 ≤ r) (le : r ≤ n) :
    route n (fun x _ _ => x=0 ∨ r-1 ≤ x) (centre Z n r)
      (block (r-1) 1 (cyclicSuffix (n-(r-1)))) (arc n r) := by
  have lo := coreLeft h mod hr le
  rw [centre]
  split
  · have e : arc n r = zeros n := by
      rw [arc,show n-(r-1)=1 by omega]
      conv => rhs; rw [show n=r-1+1 by omega,zeros,List.replicate_add]
      rfl
    rw [e]
    refine changeRoute (merge lo (zeroRoute n) ?_ (by intros;omega)) ?_
    · rw [show n-r=0 by omega]
      simpa only [show r-1+1=r by omega,show r+0=n by omega] using! stepToZero (r-1) 0
    intro x y z hv;unfold valid at hv;omega
  split
  · have e : arc n r = zeros n := by
      rw [arc,show n-(r-1)=2 by omega]
      conv => rhs; rw [show n=r-1+2 by omega,zeros,List.replicate_add]
      rfl
    rw [e]
    have base := threeCoreOK h (by omega) (by omega)
    rw [ite_eq_right (by omega)] at base
    have front := merge base (lastUnit (n:=n) (j:=1) (by omega) (by omega))
      (by rw [hsymm];exact rowStep 1 (by omega) _) (by intros;omega)
    rw [show r-1=n-2 by omega, show n-(n-2)=2 by omega]
    refine changeRoute (merge front (zeroRoute n) ?_ (by intros;omega)) ?_
    · simpa only [show n-1+1=n by omega,add_zero] using! stepToZero (n-1) 0
    intro x y z hv;unfold valid at hv;omega
  split
  · rw [arcNext (by omega) (by omega),show r+2=n by omega]
    have endRow := twoRowsOK h (by omega : n%2=1) (by omega) le_rfl
      (.inr (by rw [Nat.sub_self];rfl))
    rw [ite_eq_right (by omega),show n-(n-1)=1 by omega] at endRow
    have right := merge (zeroRoute n) endRow (by
      rw [hsymm]
      simpa only [show n-2+1=n-1 by omega,show n-1+1=n by omega] using!
        stepToZero (n-2) 1) (by intros;omega)
    refine changeRoute (merge lo right ?_ (by intros;omega)) ?_
    · rw [show n-r=2 by omega]
      simpa only [show r-1+1=r by omega,show r+2=n by omega] using! stepToZero (r-1) 2
    intro x y z hv;unfold valid at hv;omega
  split
  · rw [arcNext (by omega) (by omega),show r+2=n-1 by omega,show n-(n-1)=1 by omega]
    have mid := merge (lastUnit (n:=n) (j:=1) (by omega) (by omega)) (zeroRoute n)
      (by simpa only [show n-1+1=n by omega,add_zero] using! stepToZero (n-1) 0) (by intros;omega)
    have base := threeCoreOK h (by omega) (by omega)
    rw [ite_eq_left (by omega)] at base
    have right := merge mid base (by
      rw [hsymm]
      simpa only [show n-3+1=n-2 by omega,show n-2+2=n by omega] using!
        stepToZero (n-3) 2) (by intros;omega)
    refine changeRoute (merge lo right ?_ (by intros;omega)) ?_
    · rw [show n-r=3 by omega]
      simpa only [show r-1+1=r by omega,show r-1+4=n by omega] using! skipThree (r-1) []
    intro x y z hv;unfold valid at hv;omega
  have mid := centreOK (r:=r+4) h (by omega) (by omega) (by omega)
  have right := merge mid (rightInner h mod hr (by omega)) (linkRight (by omega)) (by intros;omega)
  rw [arcNext (by omega) (by omega)]
  apply changeRoute (merge lo right (linkLeft hr (by omega)) (by intros;omega))
  intros;omega
termination_by n-r
decreasing_by omega

theorem allZ (path : route n P L (startSuffix n) (cyclicSuffix n))
    (all : ∀ r j u, valid n r j u → P r j u) : builtSpec n L := by
  have eq : cover n P = {w | Zword n w} := by
    ext w
    constructor
    · rintro ⟨x,y,z,vp,_,rfl⟩
      rcases vp with ⟨rfl,rfl,rfl⟩|⟨hj,hr,le,hz⟩
      · exact .plain n
      rw [render,ite_eq_right (by omega)]
      exact .cons hj hr le hz
    intro hw
    change Zword n w at hw
    cases hw with
    | plain => exact ⟨0,0,[],.inl ⟨rfl,rfl,rfl⟩,all _ _ _ (.inl ⟨rfl,rfl,rfl⟩),rfl⟩
    | @cons n r j u hj hr le hz =>
      have v : valid n r j u := .inr ⟨hj,hr,le,hz⟩
      exact ⟨r,j,u,v,all _ _ _ v,by simp [render,show r≠0 by omega]⟩
  unfold builtSpec
  rw [← eq]
  exact path

theorem assembled (h : indSpec n Z) : builtSpec n (assemble Z n) := by
  rw [assemble]
  split
  · have plain := zeroRoute n
    interval_cases n <;> apply allZ plain <;> intros <;> unfold valid at * <;> omega
  have thirdPath := thirdOK h (by omega)
  split
  · subst n
    apply allZ (merge (zeroRoute 3) (lastUnit (n:=3) (j:=1) (by omega) (by omega))
      (by decide) (by intros;omega))
    intros;unfold valid at *;omega
  split
  · subst n
    have front := merge (lastUnit (n:=4) (j:=1) (by omega) (by omega))
      (zeroRoute 4) (by decide) (by intros;omega)
    apply allZ (merge front thirdPath (by decide) (by intros;omega))
    intros;unfold valid at *;omega
  have main := centreOK h (r:=5) (by omega) (by omega) (by omega)
  have first : block (5-1) 1 (cyclicSuffix (n-(5-1))) = startSuffix n := by
    conv => rhs;rw [show n=n-4+3+1 by omega,startSuffix,cyclicSuffix]
    rfl
  rw [first] at main
  refine allZ (merge main thirdPath ?_ (by intros;omega)) ?_
  · rw [arc,show n-3=n-4+1 by omega,startSuffix,hsymm]
    exact hflip [false,false] _
  intro x y z hv;unfold valid at hv;omega

theorem tableValid (n) : indSpec n (tableZ n) := by
  induction n with
  | zero =>
    constructor
    · rfl
    intros;omega
  | succ k ih =>
    constructor
    · cases k
      · rfl
      simpa only [tableZ,Nat.zero_ne_add_one,ite_false] using ih.1
    intro i hi le
    rw [tableZ];dsimp only;split
    · subst i;exact assembled ih
    exact ih.2 i hi (by omega)

theorem builtTraversal (n : ℕ) : builtSpec n (paperZ n) := assembled (tableValid n)

-- Equivalence with the frozen language and its endpoints.
theorem cycleMatches (n : ℕ) : cyclicSuffix n = star001 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 3
    · interval_cases n <;> rfl
    have e : ∀ i : ℕ, decide ((3+i)%3=2) = decide (i%3=2) := by
      intro i
      rw [add_comm,Nat.add_mod_right]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ n)
    rw [cyclicSuffix,ih m (by omega)]
    unfold star001
    rw [Nat.add_comm m 3,List.range_add,List.map_append,List.map_map]
    simp only [Function.comp_def,e]
    rfl

theorem startMatches (n : ℕ) : startSuffix n = initial n := by
  cases n
  · rfl
  rw [startSuffix,initial,cycleMatches]

theorem zerosRun (i : ℕ) : run false (zeros i) = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show zeros (i+1) = false :: zeros i by rfl,run]
    simp [ih]

theorem zerosOK (i : ℕ) : backOK 1 (zeros i) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    change backOK 1 (hd0 0 (zeros i))
    rw [okHd (by omega)]
    simp [ih]

theorem zerosPrefix (w : Bits) : (∃ i, w = zeros i) ∨ ∃ i v, w = zeros i ++ true :: v := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b w ih =>
    cases b with
    | true => exact .inr ⟨0,w,rfl⟩
    | false =>
      rcases ih with ⟨i,rfl⟩|⟨i,u,rfl⟩
      · exact .inl ⟨i+1,rfl⟩
      exact .inr ⟨i+1,u,rfl⟩

theorem firstBlock (head : w = [] ∨ w.head? = some false) :
    (∃ i, w = zeros i) ∨
    ∃ i j u, 0 < i ∧ 0 < j ∧ (u = [] ∨ u.head? = some false) ∧ w = block (i+j) j u := by
  rcases zerosPrefix w with hz|⟨i,v,rfl⟩
  · exact .inl hz
  have hi : 0 < i := by
    cases i
    · simp [zeros] at head
    omega
  right
  rcases splitBits v with ⟨j,rfl⟩|⟨j,u,rfl⟩
  · exact ⟨i,j+1,[],hi,by omega,.inl rfl,by simp [block,ones,List.replicate_succ]⟩
  exact ⟨i,j+1,false::u,hi,by omega,.inr rfl,by simp [block,hd0,ones,List.replicate_succ]⟩

theorem runStops (v w : Bits) : run false (v ++ true :: w) = run false v := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp [run,ih]

-- The last zero of v and the first one of the suffix delimit different runs.
theorem backJoin (v w : Bits) (endZ : v = [] ∨ v.getLast? = some false) :
    backOK 1 (v ++ true :: w) ↔ backOK 1 v ∧ backOK 1 (true :: w) := by
  induction v using WellFounded.induction (measure List.length).wf with
  | h v ih =>
    rcases splitBits v with ⟨i,rfl⟩|⟨i,x,rfl⟩
    · cases i
      · simp [ones,backOK]
      simp [ones,List.replicate_add] at endZ
    have hx : x = [] ∨ x.getLast? = some false := by
      cases x with
      | nil => exact .inl rfl
      | cons b y =>
        right
        simpa [hd0,List.getLast?_append] using endZ
    have e : hd0 i x ++ true :: w = hd0 i (x ++ true :: w) := by simp [hd0]
    rw [e,okHd (by omega),okHd (by omega),runStops,
      ih x (show x.length < (hd0 i x).length by rw [hdLen];omega) hx]
    tauto

theorem decBlock {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (head : u = [] ∨ u.head? = some false) :
    decreasing 1 (block (i+j) j u) ↔ j < i ∧ decreasing 1 u := by
  unfold decreasing
  have rev : (block (i+j) j u).reverse = u.reverse ++ (ones j ++ zeros i) := by
    simp [block,zeros,ones]
  have hjn : backOK 1 (u.reverse ++ (ones j ++ zeros i)) ↔
      backOK 1 u.reverse ∧ backOK 1 (ones j ++ zeros i) := by
    cases j with
    | zero => omega
    | succ j =>
      exact backJoin u.reverse (ones j ++ zeros i) (by simpa using head)
  rw [rev,hjn]
  cases i with
  | zero => omega
  | succ i =>
    rw [show ones j ++ zeros (i+1) = hd0 j (zeros i) by rfl,okHd (by omega),zerosRun]
    simp [zerosOK,and_comm]

theorem toFrozen (h : Zword n w) : w ∈ Zset n := by
  refine ⟨⟨lengthZ h,?_⟩,?_⟩
  · induction h with
    | plain i => simpa [decreasing,zeros] using zerosOK i
    | @cons n r j u hj fit le hu ih =>
      have head : u = [] ∨ u.head? = some false := by
        rcases headZ hu with e|⟨v,rfl⟩
        · exact .inl e
        exact .inr rfl
      have dec := (decBlock (i:=r-j) (by omega) hj head).mpr ⟨by omega,ih⟩
      rwa [Nat.sub_add_cancel (show j ≤ r by omega)] at dec
  rcases headZ h with rfl|⟨v,rfl⟩
  · exact .inl (lengthZ h).symm
  exact .inr rfl

theorem fromFrozen (h : w ∈ Zset n) : Zword n w := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    obtain ⟨⟨len,dec⟩,head⟩ := h
    have hw : w = [] ∨ w.head? = some false := by
      rcases head with rfl|h
      · exact .inl (List.length_eq_zero_iff.mp len)
      exact .inr h
    rcases firstBlock hw with ⟨i,rfl⟩|⟨i,j,u,hi,hj,hu,rfl⟩
    · simp [zeros] at len
      subst n
      exact .plain i
    have e : i+j+u.length = n := by
      simpa [block,ones,zeros,add_assoc] using len
    obtain ⟨lt,du⟩ := (decBlock hi hj hu).mp dec
    apply Zword.cons hj (by omega) (by omega)
    apply ih _ (by omega)
    refine ⟨⟨by omega,du⟩,?_⟩
    rcases hu with rfl|h
    · simp at e;omega
    exact .inr h

theorem frozenSet (n : ℕ) : Zset n = {w | Zword n w} :=
  Set.ext fun _ => ⟨fromFrozen,toFrozen⟩

-- Z₀ is the singleton empty word (L858–60, L1244–46), including both
-- endpoint conventions at length zero. The frozen existence statement is unchanged.
-- [REPAIR] Construction only: use truncated stars, Δ³ once at n=4,5, and the
-- separate singleton in L1267. The hat removes the first word per L1077.
theorem prove_claim_16 : Audit.A8019.claim_16 := by
  intro n
  refine ⟨paperZ n,?_⟩
  unfold zSpec
  rw [frozenSet,← cycleMatches,← startMatches]
  exact builtTraversal n

-- Reverse each length n+2 word without deleting the two terminal zeros.
theorem reverseVertex (n : ℕ) (w : Bits) :
    w.reverse ∈ Zset (n+2) ↔ w ∈ runVertex n := by
  simp [Zset,Wset,family,decreasing,runVertex,and_comm,and_left_comm]

theorem distanceSnoc (u v : Bits) (b c : Bool) (len : u.length = v.length) :
    hdist (u ++ [b]) (v ++ [c]) = hdist u v + (if b=c then 0 else 1) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [hdist]
  | cons _ u ih =>
    cases v with
    | nil => simp at len
    | cons _ v =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.cons_append,hdist,ih v len,add_assoc]

theorem distanceReverse (u v : Bits) (len : u.length = v.length) :
    hdist u.reverse v.reverse = hdist u v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [hdist]
  | cons _ u ih =>
    cases v with
    | nil => simp at len
    | cons _ v =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [List.reverse_cons,List.reverse_cons,distanceSnoc _ _ _ _ (by simpa using len),
          ih _ len,hdist,add_comm]

theorem reverseEdges (nd : L.Nodup) (len : ∀ w ∈ L, w.length = n)
    (adj : L.IsChain (fun u v => hdist u v ≤ 1)) :
    (L.map List.reverse).IsChain (fun u v => hdist u v = 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      have e : a.length = b.length := (len a (by simp)).trans (len b (by simp)).symm
      have ne : a ≠ b := by
        intro eq
        exact (List.nodup_cons.mp nd).1 (by simp [eq])
      obtain ⟨one,rest⟩ := List.isChain_cons_cons.mp adj
      simp only [List.map_cons,List.isChain_cons_cons]
      refine ⟨?_,?_⟩
      · rw [distanceReverse a b e]
        exact le_antisymm one (Nat.pos_of_ne_zero (fun hz => ne (distanceZero _ _ hz)))
      simpa using ih (List.nodup_cons.mp nd).2 (fun w hw => len w (.tail _ hw)) rest

-- At graph index n the required list from Theorem 3 has index n+2
-- because L1506–11 retains both trailing zeros.
theorem prove_claim_18 : Audit.A8019.claim_18 := by
  intro n _
  obtain ⟨L,⟨⟨nd,mem⟩,adj⟩,_,_⟩ := prove_claim_16 (n+2)
  refine ⟨L.map List.reverse,⟨nd.map List.reverse_injective,?_⟩,
    reverseEdges (n:=n+2) nd (fun w hw => ((mem w).mp hw).1.1) adj⟩
  intro w
  rw [← reverseVertex,← mem,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    simpa using hv
  intro hw
  exact ⟨w.reverse,hw,List.reverse_reverse w⟩

end Sub.S10341
