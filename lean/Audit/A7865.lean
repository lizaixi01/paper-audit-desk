import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7865

open Finset Filter

-- A finite sequence occupies positions 0,...,n-1. No value outside this interval is used.
abbrev SeqZ := ℕ → ℤ
def signSeq (f : SeqZ) (n : ℕ) : Prop := ∀ x, x < n → f x = -1 ∨ f x = 1
def win (f : SeqZ) (a k : ℕ) : ℤ := ∑ i ∈ range k, f (a+i)
def balanced (f : SeqZ) (n k t : ℕ) : Prop :=
  ∃ a : ℕ, a+k ≤ n ∧ |win f a k| ≤ (t:ℤ)

def claim_1 : Prop :=
  ∀ (t : ℤ) (k n : ℕ), t ≡ k [ZMOD 2] → |t| < (k:ℤ) → k ≤ n →
    ∀ f : SeqZ, signSeq f n →
    ∀ a b, a+k ≤ n → b+k ≤ n → win f a k < t → t < win f b k →
      ∃ u, u+k ≤ n ∧ win f u k = t

-- Use the integer form of the threshold derived immediately before (2.1).
def divInput (k t q : ℕ) := q + (k-t-2)/2
def remChoice (k t q : ℕ) := divInput k t q % (t+2)
def boundary (k t q : ℕ) := (divInput k t q / (t+2))*k + (k-t)/2 + remChoice k t q

def claim_2 : Prop :=
  ∀ k t q n : ℕ, t < k → t % 2 = k % 2 → k ≤ n → boundary k t q ≤ n →
    ∀ f : SeqZ, signSeq f n → |win f 0 n| ≤ (q:ℤ) → balanced f n k t

def claim_3 : Prop :=
  ∀ k q n : ℕ, 2 ≤ k → k % 2 = 0 → k ≤ n → boundary k 0 q ≤ n →
    ∀ f : SeqZ, signSeq f n → |win f 0 n| ≤ (q:ℤ) →
      ∃ a, a+k ≤ n ∧ win f a k = 0

def claim_4 : Prop :=
  ∀ k q n : ℕ, 3 ≤ k → k % 2 = 1 → k ≤ n → boundary k 1 q ≤ n →
    ∀ f : SeqZ, signSeq f n → |win f 0 n| ≤ (q:ℤ) →
      ∃ a, a+k ≤ n ∧ |win f a k| = 1

-- The selected offsets in successive R blocks can only move left.
def extremalSeq (n k s : ℕ) (f : SeqZ) : Prop :=
  let r := n % k
  let m := n / k
  ∃ z : ℤ, (z = -1 ∨ z = 1) ∧
    ((r = 0 ∧ ∀ x < n, z*f x = 1) ∨
     (0 < r ∧ ∃ pick : ℕ → Fin s → Fin r,
       (∀ i ≤ m, StrictMono (pick i)) ∧
       (∀ i < m, ∀ j, pick (i+1) j ≤ pick i j) ∧
       ∀ x < n, z*f x =
         if x % k < r ∧ (∀ j, (pick (x/k) j).val ≠ x % k) then -1 else 1))

def claim_5 : Prop :=
  ∀ k t q n : ℕ, t < k → t % 2 = k % 2 →
    k < boundary k t q → n+1 = boundary k t q →
    ∀ f : SeqZ, signSeq f n →
    ((|win f 0 n| = (q:ℤ) ∧ ∀ a, a+k ≤ n → (t:ℤ) < |win f a k|) ↔
      extremalSeq n k (remChoice k t q) f)

def claim_6 : Prop :=
  ∀ (f : SeqZ) (ω : ℕ → ℝ), (∀ x, f x = -1 ∨ f x = 1) → Tendsto ω atTop atTop →
    (∀ n : ℕ, 1 ≤ n → 0 < ω n ∧ |(win f 0 n:ℝ)| ≤ (n:ℝ) / ω n) →
    ∀ k : ℕ, 2 ≤ k → k % 2 = 0 → Set.Infinite {a : ℕ | win f a k = 0}

def nearGaps (S : Finset ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → y ≤ z) → y ≤ x+d

def gBlock (n d k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range n ∧ S.card = k ∧ nearGaps S d

def hasZero (n d k : ℕ) (f : SeqZ) : Prop :=
  ∃ S, gBlock n d k S ∧ ∑ x ∈ S, f x = 0

-- Eight times the lower threshold minus eight.
def eightGap (d k : ℕ) : ℤ :=
  let s : ℤ := (↑((k-2)/2 % 2) : ℤ)
  ((d:ℤ)+1) * ((k:ℤ)^2 - 2*s*k + 4*s - 4)

def claim_7 : Prop :=
  ∀ k d n : ℕ, 0 < k → k % 2 = 0 → 2 ≤ d → k ≤ n →
    eightGap d k + 8 ≤ 8*(n:ℤ) →
    ∀ f : SeqZ, signSeq f n → |win f 0 n| ≤ (n:ℤ) - k →
      ((d:ℤ)+1) * |win f 0 n| ≤ ((d:ℤ)-1)*n → hasZero n d k f

def claim_8 : Prop :=
  ∀ k d n : ℕ, 6 ≤ k → k % 2 = 0 → 2 ≤ d → 1 ≤ n →
    eightGap d k + 8 ≤ 8*(n:ℤ) →
    ∀ f : SeqZ, signSeq f n → ((d:ℤ)+1)*|win f 0 n| ≤ ((d:ℤ)-1)*n → hasZero n d k f

def claim_9 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → ∀ (d q : ℤ), 1 ≤ d →
    ∀ g : V → ℤ, (∀ v, d ∣ g v - q) →
    (∀ x y, G.Adj x y → |g x - g y| = 0 ∨ |g x - g y| = d) →
    ∀ (u v : V) (p : ℤ), g u < g v → d ∣ p - q → g u ≤ p → p ≤ g v →
      ∃ w, g w = p

-- As in the proof of Lemma 3.6, k is the number of selected entries.
def claim_10 : Prop :=
  ∀ k d n : ℕ, 1 ≤ k → 2 ≤ d → 1 ≤ n →
    ∀ f : SeqZ, signSeq f n → ∀ S T, gBlock n d k S → gBlock n d k T →
      ∑ i ∈ S, f i < 0 → 0 < ∑ i ∈ T, f i → hasZero n d k f

def consecutive (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → z ∈ S

def plusFamily (d k : ℕ) (f : SeqZ) : Prop := by
  classical
  exact let s := ((k-2)/2) % 2
  let m := (k-2*s-2)/4
  let b := (d+1)*(k/2)+d-1
  let r := k/2-1+d*s
  let R := fun i => Ico (i*b) (i*b+r)
  let T := fun i => Ico (i*b+r) ((i+1)*b)
  let P := fun i => (R i).filter fun x => f x = 1
  (s = 0 →
    (∀ i ≤ m, ∀ x ∈ R i, f x = -1) ∧ (∀ i < m, ∀ x ∈ T i, f x = 1)) ∧
  (s = 1 →
    (∀ i < m, ∀ x ∈ T i, f x = 1) ∧
    (∀ i ≤ m, ∑ x ∈ R i, f x = (d:ℤ) - (↑(k/2) : ℤ) + 1) ∧
    ∀ i < m,
      let region := R i ∪ T i ∪ R (i+1)
      let allowed := fun W : Finset ℕ =>
        W ⊆ region ∧ T i ⊆ W ∧ consecutive W ∧ ∀ x ∈ W, f x = 1
      ∃ W : Finset ℕ, allowed W ∧ (∀ U, allowed U → U ⊆ W) ∧
        (¬ consecutive (P i) → d ≤ (W \ T i).card) ∧
        (consecutive (P i) → Disjoint (R i) W → consecutive (P (i+1)) ∧
          (region.filter (fun x => f x = -1 ∧ (∃ y ∈ P i, y < x) ∧
            ∃ z ∈ P (i+1), x < z)).card ≤ k/2 - 1))

def claim_11 : Prop :=
  ∀ k d n : ℕ, 6 ≤ k → k % 2 = 0 → 2 ≤ d → 1 ≤ n →
    eightGap d k = 8*(n:ℤ) → ∀ f : SeqZ, signSeq f n →
    (((((d:ℤ)+1)*|win f 0 n| = ((d:ℤ)-1)*n) ∧ ¬ hasZero n d k f) ↔
      (plusFamily d k f ∨ plusFamily d k (fun x => -f x)))

-- Each step in the layered directed graph can go to any vertex of the next layer.
abbrev GridZ (n m : ℕ) := Fin m → Fin n → ℤ
abbrev Routing (n m : ℕ) := Fin m → Equiv.Perm (Fin n)

def colors {n m : ℕ} (r s : ℕ) (f : GridZ n m) : Prop :=
  ∀ i j, f i j = -(r:ℤ) ∨ f i j = (s:ℤ)

def mass {n m : ℕ} (f : GridZ n m) := ∑ i, ∑ j, f i j

def pathZ {n m : ℕ} (f : GridZ n m) (p : Fin m → Fin n) := ∑ i, f i (p i)

def cost {n m : ℕ} (f : GridZ n m) (σ : Routing n m) (j : Fin n) :=
  pathZ f (fun i => σ i j)

def attainable (r s m : ℕ) (z : ℤ) : Prop :=
  ∃ x : ℕ, x ≤ m ∧ z = (s:ℤ)*m - ((r:ℤ)+s)*x

-- Comparison with every admissible value on the corresponding side of the mean
-- expresses the two neighbouring weights without rounding a rational number.
def neighbour (r s n m : ℕ) (total z : ℤ) : Prop :=
  ∀ p, attainable r s m p →
    ((n:ℤ)*p ≤ total → p ≤ z) ∧ (total ≤ (n:ℤ)*p → z ≤ p)

def closePair (n m : ℕ) (total z : ℤ) : Prop :=
  let k := (total + (n:ℤ) - 1) / n
  if (m:ℤ) % 2 = k % 2 then z = k-2 ∨ z = k else z = k-1 ∨ z = k+1

def splitGrid {n m : ℕ} (f : GridZ n m) (test : ℤ → Prop) : Prop :=
  ∃ σ : Routing n m, ∀ j, test (cost f σ j)

def claim_12 : Prop :=
  ∀ (r s m n : ℕ), 0 < r → 0 < s → 0 < m → 0 < n →
    ∀ f : GridZ n m, colors r s f → ∀ P Q, pathZ f P < pathZ f Q →
    ∀ p : ℤ, attainable r s m p → pathZ f P ≤ p → p ≤ pathZ f Q →
      ∃ R, pathZ f R = p

def claim_13 : Prop :=
  ∀ (r s m n : ℕ), 0 < r → 0 < s → 0 < m → 0 < n →
    ∀ f : GridZ n m, colors r s f → splitGrid f (neighbour r s n m (mass f))

def claim_14 : Prop :=
  ∀ (r s m n : ℕ), 0 < r → 0 < s → 0 < m → 0 < n →
    (r+s) / Nat.gcd r s ∣ m →
    ∀ f : GridZ n m, colors r s f → mass f = 0 → splitGrid f (fun z => z = 0)

def claim_15 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ f : GridZ n m, colors 1 1 f → splitGrid f (closePair n m (mass f))

-- Row i corresponds to the interval from i*n through (i+1)*n-1, zero-based.
def entries (n m : ℕ) (f : SeqZ) : GridZ n m := fun i j => f (i.val*n+j.val)

def splitLine (n m : ℕ) (f : SeqZ) (test : ℤ → Prop) : Prop :=
  ∃ σ : Routing n m, ∀ j, test (cost (entries n m f) σ j) ∧
    ∀ u v : Fin m, u.val + 1 = v.val →
      v.val*n + (σ v j).val ≤ u.val*n + (σ u j).val + (2*n-1)

def twoValues (r s n : ℕ) (f : SeqZ) : Prop :=
  ∀ i < n, f i = -(r:ℤ) ∨ f i = (s:ℤ)

def claim_16 : Prop :=
  ∀ (r s m n : ℕ), 0 < r → 0 < s → 0 < m → 0 < n →
    ∀ f : SeqZ, twoValues r s (n*m) f →
      splitLine n m f (neighbour r s n m (win f 0 (n*m)))

def claim_17 : Prop :=
  ∀ (r s m n : ℕ), 0 < r → 0 < s → 0 < m → 0 < n →
    (r+s) / Nat.gcd r s ∣ m →
    ∀ f : SeqZ, twoValues r s (n*m) f → win f 0 (n*m) = 0 →
      splitLine n m f (fun z => z = 0)

def claim_18 : Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ f : SeqZ, signSeq f (n*m) → splitLine n m f (closePair n m (win f 0 (n*m)))

def claim_19 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k % 2 = 0 →
    Set.Infinite {a : ℕ | 0 < a ∧ ∑ i ∈ range k, ArithmeticFunction.liouville (a+i) = 0}

def claim_20 : Prop :=
  ∀ k d : ℕ, 2 ≤ k → k % 2 = 0 → 1 ≤ d →
    Set.Infinite {a : ℕ | 0 < a ∧ ∑ i ∈ range k, ArithmeticFunction.liouville (a+i*d) = 0}

def claim_21 : Prop :=
  ∀ p : ℕ, ∀ hp : Nat.Prime p, 3 ≤ p → ∀ k : ℕ, 2 ≤ k → k % 2 = 0 →
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    Set.Infinite {a : ℕ | ∑ i ∈ range k, legendreSym p (Nat.nth Nat.Prime (a+i)) = 0}

def claim_22 : Prop :=
  ∀ k n : ℕ, k % 4 = 2 → 4*(n+1) = k^2 → ¬ Nat.Prime (k/2) →
    ∀ f : SeqZ, signSeq f n → win f 0 n = 0 →
      ∃ a d : ℕ, 0 < d ∧ a+(k-1)*d < n ∧ ∑ i ∈ range k, f (a+i*d) = 0

variable {f : SeqZ} {n k a : ℕ}

theorem windowParity (h : signSeq f n) (ha : a+k ≤ n) :
    win f a k % 2 = (k:ℤ) % 2 := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    have u := ih (by omega)
    have v := h (a+k) (by omega)
    unfold win at *
    rw [sum_range_succ]
    omega

theorem windowBound (h : signSeq f n) (ha : a+k ≤ n) :
    -(k:ℤ) ≤ win f a k ∧ win f a k ≤ (k:ℤ) := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    have u := ih (by omega)
    have v := h (a+k) (by omega)
    unfold win at *
    rw [sum_range_succ]
    omega

theorem splitWindow (f : SeqZ) (a j k : ℕ) :
    win f a (j+k) = win f a j + win f (a+j) k := by
  simp only [win, sum_range_add, add_assoc]

theorem jump (f : SeqZ) (a k : ℕ) :
    win f (a+1) k + f a = win f a k + f (a+k) := by
  rw [← show win f a 1 = f a by simp [win], add_comm (win f (a+1) k),
    ← splitWindow,add_comm 1 k,splitWindow f a k 1]
  simp [win]

theorem signsStay (h : signSeq f n) (t : ℤ) (par : t % 2 = (k:ℤ) % 2)
    (avoid : ∀ a, a+k ≤ n → win f a k ≠ t) (a : ℕ) (ha : a+k ≤ n) :
    (win f a k < t ↔ win f 0 k < t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [← ih (by omega)]
    have x := windowParity h (show a+k ≤ n by omega)
    have y := windowParity h ha
    have z := jump f a k
    have l := h a (by omega)
    have r := h (a+k) (by omega)
    have b := avoid a (by omega)
    have c := avoid (a+1) ha
    omega

theorem prove_claim_1 : claim_1 := by
  intro t k n par _ _ f h a b ha hb lo hi
  by_contra! avoid
  have at0 := (signsStay h t par avoid a ha).mp lo
  exact hi.asymm ((signsStay h t par avoid b hb).mpr at0)

theorem liftBlocks (f : SeqZ) (k n : ℕ) (bound : ℤ)
    (high : ∀ a, a+k ≤ n → bound ≤ win f a k) (m : ℕ) (hm : m*k ≤ n) :
    (m:ℤ)*bound ≤ win f 0 (m*k) := by
  induction m with
  | zero => simp [win]
  | succ m ih =>
    rw [Nat.succ_mul] at hm ⊢
    rw [splitWindow,zero_add,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (high _ hm)

theorem lowerResidual (h : signSeq f n) (kn : k ≤ n) (b : ℤ)
    (lo : ∀ a, a+k ≤ n → b ≤ win f a k) (m r : ℕ)
    (eq : n = m*k+r) (lt : r < k) :
    (m:ℤ)*b - r ≤ win f 0 n ∧ ((m:ℤ)+1)*b - ((k:ℤ)-r) ≤ win f 0 n := by
  have u := liftBlocks f k n b lo m (by omega)
  have l := (windowBound h (show m*k+r ≤ n by omega)).1
  have split : win f 0 n = win f 0 (m*k) + win f (m*k) r := by
    rw [eq,splitWindow,zero_add]
  have t := (windowBound h (show n-k+(k-r) ≤ n by omega)).2
  have w := lo (n-k) (by omega)
  have last : win f (n-k) k = win f (n-k) (k-r) + win f (m*k) r := by
    have z := splitWindow f (n-k) (k-r) r
    rwa [show k-r+r=k by omega,show n-k+(k-r)=m*k by omega] at z
  rw [Nat.cast_sub lt.le] at t
  constructor <;> linarith

theorem upperFails {t q : ℕ} (h : signSeq f n) (tk : t < k) (par : t%2 = k%2)
    (kn : k ≤ n) (size : boundary k t q ≤ n)
    (total : win f 0 n ≤ q) (big : ∀ a, a+k ≤ n → (t:ℤ) < win f a k) : False := by
  let D := divInput k t q / (t+2)
  let s := remChoice k t q
  let m := n / k
  let r := n % k
  have seq : n = m*k+r := (Nat.div_add_mod' n k).symm
  have rl : r < k := Nat.mod_lt _ (by omega)
  have sl : s < t+2 := Nat.mod_lt _ (by omega)
  have natEq : D*(t+2)+s = q+(k-t-2)/2 := Nat.div_add_mod' (divInput k t q) (t+2)
  have formula : 2*((D:ℤ)*((t:ℤ)+2)+s) = 2*(q:ℤ)+k-t-2 := by
    have u : 2*(D*(t+2)+s)+t+2 = 2*q+k := by omega
    have z : 2*((D:ℤ)*((t:ℤ)+2)+s)+t+2 = 2*(q:ℤ)+k := by exact_mod_cast u
    omega
  change D*k + (k-t)/2 + s ≤ n at size
  have lower : D ≤ m := by
    by_contra! no
    have z := Nat.mul_le_mul_right k (show m+1 ≤ D by omega)
    rw [Nat.add_mul,one_mul] at z
    omega
  have strong (a) (ha : a+k ≤ n) : (t:ℤ)+2 ≤ win f a k := by
    have p := windowParity h ha
    have v := big a ha
    omega
  obtain ⟨l,u⟩ := lowerResidual h kn _ strong m r seq rl
  rcases lower.eq_or_lt with e|e
  · rw [← e] at seq u
    have v : (k-t)/2 + s ≤ r := by omega
    have w : (k:ℤ)-t+2*s ≤ 2*(r:ℤ) := by omega
    linarith
  have inc := mul_le_mul_of_nonneg_right (show (D:ℤ)+1 ≤ (m:ℤ) by omega)
    (show (0:ℤ) ≤ (t:ℤ)+2 by omega)
  have ss : (s:ℤ) ≤ (t:ℤ)+1 := by omega
  linarith

theorem prove_claim_2 : claim_2 := by
  intro k t q n tk par kn size f h total
  by_contra missing
  have gap (a) (ha : a+k ≤ n) : (t:ℤ) < |win f a k| :=
    lt_of_not_ge fun small => missing ⟨a,ha,small⟩
  have avoid (a) (ha : a+k ≤ n) : win f a k ≠ t := by
    intro e
    have g := gap a ha
    rw [e,abs_of_nonneg (Int.natCast_nonneg _)] at g
    exact g.false
  have phase := signsStay h t (by omega) avoid
  by_cases fst : win f 0 k < (t:ℤ)
  · have hneg : signSeq (fun i => -f i) n := by
      intro i hi
      have := h i hi
      change -f i = -1 ∨ -f i = 1
      omega
    apply upperFails hneg tk par kn size (q := q)
    · simpa [win] using neg_le.mpr (abs_le.mp total).1
    intro a ha
    have w := (phase a ha).mpr fst
    have l := lt_abs.mp (gap a ha)
    have u : (t:ℤ) < -win f a k := by omega
    simpa [win] using u
  apply upperFails h tk par kn size (abs_le.mp total).2
  intro a ha
  exact lt_of_le_of_ne (le_of_not_gt (fun z => fst ((phase a ha).mp z))) (avoid a ha).symm

theorem prove_claim_3 : claim_3 := by
  intro k q n hk par kn size f h total
  obtain ⟨a,u,w⟩ := prove_claim_2 k 0 q n (by omega) (by omega) kn size f h total
  exact ⟨a,u,abs_nonpos_iff.mp w⟩

theorem prove_claim_4 : claim_4 := by
  intro k q n hk par kn size f h total
  obtain ⟨a,u,w⟩ := prove_claim_2 k 1 q n (by omega) (by omega) kn size f h total
  have z := windowParity h u
  refine ⟨a,u,?_⟩
  have l := abs_le.mp w
  rcases le_total 0 (win f a k) with y|y
  · rw [abs_of_nonneg y]; omega
  rw [abs_of_nonpos y]; omega

theorem manySame (h : signSeq f (n*k)) (par : k%2 = 0)
    (avoid : ∀ a, a+k ≤ n*k → win f a k ≠ 0) :
    (n:ℤ) ≤ |win f 0 (n*k)| := by
  have phase := signsStay h 0 (by omega) avoid
  by_cases sec : win f 0 k < 0
  · have big (a) (ha : a+k ≤ n*k) : (1:ℤ) ≤ win (fun i => -f i) a k := by
      have g := (phase a ha).mpr sec
      have t : 1 ≤ -win f a k := by omega
      simpa [win] using t
    have z := liftBlocks (fun i => -f i) k (n*k) 1 big n le_rfl
    have le : (n:ℤ) ≤ -win f 0 (n*k) := by simpa [win] using z
    exact le.trans (neg_le_abs _)
  have big (a) (ha : a+k ≤ n*k) : (1:ℤ) ≤ win f a k := by
    have p := avoid a ha
    have q := (phase a ha).not.mpr sec
    omega
  have z := liftBlocks f k (n*k) 1 big n le_rfl
  rw [mul_one] at z
  exact z.trans (le_abs_self _)

theorem prove_claim_6 : claim_6 := by
  intro f ω h tend small k hk par
  by_contra fin
  obtain ⟨A,cap⟩ := (Set.not_infinite.mp fin).bddAbove
  obtain ⟨B,bound⟩ := eventually_atTop.1 (tend.eventually (eventually_ge_atTop (2*(k:ℝ))))
  let a := A+1
  let m := B+4*a+1
  let N := a+m*k
  let g : SeqZ := fun i => f (a+i)
  have avoid (x) (_ : x+k ≤ m*k) : win g x k ≠ 0 := by
    intro z
    have e : win f (a+x) k = 0 := by simpa [g,win,add_assoc] using z
    have ce : a+x ≤ A := cap (show a+x ∈ {b : ℕ | win f b k = 0} from e)
    unfold a at ce
    omega
  have tail := manySame (fun i _ => h (a+i) : signSeq g (m*k)) par avoid
  have tr : win g 0 (m*k) = win f a (m*k) := by simp [win,g]
  rw [tr] at tail
  have first := windowBound (fun i _ => h i : signSeq f a) (show 0+a ≤ a by omega)
  have split : win f 0 N = win f 0 a + win f a (m*k) := by
    rw [show N = a+m*k from rfl,splitWindow,zero_add]
  have side : (m:ℤ) - a ≤ |win f 0 N| := by
    have z := abs_le.mp (le_refl |win f 0 N|)
    rw [le_abs] at tail
    omega
  have am : a*4 < m := by unfold m; omega
  have ml : m ≤ m*k := Nat.le_mul_of_pos_right m (by omega)
  have bn : B ≤ N := by unfold N; unfold m at *; omega
  have pos : 1 ≤ N := by unfold N a; omega
  have large := bound N bn
  obtain ⟨p,z⟩ := small N pos
  have low : (m:ℝ) - a ≤ |(win f 0 N:ℝ)| := by exact_mod_cast side
  have ll := (le_div_iff₀ p).mp (low.trans z)
  have l : (a:ℝ)*4 < m := by exact_mod_cast am
  have kp : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have zz := mul_le_mul_of_nonneg_left large (by linarith : 0 ≤ (m:ℝ)-a)
  have shape : (N:ℝ) = a + (m:ℝ)*k := by unfold N; push_cast; rfl
  nlinarith [mul_nonneg (by linarith : 0 ≤ (m:ℝ)-2*a) (by linarith : 0 ≤ (k:ℝ)-2)]

variable {d : ℕ}

theorem gapByResidue (dp : 0 < d) {i : ℕ} (id : i < d) {S : Finset ℕ}
    (sub : S ⊆ range n) (keep : ∀ z < n, z%d = i → z ∈ S) : nearGaps S d := by
  intro x _ y hy xy gap
  by_contra! gt
  have yn := mem_range.mp (sub hy)
  have hx := Nat.mod_add_div x d
  have md := Nat.mod_lt x dp
  obtain ⟨z,xz,bz,res⟩ : ∃ z, x < z ∧ z ≤ x+d ∧ z%d = i := by
    by_cases hi : x%d < i
    · refine ⟨i+d*(x/d),by omega,by omega,?_⟩
      simp [Nat.mod_eq_of_lt id]
    refine ⟨i+d*(x/d+1),?_,?_,?_⟩
    · rw [Nat.mul_add,mul_one]; omega
    · rw [Nat.mul_add,mul_one]; omega
    simp [Nat.mod_eq_of_lt id]
  have := gap z (keep z (by omega) res) xz
  omega

theorem smallestFibre (P : Finset ℕ) (dp : 0 < d) :
    ∃ j < d, d * (P.filter (fun x => x%d = j)).card ≤ P.card := by
  let count := fun j => (P.filter (fun x => x%d = j)).card
  have rows : ∑ j ∈ range d, count j = P.card := by
    have eq := sum_fiberwise_of_maps_to (s:=P) (t:=range d) (g:=fun x => x%d)
      (fun i _ => mem_range.mpr (Nat.mod_lt i dp)) (fun _ => (1:ℕ))
    simpa [count] using eq
  obtain ⟨j,hj,small⟩ := exists_min_image (range d) count ⟨0,mem_range.mpr dp⟩
  refine ⟨j,mem_range.mp hj,?_⟩
  have bound : ∑ _x ∈ range d, count j ≤ ∑ x ∈ range d, count x :=
    sum_le_sum fun x hx => small x hx
  rw [rows,sum_const,card_range,smul_eq_mul] at bound
  exact bound

theorem keepBalanced (h : signSeq f n) (dp : 0 < d) (cnt : 0 ≤ win f 0 n)
    (bd : ((d:ℤ)+1)*win f 0 n ≤ ((d:ℤ)-1)*n) :
    ∃ S : Finset ℕ, S ⊆ range n ∧ nearGaps S d ∧ (∑ x ∈ S, f x) = 0 ∧
      (S.card:ℤ) = (n:ℤ) - win f 0 n := by
  let P := (range n).filter (fun x => f x = 1)
  have count : (P.card:ℤ) * 2 = win f 0 n + n := by
    have per (i) (hi : i ∈ range n) :
        (if f i = 1 then (1:ℤ) else 0)*2 = f i + 1 := by
      rcases h i (mem_range.mp hi) with e|e <;> norm_num [e]
    have t := sum_congr rfl per
    rw [← sum_mul,sum_boole,sum_add_distrib] at t
    simpa [P,win] using t
  obtain ⟨i,id,small⟩ := smallestFibre P dp
  let A := P.filter fun x => x%d = i
  have sub : A ⊆ P := filter_subset _ _
  have few : (d:ℤ) * A.card ≤ P.card := by exact_mod_cast small
  have room : (d:ℤ) * win f 0 n ≤ (d:ℤ) * ((P.card:ℤ)-A.card) := by
    nlinarith only [count,bd,few,congrArg (fun z : ℤ => (d:ℤ)*z) count]
  have room' := (mul_le_mul_iff_right₀ (show (0:ℤ) < d by omega)).mp room
  have eq := card_sdiff_add_card_eq_card sub
  obtain ⟨D,hd,sz⟩ := exists_subset_card_eq (show (win f 0 n).toNat ≤ (P \ A).card by omega)
  have plus (x) (hx : x ∈ D) := mem_filter.mp (mem_sdiff.mp (hd hx)).1
  have subD : D ⊆ range n := fun x hx => (plus x hx).1
  have subS := sdiff_subset (s:=range n) (t:=D)
  refine ⟨range n \ D,subS,gapByResidue dp id subS ?_,?_,?_⟩
  · intro z hz r
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_range.mpr hz,fun b => ?_⟩
    have w := mem_sdiff.mp (hd b)
    exact w.2 (mem_filter.mpr ⟨w.1,r⟩)
  · have total : ∑ x ∈ D, f x = win f 0 n := by
      rw [sum_congr rfl (show ∀ x ∈ D, f x = (fun _ => (1:ℤ)) x from fun x hx => (plus x hx).2)]
      simp [sz,Int.toNat_of_nonneg cnt]
    rw [sum_sdiff_eq_sub subD,total]
    simp [win]
  have := card_sdiff_add_card_eq_card subD
  rw [card_range] at this
  omega

theorem liftZero (h : signSeq f n) (hk : 2 ≤ k) (ev : k%2 = 0)
    (S : Finset ℕ) (sub : S ⊆ range n) (close : nearGaps S d)
    (zero : ∑ x ∈ S, f x = 0) (kn : k ≤ S.card) (sz : boundary k 0 0 ≤ S.card) :
    hasZero n d k f := by
  let e := fun j : ℕ => if h : j < S.card then S.orderEmbOfFin rfl ⟨j,h⟩ else 0
  have used (x) (hx : x < S.card) : e x ∈ S := by
    simp only [e,dite_eq_left hx]
    exact orderEmbOfFin_mem _ _ _
  have onto (z) (hz : z ∈ S) : ∃ k, k < S.card ∧ e k = z := by
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp (S.range_orderEmbOfFin rfl) z).mpr hz
    exact ⟨i.val,i.isLt,by simp [e,i.isLt]⟩
  have strict {x y} (hx : x < S.card) (hy : y < S.card) : e x < e y ↔ x < y := by
    simp [e,hx,hy]
  have inj {x y} (hx : x < S.card) (hy : y < S.card) (eq : e x = e y) : x = y := by
    have a := strict hx hy
    have b := strict hy hx
    omega
  let v := fun i => f (e i)
  have signs : signSeq v S.card := fun x hx => h _ (mem_range.mp (sub (used x hx)))
  have all : win v 0 S.card = 0 := by
    rw [← zero,win]
    refine sum_bij (fun i _ => e i) (fun i hi => used i (mem_range.mp hi))
      (fun _ hi _ hj eq => inj (mem_range.mp hi) (mem_range.mp hj) eq) ?_
      (fun i _ => by simp [v])
    intro z hz
    obtain ⟨j,hj,t⟩ := onto z hz
    exact ⟨j,mem_range.mpr hj,t⟩
  obtain ⟨a,ak,winZero⟩ := prove_claim_3 k 0 S.card hk ev kn sz v signs (by simp [all])
  let b := fun i => e (a+i)
  have valid (i) (hi : i ∈ range k) : a+i < S.card := by have := mem_range.mp hi; omega
  have inS : (range k).image b ⊆ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact used _ (valid i hi)
  have bi : Set.InjOn b (↑(range k) : Set ℕ) := by
    intro i hi j hj eq
    exact Nat.add_left_cancel (inj (valid _ hi) (valid _ hj) eq)
  refine ⟨_,⟨inS.trans sub,by rw [card_image_of_injOn bi,card_range],?_⟩,?_⟩
  · intro x hx y hy xy near
    apply close x (inS hx) y (inS hy) xy
    intro z hz xz
    by_contra! zy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨l,hl,rfl⟩ := onto z hz
    have a1 := (strict (valid i hi) hl).mp xz
    have a2 := (strict hl (valid j hj)).mp zy
    have mem : e l ∈ (range k).image b := by
      have j0 := mem_range.mp hj
      exact mem_image.mpr ⟨l-a,mem_range.mpr (by omega),by unfold b; rw [Nat.add_sub_of_le (by omega : a ≤ l)]⟩
    exact zy.not_ge (near _ mem xz)
  rw [sum_image bi]
  exact winZero

theorem boundFormula (hk : 2 ≤ k) (ev : k%2 = 0) :
    eightGap d k = ((d:ℤ)+1)*(4*(boundary k 0 0:ℤ)-4) := by
  let s := (k-2)/2%2
  let b := ((k-2)/2)/2
  have e : (k:ℤ) = 4*(b:ℤ)+2*s+2 := by unfold b s;omega
  have h : (boundary k 0 0:ℤ) = (b:ℤ)*k + (↑(k/2):ℤ) + s := by
    simp [boundary,remChoice,divInput,b,s]
  have a : 2*(↑(k/2):ℤ) = k := by omega
  unfold eightGap
  dsimp only
  rw [h]
  congr 1
  change (k:ℤ)^2-2*s*k+4*s-4 = _
  linear_combination (k:ℤ)*e - 2*a

theorem nonnegGap (h : signSeq f n) (hk : 2 ≤ k) (ev : k%2 = 0)
    (hd : 2 ≤ d) (size : eightGap d k + 8 ≤ 8*(n:ℤ))
    (p : 0 ≤ win f 0 n) (a : win f 0 n ≤ (n:ℤ)-k)
    (b : ((d:ℤ)+1)*win f 0 n ≤ ((d:ℤ)-1)*n) : hasZero n d k f := by
  obtain ⟨S,sub,close,z,count⟩ := keepBalanced h (by omega) p b
  apply liftZero h hk ev S sub close z (by omega)
  rw [boundFormula hk ev] at size
  by_contra! lt
  have gap := mul_le_mul_of_nonneg_left
    (show (S.card:ℤ)+1 ≤ (boundary k 0 0:ℤ) by omega)
    (show (0:ℤ) ≤ (d:ℤ)+1 by omega)
  nlinarith only [size,gap,b,congrArg (fun z : ℤ => ((d:ℤ)+1)*z) count]

theorem prove_claim_7 : claim_7 := by
  intro k d n kp ev hd _ sz f h a b
  have hk : 2 ≤ k := by omega
  rcases le_total 0 (win f 0 n) with w|w
  · rw [abs_of_nonneg w] at a b
    exact nonnegGap h hk ev hd sz w a b
  rw [abs_of_nonpos w] at a b
  have neg : signSeq (fun i => -f i) n := by
    intro i hi
    rcases h i hi with e|e <;> simp [e]
  obtain ⟨S,bk,z⟩ := nonnegGap neg hk ev hd sz (by simpa [win] using w)
    (by simpa [win] using a) (by simpa [win] using b)
  exact ⟨S,bk,by simpa using z⟩

theorem prove_claim_8 : claim_8 := by
  intro k d n hk ev hd _ sz f h b
  let s : ℤ := (↑((k-2)/2 % 2) : ℤ)
  have fit : 4*(k:ℤ) ≤ (k:ℤ)^2 - 2*s*k + 4*s - 4 := by
    have k6 : 6 ≤ (k:ℤ) := by omega
    have es : s = 0 ∨ s = 1 := by unfold s;omega
    rcases es with y|y <;> rw [y] <;> nlinarith
  have p : (0:ℤ) < (d:ℤ)+1 := by omega
  have gap := mul_le_mul_of_nonneg_left fit p.le
  have room : ((d:ℤ)+1)*k ≤ 2*(n:ℤ) := by
    unfold eightGap at sz
    dsimp only at sz
    unfold s at gap
    linarith
  have fit2 := Nat.cast_nonneg (α:=ℤ) k
  have kn : k ≤ n := by
    have u : 2*(k:ℤ) ≤ 2*(n:ℤ) :=
      (mul_le_mul_of_nonneg_right (by omega : (2:ℤ) ≤ (d:ℤ)+1) fit2).trans room
    omega
  refine prove_claim_7 k d n (by omega) ev hd kn sz f h ?_ b
  apply (mul_le_mul_iff_right₀ p).mp
  linarith

theorem latticeGap {d p q a b : ℤ} (da : d ∣ a-q) (dp : d ∣ p-q) (lt : a < p)
    (step : |a-b| = 0 ∨ |a-b| = d) : b ≤ p := by
  have dvd : d ∣ p-a := by
    have h := dvd_sub dp da
    rwa [sub_sub_sub_cancel_right] at h
  have u := Int.le_of_dvd (by omega : 0 < p-a) dvd
  have v := neg_le_abs (a-b)
  omega

theorem prove_claim_9 : claim_9 := by
  intro V G conn d q _ g hd edge u v p between hp l r
  clear between
  obtain ⟨w⟩ := conn.preconnected u v
  induction w with
  | nil => exact ⟨_,le_antisymm l r⟩
  | @cons x y z a w ih =>
    rcases l.eq_or_lt with e|e
    · exact ⟨_,e⟩
    exact ih (latticeGap (hd x) hp e (edge x y a)) r

def testSix (x : ℕ) : ℤ := if x < 3 then -1 else 1

theorem testParity (S : Finset ℕ) : (∑ x ∈ S, testSix x) % 2 = (S.card:ℤ) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    rw [sum_insert h,card_insert_of_notMem h]
    unfold testSix at *
    split <;> omega

-- With k=d=3 either order of the two parameters gives the same example.
theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  have signs : signSeq testSix 6 := by intro x _; unfold testSix; split <;> simp
  have a : gBlock 6 3 3 {0,1,2} := by
    refine ⟨by decide,by decide,?_⟩
    intro x hx y hy _ _
    simp at hx hy
    omega
  have b : gBlock 6 3 3 {3,4,5} := by
    refine ⟨by decide,by decide,?_⟩
    intro x hx y hy _ _
    simp at hx hy
    omega
  obtain ⟨S,hs,z⟩ := h 3 3 6 (by decide) (by decide) (by decide) testSix signs
    _ _ a b (by decide) (by decide)
  have u := testParity S
  rw [hs.2.1,z] at u
  norm_num at u

variable {m r s : ℕ} {g : GridZ n m}

theorem costLattice (h : colors r s g) (p : Fin m → Fin n) :
    (r:ℤ)+s ∣ pathZ g p - (s:ℤ)*m := by
  have eq : (s:ℤ)*m = ∑ _i : Fin m, (s:ℤ) := by simp [mul_comm]
  rw [pathZ,eq,← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rcases h i (p i) with z|z
  · exact ⟨-1,by rw [z];ring⟩
  simp [z]

theorem stepDifference (p q : Fin m → Fin n) (i : Fin m)
    (away : ∀ j, j ≠ i → p j = q j) :
    pathZ g p - pathZ g q = g i (p i) - g i (q i) := by
  rw [pathZ,pathZ,← sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i (mem_univ i) fun j _ ne => by rw [away j ne,sub_self]

theorem prove_claim_12 : claim_12 := by
  intro r s m n rp sp _ _ g h P Q _ z hz low high
  let F := fun (j : ℕ) (i : Fin m) => if i.val < j then Q i else P i
  have q0 : F 0 = P := by funext i; simp [F]
  have qm : F m = Q := by funext i; simp [F,i.isLt]
  obtain ⟨x,_,hx⟩ := hz
  have dz : (r:ℤ)+s ∣ z-(s:ℤ)*m := ⟨-(x:ℤ),by rw [hx];ring⟩
  by_contra! avoid
  have below (j : ℕ) (hj : j ≤ m) : pathZ g (F j) < z := by
    induction j with
    | zero => rw [q0]; exact lt_of_le_of_ne low (avoid P)
    | succ j ih =>
      let i : Fin m := ⟨j,hj⟩
      have same (u : Fin m) (ne : u ≠ i) : F j u = F (j+1) u := by
        have : u.val ≠ j := fun e => ne (Fin.ext e)
        unfold F
        split_ifs <;> first | rfl | omega
      have step : |pathZ g (F j) - pathZ g (F (j+1))| = 0 ∨
          |pathZ g (F j) - pathZ g (F (j+1))| = (r:ℤ)+s := by
        rw [stepDifference _ _ i same]
        rcases h i (F j i) with a|a <;> rcases h i (F (j+1) i) with b|b <;>
          rw [a,b]
        · left; simp
        · right; rw [abs_of_nonpos (by omega)]; omega
        · right; rw [abs_of_nonneg (by omega)]; omega
        · left; simp
      exact lt_of_le_of_ne (latticeGap (costLattice h (F j)) dz (ih (by omega)) step)
        (avoid _)
  have endValue := below m le_rfl
  rw [qm] at endValue
  exact endValue.not_ge high

theorem costTotal (g : GridZ n m) (σ : Routing n m) :
    ∑ j, cost g σ j = mass g := by
  unfold cost pathZ mass
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (σ i) (g i)

def potential (g : GridZ n m) (σ : Routing n m) := ∑ j, (cost g σ j)^2

theorem spreadSmall (h : colors r s g) (rp : 0 < r) (sp : 0 < s) (σ : Routing n m)
    (opt : ∀ τ, potential g σ ≤ potential g τ) (i j : Fin n) :
    cost g σ j ≤ cost g σ i + ((r:ℤ)+s) := by
  by_contra! far
  have ne : i ≠ j := by intro e; subst j; omega
  obtain ⟨u,lt⟩ : ∃ u, g u (σ u i) < g u (σ u j) := by
    by_contra! le
    have a : cost g σ j ≤ cost g σ i := by
      unfold cost pathZ
      apply sum_le_sum
      exact fun x _ => le x
    omega
  have neg : g u (σ u i) = -(r:ℤ) := by have := h u (σ u j);rcases h u (σ u i) with e|e <;> omega
  have pos : g u (σ u j) = (s:ℤ) := by rcases h u (σ u j) with e|e <;> omega
  let τ : Routing n m := fun x => if x = u then (Equiv.swap i j).trans (σ u) else σ x
  have delta (a) : cost g τ a - cost g σ a = g u (σ u (Equiv.swap i j a)) - g u (σ u a) := by
    rw [cost,cost,stepDifference _ _ u (by intro x hx; simp [τ,hx])]
    simp [τ]
  let D := (r:ℤ)+s
  let changeI := (cost g σ i + D)^2 - (cost g σ i)^2
  let changeJ := (cost g σ j - D)^2 - (cost g σ j)^2
  have law (a) : (cost g τ a)^2 - (cost g σ a)^2 =
      (if a = i then changeI else 0) + (if a = j then changeJ else 0) := by
    have z := delta a
    by_cases hi : a = i
    · subst a
      rw [Equiv.swap_apply_left,neg,pos] at z
      rw [show cost g τ i = cost g σ i + D by unfold D; omega]
      simp [changeI,ne]
    by_cases hj : a = j
    · subst a
      rw [Equiv.swap_apply_right,neg,pos] at z
      rw [show cost g τ j = cost g σ j - D by unfold D; omega]
      simp [changeJ,ne.symm]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_self] at z
    simp [sub_eq_zero.mp z,hi,hj]
  have sub : potential g τ - potential g σ = changeI + changeJ := by
    rw [potential,potential,← sum_sub_distrib,sum_congr rfl (fun a _ => law a),sum_add_distrib]
    simp
  have z : 0 < D * (cost g σ j - cost g σ i - D) := by
    unfold D
    exact mul_pos (by omega) (by omega)
  unfold changeI changeJ at sub
  nlinarith only [opt τ,sub,z]

theorem bestRouting (g : GridZ n m) :
    ∃ σ : Routing n m, ∀ τ, potential g σ ≤ potential g τ := by
  classical
  obtain ⟨σ,_,h⟩ := exists_min_image univ (potential g) (univ_nonempty)
  exact ⟨σ,fun τ => h τ (mem_univ _)⟩

theorem prove_claim_13 : claim_13 := by
  intro r s m n rp sp _ _ g h
  obtain ⟨σ,ho⟩ := bestRouting g
  have narrow := spreadSmall h rp sp σ ho
  refine ⟨σ,?_⟩
  intro j p possible
  obtain ⟨x,_,hx⟩ := possible
  have pd : (r:ℤ)+s ∣ p-(s:ℤ)*m := ⟨-(x:ℤ),by rw [hx];ring⟩
  have cd : (r:ℤ)+s ∣ cost g σ j - (s:ℤ)*m := costLattice h _
  constructor
  · intro le
    by_contra! small
    have dvd := dvd_sub pd cd
    rw [sub_sub_sub_cancel_right] at dvd
    have q := Int.le_of_dvd (by omega : 0 < p-cost g σ j) dvd
    have lt : ∑ a, cost g σ a < ∑ _a : Fin n, p :=
      sum_lt_sum (fun a _ => (narrow j a).trans (by omega)) ⟨j,mem_univ _,small⟩
    exact le.not_gt (by simpa [costTotal] using lt)
  intro ge
  by_contra! big
  have dvd := dvd_sub cd pd
  rw [sub_sub_sub_cancel_right] at dvd
  have q := Int.le_of_dvd (by omega : 0 < cost g σ j - p) dvd
  have lt : ∑ _a : Fin n, p < ∑ a, cost g σ a := by
    refine sum_lt_sum (fun a _ => ?_) ⟨j,mem_univ _,big⟩
    have := narrow a j
    omega
  exact ge.not_gt (by simpa [costTotal] using lt)

theorem prove_claim_14 : claim_14 := by
  intro r s m n rp sp mp np hd g h zero
  have div : r+s ∣ s*m := by
    obtain ⟨b,bh⟩ := hd
    obtain ⟨c,ch⟩ := Nat.gcd_dvd_right r s
    have gdiv := Nat.dvd_add (Nat.gcd_dvd_left r s) (Nat.gcd_dvd_right r s)
    refine ⟨c*b,?_⟩
    calc
      s*m = (Nat.gcd r s*c) * ((r+s)/Nat.gcd r s*b) :=
        congrArg₂ (· * ·) ch bh
      _ = ((r+s)/Nat.gcd r s*Nat.gcd r s)*(c*b) := by ring
      _ = _ := by rw [Nat.div_mul_cancel gdiv]
  obtain ⟨x,hx⟩ := div
  have le : x ≤ m := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < r+s)
    rw [← hx]
    exact Nat.mul_le_mul_right _ (by omega)
  have az : attainable r s m 0 := ⟨x,le,by exact (sub_eq_zero.mpr (by exact_mod_cast hx)).symm⟩
  obtain ⟨σ,t⟩ := prove_claim_13 r s m n rp sp mp np g h
  exact ⟨σ, fun j => ((t j 0 az).2 (by simp [zero])).antisymm ((t j 0 az).1 (by simp [zero]))⟩

theorem prove_claim_15 : claim_15 := by
  intro m n mp np g h
  obtain ⟨σ,ho⟩ := bestRouting g
  have narrow := spreadSmall h (by decide) (by decide) σ ho
  let k := (mass g + (n:ℤ) - 1) / n
  have pos : (0:ℤ) < n := by omega
  have l : (k-1)*n < mass g := by
    have a := (Int.le_ediv_iff_mul_le pos).mp (le_refl k)
    linarith
  have u : mass g ≤ k*n := by
    have b := (Int.ediv_le_iff_le_mul pos).mp (le_refl k)
    omega
  refine ⟨σ,?_⟩
  intro j
  have upper : cost g σ j < k+2 := by
    by_contra! z
    have lt : ∑ _a : Fin n, k < ∑ a, cost g σ a := by
      refine sum_lt_sum (fun a _ => ?_) ⟨j,mem_univ _,by omega⟩
      have := narrow a j
      omega
    exact u.not_gt (by simpa [costTotal,mul_comm] using lt)
  have lower : k-3 < cost g σ j := by
    by_contra! z
    have le : ∑ a, cost g σ a ≤ ∑ _a : Fin n, (k-1) := by
      apply sum_le_sum
      intro a _
      have w := narrow j a
      omega
    exact l.not_ge (by simpa [costTotal,mul_comm,mul_sub,sub_mul] using le)
  have par : (2:ℤ) ∣ cost g σ j - m := by
    simpa [cost] using costLattice h (fun i => σ i j)
  change if (m:ℤ) % 2 = k % 2 then cost g σ j = k-2 ∨ cost g σ j = k
    else cost g σ j = k-1 ∨ cost g σ j = k+1
  split <;> omega

theorem sumEntries (n m : ℕ) (f : SeqZ) : mass (entries n m f) = win f 0 (n*m) := by
  have row (i : Fin m) : (∑ j, entries n m f i j) = win f (i.val*n) n :=
    Fin.sum_univ_eq_sum_range (fun j => f (i.val*n+j)) n
  have grid (t : ℕ) : ∑ i ∈ range t, win f (i*n) n = win f 0 (t*n) := by
    induction t with
    | zero => simp [win]
    | succ t ih =>
      rw [sum_range_succ,ih,Nat.succ_mul,splitWindow,zero_add]
  rw [mass,sum_congr rfl (fun i _ => row i),
    Fin.sum_univ_eq_sum_range (fun i => win f (i*n) n),grid,mul_comm]

theorem unfoldEntries (f : SeqZ) (m n : ℕ) (s : ℤ → Prop)
    (h : splitGrid (entries n m f) s) : splitLine n m f s := by
  obtain ⟨σ,t⟩ := h
  refine ⟨σ,fun j => ⟨t j,?_⟩⟩
  intro u v e
  rw [← e,Nat.succ_mul]
  have a := (σ v j).isLt
  omega

theorem colorsMeet (h : twoValues r s (n*m) f) : colors r s (entries n m f) := by
  intro i j
  apply h
  rw [mul_comm n]
  have p := Nat.mul_le_mul_right n i.isLt
  rw [Nat.succ_mul] at p
  omega

theorem prove_claim_16 : claim_16 := by
  intro r s m n rp sp mp np f h
  apply unfoldEntries
  rw [← sumEntries]
  exact prove_claim_13 r s m n rp sp mp np _ (colorsMeet h)

theorem prove_claim_17 : claim_17 := by
  intro r s m n rp sp mp np dvd f h z
  apply unfoldEntries
  apply prove_claim_14 r s m n rp sp mp np dvd _ (colorsMeet h)
  exact (sumEntries n m f).trans z

theorem prove_claim_18 : claim_18 := by
  intro m n mp np f h
  apply unfoldEntries
  rw [← sumEntries]
  exact prove_claim_15 m n mp np _ (colorsMeet (r:=1) (s:=1) (by
    intro i hi
    simpa using h i hi))

end Audit.A7865
