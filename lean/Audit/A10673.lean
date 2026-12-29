import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10673

-- A finite joint law evaluated against a real-valued test on the two
-- output bits. In the protocol all laws come from explicitly weighted sums.
abbrev Law52 := (Bool → Bool → ℝ) → ℝ
abbrev Box52 := Bool → Bool → Bool → Bool → ℝ
def Good52 (P : Law52) : Prop :=
  ∀ (f : Bool → Bool → ℝ) (c d : ℝ),
    P (fun a b => c + d * f a b) = c + d * P f
noncomputable def sign52 (b : Bool) : ℝ := if b then -1 else 1
noncomputable def corr52 (P : Law52) : ℝ :=
  P (fun a b => sign52 (a ^^ b))
noncomputable def success52 (P : Law52) (v : Bool) : ℝ :=
  P (fun a b => if (a ^^ b) = v then 1 else 0)
noncomputable def raw52 (K : Box52) (i j : Bool) : Law52 := fun f =>
  K i j false false * f false false + K i j false true * f false true +
  K i j true false * f true false + K i j true true * f true true
-- The kernel is normalized, is non-signalling in both directions, and
-- clears the printed threshold for each of the four possible input pairs.
def Valid52 (K : Box52) : Prop :=
  (∀ i j a b, 0 ≤ K i j a b) ∧
  (∀ i j, raw52 K i j (fun _ _ => 1) = 1) ∧
  (∀ i j t a, K i j a false + K i j a true = K i t a false + K i t a true) ∧
  (∀ i j t b, K i j false b + K i j true b = K t j false b + K t j true b) ∧
  (∀ i j, (3 + Real.sqrt 6) / 6 < success52 (raw52 K i j) (i && j))
noncomputable def acc52 (K : Box52) (i j : Bool) : ℝ :=
  sign52 (i && j) * corr52 (raw52 K i j)
noncomputable def bias52 (K : Box52) : ℝ :=
  (acc52 K false false + acc52 K false true + acc52 K true false + acc52 K true true) / 4
-- Independent uniform shared masks r,s. Alice uses only u,r,s,a and
-- Bob only v,r,s,b. The transformed parity error equals the raw error.
noncomputable def mask52 (K : Box52) (u v r s : Bool) : Law52 := fun f =>
  raw52 K (u ^^ r) (v ^^ s)
    (fun a b => f (a ^^ (u && s) ^^ (r && s)) (b ^^ (r && v)))
noncomputable def twirl52 (K : Box52) (u v : Bool) : Law52 := fun f =>
  (mask52 K u v false false f + mask52 K u v false true f +
    mask52 K u v true false f + mask52 K u v true true f) / 4
-- z is public and uniform. Bob uses an independent fair bit on a mismatch.
noncomputable def seed52 {X Y : Type} [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (x : X) (y : Y) : Law52 := fun g =>
  (∑ z : Y, if z = y then g (f x z) false else
    (g (f x z) false + g (f x z) true) / 2) / (Fintype.card Y : ℝ)
def maj52 (x y z : Bool) : Bool := z ^^ ((x ^^ z) && (y ^^ z))
-- Each cross term uses a separate call. The last two XORs on each side
-- use just the two outputs that party saw.
noncomputable def vote52 (K : Box52) (a b c d e f : Bool) : Law52 := fun g =>
  twirl52 K (a ^^ e) (d ^^ f) (fun u v =>
    twirl52 K (c ^^ e) (b ^^ f) (fun w z =>
      g (maj52 a c e ^^ u ^^ w) (maj52 b d f ^^ v ^^ z)))
-- Nesting independent expectations gives three independent executions.
noncomputable def step52 (K : Box52) (P : Law52) : Law52 := fun g =>
  P (fun a b => P (fun c d => P (fun e f => vote52 K a b c d e f g)))
noncomputable def boost52 (a b : ℝ) : ℝ := a * b * (3 - b^2) / 2
noncomputable def protocol52 {X Y : Type} [Fintype Y] [DecidableEq Y]
    (K : Box52) (f : X → Y → Bool) (x : X) (y : Y) : ℕ → Law52
  | 0 => seed52 f x y
  | t+1 => step52 K (protocol52 K f x y t)


-- Operational semantics for finite strategies. The input type on each
-- side is its private state. A continuation sees the bit on its own side
-- only. Every invocation is fresh, modelled by a nested finite expectation.
inductive Plays52 (K : Box52) : {X Y : Type} → (X → Y → Law52) → Prop where
  | output {X Y : Type} (a : X → Bool) (b : Y → Bool) :
      Plays52 K (fun x y g => g (a x) (b y))
  | coin {X Y : Type} {p q : X → Y → Law52} (hp : Plays52 K p) (hq : Plays52 K q) :
      Plays52 K (fun x y g => (p x y g + q x y g) / 2)
  | twoCoins {X Y : Type} {p q s t : X → Y → Law52}
      (hp : Plays52 K p) (hq : Plays52 K q) (hs : Plays52 K s) (ht : Plays52 K t) :
      Plays52 K (fun x y g => (p x y g + q x y g + s x y g + t x y g) / 4)
  | shared {X Y R : Type} [Fintype R] [Nonempty R]
      (p : R → X → Y → Law52) (hp : ∀ z, Plays52 K (p z)) :
      Plays52 K (fun x y g => (∑ z, p z x y g) / (Fintype.card R : ℝ))
  | device {X Y : Type} (i : X → Bool) (j : Y → Bool) :
      Plays52 K (fun x y => raw52 K (i x) (j y))
  | changeInputs {X Y U V : Type} {p : U → V → Law52} (hp : Plays52 K p)
      (i : X → U) (j : Y → V) : Plays52 K (fun x y => p (i x) (j y))
  | next {X Y : Type} {p : X → Y → Law52}
      {q : (X × Bool) → (Y × Bool) → Law52}
      (hp : Plays52 K p) (hq : Plays52 K q) :
      Plays52 K (fun x y g => p x y (fun a b => q (x,a) (y,b) g))

theorem allowedSeed52 {X Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (K : Box52) (f : X → Y → Bool) : Plays52 K (seed52 f) := by
  let q : Y → X → Y → Law52 := fun z x y g =>
    if z = y then g (f x z) false else (g (f x z) false + g (f x z) true) / 2
  refine Plays52.shared q (fun z => ?_)
  have h := Plays52.coin
    (Plays52.output (K := K) (fun x => f x z) (fun _ : Y => false))
    (Plays52.output (K := K) (fun x => f x z) (fun y : Y => decide (z ≠ y)))
  convert h using 1
  funext x y g
  by_cases e : z = y
  · simp [q,e]
  · simp [q,e]

theorem allowedMask52 (K : Box52) (r s : Bool) :
    Plays52 K (fun u v => mask52 K u v r s) := by
  have hp := Plays52.device (K := K) (fun u : Bool => u ^^ r) (fun v : Bool => v ^^ s)
  have hq := Plays52.output (K := K) (fun x : Bool × Bool => x.2 ^^ (x.1 && s) ^^ (r && s))
    (fun y : Bool × Bool => y.2 ^^ (r && y.1))
  exact hp.next hq

theorem allowedTwirl52 (K : Box52) : Plays52 K (twirl52 K) :=
  Plays52.twoCoins (allowedMask52 K false false) (allowedMask52 K false true)
    (allowedMask52 K true false) (allowedMask52 K true true)

theorem playsCong52 {K : Box52} {X Y : Type} {P Q : X → Y → Law52}
    (hp : Plays52 K P) (he : ∀ x y g, P x y g = Q x y g) : Plays52 K Q := by
  have eq : P = Q := by funext x y g; exact he x y g
  rw [← eq]
  exact hp

theorem allowedVote52 {X Y : Type} (K : Box52)
    (a c e : X → Bool) (b d f : Y → Bool) :
    Plays52 K (fun x y => vote52 K (a x) (b y) (c x) (d y) (e x) (f y)) := by
  have hp := (allowedTwirl52 K).changeInputs (fun x => a x ^^ e x) (fun y => d y ^^ f y)
  have hq := (allowedTwirl52 K).changeInputs
    (fun x : X × Bool => c x.1 ^^ e x.1) (fun y : Y × Bool => b y.1 ^^ f y.1)
  have hr := Plays52.output (K := K)
    (fun x : (X × Bool) × Bool => maj52 (a x.1.1) (c x.1.1) (e x.1.1) ^^ x.1.2 ^^ x.2)
    (fun y : (Y × Bool) × Bool => maj52 (b y.1.1) (d y.1.1) (f y.1.1) ^^ y.1.2 ^^ y.2)
  have w := hp.next (hq.next hr)
  refine playsCong52 w ?_
  intro x y g
  rw [vote52]

theorem allowedStep52 {K : Box52} {X Y : Type} {P : X → Y → Law52}
    (hp : Plays52 K P) : Plays52 K (fun x y => step52 K (P x y)) := by
  have hq := hp.changeInputs (fun x : X × Bool => x.1) (fun y : Y × Bool => y.1)
  have hr := hp.changeInputs (fun x : (X × Bool) × Bool => x.1.1)
    (fun y : (Y × Bool) × Bool => y.1.1)
  have hs := allowedVote52 K (X := ((X × Bool) × Bool) × Bool)
    (Y := ((Y × Bool) × Bool) × Bool) (fun x => x.1.1.2) (fun x => x.1.2) Prod.snd
    (fun y => y.1.1.2) (fun y => y.1.2) Prod.snd
  have w := hp.next (hq.next (hr.next hs))
  refine playsCong52 w ?_
  intro x y g
  rw [step52]

theorem allowedProtocol52 {X Y : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (K : Box52) (f : X → Y → Bool) (t : ℕ) :
    Plays52 K (fun x y => protocol52 K f x y t) := by
  induction t with
  | zero => simp only [protocol52]; exact allowedSeed52 K f
  | succ t ih => simp only [protocol52]; exact allowedStep52 ih


theorem seedGood52 {X Y : Type} [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (x : X) (y : Y) : Good52 (seed52 f x y) := by
  intro g c d
  have hn : (Fintype.card Y : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne'
  let h := fun z : Y => if z = y then g (f x z) false else
    (g (f x z) false + g (f x z) true) / 2
  unfold seed52
  calc
    _ = (∑ z : Y, (c + d * h z)) / (Fintype.card Y : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [h]
      split <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, add_div, mul_div_cancel_left₀ _ hn, mul_div_assoc]

theorem seedCorr52 {X Y : Type} [Fintype Y] [DecidableEq Y]
    (f : X → Y → Bool) (x : X) (y : Y) :
    corr52 (seed52 f x y) = sign52 (f x y) * (1 / (Fintype.card Y : ℝ)) := by
  unfold corr52 seed52
  rw [Finset.sum_eq_single y]
  · simp [div_eq_mul_inv]
  · intro z _ hz
    rw [ite_eq_right hz]
    cases f x z <;> norm_num [sign52]
  · simp


theorem twirlRawGood52 {K : Box52} (hk : Valid52 K) (i j : Bool) :
    Good52 (raw52 K i j) := by
  intro f c d
  calc
    _ = c * raw52 K i j (fun _ _ => 1) + d * raw52 K i j f := by
      unfold raw52
      ring
    _ = _ := by rw [hk.2.1 i j, mul_one]

theorem twirlMaskGood52 {K : Box52} (hk : Valid52 K) (u v r s : Bool) :
    Good52 (mask52 K u v r s) := by
  intro f c d
  exact twirlRawGood52 hk (u ^^ r) (v ^^ s)
    (fun a b => f (a ^^ (u && s) ^^ (r && s)) (b ^^ (r && v))) c d

theorem twirlGood52 {K : Box52} (hk : Valid52 K) (u v : Bool) :
    Good52 (twirl52 K u v) := by
  intro f c d
  unfold twirl52
  rw [twirlMaskGood52 hk u v false false f c d, twirlMaskGood52 hk u v false true f c d,
      twirlMaskGood52 hk u v true false f c d, twirlMaskGood52 hk u v true true f c d]
  ring

-- The output parity changes by precisely the change in the target bit.
theorem twirlParity52 (u v r s a b : Bool) :
    ((a ^^ (u && s) ^^ (r && s)) ^^ (b ^^ (r && v))) =
      ((u && v) ^^ ((u ^^ r) && (v ^^ s)) ^^ (a ^^ b)) := by
  cases u <;> cases v <;> cases r <;> cases s <;> cases a <;> cases b <;> rfl

theorem twirlSignMul52 (x y : Bool) : sign52 (x ^^ y) = sign52 x * sign52 y := by
  cases x <;> cases y <;> norm_num [sign52]

theorem twirlMaskCorr52 {K : Box52} (hk : Valid52 K) (u v r s : Bool) :
    corr52 (mask52 K u v r s) = sign52 (u && v) * acc52 K (u ^^ r) (v ^^ s) := by
  have parity :
      (fun a b => sign52 ((a ^^ (u && s) ^^ (r && s)) ^^ (b ^^ (r && v)))) =
      (fun a b => sign52 (u && v) * sign52 ((u ^^ r) && (v ^^ s)) * sign52 (a ^^ b)) := by
    funext a b
    rw [twirlParity52, twirlSignMul52, twirlSignMul52 (u && v)]
  have h := twirlRawGood52 hk (u ^^ r) (v ^^ s) (fun a b => sign52 (a ^^ b))
    0 (sign52 (u && v) * sign52 ((u ^^ r) && (v ^^ s)))
  simp only [zero_add] at h
  unfold acc52 corr52 mask52
  rw [parity, h, mul_assoc]

theorem twirlCorr52 {K : Box52} (hk : Valid52 K) (u v : Bool) :
    corr52 (twirl52 K u v) = sign52 (u && v) * bias52 K := by
  change (corr52 (mask52 K u v false false) + corr52 (mask52 K u v false true) +
    corr52 (mask52 K u v true false) + corr52 (mask52 K u v true true)) / 4 = _
  rw [twirlMaskCorr52 hk, twirlMaskCorr52 hk, twirlMaskCorr52 hk, twirlMaskCorr52 hk]
  cases u <;> cases v <;> simp [bias52] <;> ring


theorem voteGood52 {K : Box52} (hg : ∀ u v, Good52 (twirl52 K u v))
    (a b c d e f : Bool) : Good52 (vote52 K a b c d e f) := by
  intro g x y
  let h := fun u v w z => g (maj52 a c e ^^ u ^^ w) (maj52 b d f ^^ v ^^ z)
  refine Eq.trans ?_ (hg (a ^^ e) (d ^^ f)
    (fun u v => twirl52 K (c ^^ e) (b ^^ f) (h u v)) x y)
  unfold vote52
  apply congrArg (twirl52 K (a ^^ e) (d ^^ f))
  funext u v
  exact hg (c ^^ e) (b ^^ f) (h u v) x y

theorem voteSignXor52 (i j : Bool) : sign52 (i ^^ j) = sign52 i * sign52 j := by
  cases i <;> cases j <;> norm_num [sign52]

theorem voteScale52 {P : Law52} (hp : Good52 P) (k : ℝ) :
    P (fun i j => k * sign52 (i ^^ j)) = k * corr52 P := by
  simpa only [zero_add, corr52] using hp (fun i j => sign52 (i ^^ j)) 0 k

-- Independent calls allow the two parity expectations to factor.
theorem votePairCorr52 {P Q : Law52} (hp : Good52 P) (hq : Good52 Q) (m n : Bool) :
    P (fun u v => Q (fun w z => sign52 ((m ^^ u ^^ w) ^^ (n ^^ v ^^ z)))) =
      (sign52 (m ^^ n) * corr52 Q) * corr52 P := by
  refine Eq.trans ?_ (voteScale52 hp (sign52 (m ^^ n) * corr52 Q))
  apply congrArg P
  funext u v
  rw [mul_right_comm, ← voteScale52 hq]
  apply congrArg Q
  funext w z
  simp only [voteSignXor52]
  ring

-- The local majorities account for the two diagonal terms of the product.
theorem voteParity52 (a b c d e f : Bool) :
    (((maj52 a c e ^^ maj52 b d f) ^^ ((c ^^ e) && (b ^^ f))) ^^
      ((a ^^ e) && (d ^^ f))) = maj52 (a ^^ b) (c ^^ d) (e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem voteCorr52 {K : Box52} (hg : ∀ u v, Good52 (twirl52 K u v))
    (ht : ∀ u v, corr52 (twirl52 K u v) = sign52 (u && v) * bias52 K)
    (a b c d e f : Bool) :
    corr52 (vote52 K a b c d e f) =
      (bias52 K)^2 * sign52 (maj52 (a ^^ b) (c ^^ d) (e ^^ f)) := by
  refine Eq.trans (votePairCorr52 (hg (a ^^ e) (d ^^ f)) (hg (c ^^ e) (b ^^ f))
    (maj52 a c e) (maj52 b d f)) ?_
  rw [ht, ht, ← voteParity52]
  simp only [voteSignXor52]
  ring


theorem stepGood52 {K : Box52} {P : Law52} (hp : Good52 P)
    (hg : ∀ a b c d e f, Good52 (vote52 K a b c d e f)) : Good52 (step52 K P) := by
  intro g x y
  unfold step52
  refine Eq.trans ?_ (hp (fun a b => P (fun c d => P (fun e f => vote52 K a b c d e f g))) x y)
  apply congrArg P
  funext a b
  refine Eq.trans ?_ (hp (fun c d => P (fun e f => vote52 K a b c d e f g)) x y)
  apply congrArg P
  funext c d
  refine Eq.trans ?_ (hp (fun e f => vote52 K a b c d e f g) x y)
  apply congrArg P
  funext e f
  exact hg a b c d e f g x y

theorem stepMajSign52 (x y z : Bool) :
    sign52 (maj52 x y z) =
      (sign52 x + sign52 y + sign52 z - sign52 x * sign52 y * sign52 z) / 2 := by
  cases x <;> cases y <;> cases z <;> norm_num [maj52, sign52]

-- Averaging the last sign and rotating the arguments makes this same
-- identity applicable to each of the three independent executions.
theorem stepMean52 {P : Law52} (hp : Good52 P) (A x y : ℝ) :
    P (fun e f => A * ((x + y + sign52 (e ^^ f) - x * y * sign52 (e ^^ f)) / 2)) =
      A * ((corr52 P + x + y - corr52 P * x * y) / 2) := by
  calc
    _ = P (fun e f => A * (x + y) / 2 + A * (1 - x * y) / 2 * sign52 (e ^^ f)) := by
      apply congrArg P
      funext e f
      ring
    _ = _ := by
      rw [hp (fun e f => sign52 (e ^^ f))]
      unfold corr52
      ring

theorem stepCorr52 {K : Box52} {P : Law52} (hp : Good52 P)
    (ht : ∀ a b c d e f, corr52 (vote52 K a b c d e f) =
      (bias52 K)^2 * sign52 (maj52 (a ^^ b) (c ^^ d) (e ^^ f))) :
    corr52 (step52 K P) = boost52 ((bias52 K)^2) (corr52 P) := by
  change P (fun a b => P (fun c d => P (fun e f => corr52 (vote52 K a b c d e f)))) = _
  simp only [ht, stepMajSign52, stepMean52 hp]
  unfold boost52
  ring


theorem successCorr52 {P : Law52} (hp : Good52 P) (v : Bool) :
    success52 P v = (1 + sign52 v * corr52 P) / 2 := by
  have h : (fun a b : Bool => if (a ^^ b) = v then (1 : ℝ) else 0) =
      (fun a b : Bool => 1 / 2 + (sign52 v / 2) * sign52 (a ^^ b)) := by
    funext a b
    cases a <;> cases b <;> cases v <;> norm_num [sign52]
  unfold success52 corr52
  rw [h, hp (fun a b => sign52 (a ^^ b)) (1 / 2) (sign52 v / 2)]
  ring

theorem accThreshold52 {K : Box52} (hk : Valid52 K) (i j : Bool) :
    Real.sqrt 6 / 3 < acc52 K i j ∧ acc52 K i j ≤ 1 := by
  have hn := hk.2.1 i j
  have hs := hk.2.2.2.2 i j
  have hp := hk.1 i j
  unfold success52 at hs
  unfold acc52 corr52
  cases hv : (i && j) <;> rw [hv] at hs <;>
    norm_num [raw52, sign52] at hn hs ⊢ <;> constructor <;>
    linarith only [hn, hs, hp false false, hp false true, hp true false, hp true true]

theorem threshold52 {K : Box52} (hk : Valid52 K) :
    2/3 < (bias52 K)^2 ∧ (bias52 K)^2 ≤ 1 := by
  have hb : Real.sqrt 6 / 3 < bias52 K ∧ bias52 K ≤ 1 := by
    unfold bias52
    constructor <;> linarith only [accThreshold52 hk false false, accThreshold52 hk false true,
      accThreshold52 hk true false, accThreshold52 hk true true]
  have h₀ : 0 ≤ Real.sqrt 6 / 3 := by positivity
  constructor
  · have hsq := pow_lt_pow_left₀ hb.1 h₀ (show (2 : ℕ) ≠ 0 by decide)
    linarith only [hsq, Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)]
  · simpa using pow_le_pow_left₀ (h₀.trans hb.1.le) hb.2 2


theorem grow52 {a : ℝ} (ha : 2 / 3 < a) (ha1 : a ≤ 1) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ 1 ∧ ∀ b : ℝ, 0 < b → ∃ t : ℕ, b₀ ≤ (boost52 a)^[t] b := by
  let d := (3 * a - 2) / 2
  have hd : 0 < d := by unfold d; linarith
  have hd1 : d ≤ 1 := by unfold d; linarith
  refine ⟨d, hd, hd1, ?_⟩
  intro b hb
  let q := 1 + d / 2
  have hq : 1 < q := by unfold q; linarith
  have hq0 : 0 < q := by linarith
  -- Below d the loss a*x² is at most x, leaving a uniform growth factor.
  have step (x : ℝ) (hx : 0 < x) (hxd : x < d) : q * x ≤ boost52 a x := by
    have hax : a * x ^ 2 ≤ d := calc
      a * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) ha1
      _ ≤ x := by rw [sq]; exact mul_le_of_le_one_left hx.le (hxd.le.trans hd1)
      _ ≤ d := hxd.le
    have hfactor : q ≤ a * (3 - x ^ 2) / 2 := by
      unfold q
      unfold d at *
      linarith
    exact (mul_le_mul_of_nonneg_right hfactor hx.le).trans_eq (by unfold boost52; ring)
  by_contra h
  have below (n : ℕ) : (boost52 a)^[n] b < d :=
    lt_of_not_ge fun hn => h ⟨n, hn⟩
  have lower (n : ℕ) : q ^ n * b ≤ (boost52 a)^[n] b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hx := lt_of_lt_of_le (mul_pos (pow_pos hq0 n) hb) ih
      exact (mul_le_mul_of_nonneg_left ih hq0.le).trans (step _ hx (below n))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d / b) hq
  exact ((div_lt_iff₀ hb).mp hn).not_ge ((lower n).trans (below n).le)


theorem biasSign52 (a b : ℝ) (z : Bool) :
    boost52 a (sign52 z * b) = sign52 z * boost52 a b := by
  cases z <;> norm_num [sign52, boost52]
  ring

-- At each fixed input pair the probability is evaluated under the actual
-- protocol. No independence assumption is made about the two half-bits.
theorem iterateCorr52 {X Y : Type} [Fintype Y] [DecidableEq Y]
    {K : Box52} (hk : Valid52 K) (f : X → Y → Bool) (x : X) (y : Y) (t : ℕ) :
    Good52 (protocol52 K f x y t) ∧
    corr52 (protocol52 K f x y t) =
      sign52 (f x y) * (boost52 ((bias52 K)^2))^[t] (1 / (Fintype.card Y : ℝ)) := by
  induction t with
  | zero =>
    rw [protocol52, Function.iterate_zero_apply]
    exact ⟨seedGood52 f x y, seedCorr52 f x y⟩
  | succ t ih =>
    have htg := twirlGood52 hk
    have htc := twirlCorr52 hk
    rw [protocol52, Function.iterate_succ_apply']
    refine ⟨stepGood52 ih.1 (voteGood52 htg), ?_⟩
    rw [stepCorr52 ih.1 (voteCorr52 htg htc), ih.2, biasSign52]

-- Theorem 1. A family can have arbitrary dependence on both input lengths.
-- [REPAIR] SAFE_GENERALIZATION Uniform local marginals are not needed.
-- A fresh independent use of the same non-signalling kernel is made for
-- each invocation, with the threshold required separately at every input.
-- [REPAIR] IMPLICIT_GUARD Use independent devices and shared randomness
-- as in the proof. Each calculation before the final message is local.
-- Bob sends only his output bit b. Our decoder is a XOR b.
-- One probability works for all lengths. Depth depends on the lengths,
-- never on the private inputs. Shared randomness is available as in Lemma 1.
def claim_1 : Prop :=
  ∀ (K : Box52), Valid52 K →
    ∀ f : (m n : ℕ) → (Fin m → Bool) → (Fin n → Bool) → Bool,
      ∃ p : ℝ, 1 / 2 < p ∧ p ≤ 1 ∧
        ∀ m n : ℕ,
          ∃ (P : (Fin m → Bool) → (Fin n → Bool) → Law52)
            (decode : (Fin m → Bool) → Bool → Bool → Bool),
            Plays52 K P ∧ ∀ (x : Fin m → Bool) (y : Fin n → Bool),
              p ≤ P x y (fun a b => if decode x a b = f m n x y then 1 else 0)

theorem prove_claim_1 : claim_1 := by
  intro K hk f
  obtain ⟨ha, ha1⟩ := threshold52 hk
  obtain ⟨δ, hδ, hδ1, grow⟩ := grow52 ha ha1
  refine ⟨(1 + δ) / 2, by linarith, by linarith, ?_⟩
  intro m n
  have hcard : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Fin n → Bool))
  obtain ⟨t, ht⟩ := grow (1 / (Fintype.card (Fin n → Bool) : ℝ)) (by positivity)
  refine ⟨(fun x y => protocol52 K (f m n) x y t), (fun _ a b => a ^^ b),
    allowedProtocol52 K (f m n) t, ?_⟩
  intro x y
  change (1 + δ) / 2 ≤ success52 (protocol52 K (f m n) x y t) (f m n x y)
  obtain ⟨hp, hc⟩ := iterateCorr52 hk (f m n) x y t
  rw [successCorr52 hp, hc, ← mul_assoc]
  have hs : sign52 (f m n x y) * sign52 (f m n x y) = 1 := by
    cases f m n x y <;> norm_num [sign52]
  rw [hs, one_mul]
  exact div_le_div_of_nonneg_right (add_le_add_right ht _) (by norm_num)

end Audit.A10673
