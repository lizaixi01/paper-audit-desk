import Mathlib
import Audit.A9630
import Audit.A9630s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9697

-- Both implications transform protocols using the given success bound.
open Audit.A9630 Audit.A9630s6

abbrev Pay (X Y : Type) := X → Y → Bool → ℝ
abbrev Law (X Y : Type) := X → Y → Bool → Bool → ℝ

variable {X Y : Type} {K : BoxLaw}

noncomputable def acc (W : Law X Y) : Pay X Y :=
  fun x y z => W x y false z + W x y true (!z)

theorem acc_eq (W : Law X Y) (f : X → Y → Bool) (x : X) (y : Y) :
    acc W x y (f x y) = Succ W f x y := by
  unfold acc Succ
  cases f x y <;> simp [add_comm]

noncomputable def stepVal (w : Bool → Bool → ℝ) (g : Bool → Bool → ℝ) : ℝ :=
  w false false * g false false + w false true * g false true +
  w true false * g true false + w true true * g true true

noncomputable def stepPay (R : BoxLaw) (u : X → Bool) (v : Y → Bool)
    (g : Pay (X × Bool) (Y × Bool)) : Pay X Y :=
  fun x y z => stepVal (R (u x) (v y)) (fun a b => g (x,a) (y,b) z)

noncomputable def av (g h : Pay X Y) : Pay X Y := fun x y z => (g x y z + h x y z) / 2

theorem acc_step (R : BoxLaw) (u : X → Bool) (v : Y → Bool)
    (P : Law (X × Bool) (Y × Bool)) :
    acc (fun x y a b => ∑ i, ∑ j, R (u x) (v y) i j * P (x,i) (y,j) a b) =
      stepPay R u v (acc P) := by
  funext x y z
  simp only [acc, Fintype.sum_bool, stepPay, stepVal]
  ring

theorem acc_local (a : X → Bool) (b : Y → Bool) :
    acc (fun x y i j => (if a x = i then (1 : ℝ) else 0) * (if b y = j then 1 else 0)) =
      fun x y z => if xor (a x) (b y) = z then 1 else 0 := by
  funext x y z
  simp only [acc]
  cases a x <;> cases b y <;> cases z <;> norm_num

theorem stoch_of_box (h : IsBox K) : Stochastic K := by
  intro u v
  refine ⟨(h.1 u v).1, ?_⟩
  have hn := (h.1 u v).2
  simp only [Fintype.sum_bool] at hn
  linarith

def Possible (R : BoxLaw) (g : Pay X Y) : Prop :=
  ∃ W : Law X Y, ResourceProtocol R W ∧ acc W = g

theorem possible_av {g h : Pay X Y} (hg : Possible K g) (hh : Possible K h) :
    Possible K (av g h) := by
  obtain ⟨U, hu, rfl⟩ := hg
  obtain ⟨V, hv, rfl⟩ := hh
  let P := fun b : Bool => if b then U else V
  refine ⟨_, ResourceProtocol.mixStep Finset.univ (fun _ : Bool => 1/2)
    (by intros; norm_num) (by norm_num [Fintype.sum_bool]) P ?_, ?_⟩
  · intro b _
    cases b
    · exact hv
    · exact hu
  · funext x y z
    simp [P, acc, av]
    ring

theorem possible_local (a : X → Bool) (b : Y → Bool) :
    Possible K (fun x y z => if xor (a x) (b y) = z then 1 else 0) :=
  ⟨_, ResourceProtocol.localStep a b, acc_local a b⟩

-- Guess Bob's message publicly. On a wrong guess Bob masks the answer with a fair bit.
noncomputable def biasPay (g : Pay X Y) : Pay X Y := fun x y z => g x y z / 2 + 1/4

theorem guess_bit (d : X → Bool → Bool) (m : Y → Bool) :
    Possible K (biasPay (fun x y z => if d x (m y) = z then 1 else 0)) := by
  have hg := fun (b c : Bool) => possible_local (K := K) (fun x => d x b)
    (fun y => if m y = b then false else c)
  have h := possible_av (possible_av (hg false false) (hg false true))
    (possible_av (hg true false) (hg true true))
  refine Eq.mp (congrArg (Possible K) ?_) h
  funext x y z
  simp only [av, biasPay]
  cases m y <;> cases d x false <;> cases d x true <;> cases z <;> norm_num

theorem bias_step (hk : Stochastic K) (u : X → Bool) (v : Y → Bool)
    {g : Pay (X × Bool) (Y × Bool)} (hg : Possible K (biasPay g)) :
    Possible K (biasPay (stepPay K u v g)) := by
  obtain ⟨W, hw, he⟩ := hg
  refine ⟨_, ResourceProtocol.boxStep u v W hw, ?_⟩
  rw [acc_step, he]
  funext x y z
  simp only [biasPay, stepPay, stepVal]
  linarith only [(hk (u x) (v y)).2]

theorem run_possible {m n : ℕ} (hk : Stochastic K) (P : Protocol m n) (s : List Bool)
    (t : ℕ) (i : X → Bits m) (j : Y → Bits n) (a : X → List Bool) (b : Y → List Bool) :
    Possible K (biasPay (fun x y z => runBoxes K P (i x) (j y) z s t (a x) (b y))) := by
  induction t generalizing X Y with
  | zero =>
    simp only [runBoxes]
    exact guess_bit (fun x => P.decode (i x) s (a x)) (fun y => P.sendBit (j y) s (b y))
  | succ t ih =>
    simp only [runBoxes]
    exact bias_step hk (fun x => P.aliceQuery (i x) s (a x)) (fun y => P.bobQuery (j y) s (b y))
      (ih (X := X × Bool) (Y := Y × Bool) (fun p => i p.1) (fun p => j p.1)
        (fun p => p.2 :: a p.1) (fun p => p.2 :: b p.1))

theorem coins_possible (g : List Bool → Pay X Y) (h : ∀ s, Possible K (biasPay (g s)))
    (c : ℕ) (s : List Bool) :
    Possible K (biasPay (fun x y z => publicCoins (fun r => g r x y z) c s)) := by
  induction c generalizing s with
  | zero => exact h s
  | succ c ih =>
    have ha := possible_av (ih (false :: s)) (ih (true :: s))
    refine Eq.mp (congrArg (Possible K) ?_) ha
    funext x y z
    simp only [biasPay, av, publicCoins]
    ring

theorem to_resource (h : Audit.A9630s6.claim_1) : Audit.A9630.claim_6 := by
  intro p hp _ R hR
  have hk := stoch_of_box hR.1
  have lo (u v : Bool) : p ≤ wins R u v := by
    have e := hR.2 u v
    rw [← acc_eq] at e
    exact e
  have hs : (3 + Real.sqrt 6) / 6 < score R := by
    unfold score
    linarith only [hp, lo false false, lo false true, lo true false, lo true true]
  obtain ⟨t, ht, _, hP⟩ := h R hk ⟨Real.sqrt 6, Real.sqrt_nonneg _, Real.mul_self_sqrt (by norm_num), hs⟩
  refine ⟨t / 2 + 1 / 4, by linarith, ?_⟩
  intro m n f
  obtain ⟨c, r, P, hgood⟩ := hP m n f
  obtain ⟨W, hW, hw⟩ := coins_possible
    (fun s x y z => runBoxes R P x y z s r [] [])
    (fun s => run_possible hk P s r id id (fun _ => []) (fun _ => [])) c []
  refine ⟨W, hW, ?_⟩
  intro x y
  rw [← acc_eq, hw]
  unfold biasPay
  exact add_le_add_left (div_le_div_of_nonneg_right (hgood x y) (by norm_num : (0:ℝ) ≤ 2)) _

-- Local response functions read their own outputs in reverse chronological order.
structure Plan (X Y : Type) where
  left : X → List Bool → Bool
  right : Y → List Bool → Bool

noncomputable def live (R : BoxLaw) (P : Plan X Y) (x : X) (y : Y) (z : Bool) :
    ℕ → List Bool → List Bool → ℝ
  | 0, a, b => if xor (P.left x a) (P.right y b) = z then 1 else 0
  | t+1, a, b => stepVal (R (P.left x a) (P.right y b))
      (fun i j => live R P x y z t (i :: a) (j :: b))

def insertQuery (q : X → Bool) (p : X × Bool → List Bool → Bool)
    (x : X) (l : List Bool) : Bool :=
  if l.isEmpty then q x else p (x, l.getLast?.getD false) l.dropLast

theorem insert_seen (q : X → Bool) (p : X × Bool → List Bool → Bool)
    (x : X) (l : List Bool) (a : Bool) :
    insertQuery q p x (l ++ [a]) = p (x,a) l := by
  simp [insertQuery]

def putFirst (u : X → Bool) (v : Y → Bool) (P : Plan (X × Bool) (Y × Bool)) :
    Plan X Y := ⟨insertQuery u P.left, insertQuery v P.right⟩

theorem afterFirst (u : X → Bool) (v : Y → Bool) (P : Plan (X × Bool) (Y × Bool))
    (x : X) (y : Y) (z a b : Bool) (t : ℕ) (l r : List Bool) :
    live K (putFirst u v P) x y z t (l ++ [a]) (r ++ [b]) =
      live K P (x,a) (y,b) z t l r := by
  induction t generalizing l r with
  | zero => simp only [live, putFirst, insert_seen]
  | succ t ih =>
    rw [live, live]
    simp only [putFirst, insert_seen]
    congr 1
    funext i j
    exact ih (i :: l) (j :: r)

theorem startFirst (u : X → Bool) (v : Y → Bool) (P : Plan (X × Bool) (Y × Bool))
    (x : X) (y : Y) (z : Bool) (t : ℕ) :
    live K (putFirst u v P) x y z (t+1) [] [] =
      stepVal (K (u x) (v y)) (fun a b => live K P (x,a) (y,b) z t [] []) := by
  rw [live]
  apply congrArg (stepVal (K (u x) (v y)))
  funext i j
  exact afterFirst u v P x y z i j t [] []

def liftPlan {U V : Type} (u : X → U) (v : Y → V) (P : Plan U V) : Plan X Y :=
  ⟨fun x => P.left (u x), fun y => P.right (v y)⟩

theorem lift_live {U V : Type} (u : X → U) (v : Y → V) (P : Plan U V)
    (x : X) (y : Y) (z : Bool) (t : ℕ) (l r : List Bool) :
    live K (liftPlan u v P) x y z t l r = live K P (u x) (v y) z t l r := by
  induction t generalizing l r with
  | zero => rfl
  | succ t ih => simp only [live, ih]; rfl

theorem local_live (hk : Stochastic K) (a : X → Bool) (b : Y → Bool)
    (x : X) (y : Y) (z : Bool) (t : ℕ) (l r : List Bool) :
    live K ⟨fun x _ => a x, fun y _ => b y⟩ x y z t l r =
      if xor (a x) (b y) = z then 1 else 0 := by
  induction t generalizing l r with
  | zero => rfl
  | succ t ih =>
    rw [live]
    simp only [ih, stepVal]
    split <;> simp [ (hk (a x) (b y)).2 ]

theorem const_coins (w : ℝ) (c : ℕ) (s : List Bool) :
    publicCoins (fun _ => w) c s = w := by
  induction c generalizing s with
  | zero => rfl
  | succ c ih => rw [publicCoins, ih, ih]; ring

theorem append_coins (p q : List Bool → ℝ) (b : Bool)
    (h : ∀ s, p (s ++ [b]) = q s) (c : ℕ) (s : List Bool) :
    publicCoins p c (s ++ [b]) = publicCoins q c s := by
  induction c generalizing s with
  | zero => exact h s
  | succ c ih =>
    rw [publicCoins, publicCoins, ← ih (false :: s), ← ih (true :: s)]
    rfl

theorem coins_step (w : Bool → Bool → ℝ) (g : Bool → Bool → List Bool → ℝ)
    (c : ℕ) (s : List Bool) :
    publicCoins (fun l => stepVal w (fun a b => g a b l)) c s =
      stepVal w (fun a b => publicCoins (g a b) c s) := by
  induction c generalizing s with
  | zero => rfl
  | succ c ih =>
    rw [publicCoins, ih, ih]
    simp only [stepVal, publicCoins]
    ring

-- Budgets may be increased before combining any finite pair of protocols.
def Reach (R : BoxLaw) (g : Pay X Y) : Prop :=
  ∃ c d : ℕ, ∀ i ≥ c, ∀ j ≥ d, ∃ P : List Bool → Plan X Y,
    ∀ x y z, publicCoins (fun s => live R (P s) x y z j [] []) i [] = g x y z

theorem reach_local (hk : Stochastic K) (a : X → Bool) (b : Y → Bool) :
    Reach K (fun x y z => if xor (a x) (b y) = z then 1 else 0) := by
  refine ⟨0, 0, fun i _ j _ => ⟨fun _ => ⟨fun x _ => a x, fun y _ => b y⟩, ?_⟩⟩
  intro x y z
  simp only [local_live hk, const_coins]

theorem reach_lift {U V : Type} (u : X → U) (v : Y → V) {g : Pay U V}
    (hg : Reach K g) : Reach K (fun x y => g (u x) (v y)) := by
  obtain ⟨c,d,h⟩ := hg
  refine ⟨c,d,?_⟩
  intro i hi j hj
  obtain ⟨P,hP⟩ := h i hi j hj
  refine ⟨fun s => liftPlan u v (P s), ?_⟩
  intro x y z
  simp only [lift_live, hP]

theorem reach_step (u : X → Bool) (v : Y → Bool) {g : Pay (X × Bool) (Y × Bool)}
    (hg : Reach K g) : Reach K (stepPay K u v g) := by
  obtain ⟨c,d,h⟩ := hg
  refine ⟨c,d+1,?_⟩
  intro i hi j hj
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨P,hP⟩ := h i hi j (by omega)
    refine ⟨fun s => putFirst u v (P s), ?_⟩
    intro x y z
    simp only [startFirst, stepPay]
    rw [coins_step (K (u x) (v y)) (fun a b s => live K (P s) (x,a) (y,b) z j [] [])]
    simp only [hP]

theorem reach_av {g h : Pay X Y} (hg : Reach K g) (hh : Reach K h) :
    Reach K (av g h) := by
  obtain ⟨c,d,hg⟩ := hg
  obtain ⟨e,f,hh⟩ := hh
  refine ⟨max c e + 1, max d f, ?_⟩
  intro i hi j hj
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨P,hP⟩ := hg i (by omega) j (by omega)
    obtain ⟨Q,hQ⟩ := hh i (by omega) j (by omega)
    let T := fun l : List Bool => if l.getLast? = some true then Q l.dropLast else P l.dropLast
    refine ⟨T, ?_⟩
    intro x y z
    let L := fun s => live K (T s) x y z j [] []
    have a := append_coins L (fun s => live K (P s) x y z j [] []) false
      (by intro s; simp [L, T]) i []
    have b := append_coins L (fun s => live K (Q s) x y z j [] []) true
      (by intro s; simp [L, T]) i []
    change publicCoins L (i+1) [] = _
    rw [publicCoins, show false :: ([] : List Bool) = [] ++ [false] from rfl,
      show true :: ([] : List Bool) = [] ++ [true] from rfl, a, b, hP, hQ]
    rfl

-- Shared masks translate the two questions. The local answer corrections
-- cancel the three extra terms in the translated Boolean product.
def leftMask (j s u : Bool) := xor (u && j) s
def rightMask (i j s v : Bool) := xor (xor (i && v) (i && j)) s

noncomputable def relabel (R : BoxLaw) (i j s : Bool) : BoxLaw :=
  fun u v a b => R (xor u i) (xor v j) (xor a (leftMask j s u)) (xor b (rightMask i j s v))

noncomputable def avgBox (R S : BoxLaw) : BoxLaw :=
  fun u v a b => (R u v a b + S u v a b) / 2

noncomputable def paired (R : BoxLaw) (i j : Bool) : BoxLaw :=
  avgBox (relabel R i j false) (relabel R i j true)

noncomputable def twirl (R : BoxLaw) : BoxLaw :=
  avgBox (avgBox (paired R false false) (paired R false true))
    (avgBox (paired R true false) (paired R true true))

theorem step_flip (w : Bool → Bool → ℝ) (a b : Bool) (g : Bool → Bool → ℝ) :
    stepVal (fun i j => w (xor i a) (xor j b)) g =
      stepVal w (fun i j => g (xor i a) (xor j b)) := by
  cases a <;> cases b <;> simp [stepVal] <;> ring

theorem reach_relabel (u : X → Bool) (v : Y → Bool) {g : Pay (X × Bool) (Y × Bool)}
    (hg : Reach K g) (i j s : Bool) : Reach K (stepPay (relabel K i j s) u v g) := by
  have h := reach_lift (fun p : X × Bool => (p.1, xor p.2 (leftMask j s (u p.1))))
    (fun p : Y × Bool => (p.1, xor p.2 (rightMask i j s (v p.1)))) hg
  have h' := reach_step (fun x => xor (u x) i) (fun y => xor (v y) j) h
  refine Eq.mp (congrArg (Reach K) ?_) h'
  funext x y z
  exact (step_flip (K (xor (u x) i) (xor (v y) j)) (leftMask j s (u x))
    (rightMask i j s (v y)) (fun a b => g (x,a) (y,b) z)).symm

theorem reach_avgBox {R S : BoxLaw} {u : X → Bool} {v : Y → Bool}
    {g : Pay (X × Bool) (Y × Bool)}
    (h : Reach K (stepPay R u v g)) (k : Reach K (stepPay S u v g)) :
    Reach K (stepPay (avgBox R S) u v g) := by
  refine Eq.mp (congrArg (Reach K) ?_) (reach_av h k)
  funext x y z
  simp only [stepPay, stepVal, avgBox, av]
  ring

theorem reach_twirl (u : X → Bool) (v : Y → Bool) {g : Pay (X × Bool) (Y × Bool)}
    (hg : Reach K g) : Reach K (stepPay (twirl K) u v g) := by
  have h (i j : Bool) : Reach K (stepPay (paired K i j) u v g) :=
    reach_avgBox (reach_relabel u v hg i j false) (reach_relabel u v hg i j true)
  exact reach_avgBox (reach_avgBox (h false false) (h false true))
    (reach_avgBox (h true false) (h true true))

theorem score_bounds (hk : Stochastic K) : 0 ≤ score K ∧ score K ≤ 1 := by
  have h (u v : Bool) : 0 ≤ wins K u v ∧ wins K u v ≤ 1 := by
    have hn := (hk u v).1
    unfold wins
    refine ⟨add_nonneg (hn _ _) (hn _ _), ?_⟩
    cases u && v <;> simp only [Bool.not_true, Bool.not_false] <;>
      linarith only [(hk u v).2, hn false false, hn true true, hn false true, hn true false]
  unfold score
  constructor <;> linarith only [h false false, h false true, h true false, h true true]

theorem twirl_entry (hk : Stochastic K) (u v a b : Bool) :
    twirl K u v a b = if xor a b = (u && v) then score K / 2 else (1 - score K) / 2 := by
  have h0 := (hk false false).2
  have h1 := (hk false true).2
  have h2 := (hk true false).2
  have h3 := (hk true true).2
  cases u <;> cases v <;> cases a <;> cases b <;>
    norm_num [twirl, paired, avgBox, relabel, leftMask, rightMask, score, wins] <;>
    linarith only [h0,h1,h2,h3]

theorem twirl_box (hk : Stochastic K) : NLBApprox (twirl K) (score K) := by
  have hb := score_bounds hk
  have row (u v a : Bool) : ∑ b, twirl K u v a b = 1/2 := by
    simp only [Fintype.sum_bool, twirl_entry hk]
    cases a <;> cases u && v <;> norm_num <;> ring
  have col (u v b : Bool) : ∑ a, twirl K u v a b = 1/2 := by
    simp only [Fintype.sum_bool, twirl_entry hk]
    cases b <;> cases u && v <;> norm_num <;> ring
  refine ⟨⟨?_, fun u v v' a => (row u v a).trans (row u v' a).symm,
    fun u u' v b => (col u v b).trans (col u' v b).symm⟩, ?_⟩
  · intro u v
    constructor
    · intro a b
      rw [twirl_entry hk]
      split <;> linarith
    · simp only [row, Fintype.sum_bool]
      norm_num
  · intro u v
    rw [← acc_eq]
    simp only [acc, twirl_entry hk]
    cases u && v <;> norm_num

-- Repeated fair splits approximate every real interpolation parameter.
theorem dense_splits (S : Set ℝ) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, (x + y) / 2 ∈ S)
    (n : ℕ) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    ∃ t ∈ S, |w - t| ≤ (1 / 2 : ℝ) ^ n := by
  induction n generalizing w with
  | zero =>
    refine ⟨0,h0,?_⟩
    rw [sub_zero, abs_of_nonneg hw, pow_zero]
    exact hw'
  | succ n ih =>
    rw [pow_succ]
    by_cases h : w ≤ 1/2
    · obtain ⟨t,ht,he⟩ := ih (2*w) (by linarith) (by linarith)
      refine ⟨_,ha 0 h0 t ht,?_⟩
      rw [abs_le] at he ⊢
      constructor <;> linarith
    · obtain ⟨t,ht,he⟩ := ih (2*w-1) (by linarith) (by linarith)
      refine ⟨_,ha 1 h1 t ht,?_⟩
      rw [abs_le] at he ⊢
      constructor <;> linarith

theorem split_interval (S : Set ℝ) (hc : IsClosed S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, (x + y) / 2 ∈ S)
    (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) : w ∈ S := by
  apply closure_minimal (Set.Subset.refl S) hc
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨t,ht,he'⟩ := dense_splits S h0 h1 ha n w hw hw'
  exact ⟨t,ht, by rw [Real.dist_eq]; exact he'.trans_lt hn⟩

def attainable (R : BoxLaw) (X Y : Type) : Set (Pay X Y) := {g | Reach R g}

theorem midpoint_limit {g h : Pay X Y} (hg : g ∈ closure (attainable K X Y))
    (hh : h ∈ closure (attainable K X Y)) : av g h ∈ closure (attainable K X Y) := by
  have first (f : Pay X Y) (hf : f ∈ attainable K X Y) :
      av f h ∈ closure (attainable K X Y) := by
    have m : Set.MapsTo (av f) (attainable K X Y) (attainable K X Y) :=
      fun _ hw => reach_av hf hw
    exact m.closure (by unfold av; fun_prop) hh
  have m : Set.MapsTo (fun f => av f h) (attainable K X Y) (closure (attainable K X Y)) :=
    fun f hf => first f hf
  have hh' := m.closure (by unfold av; fun_prop) hg
  rwa [closure_closure] at hh'

theorem convex_limit (R : BoxLaw) (X Y : Type) :
    Convex ℝ (closure (attainable R X Y)) := by
  intro g hg h hh a b ha hb hab
  let L := fun t : ℝ => t • g + (1 - t) • h
  let S := L ⁻¹' closure (attainable R X Y)
  have hc : IsClosed S := isClosed_closure.preimage (show Continuous L by unfold L; fun_prop)
  have h0 : 0 ∈ S := by simpa [S,L] using hh
  have h1 : 1 ∈ S := by simpa [S,L] using hg
  have hm (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) : (x + y) / 2 ∈ S := by
    have eq : L ((x+y)/2) = av (L x) (L y) := by
      funext i j z
      simp only [L, av, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change L _ ∈ closure _
    rw [eq]
    exact midpoint_limit (g := L x) (h := L y) hx hy
  have hmem := split_interval S hc h0 h1 hm a ha (by linarith)
  rw [show b = 1 - a by linarith]
  exact hmem

theorem acc_mix {Ω : Type} (s : Finset Ω) (μ : Ω → ℝ) (P : Ω → Law X Y) :
    acc (fun x y a b => ∑ i ∈ s, μ i * P i x y a b) =
      ∑ i ∈ s, μ i • acc (P i) := by
  funext x y z
  simp only [acc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]

theorem step_continuous (R : BoxLaw) (u : X → Bool) (v : Y → Bool) :
    Continuous (stepPay R u v) := by
  unfold stepPay stepVal
  fun_prop

-- The closed set of limiting payoffs absorbs every finite real mixture.
-- A strict gap lets us return to an actual finite plan on all inputs at once.
theorem simulate (hk : Stochastic K) {W : Law X Y}
    (hw : ResourceProtocol (twirl K) W) :
    acc W ∈ closure (attainable K X Y) := by
  induction hw with
  | localStep a b =>
    rw [acc_local]
    exact subset_closure (reach_local hk a b)
  | @mixStep U V Ω s μ hμ0 hμ1 P _ ih =>
    rw [acc_mix]
    exact (convex_limit K U V).sum_mem (fun i _ => hμ0 i) hμ1 ih
  | @boxStep U V u v P _ ih =>
    rw [acc_step]
    have m : Set.MapsTo (stepPay (twirl K) u v)
        (attainable K (U × Bool) (V × Bool)) (attainable K U V) :=
      fun _ hg => reach_twirl u v hg
    exact m.closure (step_continuous _ u v) ih

theorem finite_plan [Finite X] [Finite Y] (f : X → Y → Bool)
    (p : ℝ) {g : Pay X Y} (hg : g ∈ closure (attainable K X Y))
    (hgood : ∀ x y, p < g x y (f x y)) :
    ∃ w : Pay X Y, Reach K w ∧ ∀ x y, p < w x y (f x y) := by
  let O := ⋂ x, ⋂ y, {w : Pay X Y | p < w x y (f x y)}
  have ho : IsOpen O := by
    apply isOpen_iInter_of_finite
    intro x
    apply isOpen_iInter_of_finite
    intro y
    exact isOpen_lt continuous_const (show Continuous (fun w : Pay X Y => w x y (f x y)) by fun_prop)
  have hm : g ∈ O := Set.mem_iInter.mpr (fun x => Set.mem_iInter.mpr (hgood x))
  obtain ⟨w,hw,hr⟩ := mem_closure_iff.mp hg O ho hm
  exact ⟨w,hr,fun x y => Set.mem_iInter.mp (Set.mem_iInter.mp hw x) y⟩

-- Bob sends his share once, after all box queries. Alice takes their parity.
def sendShare {m n : ℕ} (P : List Bool → Plan (Bits m) (Bits n)) : Protocol m n where
  aliceQuery x s l := (P s).left x l
  bobQuery y s r := (P s).right y r
  sendBit y s r := (P s).right y r
  decode x s l b := xor ((P s).left x l) b

theorem share_value {m n : ℕ} (P : List Bool → Plan (Bits m) (Bits n))
    (x : Bits m) (y : Bits n) (z : Bool) (s : List Bool) (d : ℕ) (l r : List Bool) :
    runBoxes K (sendShare P) x y z s d l r = live K (P s) x y z d l r := by
  induction d generalizing l r with
  | zero => rfl
  | succ d ih =>
    simp only [runBoxes, live, ih, stepVal]
    rfl

theorem to_bit (h : Audit.A9630.claim_6) : Audit.A9630s6.claim_1 := by
  intro K hk hs
  obtain ⟨r,hr,hr6,hs⟩ := hs
  have he : Real.sqrt 6 = r := (Real.sqrt_eq_iff_mul_self_eq (by norm_num) hr).mpr hr6.symm
  rw [← he] at hs
  obtain ⟨t,ht,hw⟩ := h (score K) hs (score_bounds hk).2 (twirl K) (twirl_box hk)
  let p : ℝ := min ((t + 1/2) / 2) 1
  have hp : 1/2 < p := lt_min (by linarith) (by norm_num)
  have hpt : p < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨p,hp,min_le_right _ _,?_⟩
  intro m n f
  obtain ⟨W,hW,hsucc⟩ := hw m n f
  obtain ⟨w,⟨c,d,k⟩,hw'⟩ := finite_plan f p (simulate hk hW) (by
    intro x y
    rw [acc_eq]
    exact hpt.trans_le (hsucc x y))
  obtain ⟨P,hP⟩ := k c le_rfl d le_rfl
  refine ⟨c,d,sendShare P,?_⟩
  intro x y
  simp only [share_value, hP]
  exact (hw' x y).le

theorem solution : Audit.A9630.claim_6 ↔ Audit.A9630s6.claim_1 :=
  ⟨to_bit, to_resource⟩

end Sub.S9697
