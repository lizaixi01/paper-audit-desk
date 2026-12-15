import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4197

def cycShift {n : ℕ} [NeZero n] {p : ℕ} (x : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => x ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def pairWeight {n : ℕ} [NeZero n] {p : ℕ} (x : Fin n → ZMod p) : ℕ :=
  (Finset.univ.filter fun i => (x i, cycShift x i) ≠ (0, 0)).card

def cycConv {n : ℕ} [NeZero n] {p : ℕ} (q g : Fin n → ZMod p) : Fin n → ZMod p :=
  fun i => ∑ j : Fin n, q j * g ⟨(i.val + n - j.val) % n, Nat.mod_lt _ (NeZero.pos n)⟩

def cycPow {n : ℕ} [NeZero n] {p : ℕ} (g : Fin n → ZMod p) : ℕ → Fin n → ZMod p
  | 0 => fun i => if i.val = 0 then 1 else 0
  | k + 1 => cycConv (cycPow g k) g

def vecXSub {n : ℕ} {p : ℕ} (a : ZMod p) : Fin n → ZMod p :=
  fun i => if i.val = 0 then -a else if i.val = 1 then 1 else 0

def vecXAdd {n : ℕ} {p : ℕ} : Fin n → ZMod p :=
  fun i => if i.val = 0 then 1 else if i.val = 1 then 1 else 0

def vecXSqAddOne {n : ℕ} {p : ℕ} : Fin n → ZMod p :=
  fun i => if i.val = 0 then 1 else if i.val = 2 then 1 else 0

def genLp {n : ℕ} [NeZero n] {p : ℕ} (r1 r2 r3 : ℕ) (ω : ZMod p) : Fin n → ZMod p :=
  cycConv (cycConv (cycPow (vecXSub 1) r1) (cycPow vecXAdd r2)) (cycPow (vecXSub ω) r3)

def gen3p {n : ℕ} [NeZero n] {p : ℕ} (r1 r2 r3 : ℕ) (ω : ZMod p) : Fin n → ZMod p :=
  cycConv (cycConv (cycPow (vecXSub 1) r1) (cycPow (vecXSub ω) r2)) (cycPow (vecXSub (ω ^ 2)) r3)

def genA {n : ℕ} [NeZero n] {p : ℕ} (t1 t2 r1 r2 : ℕ) (ω : ZMod p) : Fin n → ZMod p :=
  cycConv (cycPow (vecXSub (ω ^ t1)) r1) (cycPow (vecXSub (ω ^ t2)) r2)

def gen421 {p : ℕ} [NeZero (3 * p)] (ω : ZMod p) : Fin (3 * p) → ZMod p :=
  gen3p (n := 3 * p) 4 2 1 ω

def genC2 {n : ℕ} [NeZero n] {p : ℕ} : Fin n → ZMod p :=
  cycConv (cycConv (cycPow (vecXSub 1) 3) (cycPow vecXAdd 2)) (cycPow vecXSqAddOne 1)

def codeOf {n : ℕ} [NeZero n] {p : ℕ} (g : Fin n → ZMod p) : Set (Fin n → ZMod p) :=
  {c | ∃ q : Fin n → ZMod p, c = cycConv q g}

def code421 {p : ℕ} [NeZero (3 * p)] (ω : ZMod p) : Set (Fin (3 * p) → ZMod p) :=
  codeOf (gen421 ω)

def pairMinEq {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  (∀ c ∈ C, c ≠ 0 → d ≤ pairWeight c) ∧ ∃ c ∈ C, c ≠ 0 ∧ pairWeight c = d

def oldMdsTarget {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  pairMinEq C d

def oldAmdsTarget {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  pairMinEq C d

def codeEquiv {n : ℕ} {p : ℕ} (C C' : Set (Fin n → ZMod p)) : Prop :=
  ∃ (σ : Fin n → Fin n) (a : Fin n → ZMod p), Function.Bijective σ ∧ (∀ i, a i ≠ 0) ∧
    C' = {y | ∃ x ∈ C, ∀ i, y i = a i * x (σ i)}

def snapshot_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    oldMdsTarget (code421 ω) 9

def snapshot_2 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l),
    (∀ (hn : NeZero p), oldMdsTarget (codeOf (genLp (n := p) 4 0 0 ω)) 6) ∧
    (∀ (hn : NeZero (l * p)), oldMdsTarget (codeOf (genLp (n := l * p) 3 0 1 ω)) 6) ∧
    (∀ (hn : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
      oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 2 1 1 ω)) 6) ∧
    (∀ (hn : NeZero (l * p)), oldMdsTarget (codeOf (genLp (n := l * p) 2 0 2 ω)) 6)

def snapshot_3 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l)
    (hn : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
    oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 2 1 1 ω)) 6 ∧
    oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 1 2 1 ω)) 6 ∧
    oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 1 1 2 ω)) 6

def snapshot_4 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l)
    (hn1 : NeZero (l * p))
    (hn2 : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
    oldMdsTarget (codeOf (genLp (n := l * p) 1 0 3 ω)) 6 ∧
    oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 0 3 1 ω)) 6 ∧
    oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 0 1 3 ω)) 6

def snapshot_5 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l)
    (hn1 : NeZero (l * p))
    (hn2 : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
    oldMdsTarget (codeOf (genLp (n := l * p) 2 0 2 ω)) 6 ∧
    oldMdsTarget (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 0 2 2 ω)) 6

def snapshot_6 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 0 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω (p - 1)) (t1 t2 m1 m2 r1 r2 : ℕ)
    (ht : t2 ≤ t1) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hord1 : IsPrimitiveRoot (ω ^ t1) m1) (hord2 : IsPrimitiveRoot (ω ^ t2) m2)
    (hlcm : Nat.lcm m1 m2 = l) (hgcd : Nat.gcd (t1 - t2) l = 1)
    (hrsum : 3 ≤ r1 + r2 ∧ r1 + r2 ≤ 4)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hn : NeZero (l * p)),
    pairMinEq (codeOf (genA (n := l * p) t1 t2 r1 r2 ω)) (r1 + r2 + 2)

def snapshot_7 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (r1 r2 r3 : ℕ)
    (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    (hn : NeZero (3 * p)) (σ : Equiv.Perm (Fin 3)),
    codeEquiv (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω))
      (codeOf (gen3p (n := 3 * p) (![r1, r2, r3] (σ 0)) (![r1, r2, r3] (σ 1)) (![r1, r2, r3] (σ 2)) ω))

def snapshot_8 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (r1 r2 r3 : ℕ)
    (hord : r3 ≤ r2 ∧ r2 ≤ r1)
    (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    (hn : NeZero (3 * p)),
    ((r1 ≤ 5 ∧ 0 ≤ r2 - r3 ∧ r2 - r3 ≤ 1 ∧ r1 = r2 + r3) ∨
     (r1 < 5 ∧ 0 ≤ r2 - r3 ∧ r2 - r3 ≤ 1 ∧ r1 = r2 + r3 + 1)) →
    pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) (r1 + r2 + r3 + 2)

def snapshot_9 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    (∀ (r2 : ℕ), 2 ≤ r2 → r2 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 0 r2 0 ω)) 4) ∧
    pairMinEq (codeOf (gen3p (n := 3 * p) 2 1 0 ω)) 5 ∧
    (∀ (r1 r2 : ℕ), 4 ≤ r1 + r2 → r1 ≠ 0 → r2 ≠ 0 → r1 + 1 ≤ p → r2 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 0 ω)) 6) ∧
    (∀ (r2 r3 : ℕ), 2 ≤ r2 + r3 → r2 + r3 ≤ 4 → r2 + 1 ≤ p → r3 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 2 r2 r3 ω)) 6)

def snapshot_10 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)) (r1 : ℕ),
    3 ≤ r1 → r1 + 1 ≤ p →
    pairMinEq (codeOf (gen3p (n := 3 * p) r1 1 1 ω)) 7

def snapshot_11 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)) (r2 r3 : ℕ),
    3 ≤ r2 + r3 → r2 + r3 ≤ 6 → r2 + 1 ≤ p → r3 + 1 ≤ p →
    pairMinEq (codeOf (gen3p (n := 3 * p) 3 r2 r3 ω)) 8

def snapshot_12 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)) (r1 r2 : ℕ),
    4 ≤ r1 → r1 + 1 ≤ p → 2 ≤ r2 → r2 + 1 ≤ p →
    pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 1 ω)) 9

def snapshot_13 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    (∀ (r1 : ℕ), 4 ≤ r1 → r1 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) r1 2 2 ω)) 10) ∧
    (∀ (r2 r3 : ℕ), 4 ≤ r2 + r3 → r2 + r3 ≤ 8 → r2 + 1 ≤ p → r3 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 4 r2 r3 ω)) 10)

def snapshot_14 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (r1 r2 r3 : ℕ)
    (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    (hdeg : r1 + r2 + r3 ≤ 10) (hn : NeZero (3 * p)),
    ¬ oldMdsTarget (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) 11 ∧
    ¬ oldAmdsTarget (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) 11

def snapshot_15 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : Odd l) (hl3 : 3 ≤ l)
    (ω : ZMod p) (hω : IsPrimitiveRoot ω l) (hn : NeZero (l * p)),
    oldAmdsTarget (codeOf (genLp (n := l * p) 2 1 1 ω)) 7

def snapshot_16 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (hn : NeZero (4 * p)),
    oldAmdsTarget (codeOf (genC2 (n := 4 * p) (p := p))) 8

open Polynomial Finset
open scoped Fin.NatCast
variable {p n m : ℕ} [NeZero n] [Fact p.Prime]

-- Claim16


lemma cycConv_cycPow_zero {n : ℕ} [NeZero n] {p : ℕ} (g : Fin n → ZMod p) :
    cycConv (cycPow g 0) g = g := by
  funext i
  have hpow : cycPow g 0 = fun j : Fin n => if j.val = 0 then (1 : ZMod p) else 0 := rfl
  rw [hpow]
  unfold cycConv
  have hidx :
      (⟨(i.val + n - (⟨0, NeZero.pos n⟩ : Fin n).val) % n,
        Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i := by
    apply Fin.ext
    show (i.val + n - 0) % n = i.val
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rw [Finset.sum_eq_single ⟨0, NeZero.pos n⟩]
  · rw [hidx]
    simp
  · intro j _ hj
    have hj0 : j.val ≠ 0 := by
      intro hv
      exact hj (Fin.ext hv)
    simp [hj0]
  · intro h
    simp at h

lemma genC2_mem_codeOf {n : ℕ} [NeZero n] {p : ℕ} :
    genC2 (n := n) (p := p) ∈ codeOf (genC2 (n := n) (p := p)) := by
  refine ⟨cycPow (genC2 (n := n) (p := p)) 0, ?_⟩
  exact (cycConv_cycPow_zero _).symm

lemma supportCard_le_pairWeight {n : ℕ} [NeZero n] {p : ℕ}
    (x : Fin n → ZMod p) :
    (Finset.univ.filter fun i => x i ≠ 0).card ≤ pairWeight x := by
  unfold pairWeight
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hpair
  exact hi (congrArg Prod.fst hpair)

lemma cycShift_apply_finRotate {n : ℕ} [NeZero n] {p : ℕ}
    (x : Fin n → ZMod p) (i : Fin n) :
    cycShift x i = x (finRotate n i) := by
  unfold cycShift
  rw [finRotate_apply]
  apply congrArg x
  apply Fin.ext
  change (i.val + 1) % n = (i.val + 1 % n) % n
  rw [Nat.add_mod i.val 1 n, Nat.mod_eq_of_lt i.isLt]

lemma pairWeight_le_two_mul_supportCard {n : ℕ} [NeZero n] {p : ℕ}
    (x : Fin n → ZMod p) :
    pairWeight x ≤ 2 * (Finset.univ.filter fun i => x i ≠ 0).card := by
  set S := Finset.univ.filter (fun i => x i ≠ 0) with hS
  set T := Finset.univ.filter (fun i => x (finRotate n i) ≠ 0) with hT
  have hTcard : T.card = S.card := by
    have himage : T = S.image (finRotate n).symm := by
      ext i
      simp only [hT, hS, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hi
        exact ⟨finRotate n i, hi, by simp⟩
      · rintro ⟨j, hj, rfl⟩
        simpa using hj
    rw [himage, Finset.card_image_of_injOn]
    intro a _ b _ hab
    exact (finRotate n).symm.injective hab
  have hsubset :
      Finset.univ.filter (fun i => (x i, cycShift x i) ≠ (0, 0)) ⊆ S ∪ T := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [hS, hT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxi : x i = 0
    · right
      intro hrot
      apply hi
      rw [cycShift_apply_finRotate]
      rw [hxi,hrot]
    · left
      exact hxi
  calc
    pairWeight x =
        (Finset.univ.filter fun i => (x i, cycShift x i) ≠ (0, 0)).card := rfl
    _ ≤ (S ∪ T).card := Finset.card_le_card hsubset
    _ ≤ S.card + T.card := Finset.card_union_le _ _
    _ = 2 * S.card := by rw [hTcard]; ring

noncomputable def upperWitness (p : ℕ) : Fin (4 * p) → ZMod p :=
  fun i =>
    if i.val = 0 then -1
    else if i.val = 2 then -1
    else if i.val = 2 * p then 1
    else if i.val = 2 * p + 2 then 1
    else 0

lemma upperWitness_ne_zero {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    upperWitness p ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp [upperWitness] at h0

lemma upperWitness_supportCard_le_four {p : ℕ} (hp3 : 3 ≤ p) :
    (Finset.univ.filter fun i => upperWitness p i ≠ 0).card ≤ 4 := by
  have hsub :
      Finset.univ.filter (fun i => upperWitness p i ≠ 0) ⊆
        ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨2 * p, by omega⟩,
          ⟨2 * p + 2, by omega⟩} : Finset (Fin (4 * p))) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]; simp
    by_cases h2 : i.val = 2
    · have hi2 : i = ⟨2, by omega⟩ := Fin.ext h2
      rw [hi2]; simp
    by_cases h2p : i.val = 2 * p
    · have hi2p : i = ⟨2 * p, by omega⟩ := Fin.ext h2p
      rw [hi2p]; simp
    by_cases h2p2 : i.val = 2 * p + 2
    · have hi2p2 : i = ⟨2 * p + 2, by omega⟩ := Fin.ext h2p2
      rw [hi2p2]; simp
    · exfalso
      apply hi
      simp [upperWitness, h0, h2, h2p, h2p2]
  calc
    (Finset.univ.filter fun i => upperWitness p i ≠ 0).card
        ≤ ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨2 * p, by omega⟩,
            ⟨2 * p + 2, by omega⟩} : Finset (Fin (4 * p))).card :=
        Finset.card_le_card hsub
    _ ≤ 4 := by
        have ins {a : Fin (4*p)} {s : Finset (Fin (4*p))} {m : ℕ} (h : s.card ≤ m) :
            (insert a s).card ≤ m+1 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ h)
        apply ins; apply ins; apply ins
        simp

lemma upperWitness_pairWeight_le_eight {p : ℕ} [NeZero (4 * p)] (hp3 : 3 ≤ p) :
    pairWeight (upperWitness p) ≤ 8 := by
  have h1 := pairWeight_le_two_mul_supportCard (upperWitness p)
  have h2 := upperWitness_supportCard_le_four hp3
  omega

theorem claim16_dvd {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    ((X-1)^3 * (X+1)^2 * (X^2+1) : (ZMod p)[X]) ∣
    (X^(2*p)-1)*(X^2+1) := by
  have e : (X^(2*p)-1 : (ZMod p)[X]) = (X-1)^p * (X+1)^p := by
    rw [← mul_pow,show ((X-1)*(X+1) : (ZMod p)[X]) = X^2 - 1 by ring,
      sub_pow_char, one_pow, pow_mul]
  rw [e]
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ hp) (pow_dvd_pow _ (by omega))) (dvd_refl _)

noncomputable def poly16 (p : ℕ) : (ZMod p)[X] := (X^(2*p)-1)*(X^2+1)

theorem coeff16 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (i : Fin (4*p)) :
    (poly16 p).coeff i.val = upperWitness p i := by
  have eq : poly16 p = X^(2*p+2) + X^(2*p) - X^2 - 1 := by
    unfold poly16
    rw [pow_add]
    ring
  rw [eq]
  simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_one,upperWitness]
  split_ifs <;> first | omega | ring

theorem upper16 {p : ℕ} [Fact p.Prime] [NeZero (4*p)] (hp : 3 ≤ p) :
    let f := poly16 p
    let c := fun i : Fin (4*p) => f.coeff i.val
    ((X-1)^3*(X+1)^2*(X^2+1)) ∣ f ∧ f.natDegree < 4*p ∧ c ≠ 0 ∧ pairWeight c ≤ 8 := by
  have e : (fun i : Fin (4*p) => (poly16 p).coeff i.val) = upperWitness p := funext (coeff16 hp)
  dsimp only
  rw [e]
  refine ⟨claim16_dvd hp,?_,upperWitness_ne_zero hp,upperWitness_pairWeight_le_eight hp⟩
  apply lt_of_le_of_lt _ (show 2*p+2 < 4*p by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  unfold poly16
  rw [show ((X^(2*p)-1)*(X^2+1) : (ZMod p)[X]) = X^(2*p+2)+X^(2*p)-X^2-1 by rw [pow_add]; ring]
  simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_one]
  split_ifs <;> first | omega | ring

-- Bridge


noncomputable def Bridge.foldN (n : ℕ) [NeZero n] : (ZMod p)[X] →+ (Fin n → (ZMod p)) where
  toFun f i := f.sum fun j a => if i = (j : Fin n) then a else 0
  map_zero' := by ext i; simp
  map_add' f g := by
    ext i
    exact Polynomial.sum_add_index f g (fun j a => if i = (j : Fin n) then a else 0) (by simp) (by intros; split <;> simp)

open Bridge in
lemma Bridge.mono (k : ℕ) (a : (ZMod p)) (i : Fin n) :
    foldN n (monomial k a) i = if i = (k : Fin n) then a else 0 := by
  exact sum_monomial_index a (fun j b => if i = (j : Fin n) then b else 0) (by simp)

open Bridge in
lemma Bridge.conv (x y : Fin n → (ZMod p)) (i : Fin n) :
    cycConv x y i = ∑ j, x j * y (i-j) := by
  unfold cycConv
  apply sum_congr rfl
  intro j _
  congr 2
  apply Fin.ext
  change (i.val+n-j.val)%n = (n-j.val+i.val)%n
  rw [show i.val+n-j.val = n-j.val+i.val by omega]

open Bridge in
theorem Bridge.mul (f g : (ZMod p)[X]) : foldN n (f*g) = cycConv (foldN n f) (foldN n g) := by
  induction f using Polynomial.induction_on' with
  | add f h ih ik =>
    rw [add_mul,map_add,ih,ik,map_add]
    ext i
    simp only [Pi.add_apply,conv,add_mul,sum_add_distrib]
  | monomial s a =>
    induction g using Polynomial.induction_on' with
    | add g h ih ik =>
      rw [mul_add,map_add,ih,ik,map_add]
      ext i
      simp only [Pi.add_apply,conv,mul_add,sum_add_distrib]
    | monomial t b =>
      ext i
      rw [monomial_mul_monomial,mono,conv,sum_eq_single (s : Fin n)]
      · simp only [mono, Nat.cast_add, sub_eq_iff_eq_add, add_comm (t : Fin n), if_true]
        split <;> simp
      · intro j _ hj
        rw [mono,if_neg hj,zero_mul]
      · simp

open Bridge in
lemma Bridge.small {f : (ZMod p)[X]} (h : f.natDegree < n) (i : Fin n) :
    foldN n f i = f.coeff i.val := by
  change f.sum (fun j a => if i = (j : Fin n) then a else 0) = _
  have hs : f.support ⊆ range n := by
    intro j hj
    exact mem_range.mpr (lt_of_le_of_lt (le_natDegree_of_ne_zero (mem_support_iff.mp hj)) h)
  rw [Polynomial.sum_eq_of_subset _ (by simp) hs, sum_eq_single i.val]
  · simp
  · intro j hj hne
    have hji : i ≠ (j : Fin n) := by
      intro he
      have := congrArg Fin.val he
      rw [Fin.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)] at this
      exact hne this.symm
    simp [hji]
  · simp

open Bridge in
noncomputable def Bridge.reprN (x : Fin n → (ZMod p)) : (ZMod p)[X] := ∑ i, monomial i.val (x i)

open Bridge in
lemma Bridge.sectionN (x : Fin n → (ZMod p)) : foldN n (reprN x) = x := by
  unfold reprN
  rw [map_sum]
  ext i
  simp [mono]

open Bridge in
lemma Bridge.injSmall {f g : (ZMod p)[X]} (hf : f.natDegree < n) (hg : g.natDegree < n)
    (he : foldN n f = foldN n g) : f = g := by
  ext i
  by_cases h : i < n
  · exact (small hf ⟨i,h⟩).symm.trans ((congrFun he ⟨i,h⟩).trans (small hg ⟨i,h⟩))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < i)]

open Bridge in
lemma Bridge.oneN : foldN n (1 : (ZMod p)[X]) = fun i => if i.val = 0 then 1 else 0 := by
  ext i
  rw [small (by simpa using NeZero.pos n : (1 : (ZMod p)[X]).natDegree < n), coeff_one]

open Bridge in
lemma Bridge.powN (f : (ZMod p)[X]) (k : ℕ) : foldN n (f^k) = cycPow (foldN n f) k := by
  induction k with
  | zero => rw [pow_zero,oneN]; rfl
  | succ k ih => rw [pow_succ,mul,ih]; rfl

open Bridge in
lemma Bridge.vanish : foldN n ((X : (ZMod p)[X])^n-1) = 0 := by
  rw [map_sub,sub_eq_zero,←monomial_one_right_eq_X_pow,←monomial_zero_one]
  ext i
  rw [mono,mono]
  simp

open Bridge in
lemma Bridge.reduce (f : (ZMod p)[X]) : foldN n (f %ₘ (X^n-1)) = foldN n f := by
  have e := congrArg (foldN n) (modByMonic_add_div f (X^n-1))
  rw [map_add,mul,vanish] at e
  have hz (v : Fin n → (ZMod p)) : cycConv 0 v = 0 := by ext i; simp [conv]
  rwa [hz,add_zero] at e

open Bridge in
theorem Bridge.mem_iff {g f : (ZMod p)[X]} (hg : g ∣ X^n-1) (hf : f.natDegree < n) :
    foldN n f ∈ codeOf (foldN n g) ↔ g ∣ f := by
  constructor
  · rintro ⟨q,hq⟩
    let z := reprN q * g
    have hd : ((X:(ZMod p)[X])^n-1).natDegree = n := by
      simpa using (natDegree_X_pow_sub_C (n:=n) (1:(ZMod p)))
    have hn : ((X:(ZMod p)[X])^n-1) ≠ 1 := by
      intro e
      rw [e,natDegree_one] at hd
      exact NeZero.ne n hd.symm
    have hlt := natDegree_modByMonic_lt z (monic_X_pow_sub_one (NeZero.ne n)) hn
    rw [hd] at hlt
    have eq : f = z %ₘ (X^n-1) := by
      apply injSmall hf hlt
      rw [reduce,show z = reprN q * g from rfl,mul,sectionN,hq]
    rw [eq]
    have hh := dvd_add (hg.trans (dvd_modByMonic_sub z _)) (show g ∣ z from dvd_mul_left g _)
    rwa [sub_add_cancel] at hh
  · rintro ⟨q,rfl⟩
    exact ⟨foldN n q,by rw [mul_comm,mul]⟩

-- Claim7


lemma Perm3.comm (x y : (Fin n → (ZMod p))) : cycConv x y = cycConv y x := by
  simpa only [Bridge.mul,Bridge.sectionN] using
    congrArg (Bridge.foldN n) (mul_comm (Bridge.reprN x) (Bridge.reprN y))

open Perm3 in
lemma Perm3.assoc (x y z : (Fin n → (ZMod p))) : cycConv (cycConv x y) z = cycConv x (cycConv y z) := by
  simpa only [Bridge.mul,Bridge.sectionN] using
    congrArg (Bridge.foldN n) (mul_assoc (Bridge.reprN x) (Bridge.reprN y) (Bridge.reprN z))

open Perm3 in
noncomputable def Perm3.delta (j : Fin n) (b : (ZMod p)) : (Fin n → (ZMod p)) := fun i => if i=j then b else 0

open Perm3 in
lemma Perm3.applyDelta (x : (Fin n → (ZMod p))) (j i : Fin n) (b : (ZMod p)) :
    (cycConv (delta j b) x) i = b * x (i-j) := by
  rw [Bridge.conv,sum_eq_single j]
  · simp [delta]
  · intro k _ h
    simp [delta,h]
  · simp

open Perm3 in
noncomputable def Perm3.factor (a : (ZMod p)) : (Fin n → (ZMod p)) := vecXSub a

open Perm3 in
lemma Perm3.factor_val (hn : 1 < n) (a : (ZMod p)) (i : Fin n) :
    factor a i = if i=0 then -a else if i=1 then 1 else 0 := by
  have e0 : i=0 ↔ i.val=0 := Fin.ext_iff
  have e1 : i=1 ↔ i.val=1 := by
    rw [Fin.ext_iff]
    change (i.val = 1%n) ↔ _
    rw [Nat.mod_eq_of_lt hn]
  unfold factor vecXSub
  simp only [e0,e1]

open Perm3 in
noncomputable def Perm3.twist (w : (ZMod p)) (x : (Fin n → (ZMod p))) : (Fin n → (ZMod p)) := fun i => w^i.val * x i

open Perm3 in
noncomputable def Perm3.rev (x : (Fin n → (ZMod p))) : (Fin n → (ZMod p)) := fun i => x (-i)

open Perm3 in
lemma Perm3.twist_mul (w : (ZMod p)) (hw : w^n=1) (x y : (Fin n → (ZMod p))) :
    twist w (cycConv x y) = cycConv (twist w x) (twist w y) := by
  have periodic (a b : Fin n) : w^(a+b).val = w^a.val * w^b.val := by
    rw [← pow_add]
    change w^((a.val+b.val)%n) = _
    calc
      _ = w^((a.val+b.val)%n + n*((a.val+b.val)/n)) := by
        rw [pow_add,pow_mul,hw,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  funext i
  unfold twist
  rw [Bridge.conv,Bridge.conv,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have h := periodic j (i-j)
  rw [add_sub_cancel] at h
  rw [h]
  ring

open Perm3 in
lemma Perm3.rev_mul (x y : (Fin n → (ZMod p))) : rev (cycConv x y) = cycConv (rev x) (rev y) := by
  funext i
  unfold rev
  rw [Bridge.conv,Bridge.conv]
  apply Fintype.sum_equiv (Equiv.neg (Fin n))
  intro j
  simp [sub_eq_add_neg,add_comm]

open Perm3 in
lemma Perm3.twist_factor (hn : 1 < n) (w a b : (ZMod p)) (h : w*b=a) :
    twist w (factor (n:=n) a) ∈ codeOf (factor b) := by
  refine ⟨delta 0 w,?_⟩
  funext i
  unfold twist
  rw [applyDelta,sub_zero,factor_val hn,factor_val hn]
  have e : (1:Fin n).val = 1 := Nat.mod_eq_of_lt hn
  split_ifs with h0 h1
  · subst i; simp [←h]
  · subst i; rw [e,pow_one]
  · simp

open Perm3 in
lemma Perm3.rev_factor (hn : 1 < n) (a b : (ZMod p)) (h : a*b=1) :
    rev (factor (n:=n) a) ∈ codeOf (factor b) := by
  refine ⟨delta (-1) (-a),?_⟩
  funext i
  unfold rev
  rw [applyDelta,sub_neg_eq_add,factor_val hn,factor_val hn]
  have e : (-i = 1) ↔ i+1=0 := by rw [neg_eq_iff_add_eq_zero]
  have nz : (1:Fin n) ≠ 0 := by
    intro z
    have v := congrArg Fin.val z
    change 1%n = 0 at v
    rw [Nat.mod_eq_of_lt hn] at v
    omega
  by_cases hi : i=0
  · subst i; simp [nz]
  · simp [hi,e]
    split <;> simp [h]

open Perm3 in
lemma Perm3.combine {x y u v : (Fin n → (ZMod p))} (h : x ∈ codeOf u) (k : y ∈ codeOf v) :
    cycConv x y ∈ codeOf (cycConv u v) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  refine ⟨cycConv a b,?_⟩
  rw [assoc,assoc,←assoc u b v, comm u b,assoc]

open Perm3 in
lemma Perm3.multPow {T : (Fin n → (ZMod p)) → (Fin n → (ZMod p))} (hm : ∀ x y, T (cycConv x y) = cycConv (T x) (T y))
    (hu : T (delta 0 1) = delta 0 1) {x y : (Fin n → (ZMod p))} (hx : T x ∈ codeOf y) (r : ℕ) :
    T (cycPow x r) ∈ codeOf (cycPow y r) := by
  induction r with
  | zero =>
    have z (a : (Fin n → (ZMod p))) : cycPow a 0 = delta 0 1 := by
      funext i
      have h : i = 0 ↔ i.val = 0 := Fin.ext_iff
      change (if i.val = 0 then (1 : (ZMod p)) else 0) = (if i = 0 then 1 else 0)
      simp only [h]
    rw [z,z,hu]
    refine ⟨delta 0 1,?_⟩
    funext i
    rw [applyDelta,one_mul,sub_zero]
  | succ r ih =>
    rw [cycPow,cycPow,hm]
    exact combine ih hx

open Perm3 in
lemma Perm3.carries {T : (Fin n → (ZMod p)) → (Fin n → (ZMod p))} (hm : ∀ x y, T (cycConv x y) = cycConv (T x) (T y))
    {g h : (Fin n → (ZMod p))} (hg : T g ∈ codeOf h) {x : (Fin n → (ZMod p))} (hx : x ∈ codeOf g) :
    T x ∈ codeOf h := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨u,hu⟩ := hg
  exact ⟨cycConv (T q) u,by rw [hm,hu,assoc]⟩

open Perm3 in
noncomputable def Perm3.Strong (A B : Set (Fin n → (ZMod p))) : Prop :=
  ∃ T : (Fin n → (ZMod p)) → (Fin n → (ZMod p)), T '' A = B ∧ (∀ x, pairWeight (T x) = pairWeight x) ∧
    ∃ (σ : Fin n → Fin n) (a : (Fin n → (ZMod p))), Function.Bijective σ ∧ (∀ i, a i ≠ 0) ∧
      ∀ x i, T x i = a i * x (σ i)

open Perm3 in
lemma Perm3.Strong.toCode {A B : Set (Fin n → (ZMod p))} (h : Strong A B) : codeEquiv A B := by
  obtain ⟨T,rfl,_,σ,a,hσ,ha,ht⟩ := h
  refine ⟨σ,a,hσ,ha,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,ht x⟩
  · rintro ⟨x,hx,he⟩
    exact ⟨x,hx,funext fun i => (ht x i).trans (he i).symm⟩

open Perm3 in
lemma Perm3.Strong.refl (A : Set (Fin n → (ZMod p))) : Strong A A := by
  refine ⟨id,Set.image_id _,fun _ => rfl,id,fun _ => 1,Function.bijective_id,fun _ => one_ne_zero,?_⟩
  intro x i
  simp

open Perm3 in
lemma Perm3.Strong.trans {A B D : Set (Fin n → (ZMod p))} (h : Strong A B) (k : Strong B D) : Strong A D := by
  obtain ⟨T,ht,wt,σ,a,hσ,ha,et⟩ := h
  obtain ⟨U,hu,wu,τ,b,hτ,hb,eu⟩ := k
  refine ⟨U ∘ T,by rw [←hu,←ht,Set.image_image]; rfl,fun x => (wu _).trans (wt x),
    σ ∘ τ,fun i => b i * a (τ i),hσ.comp hτ,fun i => mul_ne_zero (hb i) (ha _),?_⟩
  intro x i
  simp only [Function.comp_apply,eu,et,mul_assoc]

open Perm3 in
lemma Perm3.twist_wt {w : (ZMod p)} (hw : w ≠ 0) (x : (Fin n → (ZMod p))) :
    pairWeight (twist w x) = pairWeight x := by
  unfold pairWeight
  have e (i : Fin n) : twist w x i = 0 ↔ x i = 0 := by
    simp [twist,hw]
  simp only [cycShift, Ne, Prod.mk.injEq, e]

open Perm3 in
lemma Perm3.rev_wt (x : (Fin n → (ZMod p))) : pairWeight (rev x) = pairWeight x := by
  let ρ : Fin n → Fin n := fun i => -(i+1)
  have hi : Function.Involutive ρ := by
    intro i
    simp [ρ,neg_add_rev,add_assoc,add_comm]
  have swap (i : Fin n) :
      (rev x i, cycShift (rev x) i) ≠ (0,0) ↔
      (x (ρ i), cycShift x (ρ i)) ≠ (0,0) := by
    have h : ρ i + 1 = -i := by unfold ρ; rw [neg_add,add_assoc,neg_add_cancel,add_zero]
    simp only [cycShift_apply_finRotate,finRotate_apply,h,rev,Ne,Prod.mk.injEq]
    exact not_congr and_comm
  unfold pairWeight
  apply card_bij (fun i _ => ρ i)
  · intro i h
    exact mem_filter.mpr ⟨mem_univ _,(swap i).mp (mem_filter.mp h).2⟩
  · exact fun _ _ _ _ eq => hi.injective eq
  · intro i h
    refine ⟨ρ i,mem_filter.mpr ⟨mem_univ _,(swap _).mpr ?_⟩,hi i⟩
    rw [hi i]
    exact (mem_filter.mp h).2

open Perm3 in
noncomputable def Perm3.family (n : ℕ) [NeZero n] (w : (ZMod p)) (a b c : ℕ) : Set (Fin n → (ZMod p)) :=
  codeOf (gen3p a b c w)

open Perm3 in
lemma Perm3.turn {w : (ZMod p)} (hn : 1 < n) (hw : w^3 = 1) (hwn : w^n=1) (a b c : ℕ)
    {x : (Fin n → (ZMod p))} (hx : x ∈ family n w a b c) : twist w x ∈ family n w b c a := by
  have hm := twist_mul (n:=n) w hwn
  have hu : twist w (delta (n:=n) 0 1) = delta 0 1 := by
    funext i
    by_cases he : i=0
    · subst i; simp [twist,delta]
    · simp [twist,delta,he]
  have ha := multPow hm hu (twist_factor hn w 1 (w^2) (by rw [←pow_succ']; exact hw)) a
  have hb := multPow hm hu (twist_factor hn w w 1 (mul_one _)) b
  have hc := multPow hm hu (twist_factor hn w (w^2) w (pow_two _).symm) c
  refine carries hm ?_ hx
  unfold gen3p
  rw [hm,hm]
  have h := combine (combine ha hb) hc
  rw [assoc,comm (cycPow (factor (n:=n) (w^2)) a)] at h
  exact h

open Perm3 in
lemma Perm3.mirror {w : (ZMod p)} (hn : 1 < n) (hw : w^3=1) (a b c : ℕ)
    {x : (Fin n → (ZMod p))} (hx : x ∈ family n w a b c) : rev x ∈ family n w a c b := by
  have hm := rev_mul (n:=n) (p:=p)
  have hu : rev (delta (n:=n) 0 (1:(ZMod p))) = delta 0 1 := by
    funext i
    simp [rev,delta]
  have ha := multPow hm hu (rev_factor hn (1:(ZMod p)) 1 (mul_one _)) a
  have hb := multPow hm hu (rev_factor hn w (w^2) (by rw [←pow_succ']; exact hw)) b
  have hc := multPow hm hu (rev_factor hn (w^2) w (by rw [←pow_succ]; exact hw)) c
  refine carries hm ?_ hx
  unfold gen3p
  rw [hm,hm]
  have h := combine (combine ha hb) hc
  rw [assoc (cycPow (factor (n:=n) (1:(ZMod p))) a),comm (cycPow (factor (n:=n) (w^2)) b),←assoc] at h
  exact h

open Perm3 in
theorem Perm3.cyclic {w : (ZMod p)} (hn : 1 < n) (hw : w^3 = 1) (hwn : w^n=1)
    (a b c : ℕ) : Strong (family n w a b c) (family n w b c a) := by
  have h0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  refine ⟨twist w,?_,twist_wt h0,id,fun i => w^i.val,Function.bijective_id,
    fun _ => pow_ne_zero _ h0,fun _ _ => rfl⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact turn hn hw hwn a b c hy
  · intro hx
    have h := turn hn hw hwn c a b (turn hn hw hwn b c a hx)
    refine ⟨_,h,?_⟩
    funext i
    have pow3 : (w^i.val)^3 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hw,one_pow]
    unfold twist
    rw [←mul_assoc,←mul_assoc,←pow_two,←pow_succ,pow3,one_mul]

open Perm3 in
theorem Perm3.reflect {w : (ZMod p)} (hn : 1 < n) (hw : w^3=1)
    (a b c : ℕ) : Strong (family n w a b c) (family n w a c b) := by
  refine ⟨rev,?_,rev_wt,fun i => -i,fun _ => 1,(Equiv.neg (Fin n)).bijective,
    fun _ => one_ne_zero,fun x i => (one_mul _).symm⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact mirror hn hw a b c hy
  · intro hx
    refine ⟨_,mirror hn hw a c b hx,?_⟩
    funext i
    simp [rev]

open Perm3 in
lemma Perm3.cases3 (σ : Equiv.Perm (Fin 3)) :
    (σ 0=0 ∧ σ 1=1 ∧ σ 2=2) ∨ (σ 0=1 ∧ σ 1=2 ∧ σ 2=0) ∨
    (σ 0=2 ∧ σ 1=0 ∧ σ 2=1) ∨ (σ 0=0 ∧ σ 1=2 ∧ σ 2=1) ∨
    (σ 0=1 ∧ σ 1=0 ∧ σ 2=2) ∨ (σ 0=2 ∧ σ 1=1 ∧ σ 2=0) := by
  have enum3 : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1) ∨
      (i=0 ∧ j=2 ∧ k=1) ∨ (i=1 ∧ j=0 ∧ k=2) ∨ (i=2 ∧ j=1 ∧ k=0) := by decide
  exact enum3 _ _ _ (σ.injective.ne (by decide : (0:Fin 3)≠1))
    (σ.injective.ne (by decide : (1:Fin 3)≠2)) (σ.injective.ne (by decide : (0:Fin 3)≠2))

open Perm3 in
theorem Perm3.allPermutations (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) (a b c : ℕ)
    [NeZero (3*p)] (σ : Equiv.Perm (Fin 3)) :
    Strong (family (3*p) w a b c)
      (family (3*p) w (![a,b,c] (σ 0)) (![a,b,c] (σ 1)) (![a,b,c] (σ 2))) := by
  have hp : p.Prime := Fact.out
  have hn : 1 < 3*p := by have := hp.two_le; omega
  have e := hw.pow_eq_one
  have h : w^(3*p)=1 := by rw [pow_mul,e,one_pow]
  have r := cyclic hn e h a b c
  have rr := r.trans (cyclic hn e h b c a)
  rcases cases3 σ with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩ <;> rw [i,j,k]
  · exact Strong.refl (family (3*p) w a b c)
  · exact r
  · exact rr
  · exact reflect hn e a b c
  · exact r.trans (reflect hn e b c a)
  · exact rr.trans (reflect hn e c a b)

theorem prove_snapshot_7 : snapshot_7 := by
  intro p inst hp ho w hw a b c ha hb hc hn σ
  exact (Perm3.allPermutations w hw a b c σ).toCode

-- General


noncomputable def C421.gen (w : (ZMod p)) : (ZMod p)[X] :=
  (X - C 1)^4 * (X - C w)^2 * (X - C (w^2))

open C421 in
noncomputable def C421.word (w : (ZMod p)) (t : ℕ) : (ZMod p)[X] :=
  monomial 0 ((t : (ZMod p)) - 1) + monomial 1 (3*w) + monomial 2 (3*w^2)
  - monomial 3 ((t : (ZMod p)) - 1) - monomial t (3*w) - monomial (t+1) (3*w^2)

open C421 in
noncomputable def C421.polyPairWeight (n : ℕ) (f : (ZMod p)[X]) : ℕ :=
  ((Finset.range n).filter fun i => (f.coeff i, f.coeff ((i+1)%n)) ≠ (0,0)).card

open C421 in
lemma C421.lowCoeffs {a : (ZMod p)} {f : (ZMod p)[X]} {m : ℕ}
    (h : ∀ i < m, eval a (hasseDeriv i f) = 0) : (X - C a)^m ∣ f := by
  have hd : X^m ∣ taylor a f := X_pow_dvd_iff.mpr (by
    intro i hi
    rw [taylor_coeff, h i hi])
  obtain ⟨q,hq⟩ := hd
  refine ⟨taylor (-a) q, ?_⟩
  apply taylor_injective a
  rw [taylor_mul,taylor_pow,taylor_X_sub_C,taylor_taylor,add_neg_cancel,taylor_zero,hq]

open C421 in
lemma C421.calcH (w a : (ZMod p)) (t i : ℕ) :
    eval a (hasseDeriv i (word w t)) =
    (↑(Nat.choose 0 i) * ((t : (ZMod p)) - 1)) * a^(0-i) +
    (↑(Nat.choose 1 i) * (3*w)) * a^(1-i) +
    (↑(Nat.choose 2 i) * (3*w^2)) * a^(2-i) -
    (↑(Nat.choose 3 i) * ((t : (ZMod p)) - 1)) * a^(3-i) -
    (↑(t.choose i) * (3*w)) * a^(t-i) -
    (↑((t+1).choose i) * (3*w^2)) * a^(t+1-i) := by
  simp only [word, map_add, map_sub, hasseDeriv_monomial, eval_add, eval_sub, eval_monomial]
  ring

open C421 in
lemma C421.choose2 (n : ℕ) (hn : 2 ≤ n) :
    2 * (n.choose 2 : (ZMod p)) = (n:(ZMod p)) * ((n:(ZMod p))-1) := by
  have h := congrArg (fun m : ℕ => (m : (ZMod p))) (Nat.descFactorial_eq_factorial_mul_choose n 2)
  norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (show 1 ≤ n by omega)] at h
  linear_combination -h

open C421 in
lemma C421.choose3 (n : ℕ) (hn : 3 ≤ n) :
    6 * (n.choose 3 : (ZMod p)) = (n:(ZMod p)) * ((n:(ZMod p))-1) * ((n:(ZMod p))-2) := by
  have h := congrArg (fun m : ℕ => (m : (ZMod p))) (Nat.descFactorial_eq_factorial_mul_choose n 3)
  norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 2 ≤ n by omega)] at h
  linear_combination -h

open C421 in
lemma C421.zeroH (w a : (ZMod p)) (t k : ℕ) (ht : t = 3*k+1) (ha : a^3 = 1) :
    eval a (hasseDeriv 0 (word w t)) = 0 := by
  have hat : a^t = a := by rw [ht,pow_succ,pow_mul,ha,one_pow,one_mul]
  rw [calcH]
  simp only [Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero,pow_zero,ha,pow_succ a t,hat]
  ring

open C421 in
lemma C421.firstH (w a : (ZMod p)) (t k : ℕ) (ht : t = 3*k+1) (ha : a^3 = 1)
    (h : a^2 + w + w^2*a = 0) :
    eval a (hasseDeriv 1 (word w t)) = 0 := by
  have ht1 : a^(t-1) = 1 := by rw [ht,Nat.add_sub_cancel,pow_mul,ha,one_pow]
  have ht2 : a^t = a := by rw [ht,pow_succ,pow_mul,ha,one_pow,one_mul]
  rw [calcH]
  simp only [Nat.choose_one_right, Nat.add_sub_cancel, ht1, ht2, Nat.cast_add, Nat.cast_one]
  norm_num
  linear_combination -3*((t:(ZMod p))-1)*h

open C421 in
lemma C421.mainDvd (w : (ZMod p)) (t k : ℕ) (ht : t = 3*k+1) (ht4 : 4 ≤ t)
    (hw : IsPrimitiveRoot w 3) (hr : w^2+w+1=0) (he : (t:(ZMod p)) = -2*w)
    (h2 : (2:(ZMod p)) ≠ 0) (h6 : (6:(ZMod p)) ≠ 0) : gen w ∣ word w t := by
  have hc := hw.pow_eq_one
  have hw1 := hw.ne_one (by decide)
  have hsq : w^2 ≠ 1 := by
    intro h
    have := hw.dvd_of_pow_eq_one 2 h
    omega
  have hneq : w ≠ w^2 := by
    intro h
    apply hw1
    calc
      w = w^2 := h
      _ = w*w := pow_two _
      _ = w^2*w := congrArg (· * w) h
      _ = 1 := by rw [←pow_succ]; exact hc
  have cp (a b : (ZMod p)) (hne : a ≠ b) : IsCoprime (X-C a) (X-C b) :=
    isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hA : (X-C 1)^4 ∣ word w t := by
    apply lowCoeffs
    intro i hi
    interval_cases i
    · exact zeroH w 1 t k ht (one_pow _)
    · apply firstH w 1 t k ht (one_pow _)
      linear_combination hr
    · apply mul_left_cancel₀ h2
      rw [calcH]
      simp only [one_pow]
      have h := choose2 (p:=p) t (by omega)
      have g := choose2 (p:=p) (t+1) (by omega)
      simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,show Nat.choose 0 2 = 0 by decide, show Nat.choose 1 2 = 0 by decide,
        show Nat.choose 2 2 = 1 by decide, show Nat.choose 3 2 = 3 by decide,
        he] at h g ⊢
      linear_combination -3*w*h - 3*w^2*g - (6+12*w)*hc
    · apply mul_left_cancel₀ h6
      rw [calcH]
      simp only [one_pow]
      have h := choose3 (p:=p) t (by omega)
      have g := choose3 (p:=p) (t+1) (by omega)
      simp only [Nat.cast_add,Nat.cast_zero,Nat.cast_one,show Nat.choose 0 3 = 0 by decide, show Nat.choose 1 3 = 0 by decide,
        show Nat.choose 2 3 = 0 by decide, show Nat.choose 3 3 = 1 by decide, he] at h g ⊢
      linear_combination -3*w*h - 3*w^2*g + (24*w^2+24*w+30)*hc + 36*hr
  have hB : (X-C w)^2 ∣ word w t := by
    apply lowCoeffs
    intro i hi
    interval_cases i
    · exact zeroH w w t k ht hc
    · apply firstH w w t k ht hc
      linear_combination w*hr
  have hC : X-C (w^2) ∣ word w t := by
    rw [← pow_one (X-C (w^2))]
    apply lowCoeffs
    intro i hi
    have : i = 0 := by omega
    subst i
    exact zeroH w (w^2) t k ht (by rw [←pow_mul, Nat.mul_comm, pow_mul, hc, one_pow])
  have q : IsCoprime ((X-C 1)^4 * (X-C w)^2) ((X-C (w^2))^1) :=
    (cp 1 (w^2) hsq.symm).pow.mul_left (cp w (w^2) hneq).pow
  rw [pow_one] at q
  exact q.mul_dvd ((cp 1 w hw1.symm).pow.mul_dvd hA hB) hC

open C421 in
lemma C421.sparse (w : (ZMod p)) (t i : ℕ) (hi : (word w t).coeff i ≠ 0) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = t ∨ i = t+1 := by
  by_contra! h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  apply hi
  simp only [word,coeff_add,coeff_sub,coeff_monomial,Finsupp.single_apply]
  split_ifs <;> first | omega | ring

open C421 in
lemma C421.weight_bound (w : (ZMod p)) (t n : ℕ) :
    polyPairWeight n (word w t) ≤ 8 := by
  let s : Finset ℕ := {n-1, 0, 1, 2, 3, t-1, t, t+1}
  have hs : s.card ≤ 8 := by
    unfold s
    have ins {a : ℕ} {s : Finset ℕ} {n : ℕ} (h : s.card ≤ n) : (insert a s).card ≤ n+1 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ h)
    apply ins; apply ins; apply ins; apply ins; apply ins; apply ins; apply ins
    simp
  refine le_trans (Finset.card_le_card ?_) hs
  intro i hi
  obtain ⟨hn,hpair⟩ := Finset.mem_filter.mp hi
  have ilt := Finset.mem_range.mp hn
  simp only [s,Finset.mem_insert,Finset.mem_singleton]
  by_cases hz : (word w t).coeff i = 0
  · have hnext : (word w t).coeff ((i+1)%n) ≠ 0 := by
      intro h
      exact hpair (by rw [hz,h])
    have h := sparse w t _ hnext
    by_cases he : i+1=n
    · left; omega
    rw [Nat.mod_eq_of_lt (by omega : i+1 < n)] at h
    omega
  · have h := sparse w t i hz
    omega

open C421 in
noncomputable def C421.CyclicMember (n : ℕ) (g f : (ZMod p)[X]) : Prop :=
  f.natDegree < n ∧ g ∣ f

open C421 in
theorem C421.counterexample (hp : 7 ≤ p) (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) :
    ∃ f : (ZMod p)[X], CyclicMember (3*p) (gen w) f ∧ f ≠ 0 ∧ polyPairWeight (3*p) f ≤ 8 := by
  have hn (m : ℕ) (lo : 0 < m) (hi : m < p) : (m:(ZMod p)) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt lo hi
  have h2 : (2:(ZMod p)) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3:(ZMod p)) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h6 : (6:(ZMod p)) ≠ 0 := by simpa using hn 6 (by decide) (by omega)
  have hr : w^2+w+1=0 := by
    apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1)=0 by
      linear_combination hw.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr (hw.ne_one (by decide))
  let k := ((-2*w-1)/(3:(ZMod p))).val
  let t := 3*k+1
  have hk : (k:(ZMod p)) = (-2*w-1)/3 := ZMod.natCast_zmod_val _
  have he : (t:(ZMod p)) = -2*w := by
    unfold t
    push_cast
    rw [hk]
    field_simp
    <;> ring
  have hu : (t:(ZMod p))-1 ≠ 0 := by
    rw [he]
    intro h
    apply h3
    linear_combination 4*hr + (2*w+1)*h
  have hk0 : k ≠ 0 := by
    intro h
    apply hu
    simp [t,h]
  have hkl : k < p := ZMod.val_lt _
  have ht4 : 4 ≤ t := by unfold t; omega
  have htmax : t+1 < 3*p := by unfold t; omega
  refine ⟨word w t,⟨?_,mainDvd w t k rfl ht4 hw hr he h2 h6⟩,?_,weight_bound w t _⟩
  · apply lt_of_le_of_lt _ htmax
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra hz
    have := sparse w t i hz
    omega
  · intro hz
    have hh : (word w t).coeff 0 = (t:(ZMod p))-1 := by
      have ht0 : t ≠ 0 := by omega
      simp only [word,coeff_add,coeff_sub,coeff_monomial,Finsupp.single_apply]
      split_ifs <;> first | contradiction | omega | ring
    apply hu
    rw [← hh,hz,coeff_zero]

open C421 in
theorem C421.refute_distance_nine (hp : p % 3 = 1) (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) :
    ¬ (∀ f : (ZMod p)[X], CyclicMember (3*p) (gen w) f → f ≠ 0 → 9 ≤ polyPairWeight (3*p) f) := by
  have prime : Nat.Prime p := Fact.out
  have hmin := prime.two_le
  have h4 : p ≠ 4 := by
    intro e
    rw [e] at prime
    exact (by decide : ¬ Nat.Prime 4) prime
  obtain ⟨f,hm,hne,hwt⟩ := counterexample (p:=p) (by omega) w hw
  intro h
  have := h f hm hne
  omega

-- Claim10


theorem claim10_corrected_polynomial_dvd
    {p r1 : ℕ} [Fact (Nat.Prime p)] (_hp : Nat.Prime p) (hodd : Odd p)
    (hr1 : r1 ≤ p) {k : ℕ} (hp3 : p = 3 * k + 1) :
    ((1 - X) ^ r1 * (X ^ 2 + X + 1) : Polynomial (ZMod p)) ∣
      (1 + X - X ^ p - X ^ (2 * p + 1) : Polynomial (ZMod p)) := by
  have hgeom : ∀ m : ℕ,
      (∑ i ∈ Finset.range m, (X ^ 3 : Polynomial (ZMod p)) ^ i) * (X ^ 3 - 1)
        = X ^ (3 * m) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hpowk : ((X : Polynomial (ZMod p)) ^ 3) ^ m = X ^ (3 * m) := by
          rw [← pow_mul]
        have hpow_succ : (X : Polynomial (ZMod p)) ^ (3 * (m + 1))
            = X ^ (3 * m) * X ^ 3 := by
          rw [show 3 * (m + 1) = 3 * m + 3 by ring, pow_add]
        rw [Finset.sum_range_succ, hpow_succ]
        calc ((∑ i ∈ Finset.range m, (X ^ 3 : Polynomial (ZMod p)) ^ i)
                + (X ^ 3) ^ m) * (X ^ 3 - 1)
            = (∑ i ∈ Finset.range m, (X ^ 3 : Polynomial (ZMod p)) ^ i)
                * (X ^ 3 - 1) + (X ^ 3) ^ m * (X ^ 3 - 1) := by ring
          _ = (X ^ (3 * m) - 1) + ((X ^ 3) ^ m * X ^ 3 - (X ^ 3) ^ m) := by
                rw [ih]; ring
          _ = X ^ (3 * m) * X ^ 3 - 1 := by rw [hpowk]; ring
  have hgeomk := hgeom k
  have hX3 : ((X : Polynomial (ZMod p)) ^ 2 + X + 1) * (X - 1) = X ^ 3 - 1 := by
    ring
  have hkey : (X : Polynomial (ZMod p)) ^ 2 * (X ^ 3 - 1)
        * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i)
      = X ^ (3 * k + 2) - X ^ 2 := by
    calc (X : Polynomial (ZMod p)) ^ 2 * (X ^ 3 - 1)
          * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i)
        = X ^ 2 * ((∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i)
            * (X ^ 3 - 1)) := by ring
      _ = X ^ 2 * (X ^ (3 * k) - 1) := by rw [hgeomk]
      _ = X ^ (3 * k + 2) - X ^ 2 := by
          have hexp : (X : Polynomial (ZMod p)) ^ 2 * X ^ (3 * k)
              = X ^ (3 * k + 2) := by
            rw [← pow_add, show 2 + 3 * k = 3 * k + 2 by ring]
          rw [mul_sub, hexp]; ring
  have hsecond : (X ^ 2 + X + 1 : Polynomial (ZMod p))
        * (1 + X ^ 2 * (X - 1)
          * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i))
      = 1 + X + X ^ (p + 1) := by
    calc (X ^ 2 + X + 1 : Polynomial (ZMod p))
          * (1 + X ^ 2 * (X - 1)
            * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i))
        = (X ^ 2 + X + 1) + X ^ 2 * (X ^ 3 - 1)
            * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i) := by
          rw [← hX3]; ring
      _ = (X ^ 2 + X + 1) + (X ^ (3 * k + 2) - X ^ 2) := by rw [hkey]
      _ = 1 + X + X ^ (p + 1) := by
          rw [show p + 1 = 3 * k + 2 by omega]; ring
  have hfirst : ((1 - X) ^ p : Polynomial (ZMod p)) = 1 - X ^ p := by
    rw [sub_eq_add_neg]
    simp [add_pow_char, hodd.neg_pow, sub_eq_add_neg]
  have hfactor : (1 - X ^ p : Polynomial (ZMod p)) * (1 + X + X ^ (p + 1))
      = 1 + X - X ^ p - X ^ (2 * p + 1) := by
    have h2 : (X : Polynomial (ZMod p)) ^ p * X = X ^ (p + 1) := by
      simpa using (pow_add (X : Polynomial (ZMod p)) p 1).symm
    have h1 : (X : Polynomial (ZMod p)) ^ p * X ^ (p + 1) = X ^ (2 * p + 1) := by
      rw [← pow_add, show p + (p + 1) = 2 * p + 1 by ring]
    calc (1 - X ^ p : Polynomial (ZMod p)) * (1 + X + X ^ (p + 1))
        = 1 + X + X ^ (p + 1) - X ^ p - X ^ p * X - X ^ p * X ^ (p + 1) := by ring
      _ = 1 + X - X ^ p - X ^ (2 * p + 1) := by rw [h2, h1]; ring
  have hpow_split : ((1 - X) ^ p : Polynomial (ZMod p))
      = (1 - X) ^ r1 * (1 - X) ^ (p - r1) := by
    rw [← pow_add, show r1 + (p - r1) = p by omega]
  refine ⟨(1 - X) ^ (p - r1)
      * (1 + X ^ 2 * (X - 1)
        * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i)), ?_⟩
  calc (1 + X - X ^ p - X ^ (2 * p + 1) : Polynomial (ZMod p))
      = (1 - X ^ p) * (1 + X + X ^ (p + 1)) := hfactor.symm
    _ = ((1 - X) ^ r1 * (X ^ 2 + X + 1))
          * ((1 - X) ^ (p - r1)
            * (1 + X ^ 2 * (X - 1)
              * (∑ i ∈ Finset.range k, (X ^ 3 : Polynomial (ZMod p)) ^ i))) := by
        rw [← hfirst, ← hsecond, hpow_split]; ring

noncomputable def Corrected10.vector (p : ℕ) : (ZMod p)[X] := 1 + X - X ^ p - X ^ (2 * p + 1)

open Corrected10 in
theorem Corrected10.weight (hp : 7 ≤ p) :
    (vector p).natDegree < 3*p ∧ vector p ≠ 0 ∧
    ((Finset.range (3*p)).filter fun i =>
      ((vector p).coeff i,(vector p).coeff ((i+1)%(3*p))) ≠ (0,0)).card = 7 := by
  have nz (i : ℕ) : (vector p).coeff i ≠ 0 ↔ i=0 ∨ i=1 ∨ i=p ∨ i=2*p+1 := by
    simp only [vector,coeff_add,coeff_sub,coeff_one,coeff_X,coeff_X_pow]
    split_ifs <;> first | omega | (simp; omega)
  have z : vector p ≠ 0 := by
    intro h
    exact (nz 0).mpr (by omega) (by rw [h,coeff_zero])
  refine ⟨?_,z,?_⟩
  · apply lt_of_le_of_lt _ (show 2*p+1 < 3*p by omega)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra h
    have := (nz i).mp h
    omega
  · have eq : ((Finset.range (3*p)).filter fun i =>
        ((vector p).coeff i,(vector p).coeff ((i+1)%(3*p))) ≠ (0,0)) =
        {0,1,p-1,p,2*p,2*p+1,3*p-1} := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,
        Ne,Prod.mk.injEq,not_and_or]
      change (i < 3*p ∧ ((vector p).coeff i ≠ 0 ∨ (vector p).coeff ((i+1)%(3*p)) ≠ 0)) ↔ _
      rw [nz,nz]
      by_cases h : i+1 < 3*p
      · rw [Nat.mod_eq_of_lt h]; omega
      · by_cases e : i+1 = 3*p
        · rw [e,Nat.mod_self]; omega
        · omega
    rw [eq]
    repeat' rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)]
    simp

open Corrected10 in
theorem Corrected10.upper {p r : ℕ} [Fact p.Prime] (hodd : Odd p) (w : ZMod p)
    (hw : IsPrimitiveRoot w 3) (hr : 3 ≤ r) (hmax : r+1 ≤ p) :
    ((X-1)^r * (X-C w) * (X-C (w^2))) ∣ vector p ∧
    (vector p).natDegree < 3*p ∧ vector p ≠ 0 ∧
    ((Finset.range (3*p)).filter fun i =>
      ((vector p).coeff i,(vector p).coeff ((i+1)%(3*p))) ≠ (0,0)).card = 7 := by
  have hp : Nat.Prime p := Fact.out
  have h0 : w ≠ 0 := by
    intro h
    have e := hw.pow_eq_one
    rw [h] at e
    simp at e
  have hc := hw.pow_eq_one
  have hrw : w^2+w+1=0 := by
    apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1)=0 by linear_combination hc)).resolve_right
    exact sub_ne_zero.mpr (hw.ne_one (by decide))
  obtain ⟨k,hk⟩ := hw.dvd_of_pow_eq_one (p-1) (ZMod.pow_card_sub_one_eq_one h0)
  have hp3 : p=3*k+1 := by omega
  have h4 : p ≠ 4 := by
    intro e
    rw [e] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  refine ⟨?_,weight (by omega)⟩
  have hx : (X-C w)*(X-C (w^2)) = X^2+X+1 := by
    have h1 := congrArg (C : ZMod p →+* (ZMod p)[X]) hrw
    have h2 := congrArg (C : ZMod p →+* (ZMod p)[X]) hc
    simp only [map_pow,map_add,map_one,map_zero] at h1 h2
    rw [map_pow]
    linear_combination -X*h1 + h2
  rw [mul_assoc,hx]
  apply dvd_trans _ (claim10_corrected_polynomial_dvd hp hodd (r1:=r) (by omega) hp3)
  apply mul_dvd_mul _ (dvd_refl _)
  exact pow_dvd_pow_of_dvd (show (X-1 : (ZMod p)[X]) ∣ 1-X from ⟨-1,by ring⟩) r

-- Transfer


open Bridge in
lemma Bridge.weight_eq {f : (ZMod p)[X]} (h : f.natDegree < n) :
    pairWeight (foldN n f) = C421.polyPairWeight n f := by
  unfold pairWeight C421.polyPairWeight
  apply card_bij (fun i _ => i.val)
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    unfold cycShift at hi'
    rw [small h,small h] at hi'
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,hi'⟩
  · intro i _ j _ he
    exact Fin.ext he
  · intro i hi
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    refine ⟨⟨i,mem_range.mp hi⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    unfold cycShift
    rw [small h,small h]
    exact hz

open Bridge in
lemma Bridge.foldSub (hn : 1 < n) (a : (ZMod p)) : foldN n (X-C a) = vecXSub a := by
  ext i
  rw [small (by simpa using hn : (X-C a).natDegree < n),coeff_sub,coeff_X,coeff_C]
  unfold vecXSub
  split_ifs <;> first | omega | ring

open Bridge in
lemma Bridge.foldAdd (hn : 1 < n) : foldN n (X+1 : (ZMod p)[X]) = vecXAdd := by
  have e : (X+1 : (ZMod p)[X]) = X-C (-1) := by simp
  rw [e,foldSub hn]
  funext i
  simp [vecXSub,vecXAdd]

open Bridge in
lemma Bridge.foldSq (hn : 2 < n) : foldN n (X^2+1 : (ZMod p)[X]) = vecXSqAddOne := by
  have hd : (X^2+1 : (ZMod p)[X]).natDegree < n := by
    rw [show (X^2+1 : (ZMod p)[X]) = X^2-C (-1) by simp,natDegree_X_pow_sub_C]
    exact hn
  ext i
  rw [small hd,coeff_add,coeff_X_pow,coeff_one]
  unfold vecXSqAddOne
  split_ifs <;> first | omega | ring

open Bridge in
lemma Bridge.fold3 (hn : 1 < n) (a b c : ℕ) (w : (ZMod p)) :
    foldN n ((X-1)^a*(X-C w)^b*(X-C (w^2))^c) = gen3p a b c w := by
  have e : foldN n (X-1 : (ZMod p)[X]) = vecXSub 1 := by simpa using foldSub (p:=p) hn 1
  rw [mul,mul,powN,powN,powN,e,foldSub hn,foldSub hn]
  rfl

open Bridge in
lemma Bridge.fold4 (hn : 2 < n) :
    foldN n ((X-1)^3 * (X+1)^2 * (X^2+1) : (ZMod p)[X]) = genC2 := by
  have h : 1 < n := by omega
  have e : foldN n (X-1 : (ZMod p)[X]) = vecXSub 1 := by simpa using foldSub (p:=p) h 1
  have e1 := powN (n:=n) ((X : (ZMod p)[X])^2+1) 1
  rw [pow_one,foldSq hn] at e1
  rw [mul,mul,powN,powN,e,foldAdd h,foldSq hn]
  unfold genC2
  rw [←e1]

open Bridge in
lemma Bridge.member {f g : (ZMod p)[X]} (h : g ∣ f) : foldN n f ∈ codeOf (foldN n g) := by
  obtain ⟨q,rfl⟩ := h
  exact ⟨foldN n q, by rw [mul_comm,mul]⟩

open Bridge in
lemma Bridge.nz {f : (ZMod p)[X]} (h : f.natDegree < n) (hf : f ≠ 0) : foldN n f ≠ 0 := by
  intro e
  exact hf (injSmall h (by simpa using NeZero.pos n) (e.trans (map_zero _).symm))

open Bridge in
lemma Bridge.minPrime (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) : 7 ≤ p := by
  have hp : p.Prime := Fact.out
  have hh := hp.two_le
  have hn : w ≠ 0 := by
    intro h
    have e := hw.pow_eq_one
    rw [h] at e
    simp at e
  have hd := hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one hn)
  have h4 : p ≠ 4 := by
    intro e
    rw [e] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  omega

open Bridge in
theorem Bridge.refute421 (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) [NeZero (3*p)] :
    ¬ pairMinEq (codeOf (gen3p (n:=3*p) 4 2 1 w)) 9 := by
  have hp := minPrime w hw
  obtain ⟨f,⟨hl,hd⟩,hf,hwt⟩ := C421.counterexample hp w hw
  have hm := member (n:=3*p) hd
  unfold C421.gen at hm
  rw [map_one] at hm
  have e := fold3 (n:=3*p) (by omega) 4 2 1 w
  rw [pow_one] at e
  rw [e] at hm
  intro h
  have hh := h.1 _ hm (nz hl hf)
  rw [weight_eq hl] at hh
  omega

open Bridge in
theorem Bridge.mainRefutation : ¬ snapshot_8 := by
  intro h
  have hw : IsPrimitiveRoot (2 : ZMod 7) 3 := by
    refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) ?_
    intro i hi hi'
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> decide
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact refute421 _ hw (h 7 (by decide) ⟨3,rfl⟩ 2 hw 4 2 1 (by decide)
    (by decide) (by decide) (by decide) (by infer_instance) (by decide))

open Bridge in
theorem Bridge.witness10 (ho : Odd p) (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) (r : ℕ)
    (hr : 3 ≤ r) (hm : r+1 ≤ p) [NeZero (3*p)] :
    ∃ c ∈ codeOf (gen3p (n:=3*p) r 1 1 w), c ≠ 0 ∧ pairWeight c = 7 := by
  obtain ⟨hd,hl,hne,hwt⟩ := Corrected10.upper ho w hw hr hm
  have h := member (n:=3*p) hd
  have e := fold3 (n:=3*p) (by omega) r 1 1 w
  simp only [pow_one] at e
  rw [e] at h
  exact ⟨_,h,nz hl hne,(weight_eq hl).trans hwt⟩

open Bridge in
theorem Bridge.witness16 (hp : 3 ≤ p) [NeZero (4*p)] :
    ∃ c ∈ codeOf (genC2 (n:=4*p) (p:=p)), c ≠ 0 ∧ pairWeight c ≤ 8 := by
  obtain ⟨hd,hl,hne,hwt⟩ := upper16 hp
  have h := member (n:=4*p) hd
  rw [fold4 (by omega)] at h
  have e : foldN (4*p) (poly16 p) = fun i => (poly16 p).coeff i.val := funext (small hl)
  rw [e] at h
  exact ⟨_,h,hne,hwt⟩

-- Lower


open Bridge in
noncomputable def LB.S (x : Fin n → (ZMod p)) (m r : ℕ) :=
  (univ.filter fun i => x i ≠ 0).filter fun i => i.val % m = r

open Bridge LB in
noncomputable def LB.P (x : Fin n → (ZMod p)) (m r : ℕ) :=
  (univ.filter fun i => (x i,cycShift x i) ≠ (0,0)).filter fun i => i.val % m = r

open Bridge LB in
noncomputable def LB.M (x : Fin n → (ZMod p)) (m r k : ℕ) : (ZMod p) :=
  ∑ i ∈ S x m r, x i * (i.val : (ZMod p))^k
omit [NeZero n] in

open Bridge LB in
lemma LB.inS {x : Fin n → (ZMod p)} {i : Fin n} {r : ℕ} :
    i ∈ S x m r ↔ x i ≠ 0 ∧ i.val % m = r := by simp [S]

open Bridge LB in
lemma LB.splitWeight (x : Fin n → (ZMod p)) (hm : 0 < m) :
    pairWeight x = ∑ r ∈ range m, (P x m r).card :=
  card_eq_sum_card_fiberwise (f:=fun i : Fin n => i.val % m)
    (t:=range m) (fun i _ => mem_range.mpr (Nat.mod_lt _ hm))

open Bridge LB in
lemma LB.nonempty (x : Fin n → (ZMod p)) (hm : 0 < m) (hne : x ≠ 0) :
    ∃ r < m, 0 < (S x m r).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact ⟨_,Nat.mod_lt i.val hm, card_pos.mpr ⟨i,inS.mpr ⟨hi,rfl⟩⟩⟩

open Bridge LB in
lemma LB.leftSub (x : Fin n → (ZMod p)) (m r : ℕ) : S x m r ⊆ P x m r := by
  intro i hi
  obtain ⟨h,g⟩ := inS.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun he => h (congrArg Prod.fst he)⟩,g⟩

open Bridge LB in
lemma LB.nextMod (hm : m ∣ n) (i : Fin n) :
    (finRotate n i).val % m = (i.val % m + 1) % m := by
  rw [finRotate_apply]
  change (i.val + 1 % n) % n % m = _
  rw [Nat.add_mod_mod, Nat.mod_mod_of_dvd _ hm, Nat.mod_add_mod]

open Bridge LB in
lemma LB.rightSub (x : Fin n → (ZMod p)) (hm : 0 < m) (hd : m ∣ n) {r : ℕ} (hr : r < m) :
    S x m ((r+1)%m) ⊆ (P x m r).image (finRotate n) := by
  intro j hj
  obtain ⟨i,rfl⟩ := (finRotate n).surjective j
  obtain ⟨h,g⟩ := inS.mp hj
  rw [nextMod hd] at g
  have eq : i.val % m = r := by
    have : i.val ≡ r [MOD m] := Nat.ModEq.add_right_cancel' 1
      (by simpa only [Nat.ModEq, Nat.mod_add_mod] using g)
    exact Eq.trans this (Nat.mod_eq_of_lt hr)
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩,rfl⟩
  intro e
  rw [cycShift_apply_finRotate] at e
  exact h (congrArg Prod.snd e)

open Bridge LB in
lemma LB.bounds (x : Fin n → (ZMod p)) (hm : 0 < m) (hd : m ∣ n) {r : ℕ} (hr : r < m) :
    (S x m r).card ≤ (P x m r).card ∧
    (S x m ((r+1)%m)).card ≤ (P x m r).card :=
  ⟨card_le_card (leftSub x m r), (card_le_card (rightSub x hm hd hr)).trans card_image_le⟩

open Bridge LB in
lemma LB.inject {x : Fin (m*p) → (ZMod p)} {r : ℕ} (hc : m.Coprime p)
    {i j : Fin (m*p)} (hi : i ∈ S x m r) (hj : j ∈ S x m r) (h : i ≠ j) :
    (i.val : (ZMod p)) ≠ j.val := by
  intro e
  have f : i.val ≡ j.val [MOD m] := (inS.mp hi).2.trans (inS.mp hj).2.symm
  have t := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨f,(ZMod.natCast_eq_natCast_iff _ _ p).mp e⟩
  apply h
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using t

open Bridge LB in
lemma LB.few {x : Fin (m*p) → (ZMod p)} {r : ℕ} (hc : m.Coprime p)
    (h : M x m r 0 = 0) :
    ((S x m r).card = 0 ∧ M x m r 1 = 0 ∧ M x m r 2 = 0) ∨
    ((S x m r).card = 2 ∧ M x m r 1 ≠ 0) ∨
    ((S x m r).card = 3 ∧ (M x m r 1 ≠ 0 ∨ M x m r 2 ≠ 0)) ∨
    4 ≤ (S x m r).card := by
  by_cases hz : (S x m r).card = 0
  · left
    exact ⟨hz,by simp [M,card_eq_zero.mp hz],by simp [M,card_eq_zero.mp hz]⟩
  right
  by_cases ho : (S x m r).card = 1
  · obtain ⟨i,hi⟩ := card_eq_one.mp ho
    exact ((inS.mp (show i ∈ S x m r by simp [hi])).1 (by simpa [M,hi] using h)).elim
  by_cases ht : (S x m r).card = 2
  · left
    refine ⟨ht,?_⟩
    obtain ⟨i,j,he,hs⟩ := card_eq_two.mp ht
    have hi : i ∈ S x m r := by simp [hs]
    have hj : j ∈ S x m r := by simp [hs]
    intro h1
    simp [M,hs,he] at h h1
    apply mul_ne_zero (inS.mp hi).1 (sub_ne_zero.mpr (inject hc hi hj he))
    linear_combination h1 - (j.val:(ZMod p))*h
  right
  by_cases h3 : (S x m r).card = 3
  · left
    refine ⟨h3,?_⟩
    obtain ⟨i,j,k,hij,hik,hjk,hs⟩ := card_eq_three.mp h3
    have hi : i ∈ S x m r := by simp [hs]
    have hj : j ∈ S x m r := by simp [hs]
    have hk : k ∈ S x m r := by simp [hs]
    by_contra! hh
    obtain ⟨h1,h2⟩ := hh
    simp [M,hs,hij,hik,hjk] at h h1 h2
    apply mul_ne_zero (mul_ne_zero (inS.mp hi).1 (sub_ne_zero.mpr (inject hc hi hj hij)))
      (sub_ne_zero.mpr (inject hc hi hk hik))
    linear_combination h2 - ((j.val:(ZMod p))+k.val)*h1 + (j.val:(ZMod p))*k.val*h
  right; omega

open Bridge LB in
lemma LB.repr_lt (x : Fin n → (ZMod p)) : (reprN x).natDegree < n := by
  apply lt_of_le_of_lt _ (show n-1 < n from Nat.sub_lt (NeZero.pos n) (by decide))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  unfold reprN
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_monomial,Finsupp.single_apply]
  split <;> first | omega | rfl

open Bridge LB in
noncomputable def LB.euler (f : (ZMod p)[X]) := X * derivative f

open Bridge LB in
lemma LB.eulerMono (i : ℕ) (a : (ZMod p)) :
    euler (monomial i a) = monomial i (a*i) := by
  unfold euler
  rw [derivative_monomial,← monomial_one_one_eq_X,monomial_mul_monomial,one_mul]
  cases i with
  | zero => simp
  | succ i => rw [show 1+(i+1-1)=i+1 by omega]

open Bridge LB in
lemma LB.moment (x : Fin n → (ZMod p)) (k : ℕ) :
    euler^[k] (reprN x) = ∑ i : Fin n, monomial i.val (x i * (i.val:(ZMod p))^k) := by
  induction k with
  | zero => simp [reprN]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold euler
    rw [derivative_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_succ,←mul_assoc]
    exact eulerMono _ _

open Bridge LB in
lemma LB.divMoment {f g : (ZMod p)[X]} (k : ℕ) (h : g^(k+1) ∣ f) :
    g ∣ euler^[k] f := by
  induction k generalizing f with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _

open Bridge LB in
lemma LB.zeroM {x : Fin n → (ZMod p)} {d k : ℕ} (hd : 0 < d) (h : (X^d-1)^(k+1) ∣ reprN x)
    {r : ℕ} (hr : r < d) : M x d r k = 0 := by
  letI : NeZero d := ⟨by omega⟩
  have hz : foldN d (euler^[k] (reprN x)) = 0 := by
    obtain ⟨q,e⟩ := divMoment k h
    rw [e,Bridge.mul,vanish]
    ext i; simp [conv]
  rw [moment,map_sum] at hz
  have z := congrFun hz ⟨r,hr⟩
  simp only [Finset.sum_apply,mono,Pi.zero_apply,Fin.ext_iff,Fin.val_natCast] at z
  unfold M S
  rw [sum_filter,sum_filter]
  refine Eq.trans (sum_congr rfl ?_) z
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  simp [hi,eq_comm]

open Bridge LB in
lemma LB.combine (x : Fin n → (ZMod p)) {d m : ℕ} (hd : d ∣ m) (hm : 0 < m) (j k : ℕ) :
    M x d j k = ∑ r ∈ range m, if r%d=j then M x m r k else 0 := by
  let u := univ.filter (fun i => x i ≠ 0)
  let F := fun i : Fin n => if i.val%d=j then x i * (i.val:(ZMod p))^k else 0
  have part : ∑ r ∈ range m, ∑ i ∈ u with i.val%m=r, F i = ∑ i ∈ u, F i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i.val hm)) F
  unfold M S
  rw [sum_filter,←part]
  apply sum_congr rfl
  intro r _
  split
  · rename_i h
    apply sum_congr rfl
    intro i hi
    have he := (mem_filter.mp hi).2
    have e : i.val%d=j := by rw [←Nat.mod_mod_of_dvd i.val hd,he,h]
    simp [F,e]
  · rename_i h
    apply sum_eq_zero
    intro i hi
    have he := (mem_filter.mp hi).2
    have e : i.val%d≠j := by rw [←Nat.mod_mod_of_dvd i.val hd,he]; exact h
    simp [F,e]

open Bridge LB in
lemma LB.rotate_cast (hd : p ∣ n) (i : Fin n) :
    ((finRotate n i).val:(ZMod p)) = (i.val:(ZMod p))+1 := by
  rw [finRotate_apply, ←Nat.cast_one (R:=(ZMod p)), ← Nat.cast_add,ZMod.natCast_eq_natCast_iff']
  change (i.val + 1 % n)%n%p = _
  rw [Nat.add_mod_mod,Nat.mod_mod_of_dvd _ hd]

open Bridge LB in
lemma LB.pairRatio {x : Fin n → (ZMod p)} {r : ℕ} {i j : Fin n}
    (he : i ≠ j) (hs : S x m r = {i,j}) (hz : M x m r 0 = 0) :
    M x m r 2 = ((i.val:(ZMod p))+j.val)*M x m r 1 := by
  simp [M,hs,he] at hz ⊢
  linear_combination -(i.val:(ZMod p))*j.val*hz

open Bridge LB in
lemma LB.adjacent {x : Fin n → (ZMod p)} (hm : 0 < m) (hd : m ∣ n) (hp : p ∣ n)
    {r : ℕ} (hr : r < m) (hz : ∀ i < m, M x m i 0 = 0)
    (ha : (S x m r).card = 2) (hb : (S x m ((r+1)%m)).card = 2)
    (ht : (P x m r).card = 2) :
    ∃ l : (ZMod p), M x m r 2 = l*M x m r 1 ∧
      M x m ((r+1)%m) 2 = (l+2)*M x m ((r+1)%m) 1 := by
  have e := eq_of_subset_of_card_le (leftSub x m r) (le_of_eq (ht.trans ha.symm))
  have f := eq_of_subset_of_card_le (rightSub x hm hd hr)
    (card_image_le.trans (le_of_eq (ht.trans hb.symm)))
  obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp ha
  refine ⟨_,pairRatio hij hs (hz _ hr),?_⟩
  rw [←e,hs,image_insert,image_singleton] at f
  have h := pairRatio ((finRotate n).injective.ne hij) f (hz _ (Nat.mod_lt _ hm))
  rw [rotate_cast hp,rotate_cast hp] at h
  rw [h]
  ring

open Bridge LB in
lemma LB.sizes {x : Fin (m*p) → (ZMod p)} {r : ℕ} (hc : m.Coprime p)
    (h : M x m r 0 = 0) :
    ((S x m r).card ≠ 1) ∧
    ((S x m r).card = 0 → M x m r 1 = 0 ∧ M x m r 2 = 0) ∧
    ((S x m r).card = 2 → M x m r 1 ≠ 0) ∧
    (M x m r 1 = 0 → M x m r 2 = 0 → (S x m r).card ≠ 0 → 4 ≤ (S x m r).card) := by
  rcases few hc h with h | h | h | h
  · exact ⟨by omega,fun _ => h.2,by intro; omega,by intros; omega⟩
  · exact ⟨by omega,by intro; omega,fun _ => h.2,fun hh => (h.2 hh).elim⟩
  · exact ⟨by omega,by intro; omega,by intro; omega,fun h1 h2 =>
      (h.2.elim (fun hn => hn h1) (fun hn => hn h2)).elim⟩
  · exact ⟨by omega,by intro; omega,by intro; omega,fun _ _ _ => h⟩

-- Finish


open Bridge LB in
lemma LB.clash {A B C D l : (ZMod p)} (ha : A ≠ 0) (hn : (2:(ZMod p)) ≠ 0)
    (e : C = l*A) (f : D = (l+2)*B) (u : A+B=0) (v : C+D=0) : False := by
  apply mul_ne_zero hn ha
  linear_combination e + f - v + (l+2)*u

open Bridge LB in
lemma LB.count3 (x : Fin (3*p) → (ZMod p)) (hc : Nat.Coprime 3 p) (hmin : 7 ≤ p) (hne : x ≠ 0)
    (hz : ∀ i < 3, M x 3 i 0 = 0)
    (h1 : M x 1 0 1 = 0) (h2 : M x 1 0 2 = 0) :
    7 ≤ pairWeight x := by
  by_contra! hw
  have htot := splitWeight x (show 0 < 3 by decide)
  rw [htot] at hw
  rw [combine x (one_dvd 3) (by decide)] at h1 h2
  norm_num [sum_range_succ] at hw h1 h2
  have hm : 3 ∣ 3*p := dvd_mul_right _ _
  have hp : p ∣ 3*p := dvd_mul_left _ _
  have anyS : (S x 3 0).card ≠ 0 ∨ (S x 3 1).card ≠ 0 ∨ (S x 3 2).card ≠ 0 := by
    obtain ⟨r,hr,h⟩ := nonempty x (show 0 < 3 by decide) hne
    interval_cases r <;> omega
  obtain ⟨n0,z0,t0,f0⟩ := sizes hc (hz 0 (by decide))
  have b0 := bounds x (show 0 < 3 by decide) hm (r:=0) (by decide)
  norm_num at b0
  obtain ⟨n1,z1,t1,f1⟩ := sizes hc (hz 1 (by decide))
  have b1 := bounds x (show 0 < 3 by decide) hm (r:=1) (by decide)
  norm_num at b1
  obtain ⟨n2,z2,t2,f2⟩ := sizes hc (hz 2 (by decide))
  have b2 := bounds x (show 0 < 3 by decide) hm (r:=2) (by decide)
  norm_num at b2
  have a0 (e1 : (S x 3 1).card = 0) (e2 : (S x 3 2).card = 0) : (S x 3 0).card = 0 := by
    by_contra h
    obtain ⟨u1,v1⟩ := z1 e1
    obtain ⟨u2,v2⟩ := z2 e2
    simp only [u1,v1,u2,v2,add_zero,zero_add] at h1 h2
    have := f0 h1 h2 h
    omega
  have a1 (e0 : (S x 3 0).card = 0) (e2 : (S x 3 2).card = 0) : (S x 3 1).card = 0 := by
    by_contra h
    obtain ⟨u0,v0⟩ := z0 e0
    obtain ⟨u2,v2⟩ := z2 e2
    simp only [u0,v0,u2,v2,add_zero,zero_add] at h1 h2
    have := f1 h1 h2 h
    omega
  have a2 (e0 : (S x 3 0).card = 0) (e1 : (S x 3 1).card = 0) : (S x 3 2).card = 0 := by
    by_contra h
    obtain ⟨u0,v0⟩ := z0 e0
    obtain ⟨u1,v1⟩ := z1 e1
    simp only [u0,v0,u1,v1,add_zero,zero_add] at h1 h2
    have := f2 h1 h2 h
    omega
  have two : (2:(ZMod p)) ≠ 0 := by
    have e := (CharP.cast_eq_zero_iff (ZMod p) p 2).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using e
  have six : (6:(ZMod p)) ≠ 0 := by
    have e := (CharP.cast_eq_zero_iff (ZMod p) p 6).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using e
  by_cases e2 : (S x 3 2).card = 0
  · have sn0 : (S x 3 0).card ≠ 0 := by
      intro h
      have := a1 h e2
      omega
    have sn1 : (S x 3 1).card ≠ 0 := by
      intro h
      exact sn0 (a0 h e2)
    have ha : (S x 3 0).card = 2 := by omega
    have hb : (S x 3 1).card = 2 := by omega
    obtain ⟨l,hl,hl'⟩ := adjacent (x:=x) (by decide : 0 < 3) hm hp (r:=0) (by decide)
      hz ha hb (by omega)
    change M x 3 1 2 = (l+2)*M x 3 1 1 at hl'
    obtain ⟨u,v⟩ := z2 e2
    apply clash (t0 ha) two hl hl'
    · linear_combination h1 - u
    · linear_combination h2 - v
  by_cases e0 : (S x 3 0).card = 0
  · have sn1 : (S x 3 1).card ≠ 0 := by
      intro h
      have := a2 e0 h
      omega
    have sn2 : (S x 3 2).card ≠ 0 := by
      intro h
      exact sn1 (a1 e0 h)
    have ha : (S x 3 1).card = 2 := by omega
    have hb : (S x 3 2).card = 2 := by omega
    obtain ⟨l,hl,hl'⟩ := adjacent (x:=x) (by decide : 0 < 3) hm hp (r:=1) (by decide)
      hz ha hb (by omega)
    change M x 3 2 2 = (l+2)*M x 3 2 1 at hl'
    obtain ⟨u,v⟩ := z0 e0
    apply clash (t1 ha) two hl hl'
    · linear_combination h1 - u
    · linear_combination h2 - v
  by_cases e1 : (S x 3 1).card = 0
  · have sn2 : (S x 3 2).card ≠ 0 := by
      intro h
      have := a0 e1 h
      omega
    have sn0 : (S x 3 0).card ≠ 0 := by
      intro h
      exact sn2 (a2 h e1)
    have ha : (S x 3 2).card = 2 := by omega
    have hb : (S x 3 0).card = 2 := by omega
    obtain ⟨l,hl,hl'⟩ := adjacent (x:=x) (by decide : 0 < 3) hm hp (r:=2) (by decide)
      hz ha hb (by omega)
    change M x 3 0 2 = (l+2)*M x 3 0 1 at hl'
    obtain ⟨u,v⟩ := z1 e1
    apply clash (t2 ha) two hl hl'
    · linear_combination h1 - u
    · linear_combination h2 - v
  have h0t : (S x 3 0).card = 2 := by omega
  have h1t : (S x 3 1).card = 2 := by omega
  have h2t : (S x 3 2).card = 2 := by omega
  obtain ⟨l0,r0,s0⟩ := adjacent (x:=x) (by decide : 0 < 3) hm hp (r:=0) (by decide)
    hz h0t h1t (by omega)
  change M x 3 1 2 = (l0+2)*M x 3 1 1 at s0
  obtain ⟨l1,r1,s1⟩ := adjacent (x:=x) (by decide : 0 < 3) hm hp (r:=1) (by decide)
    hz h1t h2t (by omega)
  change M x 3 2 2 = (l1+2)*M x 3 2 1 at s1
  obtain ⟨l2,r2,s2⟩ := adjacent (x:=x) (by decide : 0 < 3) hm hp (r:=2) (by decide)
    hz h2t h0t (by omega)
  change M x 3 0 2 = (l2+2)*M x 3 0 1 at s2
  have eq0 := mul_right_cancel₀ (t1 h1t) (s0.symm.trans r1)
  have eq1 := mul_right_cancel₀ (t2 h2t) (s1.symm.trans r2)
  have eq2 := mul_right_cancel₀ (t0 h0t) (s2.symm.trans r0)
  apply six
  linear_combination eq0 + eq1 + eq2

open Bridge LB in
lemma LB.impossible4 {a b c d i j k l : ℕ}
    (h : i+j+k+l < 8) (bi : a ≤ i ∧ b ≤ i) (bj : b ≤ j ∧ c ≤ j)
    (bk : c ≤ k ∧ d ≤ k) (bl : d ≤ l ∧ a ≤ l)
    (na : a ≠ 1) (nb : b ≠ 1) (nc : c ≠ 1) (nd : d ≠ 1)
    (ta : a ≠ 2) (tb : b ≠ 2) (tc : c ≠ 2) (td : d ≠ 2)
    (za : b=0 → c=0 → d=0 → a=0) (zb : a=0 → c=0 → d=0 → b=0)
    (zc : a=0 → b=0 → d=0 → c=0) (zd : a=0 → b=0 → c=0 → d=0)
    (hany : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) : False := by
  have noPair (x y u v w : ℕ) (hu : x ≤ u) (hv : x ≤ v) (hw : y ≤ w)
      (hs : u+v+w < 8) (hx : x ≠ 0) (nx : x ≠ 1) (tx : x ≠ 2) (ny : y ≠ 1) : y = 0 := by omega
  rcases hany with ha|hb|hc|hd
  · apply ha
    exact za (noPair a b i l j bi.1 bl.2 bj.1 (by omega) ha na ta nb)
      (noPair a c i l j bi.1 bl.2 bj.2 (by omega) ha na ta nc)
      (noPair a d i l k bi.1 bl.2 bk.2 (by omega) ha na ta nd)
  · apply hb
    exact zb (noPair b a i j l bi.2 bj.1 bl.2 (by omega) hb nb tb na)
      (noPair b c i j k bi.2 bj.1 bk.1 (by omega) hb nb tb nc)
      (noPair b d i j k bi.2 bj.1 bk.2 (by omega) hb nb tb nd)
  · apply hc
    exact zc (noPair c a j k i bj.2 bk.1 bi.1 (by omega) hc nc tc na)
      (noPair c b j k i bj.2 bk.1 bi.2 (by omega) hc nc tc nb)
      (noPair c d j k l bj.2 bk.1 bl.1 (by omega) hc nc tc nd)
  · apply hd
    exact zd (noPair d a k l i bk.2 bl.1 bi.1 (by omega) hd nd td na)
      (noPair d b k l i bk.2 bl.1 bi.2 (by omega) hd nd td nb)
      (noPair d c k l j bk.2 bl.1 bj.2 (by omega) hd nd td nc)

open Bridge LB in
lemma LB.count4 (x : Fin (4*p) → (ZMod p)) (hc : Nat.Coprime 4 p) (hne : x ≠ 0)
    (hz : ∀ i < 4, M x 4 i 0 = 0)
    (h1 : M x 1 0 1 = 0) (h2 : M x 1 0 2 = 0)
    (h3 : ∀ i < 2, M x 2 i 1 = 0) :
    8 ≤ pairWeight x := by
  by_contra! hw
  have htot := splitWeight x (show 0 < 4 by decide)
  rw [htot] at hw
  rw [combine x (one_dvd 4) (by decide)] at h1 h2
  norm_num [sum_range_succ] at hw h1 h2
  have hm : 4 ∣ 4*p := dvd_mul_right _ _
  have hp : p ∣ 4*p := dvd_mul_left _ _
  have anyS : (S x 4 0).card ≠ 0 ∨ (S x 4 1).card ≠ 0 ∨ (S x 4 2).card ≠ 0 ∨ (S x 4 3).card ≠ 0 := by
    obtain ⟨r,hr,h⟩ := nonempty x (show 0 < 4 by decide) hne
    interval_cases r <;> omega
  obtain ⟨n0,z0,t0,f0⟩ := sizes hc (hz 0 (by decide))
  have b0 := bounds x (show 0 < 4 by decide) hm (r:=0) (by decide)
  norm_num at b0
  obtain ⟨n1,z1,t1,f1⟩ := sizes hc (hz 1 (by decide))
  have b1 := bounds x (show 0 < 4 by decide) hm (r:=1) (by decide)
  norm_num at b1
  obtain ⟨n2,z2,t2,f2⟩ := sizes hc (hz 2 (by decide))
  have b2 := bounds x (show 0 < 4 by decide) hm (r:=2) (by decide)
  norm_num at b2
  obtain ⟨n3,z3,t3,f3⟩ := sizes hc (hz 3 (by decide))
  have b3 := bounds x (show 0 < 4 by decide) hm (r:=3) (by decide)
  norm_num at b3
  have a0 (e1 : (S x 4 1).card = 0) (e2 : (S x 4 2).card = 0) (e3 : (S x 4 3).card = 0) : (S x 4 0).card = 0 := by
    by_contra h
    obtain ⟨u1,v1⟩ := z1 e1
    obtain ⟨u2,v2⟩ := z2 e2
    obtain ⟨u3,v3⟩ := z3 e3
    simp only [u1,v1,u2,v2,u3,v3,add_zero,zero_add] at h1 h2
    have := f0 h1 h2 h
    omega
  have a1 (e0 : (S x 4 0).card = 0) (e2 : (S x 4 2).card = 0) (e3 : (S x 4 3).card = 0) : (S x 4 1).card = 0 := by
    by_contra h
    obtain ⟨u0,v0⟩ := z0 e0
    obtain ⟨u2,v2⟩ := z2 e2
    obtain ⟨u3,v3⟩ := z3 e3
    simp only [u0,v0,u2,v2,u3,v3,add_zero,zero_add] at h1 h2
    have := f1 h1 h2 h
    omega
  have a2 (e0 : (S x 4 0).card = 0) (e1 : (S x 4 1).card = 0) (e3 : (S x 4 3).card = 0) : (S x 4 2).card = 0 := by
    by_contra h
    obtain ⟨u0,v0⟩ := z0 e0
    obtain ⟨u1,v1⟩ := z1 e1
    obtain ⟨u3,v3⟩ := z3 e3
    simp only [u0,v0,u1,v1,u3,v3,add_zero,zero_add] at h1 h2
    have := f2 h1 h2 h
    omega
  have a3 (e0 : (S x 4 0).card = 0) (e1 : (S x 4 1).card = 0) (e2 : (S x 4 2).card = 0) : (S x 4 3).card = 0 := by
    by_contra h
    obtain ⟨u0,v0⟩ := z0 e0
    obtain ⟨u1,v1⟩ := z1 e1
    obtain ⟨u2,v2⟩ := z2 e2
    simp only [u0,v0,u1,v1,u2,v2,add_zero,zero_add] at h1 h2
    have := f3 h1 h2 h
    omega
  have even := h3 0 (by decide)
  have odd := h3 1 (by decide)
  rw [combine x (show 2 ∣ 4 by decide) (by decide)] at even odd
  norm_num [sum_range_succ] at even odd
  have nt0 : (S x 4 0).card ≠ 2 := by
    intro h
    have e : (S x 4 2).card = 0 := by
      clear * - hw b0 b1 b2 b3 n2 h
      omega
    apply t0 h
    linear_combination even - (z2 e).1
  have nt1 : (S x 4 1).card ≠ 2 := by
    intro h
    have e : (S x 4 3).card = 0 := by
      clear * - hw b0 b1 b2 b3 n3 h
      omega
    apply t1 h
    linear_combination odd - (z3 e).1
  have nt2 : (S x 4 2).card ≠ 2 := by
    intro h
    have e : (S x 4 0).card = 0 := by
      clear * - hw b0 b1 b2 b3 n0 h
      omega
    apply t2 h
    linear_combination even - (z0 e).1
  have nt3 : (S x 4 3).card ≠ 2 := by
    intro h
    have e : (S x 4 1).card = 0 := by
      clear * - hw b0 b1 b2 b3 n1 h
      omega
    apply t3 h
    linear_combination odd - (z1 e).1
  exact impossible4 hw b0 b1 b2 b3 n0 n1 n2 n3 nt0 nt1 nt2 nt3 a0 a1 a2 a3 anyS

open Bridge LB in
lemma LB.repDvd {n : ℕ} [NeZero n] {x : Fin n → (ZMod p)} {g : (ZMod p)[X]}
    (hg : g ∣ X^n-1) (hx : x ∈ codeOf (foldN n g)) : g ∣ reprN x := by
  apply (mem_iff hg (repr_lt x)).mp
  rwa [sectionN]

open Bridge LB in
lemma LB.split3 (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) :
    (X^3-1 : (ZMod p)[X]) = (X-1)*(X-C w)*(X-C (w^2)) := by
  have h : w^2+w+1=0 := by
    apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1)=0 by
      linear_combination hw.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr (hw.ne_one (by decide))
  have t := congrArg (C : (ZMod p) →+* (ZMod p)[X]) h
  have u := congrArg (C : (ZMod p) →+* (ZMod p)[X]) hw.pow_eq_one
  simp only [map_pow,map_add,map_zero,map_one] at t u
  rw [map_pow]
  linear_combination X*(X-1)*t - (X-1)*u

open Bridge LB in
lemma LB.eqChar (m : ℕ) : ((X:(ZMod p)[X])^(m*p)-1) = (X^m-1)^p := by
  rw [pow_mul,sub_pow_char,one_pow]

open Bridge LB in
theorem LB.lower10 (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) (r : ℕ)
    (hr : 3 ≤ r) (hm : r+1 ≤ p) [NeZero (3*p)]
    (x : Fin (3*p) → (ZMod p)) (hx : x ∈ codeOf (gen3p (n:=3*p) r 1 1 w)) (hne : x ≠ 0) :
    7 ≤ pairWeight x := by
  have hmin := minPrime w hw
  have hfold := fold3 (n:=3*p) (by omega) r 1 1 w
  simp only [pow_one] at hfold
  rw [←hfold] at hx
  have g : ((X-1)^r*(X-C w)*(X-C (w^2))) ∣ reprN x := by
    refine repDvd ?_ hx
    rw [eqChar,split3 w hw,mul_pow,mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega))
      (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega))
  have d0 : (X^3-1) ∣ reprN x := by
    rw [split3 w hw]
    exact dvd_trans (mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by omega))
        (dvd_refl _)) (dvd_refl _)) g
  have d3 : (X-1)^3 ∣ reprN x :=
    (pow_dvd_pow _ hr).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans g))
  apply count3 x (Nat.coprime_of_lt_prime (by decide) (by omega) Fact.out).symm hmin hne
  · intro i hi
    apply zeroM (by decide : 0 < 3) _ hi
    simpa using d0
  · apply zeroM (by decide : 0 < 1) _ (by decide)
    simp only [pow_one]
    exact (pow_dvd_pow _ (by decide : 1+1 ≤ 3)).trans d3
  · apply zeroM (by decide : 0 < 1) _ (by decide)
    simpa using d3

open Bridge LB in
theorem LB.lower16 (ho : Odd p) (hp : 3 ≤ p) [NeZero (4*p)]
    (x : Fin (4*p) → (ZMod p)) (hx : x ∈ codeOf (genC2 (n:=4*p) (p:=p))) (hne : x ≠ 0) :
    8 ≤ pairWeight x := by
  rw [←fold4 (by omega)] at hx
  have g : ((X-1)^3*(X+1)^2*(X^2+1)) ∣ reprN x := by
    refine repDvd ?_ hx
    rw [eqChar,show (X^4-1 : (ZMod p)[X])=(X-1)*(X+1)*(X^2+1) by ring,mul_pow,mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ hp)
      (pow_dvd_pow _ (by omega))) (dvd_pow_self _ (by omega))
  have d0 : X^4-1 ∣ reprN x := by
    rw [show (X^4-1 : (ZMod p)[X])=(X-1)*(X+1)*(X^2+1) by ring]
    exact dvd_trans (mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by decide))
      (dvd_pow_self _ (by decide))) (dvd_refl _)) g
  have d3 : (X-1)^3 ∣ reprN x := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans g)
  have d2 : (X^2-1)^2 ∣ reprN x := by
    rw [show (X^2-1 : (ZMod p)[X])=(X-1)*(X+1) by ring,mul_pow]
    exact (mul_dvd_mul (pow_dvd_pow _ (by decide : 2 ≤ 3)) (dvd_refl _)).trans ((dvd_mul_right _ _).trans g)
  have hc : Nat.Coprime 4 p := by
    have h : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      obtain ⟨k,hk⟩ := ho
      omega)
    exact h.pow_left 2
  apply count4 x hc hne
  · intro i hi
    apply zeroM (by decide : 0 < 4) _ hi
    simpa using d0
  · apply zeroM (by decide : 0 < 1) _ (by decide)
    simp only [pow_one]
    exact (pow_dvd_pow _ (by decide : 1+1 ≤ 3)).trans d3
  · apply zeroM (by decide : 0 < 1) _ (by decide)
    simpa using d3
  · intro i hi
    exact zeroM (by decide : 0 < 2) d2 hi

open Bridge in
theorem prove_snapshot_10 : snapshot_10 := by
  intro p inst hp ho w hw hn r hr hm
  exact ⟨LB.lower10 w hw r hr hm,Bridge.witness10 ho w hw r hr hm⟩

open Bridge in
theorem prove_snapshot_16 : snapshot_16 := by
  intro p inst hp ho hn
  have hmin : 3 ≤ p := by
    have ht := hp.two_le
    obtain ⟨k,h⟩ := ho
    omega
  obtain ⟨x,hx,hne,hle⟩ := Bridge.witness16 hmin
  exact ⟨LB.lower16 ho hmin, x,hx,hne, le_antisymm hle (LB.lower16 ho hmin x hx hne)⟩

open Bridge in
theorem refute_snapshot_8 : ¬ snapshot_8 := Bridge.mainRefutation

-- Scope9


open Bridge LB in
lemma Scope9.inclusion (w : (ZMod p)) (hw : IsPrimitiveRoot w 3) :
    Perm3.family (3*p) w 3 2 1 ⊆ Perm3.family (3*p) w 3 1 1 := by
  have hp := minPrime w hw
  unfold Perm3.family
  rw [← fold3 (by omega),← fold3 (by omega)]
  have e : (X-1)^3*(X-C w)^2*(X-C (w^2))^1 =
      (X-C w)*((X-1)^3*(X-C w)^1*(X-C (w^2))^1) := by ring
  rw [e,Bridge.mul]
  rintro x ⟨q,rfl⟩
  exact ⟨_,(Perm3.assoc _ _ _).symm⟩

open Bridge LB Scope9 in
theorem Scope9.lower231 (w : (ZMod p)) (hw : IsPrimitiveRoot w 3)
    (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ Perm3.family (3*p) w 2 3 1) (hne : x ≠ 0) :
    7 ≤ pairWeight x := by
  have hp := minPrime w hw
  have hn : 1 < 3*p := by omega
  have r := Perm3.cyclic hn hw.pow_eq_one
    (by rw [pow_mul,hw.pow_eq_one,one_pow]) 2 3 1
  obtain ⟨T,ht,wt,σ,a,hs,ha,e⟩ := r.trans (Perm3.reflect hn hw.pow_eq_one 3 1 2)
  have hT : T x ∈ Perm3.family (3*p) w 3 2 1 := ht ▸ Set.mem_image_of_mem T hx
  have ne : T x ≠ 0 := by
    intro z
    apply hne
    funext j
    obtain ⟨i,rfl⟩ := hs.surjective j
    have h := e x i
    rw [z,Pi.zero_apply] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ha i)
  rw [←wt]
  exact lower10 w hw 3 (by decide) (by omega) _ (inclusion w hw hT) ne

open Bridge LB Scope9 in
theorem Scope9.wide_reading_fails : ¬ snapshot_9 := by
  intro h
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hw : IsPrimitiveRoot (2 : ZMod 7) 3 := by
    refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) ?_
    intro i hi hi'
    have : i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl <;> decide
  have d := (h 7 (by decide) ⟨3,rfl⟩ 2 hw (by infer_instance)).2.2.2
    3 1 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨x,hx,hne,he⟩ := d.2
  have hge := lower231 _ hw x hx hne
  omega

open Bridge LB Scope9 in
lemma Scope9.bound6 {x : (Fin (3*p) → (ZMod p))} (hp : 7 ≤ p) (hne : x ≠ 0)
    (hz : ∀ i < 3, M x 3 i 0 = 0) (h1 : M x 1 0 1 = 0) : 6 ≤ pairWeight x := by
  have hc := (Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) (by omega : 3 < p) Fact.out).symm
  have hm : 3 ∣ 3*p := dvd_mul_right _ _
  by_contra! hw
  rw [splitWeight x (by decide : 0 < 3)] at hw
  rw [combine x (one_dvd 3) (by decide)] at h1
  norm_num [sum_range_succ] at hw h1
  obtain ⟨n0,z0,t0,_⟩ := sizes hc (hz 0 (by decide))
  obtain ⟨n1,z1,t1,_⟩ := sizes hc (hz 1 (by decide))
  obtain ⟨n2,z2,t2,_⟩ := sizes hc (hz 2 (by decide))
  have b0 := bounds x (by decide : 0 < 3) hm (by decide : 0 < 3)
  have b1 := bounds x (by decide : 0 < 3) hm (by decide : 1 < 3)
  have b2 := bounds x (by decide : 0 < 3) hm (by decide : 2 < 3)
  norm_num at b0 b1 b2
  obtain ⟨i,hi,h⟩ := nonempty x (by decide : 0 < 3) hne
  interval_cases i
  · apply t0 (by omega)
    linear_combination h1 - (z1 (by omega)).1 - (z2 (by omega)).1
  · apply t1 (by omega)
    linear_combination h1 - (z0 (by omega)).1 - (z2 (by omega)).1
  · apply t2 (by omega)
    linear_combination h1 - (z0 (by omega)).1 - (z1 (by omega)).1

open Bridge LB Scope9 in
lemma Scope9.coord (x : (Fin (3*p) → (ZMod p))) (k : ℕ) (r : Fin 3) :
    foldN 3 (euler^[k] (reprN x)) r = M x 3 r.val k := by
  rw [moment,map_sum]
  simp only [Finset.sum_apply,Bridge.mono,Fin.ext_iff,Fin.val_natCast]
  unfold M S
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [h,eq_comm]

open Bridge LB Scope9 in
lemma Scope9.rec3 {x : (Fin (3*p) → (ZMod p))} {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (k : ℕ)
    (h : ((X-1)*(X-C w))^(k+1) ∣ reprN x) {r : ℕ} (hr : r<3) :
    M x 3 r k = w^2 * M x 3 ((r+1)%3) k := by
  let f := euler^[k] (reprN x)
  obtain ⟨q,hq⟩ := divMoment k h
  have hd : (X^3-1) ∣ (X-C (w^2))*f := by
    refine ⟨q,?_⟩
    unfold f
    rw [hq,split3 w hw]
    ring
  have z : foldN 3 ((X-C (w^2))*f) = 0 := by
    obtain ⟨u,hu⟩ := hd
    rw [hu,Bridge.mul,vanish]
    ext i
    simp [conv]
  have fm : foldN 3 (X : (ZMod p)[X]) = Perm3.delta 1 1 := by
    rw [←monomial_one_one_eq_X]
    funext i
    rw [mono]
    simp [Perm3.delta]
  have fc : foldN 3 (C (w^2)) = Perm3.delta 0 (w^2) := by
    change foldN 3 (monomial 0 (w^2)) = _
    funext i
    rw [mono]
    simp [Perm3.delta]
  rw [sub_mul,map_sub,sub_eq_zero,Bridge.mul,Bridge.mul,fm,fc] at z
  let i : Fin 3 := ⟨r,hr⟩
  have e := congrFun z (i+1)
  rw [Perm3.applyDelta,Perm3.applyDelta,add_sub_cancel_right,one_mul,sub_zero] at e
  unfold f at e
  rw [coord,coord] at e
  exact e

open Bridge LB Scope9 in
lemma Scope9.fromRec {x : (Fin (3*p) → (ZMod p))} {w : (ZMod p)} (hp : 7 ≤ p) (hne : x ≠ 0)
    (rec0 : ∀ r < 3, M x 3 r 0 = w^2*M x 3 ((r+1)%3) 0)
    (rec1 : ∀ r < 3, M x 3 r 1 = w^2*M x 3 ((r+1)%3) 1)
    (glob : M x 1 0 1 = 0) : 6 ≤ pairWeight x := by
  have hd : 3 ∣ 3*p := dvd_mul_right _ _
  by_contra! h
  have hsum := splitWeight x (by decide : 0 < 3)
  norm_num [sum_range_succ] at hsum
  have sm : ∃ r < 3, (P x 3 r).card ≤ 1 := by
    by_contra! he
    have a := he 0 (by decide)
    have b := he 1 (by decide)
    have c := he 2 (by decide)
    omega
  obtain ⟨r,hr,hp1⟩ := sm
  have hz : M x 3 r 0 = 0 := by
    by_contra hn
    have nxt : M x 3 ((r+1)%3) 0 ≠ 0 := by
      intro e
      apply hn
      rw [rec0 r hr,e,mul_zero]
    have pos (i : ℕ) (hi : M x 3 i 0 ≠ 0) : (S x 3 i).Nonempty := by
      by_contra hem
      apply hi
      simp [M,not_nonempty_iff_eq_empty.mp hem]
    obtain ⟨j,hj⟩ := pos r hn
    have eq : P x 3 r = {j} := eq_singleton_iff_unique_mem.mpr
      ⟨leftSub x 3 r hj,fun i hi => card_le_one.mp hp1 i hi j (leftSub x 3 r hj)⟩
    have e : S x 3 r = {j} := by
      apply eq_of_subset_of_card_le
      · rw [←eq]; exact leftSub _ _ _
      · simpa using card_pos.mpr (pos r hn)
    have u : S x 3 ((r+1)%3) = {finRotate _ j} := by
      apply eq_of_subset_of_card_le
      · simpa only [eq,image_singleton] using rightSub x (by decide : 0 < 3) hd hr
      · simpa using card_pos.mpr (pos _ nxt)
    have f := rec0 r hr
    have g := rec1 r hr
    simp only [M,e,u,sum_singleton,pow_zero,pow_one,mul_one,rotate_cast (dvd_mul_left p 3)] at f g
    apply (inS.mp hj).1
    linear_combination ((j.val:(ZMod p))+1)*f - g
  have hzero : ∀ i < 3, M x 3 i 0 = 0 := by
    have a := rec0 0 (by decide)
    have b := rec0 1 (by decide)
    have c := rec0 2 (by decide)
    norm_num at a b c
    have h0 : M x 3 0 0 = 0 := by
      interval_cases r
      · exact hz
      · rw [a,hz,mul_zero]
      · rw [a,b,hz,mul_zero,mul_zero]
    have h2 : M x 3 2 0 = 0 := by rw [c,h0,mul_zero]
    intro i hi
    interval_cases i
    · exact h0
    · rw [b,h2,mul_zero]
    · exact h2
  apply h.not_ge
  apply bound6 hp hne hzero
  exact glob

open Bridge LB Scope9 in
lemma Scope9.lower220 {w : (ZMod p)} (hw : IsPrimitiveRoot w 3)
    (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ Perm3.family (3*p) w 2 2 0) (hne : x ≠ 0) :
    6 ≤ pairWeight x := by
  have hp := minPrime w hw
  unfold Perm3.family at hx
  rw [←fold3 (by omega),pow_zero,mul_one,←mul_pow] at hx
  have d : ((X-1)*(X-C w))^2 ∣ reprN x := by
    refine repDvd ?_ hx
    rw [eqChar,split3 w hw,mul_pow _ _ p]
    exact (pow_dvd_pow _ (by omega : 2 ≤ p)).trans (dvd_mul_right _ _)
  have rec0 := fun r hr => rec3 (x:=x) hw 0 ((pow_dvd_pow _ (by decide : 0+1 ≤ 2)).trans d) (r:=r) hr
  have rec1 := fun r hr => rec3 (x:=x) hw 1 d (r:=r) hr
  apply fromRec hp hne rec0 rec1
  apply zeroM (by decide : 0 < 1) _ (by decide)
  rw [pow_one]
  exact (pow_dvd_pow_of_dvd (dvd_mul_right _ _) 2).trans d

open Bridge LB Scope9 in
theorem Scope9.ordered_fourth {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (a b : ℕ)
    (ha : a ≤ 2) (hb : b ≤ a) (hs : 2 ≤ a+b) :
    pairMinEq (codeOf (gen3p (n:=3*p) 2 a b w)) 6 := by
  have hp := minPrime w hw
  have hf := fold3 (n:=3*p) (by omega) 2 a b w
  let g : (ZMod p)[X] := (X-1)^2*(X-C w)^a*(X-C (w^2))^b
  have lower (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ codeOf (gen3p (n:=3*p) 2 a b w)) (hne : x ≠ 0) :
      6 ≤ pairWeight x := by
    by_cases he : b = 0
    · have : a=2 := by omega
      subst a; subst b
      exact lower220 hw x hx hne
    rw [←hf] at hx
    have dg : g ∣ reprN x := by
      refine repDvd ?_ hx
      rw [eqChar,split3 w hw,mul_pow _ _ p,mul_pow _ _ p]
      exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega : 2≤p))
        (pow_dvd_pow _ (by omega : a≤p))) (pow_dvd_pow _ (by omega : b≤p))
    apply bound6 hp hne
    · intro i hi
      apply zeroM (by decide : 0 < 3) _ hi
      rw [pow_one,split3 w hw]
      exact dvd_trans (mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by decide : 2 ≠ 0))
        (dvd_pow_self _ (by omega : a ≠ 0))) (dvd_pow_self _ he)) dg
    · apply zeroM (by decide : 0 < 1) _ (by decide)
      rw [pow_one]
      exact dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) dg)
  refine ⟨lower,?_⟩
  let f : (ZMod p)[X] := (X^3-1)^2
  have div : g ∣ f := by
    unfold f
    rw [split3 w hw,mul_pow,mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ ha)) (pow_dvd_pow _ (by omega : b≤2))
  have mem := member (n:=3*p) div
  unfold g at mem
  rw [hf] at mem
  have exp : f = X^6 - X^3 - X^3 + 1 := by unfold f; ring
  have hl : f.natDegree < 3*p := by
    apply lt_of_le_of_lt _ (by omega : 6 < 3*p)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [exp]
    simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_one]
    split_ifs <;> first | omega | ring
  have ne : foldN (3*p) f ≠ 0 := by
    apply nz hl
    intro h
    have e := congrArg (fun u : (ZMod p)[X] => u.coeff 0) h
    rw [exp] at e
    norm_num [coeff_X_pow] at e
  refine ⟨_,mem,ne,le_antisymm ?_ (lower _ mem ne)⟩
  apply le_trans (pairWeight_le_two_mul_supportCard _)
  let s : Finset (Fin (3*p)) := {⟨0,by omega⟩,⟨3,by omega⟩,⟨6,by omega⟩}
  have hc : s.card ≤ 3 := by
    unfold s
    have ins {i : Fin (3*p)} {t : Finset (Fin (3*p))} {k : ℕ} (h : t.card ≤ k) :
        (insert i t).card ≤ k+1 := le_trans (card_insert_le _ _) (Nat.succ_le_succ h)
    apply ins; apply ins; simp
  have sub : (univ.filter (fun i => foldN (3*p) f i ≠ 0)) ⊆ s := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [small hl,exp] at hi'
    simp only [s,mem_insert,mem_singleton,Fin.ext_iff]
    by_contra! h
    apply hi'
    simp only [coeff_add,coeff_sub,coeff_X_pow,coeff_one,ite_eq_right h.1,ite_eq_right h.2.1,ite_eq_right h.2.2]
    ring
  exact Nat.mul_le_mul_left 2 ((card_le_card sub).trans hc)

-- Remaining3


theorem claim_3_mul_eval_derivative_binom {p : ℕ} (α A B : ZMod p) (u v : ℕ) :
    α * (Polynomial.derivative
      (Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v)).eval α =
      A * (u : ZMod p) * α ^ u + B * (v : ZMod p) * α ^ v := by
  rcases u with _ | u <;> rcases v with _ | v <;>
    simp [Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow] <;> ring

theorem claim_3_binomial_spacing {p l u v : ℕ} {ω α A B : ZMod p}
    [Fact p.Prime] (hp : Nat.Prime p) (hodd : Odd p) (hl : 2 < l)
    (hω : IsPrimitiveRoot ω l) (hα0 : α ≠ 0) (hA : A ≠ 0) (huv : u ≤ v)
    (h1 : (Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v).eval 1 = 0)
    (hm1 : (Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v).eval (-1) = 0)
    (hωe : (Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v).eval ω = 0)
    (hαe : (Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v).eval α = 0)
    (hdα : (Polynomial.derivative
      (Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v)).eval α = 0) :
    (if l % 2 = 0 then l * p else 2 * l * p) ∣ v - u := by
  have hp1 : 1 < p := hp.one_lt
  have hω0 : ω ≠ 0 := by
    intro hω0
    have hpow : ω ^ l = 1 := hω.1
    rw [hω0, zero_pow (by omega : l ≠ 0)] at hpow
    exact zero_ne_one hpow
  have e1 : A + B = 0 := by simpa using h1
  have hB : B = -A := eq_neg_of_add_eq_zero_left ((add_comm B A).trans e1)
  have em : A * (-1) ^ u + B * (-1) ^ v = 0 := by simpa using hm1
  have eω : A * ω ^ u + B * ω ^ v = 0 := by simpa using hωe
  have eα : A * α ^ u + B * α ^ v = 0 := by simpa using hαe
  have hd : A * (u : ZMod p) * α ^ u + B * (v : ZMod p) * α ^ v = 0 := by
    rw [← claim_3_mul_eval_derivative_binom]
    rw [hdα, mul_zero]
  have hkey : A * ((v : ZMod p) - (u : ZMod p)) * α ^ u = 0 := by
    linear_combination (v : ZMod p) * eα - hd
  have hcast : (v : ZMod p) = (u : ZMod p) := by
    rcases mul_eq_zero.mp hkey with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hA
      · exact sub_eq_zero.mp h
    · exact absurd h (pow_ne_zero u hα0)
  have hpdvd : p ∣ v - u := by
    apply (CharP.cast_eq_zero_iff (ZMod p) p (v - u)).mp
    rw [Nat.cast_sub huv]
    exact sub_eq_zero.mpr hcast
  have hnegpow : (-1 : ZMod p) ^ u = (-1) ^ v := by
    have hz : A * ((-1) ^ u - (-1) ^ v) = 0 := by
      rw [hB] at em
      linear_combination em
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hA
    · exact sub_eq_zero.mp h
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h
    have hpdvd2 : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdvd2
    obtain ⟨k, hk⟩ := hodd
    omega
  have hdvd2 : 2 ∣ v - u := by
    rcases Nat.even_or_odd u with hu | hu <;> rcases Nat.even_or_odd v with hv | hv
    · obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      refine ⟨b - a, ?_⟩
      omega
    · exfalso
      rw [hu.neg_one_pow, hv.neg_one_pow] at hnegpow
      exact hne hnegpow
    · exfalso
      rw [hu.neg_one_pow, hv.neg_one_pow] at hnegpow
      exact hne hnegpow.symm
    · obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      refine ⟨b - a, ?_⟩
      omega
  have hωpow : ω ^ u = ω ^ v := by
    have hz : A * (ω ^ u - ω ^ v) = 0 := by
      rw [hB] at eω
      linear_combination eω
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h hA
    · exact sub_eq_zero.mp h
  have hωd : ω ^ (v - u) = 1 := by
    have hv_eq : v = u + (v - u) := (Nat.add_sub_cancel' huv).symm
    have hcan : ω ^ u * ω ^ (v - u) = ω ^ u * 1 := by
      rw [mul_one, ← pow_add, ← hv_eq]
      exact hωpow.symm
    exact mul_left_cancel₀ (pow_ne_zero u hω0) hcan
  have hldvd : l ∣ v - u := hω.dvd_of_pow_eq_one _ hωd
  have hωpm1 : ω ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hω0
  have hldvdpm1 : l ∣ p - 1 := hω.dvd_of_pow_eq_one _ hωpm1
  have hpl : ¬ p ∣ l := by
    intro hpld
    exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p - 1) (by omega : p-1 < p)
      (dvd_trans hpld hldvdpm1)
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num) h
    obtain ⟨k, hk⟩ := hodd
    omega
  have hnotlcm : ¬ p ∣ Nat.lcm 2 l := by
    intro h
    have hdiv : p ∣ 2 * l :=
      dvd_trans h (Nat.lcm_dvd (dvd_mul_right 2 l) (dvd_mul_left l 2))
    rcases hp.dvd_mul.mp hdiv with h | h
    · exact hp2 h
    · exact hpl h
  have hcop : Nat.Coprime (Nat.lcm 2 l) p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr hnotlcm
  have hlcm_dvd : Nat.lcm 2 l ∣ v - u := Nat.lcm_dvd hdvd2 hldvd
  have hmul : Nat.lcm 2 l * p ∣ v - u :=
    hcop.mul_dvd_of_dvd_of_dvd hlcm_dvd hpdvd
  by_cases hlpar : l % 2 = 0
  · rw [if_pos hlpar]
    have h2l : 2 ∣ l := Nat.dvd_of_mod_eq_zero hlpar
    have hlcm_eq : Nat.lcm 2 l = l := Nat.lcm_eq_right h2l
    rwa [hlcm_eq] at hmul
  · rw [if_neg hlpar]
    have hodd_l : Odd l := by
      rw [Nat.odd_iff]
      omega
    have hcop2l : Nat.Coprime 2 l := by
      rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
      exact hlpar
    have hlcm_eq : Nat.lcm 2 l = 2 * l := hcop2l.lcm_eq_mul
    rwa [hlcm_eq] at hmul

-- Tri2C3


theorem tri3_exists_mem_pairWeight_le_six {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hn : 5 < n) {g : (ZMod p)[X]} (hg : g ≠ 0) (hd : g.natDegree ≤ 4) :
    ∃ x ∈ codeOf (Bridge.foldN n g), x ≠ 0 ∧ pairWeight x ≤ 6 := by
  have hdeg : g.natDegree < n := lt_of_le_of_lt hd (by omega)
  refine ⟨Bridge.foldN n g, Bridge.member (dvd_refl g), Bridge.nz hdeg hg, ?_⟩
  let S : Finset (Fin n) :=
    (Finset.univ : Finset (Fin 5)).image
        (fun j : Fin 5 => (⟨j.val, lt_of_lt_of_le j.isLt (by omega : 5 ≤ n)⟩ : Fin n))
      ∪ {⟨n - 1, by omega⟩}
  have hScard : S.card ≤ 6 := by
    have himg :
        ((Finset.univ : Finset (Fin 5)).image
          (fun j : Fin 5 => (⟨j.val, lt_of_lt_of_le j.isLt (by omega : 5 ≤ n)⟩ : Fin n))).card ≤ 5 :=
      le_trans Finset.card_image_le (by simp)
    calc S.card
        ≤ ((Finset.univ : Finset (Fin 5)).image
            (fun j : Fin 5 => (⟨j.val, lt_of_lt_of_le j.isLt (by omega : 5 ≤ n)⟩ : Fin n))).card
          + ({⟨n - 1, by omega⟩} : Finset (Fin n)).card := Finset.card_union_le _ _
      _ ≤ 5 + 1 := Nat.add_le_add himg (by simp)
      _ = 6 := rfl
  have hmem : ∀ i : Fin n, i.val ≤ 4 → i ∈ S := by
    intro i hi
    refine Finset.mem_union_left _ ?_
    refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  have hsub :
      (Finset.univ.filter fun i =>
        (Bridge.foldN n g i, cycShift (Bridge.foldN n g) i) ≠ (0, 0)) ⊆ S := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne_or : Bridge.foldN n g i ≠ 0 ∨ cycShift (Bridge.foldN n g) i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hi (by simp [hcon.1, hcon.2])
    rcases hne_or with h | h
    · have hcoeff : g.coeff i.val ≠ 0 := by
        rwa [Bridge.small hdeg i] at h
      have hle : i.val ≤ 4 := le_trans (Polynomial.le_natDegree_of_ne_zero hcoeff) hd
      exact hmem i hle
    · have hshift : cycShift (Bridge.foldN n g) i = g.coeff ((i.val + 1) % n) :=
        Bridge.small hdeg _
      rw [hshift] at h
      have hle : (i.val + 1) % n ≤ 4 :=
        le_trans (Polynomial.le_natDegree_of_ne_zero h) hd
      by_cases htop : i.val + 1 = n
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_singleton]
        exact Fin.ext (by simp; omega)
      · have hmod : (i.val + 1) % n = i.val + 1 :=
          Nat.mod_eq_of_lt (by have := i.isLt; omega)
        rw [hmod] at hle
        exact hmem i (by omega)
  calc pairWeight (Bridge.foldN n g)
      = (Finset.univ.filter fun i =>
          (Bridge.foldN n g i, cycShift (Bridge.foldN n g) i) ≠ (0, 0)).card := rfl
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 6 := hScard

theorem tri3_fold_genLp {p n : ℕ} [Fact p.Prime] [NeZero n] (hn : 1 < n)
    (r1 r2 r3 : ℕ) (ω : ZMod p) :
    Bridge.foldN n
        (((Polynomial.X - 1) ^ r1 * (Polynomial.X + 1) ^ r2) *
          (Polynomial.X - Polynomial.C ω) ^ r3 : (ZMod p)[X])
      = genLp (n := n) r1 r2 r3 ω := by
  have hsub1 : Bridge.foldN n (Polynomial.X - 1 : (ZMod p)[X]) = vecXSub 1 := by
    have h := Bridge.foldSub hn (1 : ZMod p)
    simpa using h
  simp [Bridge.mul, Bridge.powN, hsub1, Bridge.foldAdd hn, Bridge.foldSub hn ω, genLp]

theorem tri3_exists_of_sum_eq_four {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hn : 5 < n) (r1 r2 r3 : ℕ) (hsum : r1 + r2 + r3 = 4) (ω : ZMod p) :
    ∃ x ∈ codeOf (genLp (n := n) r1 r2 r3 ω), x ≠ 0 ∧ pairWeight x ≤ 6 := by
  have hX1 : (Polynomial.X - 1 : (ZMod p)[X]) ≠ 0 := by
    have e : (Polynomial.X - 1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C (1 : ZMod p) := by
      simp
    rw [e]
    exact Polynomial.X_sub_C_ne_zero _
  have hX2 : (Polynomial.X + 1 : (ZMod p)[X]) ≠ 0 := by
    have e : (Polynomial.X + 1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C (-1 : ZMod p) := by
      simp
    rw [e]
    exact Polynomial.X_sub_C_ne_zero _
  have hXω : (Polynomial.X - Polynomial.C ω : (ZMod p)[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hp1ne : ((Polynomial.X - 1 : (ZMod p)[X]) ^ r1) ≠ 0 := pow_ne_zero _ hX1
  have hp2ne : ((Polynomial.X + 1 : (ZMod p)[X]) ^ r2) ≠ 0 := pow_ne_zero _ hX2
  have hp3ne : ((Polynomial.X - Polynomial.C ω : (ZMod p)[X]) ^ r3) ≠ 0 := pow_ne_zero _ hXω
  have hp12ne :
      (((Polynomial.X - 1) ^ r1 * (Polynomial.X + 1) ^ r2) : (ZMod p)[X]) ≠ 0 :=
    mul_ne_zero hp1ne hp2ne
  have hg0 :
      (((Polynomial.X - 1) ^ r1 * (Polynomial.X + 1) ^ r2) *
        (Polynomial.X - Polynomial.C ω) ^ r3 : (ZMod p)[X]) ≠ 0 :=
    mul_ne_zero hp12ne hp3ne
  have hd1 : ((Polynomial.X - 1 : (ZMod p)[X]) ^ r1).natDegree = r1 := by
    have e : (Polynomial.X - 1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C (1 : ZMod p) := by
      simp
    calc ((Polynomial.X - 1 : (ZMod p)[X]) ^ r1).natDegree
        = r1 * (Polynomial.X - 1 : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow _ _
      _ = r1 := by rw [e, Polynomial.natDegree_X_sub_C, mul_one]
  have hd2 : ((Polynomial.X + 1 : (ZMod p)[X]) ^ r2).natDegree = r2 := by
    have e : (Polynomial.X + 1 : (ZMod p)[X]) = Polynomial.X - Polynomial.C (-1 : ZMod p) := by
      simp
    calc ((Polynomial.X + 1 : (ZMod p)[X]) ^ r2).natDegree
        = r2 * (Polynomial.X + 1 : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow _ _
      _ = r2 := by rw [e, Polynomial.natDegree_X_sub_C, mul_one]
  have hd3 : ((Polynomial.X - Polynomial.C ω : (ZMod p)[X]) ^ r3).natDegree = r3 := by
    calc ((Polynomial.X - Polynomial.C ω : (ZMod p)[X]) ^ r3).natDegree
        = r3 * (Polynomial.X - Polynomial.C ω : (ZMod p)[X]).natDegree :=
          Polynomial.natDegree_pow _ _
      _ = r3 := by rw [Polynomial.natDegree_X_sub_C, mul_one]
  have hdeq :
      (((Polynomial.X - 1) ^ r1 * (Polynomial.X + 1) ^ r2) *
        (Polynomial.X - Polynomial.C ω) ^ r3 : (ZMod p)[X]).natDegree
        = r1 + r2 + r3 := by
    rw [Polynomial.natDegree_mul hp12ne hp3ne, Polynomial.natDegree_mul hp1ne hp2ne,
      hd1, hd2, hd3]
  rw [hsum] at hdeq
  have hdle :
      (((Polynomial.X - 1) ^ r1 * (Polynomial.X + 1) ^ r2) *
        (Polynomial.X - Polynomial.C ω) ^ r3 : (ZMod p)[X]).natDegree ≤ 4 :=
    le_of_eq hdeq
  obtain ⟨x, hxmem, hx0, hxw⟩ := tri3_exists_mem_pairWeight_le_six hn hg0 hdle
  rw [tri3_fold_genLp (by omega : 1 < n) r1 r2 r3 ω] at hxmem
  exact ⟨x, hxmem, hx0, hxw⟩

theorem tri3_genLp_upper {p l : ℕ} [Fact p.Prime] (hp : Nat.Prime p) (hodd : Odd p)
    (hl : 2 < l) (ω : ZMod p) [NeZero (if l % 2 = 0 then l * p else 2 * l * p)] :
    (∃ x ∈ codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 2 1 1 ω),
        x ≠ 0 ∧ pairWeight x ≤ 6) ∧
    (∃ x ∈ codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 1 2 1 ω),
        x ≠ 0 ∧ pairWeight x ≤ 6) ∧
    (∃ x ∈ codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 1 1 2 ω),
        x ≠ 0 ∧ pairWeight x ≤ 6) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd
    have h2 := hp.two_le
    omega
  have hn5 : 5 < (if l % 2 = 0 then l * p else 2 * l * p) := by
    by_cases hpar : l % 2 = 0
    · rw [if_pos hpar]
      calc 5 < 3 * 3 := by norm_num
        _ ≤ l * p := Nat.mul_le_mul (by omega) hp3
    · rw [if_neg hpar]
      have hlp : 3 * 3 ≤ l * p := Nat.mul_le_mul (by omega) hp3
      calc 5 < 3 * 3 := by norm_num
        _ ≤ l * p := hlp
        _ ≤ 2 * l * p := by
          rw [mul_assoc]
          exact Nat.le_mul_of_pos_left _ (by norm_num)
  exact ⟨tri3_exists_of_sum_eq_four (n := if l % 2 = 0 then l * p else 2 * l * p) hn5 2 1 1
      (by norm_num) ω,
    tri3_exists_of_sum_eq_four (n := if l % 2 = 0 then l * p else 2 * l * p) hn5 1 2 1
      (by norm_num) ω,
    tri3_exists_of_sum_eq_four (n := if l % 2 = 0 then l * p else 2 * l * p) hn5 1 1 2
      (by norm_num) ω⟩

theorem tri3_one_segment_excluded {p : ℕ} [Fact p.Prime]
    {g f : (ZMod p)[X]} (hg : g.natDegree = 4) (hf : f ≠ 0) (hfd : f.natDegree ≤ 3) :
    ¬ g ∣ f := by
  intro hdvd
  have hle := Polynomial.natDegree_le_of_dvd hdvd hf
  rw [hg] at hle
  omega

-- Tri3C3


theorem tri3_trinomial_not_both_eval_zero {p : ℕ} [Fact p.Prime]
    (hp : Nat.Prime p) (hodd : Odd p)
    {A B D : ZMod p} (hA : A ≠ 0) (hB : B ≠ 0) (_hD : D ≠ 0)
    {u v t : ℕ} (hpar : (Even u ∧ Odd v) ∨ (Odd u ∧ Even v))
    {f : (ZMod p)[X]}
    (hf : f = Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ v
      + Polynomial.C D * Polynomial.X ^ t) :
    ¬ (f.eval 1 = 0 ∧ f.eval (-1) = 0) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd2 : p ∣ 2 :=
      (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by exact_mod_cast h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    obtain ⟨k, hk⟩ := hodd
    have hge := hp.two_le
    omega
  rintro ⟨h1, hm1⟩
  rw [hf] at h1 hm1
  have e1 : A + B + D = 0 := by simpa using h1
  have em : A * (-1) ^ u + B * (-1) ^ v + D * (-1) ^ t = 0 := by simpa using hm1
  have hs : (-1 : ZMod p) ^ v = -(-1) ^ u := by
    rcases hpar with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hu.neg_one_pow, hv.neg_one_pow]
  have ht_eq : (-1 : ZMod p) ^ t = (-1) ^ u ∨ (-1 : ZMod p) ^ t = -(-1) ^ u := by
    rcases Nat.even_or_odd u with hu | hu <;>
      rcases Nat.even_or_odd t with ht | ht <;>
      simp [hu.neg_one_pow, ht.neg_one_pow]
  rcases ht_eq with hts | hts
  · have hm2 : A - B + D = 0 := by
      have hz : (A - B + D) * (-1) ^ u = 0 := by
        rw [hs, hts] at em
        linear_combination em
      rcases mul_eq_zero.mp hz with h | h
      · exact h
      · exact absurd h (pow_ne_zero u (neg_ne_zero.mpr one_ne_zero))
    have h2B : (2 : ZMod p) * B = 0 := by linear_combination e1 - hm2
    rcases mul_eq_zero.mp h2B with h | h
    · exact h2ne h
    · exact hB h
  · have hm2 : A - B - D = 0 := by
      have hz : (A - B - D) * (-1) ^ u = 0 := by
        rw [hs, hts] at em
        linear_combination em
      rcases mul_eq_zero.mp hz with h | h
      · exact h
      · exact absurd h (pow_ne_zero u (neg_ne_zero.mpr one_ne_zero))
    have h2A : (2 : ZMod p) * A = 0 := by linear_combination e1 + hm2
    rcases mul_eq_zero.mp h2A with h | h
    · exact h2ne h
    · exact hA h

theorem tri3_adjacent_trinomial_not_both_eval_zero {p : ℕ} [Fact p.Prime]
    (hp : Nat.Prime p) (hodd : Odd p)
    {A B D : ZMod p} (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    {u t : ℕ}
    {f : (ZMod p)[X]}
    (hf : f = Polynomial.C A * Polynomial.X ^ u + Polynomial.C B * Polynomial.X ^ (u + 1)
      + Polynomial.C D * Polynomial.X ^ t) :
    ¬ (f.eval 1 = 0 ∧ f.eval (-1) = 0) := by
  apply tri3_trinomial_not_both_eval_zero hp hodd hA hB hD _ hf
  rcases Nat.even_or_odd u with hu | hu
  · exact Or.inl ⟨hu, hu.add_one⟩
  · exact Or.inr ⟨hu, hu.add_one⟩

-- Remaining9


theorem claim9PrimitiveFacts {p : ℕ} [Fact (Nat.Prime p)]
    {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) :
    ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 + ω + 1 = 0 ∧ (1 : ZMod p) + ω ≠ 0 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω0 : ω ≠ 0 := by
    rintro rfl
    simp at h3
  have hω1 : ω ≠ 1 := by
    intro h
    have hord : orderOf ω = 3 := hω.eq_orderOf.symm
    rw [h] at hord
    simp at hord
  have hsum : ω ^ 2 + ω + 1 = 0 := by
    have hfact : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have hexp : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      rw [hexp, h3, sub_self]
    rcases mul_eq_zero.mp hfact with h | h
    · exact (hω1 (eq_of_sub_eq_zero h)).elim
    · exact h
  have h1ω : (1 : ZMod p) + ω ≠ 0 := by
    intro hneg
    have hsq : ω ^ 2 = 0 := by
      calc
        ω ^ 2 = (ω ^ 2 + ω + 1) - (1 + ω) := by ring
        _ = 0 := by rw [hsum, hneg]; simp
    have hω0' : ω = 0 := by simpa using hsq
    exact hω0 hω0'
  exact ⟨hω0, hω1, hsum, h1ω⟩

theorem claim_9_aux_frobenius_sub_pow {p : ℕ} [Fact (Nat.Prime p)]
    (hodd : Odd p) (a : ZMod p) :
    ((X - C a) ^ p : Polynomial (ZMod p)) = X ^ p - C (a ^ p) := by
  rw [sub_pow_char, map_pow]

theorem claim_9_aux_pow_sub_dvd {p : ℕ} [Fact (Nat.Prime p)]
    (hodd : Odd p) (a : ZMod p) {r : ℕ} (hr : r ≤ p) :
    (X - C a) ^ r ∣ (X ^ p - C (a ^ p) : Polynomial (ZMod p)) := by
  rw [← claim_9_aux_frobenius_sub_pow hodd a]
  exact pow_dvd_pow _ hr

theorem claim_9_aux_first_candidate_dvd {p : ℕ} [Fact (Nat.Prime p)]
    (hodd : Odd p) (ω : ZMod p) {r2 : ℕ} (hr2 : r2 ≤ p) :
    (X - C ω) ^ r2 ∣ (X ^ p - C ω : Polynomial (ZMod p)) := by
  have h := claim_9_aux_pow_sub_dvd hodd ω hr2
  rwa [ZMod.pow_card ω] at h

theorem claim_9_aux_first_candidate_ne_zero {p : ℕ} [Fact p.Prime] (hp : 0 < p) (ω : ZMod p) :
    (X ^ p - C ω : Polynomial (ZMod p)) ≠ 0 := by
  intro h
  have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff p) h
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, hp.ne'] at hc

theorem claim_9_aux_sq_dvd_eval_and_derivative {p : ℕ} {a : ZMod p}
    {P : Polynomial (ZMod p)} (h : (X - C a) ^ 2 ∣ P) :
    P.eval a = 0 ∧ (derivative P).eval a = 0 := by
  obtain ⟨Q, rfl⟩ := h
  constructor
  · simp
  · simp [derivative_mul, derivative_pow, derivative_sub]

theorem claim_9_aux_third_candidate_dvd {p : ℕ} [Fact (Nat.Prime p)]
    (hodd : Odd p) (ω : ZMod p) {r1 r2 : ℕ} (h1 : r1 ≤ p) (h2 : r2 ≤ p) :
    ((X - 1) ^ r1 * (X - C ω) ^ r2 : Polynomial (ZMod p)) ∣
      (X ^ p - 1) * (X ^ p - C ω) := by
  have h1' := claim_9_aux_pow_sub_dvd hodd (1 : ZMod p) h1
  have h2' := claim_9_aux_pow_sub_dvd hodd ω h2
  have hdvd := mul_dvd_mul h1' h2'
  simpa [Polynomial.C_1, ZMod.pow_card] using hdvd

theorem claim_9_aux_third_candidate_eq_monomial {p : ℕ} (ω : ZMod p) :
    ((X ^ p - 1) * (X ^ p - C ω) : Polynomial (ZMod p)) =
      monomial (p + p) 1 - monomial p (1 + ω) + monomial 0 ω := by
  have hexp :
      ((X ^ p - 1) * (X ^ p - C ω) : Polynomial (ZMod p)) =
        X ^ p * X ^ p - C (1 + ω) * X ^ p + C ω := by rw [map_add,map_one]; ring
  rw [hexp, ← pow_add, C_mul_X_pow_eq_monomial,monomial_one_right_eq_X_pow,monomial_zero_left]

theorem claim_9_aux_third_candidate_coeff_ne_zero {p : ℕ} [Fact (Nat.Prime p)]
    (hp : Nat.Prime p) {ω : ZMod p} (hω : IsPrimitiveRoot ω 3) :
    (monomial (p + p) 1 - monomial p (1 + ω) + monomial 0 ω :
      Polynomial (ZMod p)).coeff 0 ≠ 0 ∧
    (monomial (p + p) 1 - monomial p (1 + ω) + monomial 0 ω :
      Polynomial (ZMod p)).coeff p ≠ 0 ∧
    (monomial (p + p) 1 - monomial p (1 + ω) + monomial 0 ω :
      Polynomial (ZMod p)).coeff (p + p) ≠ 0 := by
  obtain ⟨hω0, -, -, h1ω⟩ := claim9PrimitiveFacts hω
  have hp0 : p ≠ 0 := hp.pos.ne'
  have h0p : (0 : ℕ) ≠ p := Ne.symm hp0
  have hpp0 : p + p ≠ 0 := by
    have hpos := hp.pos
    omega
  have hp_ne_pp : p ≠ p + p := by
    have hpos := hp.pos
    omega
  have hpp_ne_p : p + p ≠ p := by
    have hpos := hp.pos
    omega
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [coeff_add,coeff_sub,coeff_monomial,Finsupp.single_apply] <;>
    split_ifs <;> first | omega | (simp only [sub_zero, zero_sub, add_zero, zero_add, neg_ne_zero] <;> assumption) | simp

-- ReviewTri3C9


theorem tri9_first_upper {p : ℕ} [Fact p.Prime] [NeZero (3 * p)]
    (ho : Odd p) (ω : ZMod p) (hw : IsPrimitiveRoot ω 3)
    (r : ℕ) (hr : 2 ≤ r) (hm : r + 1 ≤ p) :
    ∃ x ∈ codeOf (gen3p (n := 3 * p) 0 r 0 ω), x ≠ 0 ∧ pairWeight x ≤ 4 := by
  have hp7 : 7 ≤ p := Bridge.minPrime ω hw
  have hdvd : (Polynomial.X - Polynomial.C ω) ^ r ∣
      (Polynomial.X ^ p - Polynomial.C ω : Polynomial (ZMod p)) :=
    claim_9_aux_first_candidate_dvd ho ω (show r ≤ p by omega)
  have hne : (Polynomial.X ^ p - Polynomial.C ω : Polynomial (ZMod p)) ≠ 0 :=
    claim_9_aux_first_candidate_ne_zero (p := p) (by omega) ω
  have hdeg : (Polynomial.X ^ p - Polynomial.C ω :
      Polynomial (ZMod p)).natDegree < 3 * p := by
    calc
      (Polynomial.X ^ p - Polynomial.C ω :
          Polynomial (ZMod p)).natDegree
          ≤ max (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree
              (Polynomial.C ω : Polynomial (ZMod p)).natDegree :=
            Polynomial.natDegree_sub_le _ _
      _ = p := by simp
      _ < 3 * p := by omega
  have hgen :
      Bridge.foldN (3 * p)
          ((Polynomial.X - 1) ^ 0 * (Polynomial.X - Polynomial.C ω) ^ r *
            (Polynomial.X - Polynomial.C (ω ^ 2)) ^ 0) =
        gen3p (n := 3 * p) 0 r 0 ω :=
    Bridge.fold3 (n := 3 * p) (by omega) 0 r 0 ω
  have hmem :
      Bridge.foldN (3 * p)
          (Polynomial.X ^ p - Polynomial.C ω : Polynomial (ZMod p)) ∈
        codeOf (gen3p (n := 3 * p) 0 r 0 ω) := by
    rw [← hgen]
    simpa using Bridge.member (n := 3 * p) hdvd
  have hxne :
      Bridge.foldN (3 * p)
          (Polynomial.X ^ p - Polynomial.C ω : Polynomial (ZMod p)) ≠ 0 :=
    Bridge.nz hdeg hne
  have hcoeff0 : ∀ k : ℕ, k ≠ 0 → k ≠ p →
      (Polynomial.X ^ p - Polynomial.C ω :
        Polynomial (ZMod p)).coeff k = 0 := by
    intro k hk0 hkp
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      hk0, hkp, Ne.symm hkp]
  have hsupp :
      Finset.univ.filter
          (fun i : Fin (3 * p) =>
            Bridge.foldN (3 * p)
              (Polynomial.X ^ p - Polynomial.C ω :
                Polynomial (ZMod p)) i ≠ 0) ⊆
        {0, ⟨p, by omega⟩} := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Bridge.small hdeg i] at hi
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := by
        ext
        simp [h0]
      simp [hi0]
    · by_cases hpi : i.val = p
      · have hip : i = ⟨p, by omega⟩ := Fin.ext hpi
        simp [hip]
      · exact absurd (hcoeff0 i.val h0 hpi) hi.2
  have hcard :
      (Finset.univ.filter
          (fun i : Fin (3 * p) =>
            Bridge.foldN (3 * p)
              (Polynomial.X ^ p - Polynomial.C ω :
                Polynomial (ZMod p)) i ≠ 0)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsupp) (le_trans (Finset.card_insert_le _ _) (by simp))
  refine ⟨Bridge.foldN (3 * p)
      (Polynomial.X ^ p - Polynomial.C ω : Polynomial (ZMod p)),
    hmem, hxne, ?_⟩
  have hle := pairWeight_le_two_mul_supportCard
    (Bridge.foldN (3 * p)
      (Polynomial.X ^ p - Polynomial.C ω : Polynomial (ZMod p)))
  omega

open Bridge LB in
lemma HostNine.small_support {x : Fin n → (ZMod p)} (hn : 4 ≤ n) (hx : x ≠ 0)
    (hw : pairWeight x ≤ 3) :
    (univ.filter fun i => x i ≠ 0).card ≤ 2 := by
  let A := univ.filter fun i => x i ≠ 0
  let B := univ.filter fun i => (x i,cycShift x i) ≠ (0,0)
  have hs : A ⊆ B := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hi).2 (congrArg Prod.fst e)⟩
  change A.card ≤ 2
  change B.card ≤ 3 at hw
  by_contra! h
  have eq := eq_of_subset_of_card_le hs (by omega)
  have prev (i : Fin n) (hi : i ∈ A) : i-1 ∈ A := by
    rw [eq]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro he
    rw [cycShift_apply_finRotate,finRotate_apply,sub_add_cancel] at he
    exact (mem_filter.mp hi).2 (congrArg Prod.snd he)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have run (k : ℕ) : j - (k : Fin n) ∈ A := by
    induction k with
    | zero => simpa [A] using hj
    | succ k ih => rw [Nat.cast_succ,←sub_sub]; exact prev _ ih
  have full : A = univ := by
    apply eq_univ_of_forall
    intro i
    simpa using run (j-i).val
  rw [←eq,full,card_univ,Fintype.card_fin] at hw
  omega

open Bridge LB HostNine in
lemma HostNine.low {x : Fin n → (ZMod p)} (hn : 4 ≤ n) (hp : p ∣ n) (hx : x ≠ 0)
    (hd : (X-1)^2 ∣ reprN x) : 4 ≤ pairWeight x := by
  have mz := zeroM (x:=x) (k:=0) (by decide : 0 < 1)
    (by simpa using (dvd_pow_self (X-1 : (ZMod p)[X]) (by decide : 2 ≠ 0)).trans hd) (by decide : 0 < 1)
  have mo := zeroM (x:=x) (k:=1) (by decide : 0 < 1)
    (by simpa using hd) (by decide : 0 < 1)
  by_contra! hw
  have small := small_support hn hx (by omega : pairWeight x ≤ 3)
  let A := univ.filter fun i => x i ≠ 0
  let B := univ.filter fun i => (x i,cycShift x i) ≠ (0,0)
  have ea : S x 1 0 = A := by ext i; simp [S,A]; omega
  unfold M at mz mo
  rw [ea] at mz mo
  change A.card ≤ 2 at small
  have size : A.card = 2 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    have hj' : j ∈ A := mem_filter.mpr ⟨mem_univ _,hj⟩
    have pos := card_pos.mpr (show A.Nonempty from ⟨j,hj'⟩)
    by_contra h
    obtain ⟨u,hu⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have ju : j = u := by simpa [hu] using hj'
    subst u
    exact hj (by simpa [hu] using mz)
  have adjacent : ∃ i ∈ A, finRotate n i ∈ A := by
    by_contra! h
    let T := A.image (finRotate n).symm
    have dis : Disjoint A T := by
      rw [Finset.disjoint_left]
      intro i hi ht
      obtain ⟨j,hj,e⟩ := mem_image.mp ht
      exact h i hi (by rw [←e]; simpa using hj)
    have sub : A ∪ T ⊆ B := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro e
      rcases mem_union.mp hi with ha | ht
      · exact (mem_filter.mp ha).2 (congrArg Prod.fst e)
      obtain ⟨j,hj,ej⟩ := mem_image.mp ht
      have h0 : cycShift x i = 0 := congrArg Prod.snd e
      rw [cycShift_apply_finRotate,←ej,Equiv.apply_symm_apply] at h0
      exact (mem_filter.mp hj).2 h0
    have bound := card_le_card sub
    have tc : T.card = A.card := card_image_of_injective _ (finRotate n).symm.injective
    rw [card_union_of_disjoint dis,tc,size] at bound
    change B.card < 4 at hw
    omega
  obtain ⟨i,hi,hj⟩ := adjacent
  have ne : i ≠ finRotate n i := by
    intro e
    have v := rotate_cast (p:=p) hp i
    rw [←e] at v
    exact one_ne_zero (add_left_cancel (show (i.val:(ZMod p))+1 = i.val+0 by rw [add_zero]; exact v.symm))
  have e : A = {i,finRotate n i} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    · rw [size,card_eq_two.mpr ⟨i,finRotate n i,ne,rfl⟩]
  simp only [e,sum_pair ne,pow_zero,mul_one,pow_one,rotate_cast hp] at mz mo
  apply (mem_filter.mp hj).2
  linear_combination mo - (i.val:(ZMod p))*mz

open Bridge LB HostNine in
theorem HostNine.first (ho : Odd p) (w : (ZMod p)) (hw : IsPrimitiveRoot w 3)
    (r : ℕ) (hr : 2 ≤ r) (hm : r+1 ≤ p) [NeZero (3*p)] :
    pairMinEq (codeOf (gen3p (n:=3*p) 0 r 0 w)) 4 := by
  have hp := minPrime w hw
  have lower (x : Fin (3*p) → (ZMod p)) (hx : x ∈ codeOf (gen3p (n:=3*p) 0 r 0 w)) (hne : x ≠ 0) :
      4 ≤ pairWeight x := by
    have h0 : w ≠ 0 := by
      intro e
      have he := hw.pow_eq_one
      rw [e] at he
      simp at he
    have h := Perm3.turn (n:=3*p) (by omega) hw.pow_eq_one
      (by rw [pow_mul,hw.pow_eq_one,one_pow]) 0 r 0 hx
    unfold Perm3.family at h
    rw [←fold3 (by omega),pow_zero,pow_zero,mul_one,mul_one] at h
    have div : (X-1)^r ∣ reprN (Perm3.twist w x) := by
      refine LB.repDvd ?_ h
      rw [LB.eqChar,LB.split3 w hw,mul_pow _ _ p,mul_pow _ _ p]
      exact dvd_trans (pow_dvd_pow _ (by omega : r≤p))
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have ne : Perm3.twist w x ≠ 0 := by
      intro e
      apply hne
      funext i
      exact (mul_eq_zero.mp (congrFun e i)).resolve_left (pow_ne_zero i.val h0)
    rw [←Perm3.twist_wt h0 x]
    exact low (by omega) (dvd_mul_left p 3) ne ((pow_dvd_pow _ hr).trans div)
  obtain ⟨x,hx,hne,hle⟩ := tri9_first_upper ho w hw r hr hm
  exact ⟨lower, x,hx,hne,le_antisymm hle (lower x hx hne)⟩

-- Remaining14


theorem claim14_mds_iff_amds_collapsed {n : ℕ} [NeZero n] {p : ℕ}
    (C : Set (Fin n → ZMod p)) (d : ℕ) :
    oldMdsTarget C d ↔ oldAmdsTarget C d :=
  Iff.rfl

theorem claim14_sorted_classify {r1 r2 r3 : ℕ}
    (h32 : r3 ≤ r2) (h21 : r2 ≤ r1) (hsum : r1 + r2 + r3 ≤ 10) :
    r3 ≤ 1 ∨ r1 ≤ 4 ∨ (r2 = 2 ∧ r3 = 2) ∨ (r1 = 5 ∧ r2 = 3 ∧ r3 = 2) := by
  omega

theorem claim14_cube_factor {R : Type*} [CommRing R] (x w : R)
    (hsum : 1 + w + w ^ 2 = 0) (hw : w ^ 3 = 1) :
    (x - 1) * (x - w) * (x - w ^ 2) = x ^ 3 - 1 := by
  linear_combination (x - x ^ 2) * hsum + (x - 1) * hw

theorem claim14_dvd_cube_pow_four {R : Type*} [CommRing R] (x w : R)
    (hsum : 1 + w + w ^ 2 = 0) (hw : w ^ 3 = 1)
    {a b c : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) :
    (x - 1) ^ a * (x - w) ^ b * (x - w ^ 2) ^ c ∣ (x ^ 3 - 1) ^ 4 := by
  have hfac := claim14_cube_factor x w hsum hw
  rw [← hfac, mul_pow, mul_pow]
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ hb))
    (pow_dvd_pow _ hc)

theorem claim14_cube_pow_four_expand {R : Type*} [CommRing R] (x : R) :
    (x ^ 3 - 1) ^ 4 = x ^ 12 - 4 * x ^ 9 + 6 * x ^ 6 - 4 * x ^ 3 + 1 := by
  ring

theorem claim14_min_zero_expand {R : Type*} [CommRing R] (x w : R) (p : ℕ) :
    (x ^ p - 1) * (x ^ p - w) = (x ^ p) ^ 2 - (1 + w) * x ^ p + w := by
  ring

theorem claim14_min_one_block_expand {R : Type*} [CommRing R] (x y w : R)
    (hsum : 1 + w + w ^ 2 = 0) (hw : w ^ 3 = 1) :
    (y ^ 2 - (1 + w) * y + w) * (x - w ^ 2)
      = y ^ 2 * x - w ^ 2 * y ^ 2 + w ^ 2 * y * x - w * y + w * x - 1 := by
  linear_combination y * (1 - x) * hsum + (y - 1) * hw

theorem claim14_c1091_at_one {R : Type*} [CommRing R] :
    (1 - (1 : R) ^ 2) + 1 * (2 * 1 + (1 : R) ^ 2) - (1 : R) ^ 2 * (1 + 2 * 1) = 0 := by
  ring

theorem claim14_c1091_at_w {R : Type*} [CommRing R] (w : R) (hw : w ^ 3 = 1) :
    (1 - w ^ 2) + w * (2 * w + w ^ 2) - w ^ 2 * (1 + 2 * w) = 0 := by
  linear_combination -hw

theorem claim14_c1091_at_w_sq {R : Type*} [CommRing R] (w : R) (hw : w ^ 3 = 1) :
    (1 - (w ^ 2) ^ 2) + w ^ 2 * (2 * w ^ 2 + (w ^ 2) ^ 2)
      - (w ^ 2) ^ 2 * (1 + 2 * w ^ 2) = 0 := by
  linear_combination (-(w ^ 3 + 1)) * hw

theorem claim14_c1091_deriv_at_one {R : Type*} [CommRing R] :
    (-2 * (1 : R)) + 1 * (2 + 2 * 1) - (1 : R) ^ 2 * 2 = 0 := by
  ring

theorem claim14_c1091_deriv_at_w {R : Type*} [CommRing R] (w : R) :
    (-2 * w) + w * (2 + 2 * w) - w ^ 2 * 2 = 0 := by
  ring

theorem claim14_c1091_deriv_at_w_sq {R : Type*} [CommRing R] (w : R) :
    (-2 * w ^ 2) + w ^ 2 * (2 + 2 * w ^ 2) - (w ^ 2) ^ 2 * 2 = 0 := by
  ring

theorem claim14_finset_card_ne_one_of_sum_zero {ι : Type*} {p : ℕ}
    [Fact (Nat.Prime p)] {s : Finset ι} {a : ι → ZMod p}
    (ha : ∀ i ∈ s, a i ≠ 0) (h0 : ∑ i ∈ s, a i = 0) :
    s.card ≠ 1 := by
  intro hcard
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  rw [Finset.sum_singleton] at h0
  exact ha i (by simp) h0

theorem claim14_finset_card_ne_two_of_moments {ι : Type*} {p : ℕ}
    [Fact (Nat.Prime p)] {s : Finset ι} {a pos : ι → ZMod p}
    (ha : ∀ i ∈ s, a i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, pos i = pos j → i = j)
    (h0 : ∑ i ∈ s, a i = 0) (h1 : ∑ i ∈ s, a i * pos i = 0) :
    s.card ≠ 2 := by
  classical
  intro hcard
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard
  rw [Finset.sum_pair hij] at h0 h1
  have hai : a i ≠ 0 := ha i (by simp)
  have hj_eq : a j = -a i := by linear_combination h0
  rw [hj_eq] at h1
  have hmul : a i * (pos i - pos j) = 0 := by linear_combination h1
  have hpos : pos i = pos j := by
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hai
    · exact sub_eq_zero.mp h
  exact hij (hinj i (by simp) j (by simp) hpos)

theorem claim14_class_counts_le_two_blocks {m0 m1 m2 t : ℕ}
    (h0 : m0 = 0 ∨ 3 ≤ m0) (h1 : m1 = 0 ∨ 3 ≤ m1) (h2 : m2 = 0 ∨ 3 ≤ m2)
    (hmpos : 1 ≤ m0 + m1 + m2)
    (hb01 : m0 ≤ m1 + t) (hb10 : m1 ≤ m0 + t)
    (hb02 : m0 ≤ m2 + t) (hb20 : m2 ≤ m0 + t)
    (hb12 : m1 ≤ m2 + t) (hb21 : m2 ≤ m1 + t)
    (hpair : m0 + m1 + m2 + t ≤ 11) (ht0 : 1 ≤ t) (ht2 : t ≤ 2) :
    3 ≤ m0 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ (m0 + m1 + m2 = 9 ∨ m0 + m1 + m2 = 10) := by
  omega

-- ReviewTri1C14


theorem tri14_cube_pow_four_eq_monomials {p : ℕ} [Fact (Nat.Prime p)] :
    ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p))
      = Polynomial.monomial 12 1 - Polynomial.monomial 9 4
        + Polynomial.monomial 6 6 - Polynomial.monomial 3 4
        + Polynomial.monomial 0 1 := by
  rw [claim14_cube_pow_four_expand]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_one, map_ofNat, one_mul, pow_zero]

theorem tri14_cube_pow_four_coeff_zero {p : ℕ} [Fact (Nat.Prime p)] :
    (((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)).coeff 0) = 1 := by
  rw [tri14_cube_pow_four_eq_monomials]
  simp

theorem tri14_cube_pow_four_coeff_mem {p : ℕ} [Fact (Nat.Prime p)] {k : ℕ}
    (hk : (((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)).coeff k) ≠ 0) :
    k ∈ ({0, 3, 6, 9, 12} : Finset ℕ) := by
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have e0 : (0 : ℕ) ≠ k := fun h => hnot.1 h.symm
  have e3 : (3 : ℕ) ≠ k := fun h => hnot.2.1 h.symm
  have e6 : (6 : ℕ) ≠ k := fun h => hnot.2.2.1 h.symm
  have e9 : (9 : ℕ) ≠ k := fun h => hnot.2.2.2.1 h.symm
  have e12 : (12 : ℕ) ≠ k := fun h => hnot.2.2.2.2 h.symm
  rw [tri14_cube_pow_four_eq_monomials] at hk
  apply hk
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs <;> first | omega | ring

theorem tri14_cube_pow_four_natDegree_le_twelve {p : ℕ} [Fact (Nat.Prime p)] :
    ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)).natDegree ≤ 12 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  by_contra hne
  have hmem := tri14_cube_pow_four_coeff_mem hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega

theorem tri14_cube_pow_four_support_card_le_five {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero (3 * p)] (hp7 : 7 ≤ p)
    (hfdeg : ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)).natDegree < 3 * p) :
    (Finset.univ.filter (fun i : Fin (3 * p) =>
      Bridge.foldN (3 * p) ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)) i ≠ 0)).card ≤ 5 := by
  have hcard := Finset.card_le_card_of_injOn (f := Fin.val)
    (s := Finset.univ.filter (fun i : Fin (3 * p) =>
      Bridge.foldN (3 * p) ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)) i ≠ 0))
    (t := ({0, 3, 6, 9, 12} : Finset ℕ))
    (by
      intro i hi
      have hi0 := (Finset.mem_filter.mp hi).2
      rw [Bridge.small hfdeg i] at hi0
      exact tri14_cube_pow_four_coeff_mem hi0)
    (by
      intro a _ b _ hab
      exact Fin.ext hab)
  calc
    (Finset.univ.filter (fun i : Fin (3 * p) =>
      Bridge.foldN (3 * p) ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)) i ≠ 0)).card
        ≤ ({0, 3, 6, 9, 12} : Finset ℕ).card := hcard
    _ = 5 := by decide

theorem tri14_max_le_four_not_pairMinEq11 {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero (3 * p)] (ω : ZMod p) (hω : IsPrimitiveRoot ω 3)
    {r1 r2 r3 : ℕ} (hr1 : r1 ≤ 4) (hr2 : r2 ≤ 4) (hr3 : r3 ≤ 4) :
    ¬ pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) 11 := by
  have hp7 : 7 ≤ p := Bridge.minPrime ω hω
  have hn1 : 1 < 3 * p := by omega
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωne : ω ≠ 1 := hω.ne_one (by norm_num)
  have hsumK : 1 + ω + ω ^ 2 = 0 := by
    have hfact : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      have h : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      rw [h, hω3]
      norm_num
    rcases mul_eq_zero.mp hfact with h | h
    · exact absurd (sub_eq_zero.mp h) hωne
    · exact h
  have hsumP : (1 + Polynomial.C ω + (Polynomial.C ω) ^ 2 : Polynomial (ZMod p)) = 0 := by
    have h := congrArg Polynomial.C hsumK
    simpa using h
  have hω3P : (Polynomial.C ω) ^ 3 = (1 : Polynomial (ZMod p)) := by
    have h := congrArg Polynomial.C hω3
    simpa using h
  have hdvd := claim14_dvd_cube_pow_four Polynomial.X (Polynomial.C ω) hsumP hω3P hr1 hr2 hr3
  have hC2 : (Polynomial.C ω) ^ 2 = Polynomial.C (ω ^ 2) := by simp
  rw [hC2] at hdvd
  have hfdeg : ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)).natDegree < 3 * p := by
    have hle := tri14_cube_pow_four_natDegree_le_twelve (p := p)
    omega
  have hfne : ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)) ≠ 0 := by
    intro hf
    have h0 := tri14_cube_pow_four_coeff_zero (p := p)
    rw [hf] at h0
    simp at h0
  have hmem : Bridge.foldN (3 * p)
        ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p))
      ∈ codeOf (gen3p (n := 3 * p) r1 r2 r3 ω) := by
    have h := Bridge.member (n:=3*p) hdvd
    rwa [Bridge.fold3 hn1 r1 r2 r3 ω] at h
  have hneVec : Bridge.foldN (3 * p)
        ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)) ≠ 0 :=
    Bridge.nz hfdeg hfne
  have hsupcard := tri14_cube_pow_four_support_card_le_five hp7 hfdeg
  have hweightle : pairWeight (Bridge.foldN (3 * p)
        ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p))) ≤ 10 := by
    calc
      pairWeight (Bridge.foldN (3 * p)
          ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)))
        ≤ 2 * (Finset.univ.filter (fun i : Fin (3 * p) =>
            Bridge.foldN (3 * p)
              ((Polynomial.X ^ 3 - 1) ^ 4 : Polynomial (ZMod p)) i ≠ 0)).card :=
          pairWeight_le_two_mul_supportCard _
      _ ≤ 2 * 5 := Nat.mul_le_mul_left 2 hsupcard
      _ = 10 := by norm_num
  intro hminEq
  obtain ⟨hmin, -⟩ := hminEq
  have hge := hmin _ hmem hneVec
  omega

-- Tri3C14


theorem tri14_min_zero_eq_monomials {p : ℕ} [Fact (Nat.Prime p)] (ω : ZMod p) :
    (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p))
      = Polynomial.monomial (2 * p) 1 - Polynomial.monomial p (1 + ω)
        + Polynomial.monomial 0 ω := by
  have hpow : ((Polynomial.X ^ p) ^ 2 : Polynomial (ZMod p))
      = Polynomial.X ^ (2 * p) := by
    rw [← pow_mul, mul_comm p 2]
  rw [claim14_min_zero_expand, hpow]
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_add, map_one, one_mul, pow_zero, mul_one]
  ring

theorem tri14_min_zero_coeff_mem {p : ℕ} [Fact (Nat.Prime p)] {ω : ZMod p} {k : ℕ}
    (hk : ((((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)).coeff k) ≠ 0) :
    k ∈ ({0, p, 2 * p} : Finset ℕ) := by
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  rw [tri14_min_zero_eq_monomials] at hk
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_monomial,
    Finsupp.single_apply] at hk
  apply hk
  split_ifs <;> first | omega | ring

theorem tri14_min_zero_coeff_zero {p : ℕ} [Fact (Nat.Prime p)] (hppos : 0 < p) (ω : ZMod p) :
    ((((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)).coeff 0) = ω := by
  rw [tri14_min_zero_eq_monomials]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  split_ifs <;> first | omega | ring

theorem tri14_min_zero_natDegree_le {p : ℕ} [Fact (Nat.Prime p)] {ω : ZMod p} :
    (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)).natDegree ≤ 2 * p := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  by_contra hne
  have hmem := tri14_min_zero_coeff_mem (ω := ω) hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl <;> omega

theorem tri14_min_zero_support_card_le_three {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero (3 * p)] (hppos : 0 < p) (ω : ZMod p)
    (hfdeg : (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)).natDegree < 3 * p) :
    (Finset.univ.filter (fun i : Fin (3 * p) =>
      Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p)) i ≠ 0)).card ≤ 3 := by
  have hpne : p ≠ 0 := by omega
  have h2pne : 2 * p ≠ 0 := by omega
  have hp2p : p ≠ 2 * p := by omega
  have hsetcard : ({0, p, 2 * p} : Finset ℕ).card = 3 := by
    simp [hpne, h2pne, hp2p, Ne.symm hpne, Ne.symm h2pne]
  have hcard := Finset.card_le_card_of_injOn (f := Fin.val)
    (s := Finset.univ.filter (fun i : Fin (3 * p) =>
      Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p)) i ≠ 0))
    (t := ({0, p, 2 * p} : Finset ℕ))
    (by
      intro i hi
      have hi0 := (Finset.mem_filter.mp hi).2
      rw [Bridge.small hfdeg i] at hi0
      exact tri14_min_zero_coeff_mem (ω := ω) hi0)
    (by
      intro a _ b _ hab
      exact Fin.ext hab)
  calc
    (Finset.univ.filter (fun i : Fin (3 * p) =>
      Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p)) i ≠ 0)).card
        ≤ ({0, p, 2 * p} : Finset ℕ).card := hcard
    _ = 3 := hsetcard

theorem tri14_min_zero_not_pairMinEq11 {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero (3 * p)] (ω : ZMod p) (hω : IsPrimitiveRoot ω 3)
    {r1 r2 : ℕ} (hr1 : r1 ≤ p) (hr2 : r2 ≤ p) :
    ¬ pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 0 ω)) 11 := by
  have hpprime : p.Prime := Fact.out
  have hppos : 0 < p := hpprime.pos
  have hp7 : 7 ≤ p := Bridge.minPrime ω hω
  have hn1 : 1 < 3 * p := by omega
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωp : ω ^ p = ω := ZMod.pow_card ω
  have hωne0 : ω ≠ 0 := by
    intro h0ω
    rw [h0ω] at hω3
    simp at hω3
  have hfact1 : ((Polynomial.X - 1) ^ p : Polynomial (ZMod p))
      = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char]
    simp
  have hfact2 : ((Polynomial.X - Polynomial.C ω) ^ p : Polynomial (ZMod p))
      = Polynomial.X ^ p - Polynomial.C ω := by
    rw [sub_pow_char]
    congr 1
    rw [← map_pow, hωp]
  have hdvd0 : (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2
      ∣ (Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω) := by
    rw [← hfact1, ← hfact2]
    exact mul_dvd_mul (pow_dvd_pow _ hr1) (pow_dvd_pow _ hr2)
  have hdvd : (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2
        * (Polynomial.X - Polynomial.C (ω ^ 2)) ^ 0
      ∣ (Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω) := by
    simpa using hdvd0
  have hfdeg : (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)).natDegree < 3 * p := by
    have hle := tri14_min_zero_natDegree_le (p := p) (ω := ω)
    omega
  have hfne : (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)) ≠ 0 := by
    intro hf
    have h0 := tri14_min_zero_coeff_zero hppos ω
    rw [hf] at h0
    exact hωne0 (by simpa using h0.symm)
  have hmem : Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p))
      ∈ codeOf (gen3p (n := 3 * p) r1 r2 0 ω) := by
    have h := Bridge.member (n := 3 * p) hdvd
    rwa [Bridge.fold3 hn1 r1 r2 0 ω] at h
  have hneVec : Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p)) ≠ 0 :=
    Bridge.nz hfdeg hfne
  have hsupcard := tri14_min_zero_support_card_le_three hppos ω hfdeg
  have hweightle : pairWeight (Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p))) ≤ 6 := by
    calc
      pairWeight (Bridge.foldN (3 * p)
          (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
            : Polynomial (ZMod p)))
        ≤ 2 * (Finset.univ.filter (fun i : Fin (3 * p) =>
            Bridge.foldN (3 * p)
              (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
                : Polynomial (ZMod p)) i ≠ 0)).card :=
          pairWeight_le_two_mul_supportCard _
      _ ≤ 2 * 3 := Nat.mul_le_mul_left 2 hsupcard
      _ = 6 := by norm_num
  intro hminEq
  obtain ⟨hmin, -⟩ := hminEq
  have hge := hmin _ hmem hneVec
  omega

-- Blocks


open Bridge LB in
noncomputable def Blocks.A (x : Fin n → (ZMod p)) := univ.filter fun i => x i ≠ 0

open Bridge LB Blocks in
noncomputable def Blocks.B (x : Fin n → (ZMod p)) := univ.filter fun i => (x i,cycShift x i) ≠ (0,0)
omit [NeZero n] in

open Bridge LB Blocks in
lemma Blocks.splitA (x : Fin n → (ZMod p)) {m : ℕ} (hm : 0 < m) :
    (A x).card = ∑ r ∈ range m, (S x m r).card :=
  card_eq_sum_card_fiberwise (f:=fun i : Fin n => i.val % m)
    (t:=range m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
omit [NeZero n] in

open Bridge LB Blocks in
lemma Blocks.memA (x : Fin n → (ZMod p)) (i : Fin n) : i ∈ A x ↔ x i ≠ 0 := by simp [A]

open Bridge LB Blocks in
lemma Blocks.leftB (x : Fin n → (ZMod p)) : A x ⊆ B x := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun e => (memA x i).mp hi (congrArg Prod.fst e)⟩

open Bridge LB Blocks in
lemma Blocks.gap {x : Fin n → (ZMod p)} (hx : x ≠ 0) (hw : pairWeight x < n) :
    ∃ a : Fin n, a ∈ A x ∧ a-1 ∉ A x := by
  by_contra! h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  have run (k : ℕ) : j - (k : Fin n) ∈ A x := by
    induction k with
    | zero => simpa [A] using hj
    | succ k ih => rw [Nat.cast_succ,←sub_sub]; exact h _ ih
  have full : A x = univ := by
    apply eq_univ_of_forall
    intro i
    simpa using run (j-i).val
  have le := card_le_card (leftB x)
  rw [full,card_univ,Fintype.card_fin] at le
  exact hw.not_ge le

open Bridge LB Blocks in
lemma Blocks.move {x u : Fin n → (ZMod p)} (hx : x ∈ codeOf u) (a : Fin n) :
    (fun i => x (i+a)) ∈ codeOf u := by
  obtain ⟨q,rfl⟩ := hx
  refine ⟨cycConv (Perm3.delta (-a) 1) q,?_⟩
  rw [Perm3.assoc]
  funext i
  rw [Perm3.applyDelta,sub_neg_eq_add,one_mul]

open Bridge LB Blocks in
lemma Blocks.sparse {x : Fin n → (ZMod p)} {g : (ZMod p)[X]} (hg : g ∣ X^n-1)
    (hx : x ∈ codeOf (foldN n g)) (hne : x ≠ 0) (hn : pairWeight x < n)
    (hw : pairWeight x ≤ g.natDegree+1) : (A x).card + 2 ≤ pairWeight x := by
  obtain ⟨a,ha,hz⟩ := gap hne hn
  have hs := leftB x
  have hgap (i : Fin n) (hi : i ∈ A x) (hz' : i-1 ∉ A x) : i-1 ∈ B x \ A x := by
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hz'⟩
    intro e
    rw [cycShift_apply_finRotate,finRotate_apply,sub_add_cancel] at e
    exact (memA _ _ |>.mp hi) (congrArg Prod.snd e)
  have hg0 := hgap _ ha hz
  by_contra! h
  change (A x).card + 2 > (B x).card at h
  change (B x).card ≤ _ at hw
  have sz := card_sdiff_of_subset hs
  have pos := card_pos.mpr (show (B x \ A x).Nonempty from ⟨_,hg0⟩)
  have uniq := card_le_one.mp (show (B x \ A x).card ≤ 1 by omega)
  let y := fun i : Fin n => x (i+a)
  have init : y 0 ≠ 0 := by simpa [y] using (memA x _).mp ha
  have down (k : ℕ) (hk : k+1 < n) (he : (k:Fin n)+1+a ∈ A x) :
      (k:Fin n)+a ∈ A x := by
    by_contra hh
    have eq : (k:Fin n)+1+a-1 = (k:Fin n)+a := by abel
    have u := uniq _ (hgap _ he (by rwa [eq])) _ hg0
    have v : ((k+1:ℕ):Fin n) = 0 := by
      rw [Nat.cast_succ]
      exact add_right_cancel (show (k:Fin n)+1+a = 0+a by rw [zero_add]; exact (sub_add_cancel _ (1:Fin n)).symm.trans ((congrArg (fun z : Fin n => z+1) u).trans (sub_add_cancel _ _)))
    have := congrArg Fin.val v
    rw [Fin.val_natCast,Nat.mod_eq_of_lt hk,Fin.val_zero] at this
    omega
  have low (i : Fin n) (hi : y i ≠ 0) : i.val < (A x).card := by
    have all (k : ℕ) (hk : k ≤ i.val) : (k:Fin n)+a ∈ A x := by
      induction hk using Nat.decreasingInduction with
      | self => simpa using (memA x (i+a)).mpr hi
      | of_succ k hk ih => apply down k (by omega); simpa using ih
    have sub : range (i.val+1) ⊆ (A x).image (fun j => (j-a).val) := by
      intro k hk
      have hk' := mem_range.mp hk
      exact mem_image.mpr ⟨_,all k (by omega),by simp [Fin.val_natCast,Nat.mod_eq_of_lt (show k<n by omega)]⟩
    simpa using (card_le_card sub).trans card_image_le
  have nz : reprN y ≠ 0 := by
    intro e
    apply init
    have he := sectionN y
    rw [e,map_zero] at he
    exact congrFun he.symm 0
  have hd := natDegree_le_of_dvd (repDvd hg (move hx a)) nz
  have bound : (reprN y).natDegree ≤ (A x).card - 1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    unfold reprN
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    rw [coeff_monomial,Finsupp.single_apply]
    split
    · by_contra ne
      have := low i ne
      omega
    · rfl
  change g.natDegree ≤ (reprN y).natDegree at hd
  have := card_pos.mpr (show (A x).Nonempty from ⟨_,ha⟩)
  omega

-- Direct3


open Bridge LB Blocks in
lemma DirectThree.two {x : Fin n → (ZMod p)} (hn : 2 ∣ n) (hne : x ≠ 0)
    (hw : pairWeight x ≤ 5) (hs : (A x).card ≤ 3)
    (hd : X^2-1 ∣ reprN x) : (A x).card = 2 := by
  have none (r : ℕ) (hr : r < 2) : (S x 2 r).card ≠ 1 := by
    apply claim14_finset_card_ne_one_of_sum_zero (a:=x) (fun i hi => (inS.mp hi).1)
    simpa [M] using zeroM (x:=x) (k:=0) (by decide : 0 < 2) (by simpa using hd) hr
  have a := none 0 (by decide)
  have b := none 1 (by decide)
  have ba := bounds x (by decide) hn (by decide : 0 < 2)
  have bb := bounds x (by decide) hn (by decide : 1 < 2)
  have t := splitA x (by decide : 0 < 2)
  rw [splitWeight x (by decide : 0 < 2)] at hw
  norm_num [sum_range_succ] at t hw ba bb
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have := card_pos.mpr (show (A x).Nonempty from ⟨i,(memA _ _).mpr hi⟩)
  omega
omit [NeZero n] in

open Bridge LB Blocks DirectThree in
lemma DirectThree.exclude {l : ℕ} {w a : (ZMod p)} (hp : p.Prime) (ho : Odd p) (hl : 2 < l)
    (hw : IsPrimitiveRoot w l) (ha : a ≠ 0)
    (hn : n = if l % 2 = 0 then l*p else 2*l*p)
    {x : Fin n → (ZMod p)} (sz : (A x).card = 2)
    (hd : (X^2-1)*(X-C w) ∣ reprN x)
    (dr : (X-C a)^2 ∣ reprN x) : False := by
  obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp sz
  have ex : ∃ i j : Fin n, i.val < j.val ∧ A x = {i,j} := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (Fin.ext e)) with h|h
    · exact ⟨i,j,h,hs⟩
    · exact ⟨j,i,h,by rw [hs,pair_comm]⟩
  obtain ⟨u,v,huv,e⟩ := ex
  have uv : u ≠ v := by intro h; subst v; omega
  have hu := (memA x u).mp (by simp [e])
  have eq : reprN x = C (x u)*X^u.val + C (x v)*X^v.val := by
    unfold reprN
    rw [←sum_subset (subset_univ (A x)) (by
      intro i _ hi
      simp [show x i = 0 from by simpa [memA] using hi])]
    rw [e,sum_pair uv,←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial]
  have one : (reprN x).eval 1 = 0 := by obtain ⟨q,h⟩ := hd; simp [h]
  have neg : (reprN x).eval (-1) = 0 := by obtain ⟨q,h⟩ := hd; simp [h]
  have val : (reprN x).eval w = 0 := by obtain ⟨q,h⟩ := hd; simp [h]
  have val' : (reprN x).eval a = 0 := by obtain ⟨q,h⟩ := dr; simp [h]
  have der : (derivative (reprN x)).eval a = 0 := by
    obtain ⟨q,h⟩ := dr
    rw [h,sq,derivative_mul,derivative_mul]
    simp
  rw [eq] at one neg val val' der
  have h := claim_3_binomial_spacing hp ho hl hw ha hu huv.le one neg val val' der
  rw [←hn] at h
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h
omit [NeZero n] in

open Bridge LB Blocks DirectThree in
lemma DirectThree.params {l : ℕ} {w a : (ZMod p)} (hp : p.Prime) (hl : 2 < l)
    (hw : IsPrimitiveRoot w l) 
    (hn : n = if l % 2 = 0 then l*p else 2*l*p)
    (hr : X-C a ∣ (X^2-1)*(X-C w))
    : 6 ≤ n ∧ 2 ∣ n ∧ (X^2-1)*(X-C w)*(X-C a) ∣ X^n-1 ∧
      ((X^2-1)*(X-C w)*(X-C a)).natDegree = 4 := by
  let m := if l%2=0 then l else 2*l
  have hn' : n = m*p := by rw [hn]; unfold m; split <;> rfl
  have hm : 2 ∣ m := by unfold m; split <;> omega
  have hlm : l ∣ m := by unfold m; split; exact dvd_refl _; exact dvd_mul_left _ _
  have hn6 : 6 ≤ n := by
    rw [hn']
    exact Nat.mul_le_mul (show 3 ≤ m by unfold m; split <;> omega) hp.two_le
  have hn2 : 2 ∣ n := by rw [hn']; exact hm.trans (dvd_mul_right _ _)
  let f : (ZMod p)[X] := (X^2-1)*(X-C w)
  have base : f ∣ X^m-1 := by
    have h2 : (X:(ZMod p)[X])^2-1 ∣ X^m-1 := by
      obtain ⟨k,hk⟩ := hm
      rw [hk,pow_mul]
      clear hk
      generalize (X:(ZMod p)[X])^2 = z
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show z^(k+1)-1 = (z^k-1)*z + (z-1) by ring]
        exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
    obtain ⟨q,hq⟩ := h2
    have hw2 : w^2 - 1 ≠ 0 := by
      intro he
      have := Nat.le_of_dvd (by decide : 0 < 2) (hw.dvd_of_pow_eq_one _ (sub_eq_zero.mp he))
      omega
    have val : (X^m-1 : (ZMod p)[X]).eval w = 0 := by
      obtain ⟨k,hk⟩ := hlm
      simp [hk,pow_mul,hw.pow_eq_one]
    rw [hq,eval_mul,eval_sub,eval_pow,eval_X,eval_one] at val
    have dv : X-C w ∣ q := dvd_iff_isRoot.mpr ((mul_eq_zero.mp val).resolve_left hw2)
    rw [hq]
    exact mul_dvd_mul_left _ dv
  have hg : f*(X-C a) ∣ X^n-1 := by
    rw [hn',eqChar]
    exact (mul_dvd_mul (dvd_refl f) hr).trans (by
      rw [←sq]
      exact (pow_dvd_pow _ hp.two_le).trans (pow_dvd_pow_of_dvd base _))
  have deg : (f*(X-C a)).natDegree = 4 := by
    have h2 : (X:(ZMod p)[X])^2-1 ≠ 0 := by simpa using X_pow_sub_C_ne_zero (by decide : 0 < 2) (1:(ZMod p))
    have e : ((X:(ZMod p)[X])^2-1).natDegree = 2 := by simpa using natDegree_X_pow_sub_C (n:=2) (1:(ZMod p))
    unfold f
    rw [natDegree_mul (mul_ne_zero h2 (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
        natDegree_mul h2 (X_sub_C_ne_zero _),e,natDegree_X_sub_C,natDegree_X_sub_C]
  exact ⟨hn6,hn2,hg,deg⟩

open Bridge LB Blocks DirectThree in
lemma DirectThree.lower {l : ℕ} {w a : (ZMod p)} (hp : p.Prime) (ho : Odd p) (hl : 2 < l)
    (hw : IsPrimitiveRoot w l) (ha : a ≠ 0)
    (hn : n = if l % 2 = 0 then l*p else 2*l*p)
    (hr : X-C a ∣ (X^2-1)*(X-C w))
    {x : Fin n → (ZMod p)} (hx : x ∈ codeOf (foldN n ((X^2-1)*(X-C w)*(X-C a))))
    (hne : x ≠ 0) : 6 ≤ pairWeight x := by
  let f : (ZMod p)[X] := (X^2-1)*(X-C w)
  obtain ⟨hn6,hn2,hg,deg⟩ := params hp hl hw hn hr
  by_contra! bad
  have h := sparse hg hx hne (by omega) (by omega)
  have d := repDvd hg hx
  have fd := (dvd_mul_right f _).trans d
  refine exclude hp ho hl hw ha hn ?_ fd ?_
  · exact two hn2 hne (by omega) (by omega) ((dvd_mul_right _ _).trans fd)
  · rw [sq]; exact (mul_dvd_mul hr (dvd_refl _)).trans d

open Bridge LB Blocks in
theorem prove_snapshot_3 : snapshot_3 := by
  intro p inst hp ho l hl w hw hn
  let n := if l%2=0 then l*p else 2*l*p
  have hn1 : 1 < n := by
    have := Nat.mul_le_mul (show 3 ≤ l by omega) hp.two_le
    unfold n
    rw [mul_assoc]
    split <;> omega
  have wn : w ≠ 0 := by
    intro h; have := hw.pow_eq_one; rw [h,zero_pow (by omega : l≠0)] at this; exact zero_ne_one this
  obtain ⟨u,v,t⟩ := tri3_genLp_upper hp ho hl w
  have finish (g : Fin n → ZMod p) (h : ∃ x ∈ codeOf g, x ≠ 0 ∧ pairWeight x ≤ 6)
      (lo : ∀ x ∈ codeOf g, x ≠ 0 → 6 ≤ pairWeight x) : oldMdsTarget (codeOf g) 6 := by
    obtain ⟨x,hx,ne,le⟩ := h
    exact ⟨lo,x,hx,ne,le_antisymm le (lo x hx ne)⟩
  refine ⟨finish _ u ?_,finish _ v ?_,finish _ t ?_⟩
  · intro x hx ne
    rw [←tri3_fold_genLp hn1, show (X-1)^2*(X+1)^1*(X-C w)^1 =
      (X^2-1)*(X-C w)*(X-C (1:ZMod p)) by simp; ring] at hx
    exact DirectThree.lower hp ho hl hw one_ne_zero rfl
      (dvd_iff_isRoot.mpr (by simp [IsRoot])) hx ne
  · intro x hx ne
    rw [←tri3_fold_genLp hn1, show (X-1)^1*(X+1)^2*(X-C w)^1 =
      (X^2-1)*(X-C w)*(X-C ((-1):ZMod p)) by simp; ring] at hx
    exact DirectThree.lower hp ho hl hw (neg_ne_zero.mpr one_ne_zero) rfl
      (dvd_iff_isRoot.mpr (by simp [IsRoot])) hx ne
  · intro x hx ne
    rw [←tri3_fold_genLp hn1, show (X-1)^1*(X+1)^1*(X-C w)^2 =
      (X^2-1)*(X-C w)*(X-C (w:ZMod p)) by simp; ring] at hx
    exact DirectThree.lower hp ho hl hw wn rfl
      (dvd_iff_isRoot.mpr (by simp [IsRoot])) hx ne

-- Distance


open Bridge LB Blocks in
noncomputable def Paper.MinDist (D : Set (Fin n → (ZMod p))) (d : ℕ) : Prop :=
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → d ≤ pairWeight (x-y)) ∧
    ∃ x ∈ D, ∃ y ∈ D, x ≠ y ∧ pairWeight (x-y) = d

open Bridge LB Blocks Paper in
lemma Paper.distance (g : Fin n → (ZMod p)) (d : ℕ) : MinDist (codeOf g) d ↔ pairMinEq (codeOf g) d := by
  have sub (x y : Fin n → (ZMod p)) (hx : x ∈ codeOf g) (hy : y ∈ codeOf g) : x-y ∈ codeOf g := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a-b,by ext i; simp [cycConv,sub_mul,sum_sub_distrib]⟩
  have z : (0 : Fin n → (ZMod p)) ∈ codeOf g := ⟨0,by ext; simp [cycConv]⟩
  constructor
  · rintro ⟨lo,x,hx,y,hy,ne,wt⟩
    exact ⟨fun u hu un => by simpa using lo u hu 0 z un,
      x-y,sub _ _ hx hy,sub_ne_zero.mpr ne,wt⟩
  · rintro ⟨lo,x,hx,ne,wt⟩
    exact ⟨fun u hu v hv uv => lo _ (sub _ _ hu hv) (sub_ne_zero.mpr uv),
      x,hx,0,z,ne,by simpa using wt⟩

open Bridge LB Blocks Paper in
lemma Paper.count {g : (ZMod p)[X]} (hn : g.natDegree < n) (hd : g ∣ X^n-1) :
    Nat.card (codeOf (foldN n g)) = p^(n-g.natDegree) := by
  let m := n-g.natDegree
  have hm : 0 < m := by unfold m; omega
  let _ : NeZero m := ⟨by omega⟩
  have gn : g ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at hd
    exact (show (X:(ZMod p)[X])^n-1 ≠ 0 by simpa using X_pow_sub_C_ne_zero (NeZero.pos n) (1:(ZMod p))) hd
  let F : (Fin m → (ZMod p)) → codeOf (foldN n g) :=
    fun x => ⟨foldN n (g * reprN x),Bridge.member (dvd_mul_right _ _)⟩
  have le (x : Fin m → (ZMod p)) : (g * reprN x).natDegree < n := by
    have := repr_lt x
    apply lt_of_le_of_lt natDegree_mul_le
    unfold m at *
    omega
  have bij : Function.Bijective F := by
    constructor
    · intro x y e
      have eq := injSmall (le x) (le y) (congrArg Subtype.val e)
      have eq' := mul_left_cancel₀ gn eq
      rw [←sectionN x,eq',sectionN]
    · rintro ⟨x,hx⟩
      obtain ⟨q,eq⟩ := repDvd hd hx
      have small : q.natDegree < m := by
        by_cases nz : q=0
        · simpa [nz] using hm
        have h := repr_lt x
        rw [eq,natDegree_mul gn nz] at h
        unfold m
        omega
      have eq' := injSmall (repr_lt (foldN m q)) small (sectionN _)
      refine ⟨foldN m q,Subtype.ext ?_⟩
      change foldN n (g*reprN (foldN m q)) = x
      rw [eq',←eq,sectionN]
  rw [←Nat.card_congr (Equiv.ofBijective F bij),Nat.card_eq_fintype_card]
  simp [ZMod.card,m]

open Bridge LB Blocks Paper in
noncomputable def Paper.Meets (g : Fin n → (ZMod p)) (d : ℕ) := MinDist (codeOf g) d ∧ Nat.card (codeOf g) = p^(n-d+2)

open Bridge LB Blocks Paper in
lemma Paper.meet {l : ℕ} {w a : (ZMod p)} (hp : p.Prime) (hl : 2 < l)
    (hw : IsPrimitiveRoot w l)
    (hn : n = if l % 2 = 0 then l*p else 2*l*p)
    (hr : X-C a ∣ (X^2-1)*(X-C w))
    (d : pairMinEq (codeOf (foldN n ((X^2-1)*(X-C w)*(X-C a)))) 6) :
    Meets (foldN n ((X^2-1)*(X-C w)*(X-C a))) 6 := by
  obtain ⟨h,_,dv,deg⟩ := DirectThree.params hp hl hw hn hr
  refine ⟨(distance _ _).mpr d,?_⟩
  rw [count (by omega) dv,deg,show n-4=n-6+2 by omega]

open Bridge LB Blocks Paper in
theorem Paper.mds3 (p : ℕ) [Fact p.Prime] (hp : p.Prime) (ho : Odd p)
    (l : ℕ) (hl : 2 < l) (w : ZMod p) (hw : IsPrimitiveRoot w l)
    [NeZero (if l%2=0 then l*p else 2*l*p)] :
    Meets (genLp (n:=if l%2=0 then l*p else 2*l*p) 2 1 1 w) 6 ∧
    Meets (genLp (n:=if l%2=0 then l*p else 2*l*p) 1 2 1 w) 6 ∧
    Meets (genLp (n:=if l%2=0 then l*p else 2*l*p) 1 1 2 w) 6 := by
  have hn1 : 1 < (if l%2=0 then l*p else 2*l*p) := by
    have := Nat.mul_le_mul (show 3 ≤ l by omega) hp.two_le
    rw [mul_assoc]
    split <;> omega
  obtain ⟨u,v,t⟩ := prove_snapshot_3 p hp ho l hl w hw (by infer_instance)
  refine ⟨?_,?_,?_⟩
  · rw [←tri3_fold_genLp hn1, show (X-1)^2*(X+1)^1*(X-C w)^1 =
      (X^2-1)*(X-C w)*(X-C (1:ZMod p)) by simp; ring] at u ⊢
    exact meet hp hl hw rfl (dvd_iff_isRoot.mpr (by simp [IsRoot])) u
  · rw [←tri3_fold_genLp hn1, show (X-1)^1*(X+1)^2*(X-C w)^1 =
      (X^2-1)*(X-C w)*(X-C ((-1):ZMod p)) by simp; ring] at v ⊢
    exact meet hp hl hw rfl (dvd_iff_isRoot.mpr (by simp [IsRoot])) v
  · rw [←tri3_fold_genLp hn1, show (X-1)^1*(X+1)^1*(X-C w)^2 =
      (X^2-1)*(X-C w)*(X-C (w:ZMod p)) by simp; ring] at t ⊢
    exact meet hp hl hw rfl (dvd_iff_isRoot.mpr (by simp [IsRoot])) t

-- Direct9


open Bridge LB Blocks in
theorem DirectNine.upper6 {p : ℕ} [Fact (Nat.Prime p)]
    [NeZero (3 * p)] (ω : ZMod p) (hω : IsPrimitiveRoot ω 3)
    {r1 r2 : ℕ} (hr1 : r1 ≤ p) (hr2 : r2 ≤ p) :
    ∃ x ∈ (codeOf (gen3p (n := 3 * p) r1 r2 0 ω)), x ≠ 0 ∧ pairWeight x ≤ 6 := by
  have hpprime : p.Prime := Fact.out
  have hppos : 0 < p := hpprime.pos
  have hp7 : 7 ≤ p := Bridge.minPrime ω hω
  have hn1 : 1 < 3 * p := by omega
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hωp : ω ^ p = ω := ZMod.pow_card ω
  have hωne0 : ω ≠ 0 := by
    intro h0ω
    rw [h0ω] at hω3
    simp at hω3
  have hfact1 : ((Polynomial.X - 1) ^ p : Polynomial (ZMod p))
      = Polynomial.X ^ p - 1 := by
    rw [sub_pow_char]
    simp
  have hfact2 : ((Polynomial.X - Polynomial.C ω) ^ p : Polynomial (ZMod p))
      = Polynomial.X ^ p - Polynomial.C ω := by
    rw [sub_pow_char]
    congr 1
    rw [← map_pow, hωp]
  have hdvd0 : (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2
      ∣ (Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω) := by
    rw [← hfact1, ← hfact2]
    exact mul_dvd_mul (pow_dvd_pow _ hr1) (pow_dvd_pow _ hr2)
  have hdvd : (Polynomial.X - 1) ^ r1 * (Polynomial.X - Polynomial.C ω) ^ r2
        * (Polynomial.X - Polynomial.C (ω ^ 2)) ^ 0
      ∣ (Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω) := by
    simpa using hdvd0
  have hfdeg : (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)).natDegree < 3 * p := by
    have hle := tri14_min_zero_natDegree_le (p := p) (ω := ω)
    omega
  have hfne : (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
        : Polynomial (ZMod p)) ≠ 0 := by
    intro hf
    have h0 := tri14_min_zero_coeff_zero hppos ω
    rw [hf] at h0
    exact hωne0 (by simpa using h0.symm)
  have hmem : Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p))
      ∈ codeOf (gen3p (n := 3 * p) r1 r2 0 ω) := by
    have h := Bridge.member (n := 3 * p) hdvd
    rwa [Bridge.fold3 hn1 r1 r2 0 ω] at h
  have hneVec : Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p)) ≠ 0 :=
    Bridge.nz hfdeg hfne
  have hsupcard := tri14_min_zero_support_card_le_three hppos ω hfdeg
  have hweightle : pairWeight (Bridge.foldN (3 * p)
        (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
          : Polynomial (ZMod p))) ≤ 6 := by
    calc
      pairWeight (Bridge.foldN (3 * p)
          (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
            : Polynomial (ZMod p)))
        ≤ 2 * (Finset.univ.filter (fun i : Fin (3 * p) =>
            Bridge.foldN (3 * p)
              (((Polynomial.X ^ p - 1) * (Polynomial.X ^ p - Polynomial.C ω))
                : Polynomial (ZMod p)) i ≠ 0)).card :=
          pairWeight_le_two_mul_supportCard _
      _ ≤ 2 * 3 := Nat.mul_le_mul_left 2 hsupcard
      _ = 6 := by norm_num
  exact ⟨_,hmem,hneVec,hweightle⟩

open Bridge LB Blocks DirectNine in
theorem DirectNine.upper5 {p n : ℕ} [Fact p.Prime] [NeZero n]
    (hn : 4 < n) {g : (ZMod p)[X]} (hg : g ≠ 0) (hd : g.natDegree ≤ 3) :
    ∃ x ∈ codeOf (Bridge.foldN n g), x ≠ 0 ∧ pairWeight x ≤ 5 := by
  have hdeg : g.natDegree < n := lt_of_le_of_lt hd (by omega)
  refine ⟨Bridge.foldN n g, Bridge.member (dvd_refl g), Bridge.nz hdeg hg, ?_⟩
  let S : Finset (Fin n) :=
    (Finset.univ : Finset (Fin 4)).image
        (fun j : Fin 4 => (⟨j.val, lt_of_lt_of_le j.isLt (by omega : 4 ≤ n)⟩ : Fin n))
      ∪ {⟨n - 1, by omega⟩}
  have hScard : S.card ≤ 5 := by
    have himg :
        ((Finset.univ : Finset (Fin 4)).image
          (fun j : Fin 4 => (⟨j.val, lt_of_lt_of_le j.isLt (by omega : 4 ≤ n)⟩ : Fin n))).card ≤ 4 :=
      le_trans Finset.card_image_le (by simp)
    calc S.card
        ≤ ((Finset.univ : Finset (Fin 4)).image
            (fun j : Fin 4 => (⟨j.val, lt_of_lt_of_le j.isLt (by omega : 4 ≤ n)⟩ : Fin n))).card
          + ({⟨n - 1, by omega⟩} : Finset (Fin n)).card := Finset.card_union_le _ _
      _ ≤ 4 + 1 := Nat.add_le_add himg (by simp)
      _ = 5 := rfl
  have hmem : ∀ i : Fin n, i.val ≤ 3 → i ∈ S := by
    intro i hi
    refine Finset.mem_union_left _ ?_
    refine Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext rfl
  have hsub :
      (Finset.univ.filter fun i =>
        (Bridge.foldN n g i, cycShift (Bridge.foldN n g) i) ≠ (0, 0)) ⊆ S := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne_or : Bridge.foldN n g i ≠ 0 ∨ cycShift (Bridge.foldN n g) i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hi (by simp [hcon.1, hcon.2])
    rcases hne_or with h | h
    · have hcoeff : g.coeff i.val ≠ 0 := by
        rwa [Bridge.small hdeg i] at h
      have hle : i.val ≤ 3 := le_trans (Polynomial.le_natDegree_of_ne_zero hcoeff) hd
      exact hmem i hle
    · have hshift : cycShift (Bridge.foldN n g) i = g.coeff ((i.val + 1) % n) :=
        Bridge.small hdeg _
      rw [hshift] at h
      have hle : (i.val + 1) % n ≤ 3 :=
        le_trans (Polynomial.le_natDegree_of_ne_zero h) hd
      by_cases htop : i.val + 1 = n
      · refine Finset.mem_union_right _ ?_
        simp only [Finset.mem_singleton]
        exact Fin.ext (by simp; omega)
      · have hmod : (i.val + 1) % n = i.val + 1 :=
          Nat.mod_eq_of_lt (by have := i.isLt; omega)
        rw [hmod] at hle
        exact hmem i (by omega)
  calc pairWeight (Bridge.foldN n g)
      = (Finset.univ.filter fun i =>
          (Bridge.foldN n g i, cycShift (Bridge.foldN n g) i) ≠ (0, 0)).card := rfl
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 5 := hScard

open Bridge LB Blocks DirectNine in
lemma DirectNine.recur {x : (Fin (3*p) → (ZMod p))} {w : (ZMod p)} (sz : (A x).card = 3)
    (z : M x 1 0 0 = 0) (u : M x 1 0 1 = 0) (v : M x 1 0 2 = 0)
    (rec0 : ∀ r < 3, M x 3 r 0 = w^2*M x 3 ((r+1)%3) 0) :
    ∀ r < 3, M x 3 r 1 = w^2*M x 3 ((r+1)%3) 1 := by
  obtain ⟨i,j,k,hij,hik,hjk,hs⟩ := card_eq_three.mp sz
  have hi := (memA x i).mp (by simp [hs])
  have hj := (memA x j).mp (by simp [hs])
  have hk := (memA x k).mp (by simp [hs])
  have eq : S x 1 0 = A x := by ext; simp [S,A]; omega
  simp [M,eq,hs,hij,hik,hjk] at z u v
  have h : (i.val:(ZMod p)) = j.val := by
    by_contra h
    have ik : (i.val:(ZMod p)) = k.val := by
      by_contra h'
      apply mul_ne_zero (mul_ne_zero hi (sub_ne_zero.mpr h)) (sub_ne_zero.mpr h')
      linear_combination v - ((j.val:(ZMod p))+k.val)*u + (j.val:(ZMod p))*k.val*z
    apply mul_ne_zero hj (sub_ne_zero.mpr (Ne.symm h))
    rw [←ik] at u
    linear_combination u - (i.val:(ZMod p))*z
  have h' : (k.val:(ZMod p)) = i.val := by
    rw [←h] at u
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show x k * ((k.val:(ZMod p))-i.val) = 0 by
      linear_combination u - (i.val:(ZMod p))*z)).resolve_left hk
  have rel (r : ℕ) : M x 3 r 1 = M x 3 r 0 * i.val := by
    unfold M
    rw [sum_mul]
    apply sum_congr rfl
    intro l hl
    have mem : l ∈ A x := (memA _ _).mpr (inS.mp hl).1
    rw [hs,mem_insert,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl <;> simp [←h,h']
  intro r hr
  rw [rel,rel,rec0 r hr,mul_assoc]

open Bridge LB Blocks DirectNine in
lemma DirectNine.low {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (a : ℕ) (ha : 2 ≤ a) (hb : a ≤ 3)
    (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ Perm3.family (3*p) w a 1 0) (hne : x ≠ 0) :
    a+3 ≤ pairWeight x := by
  have hp := minPrime w hw
  let g := (X-1)^a*(X-C w)
  unfold Perm3.family at hx
  rw [←fold3 (by omega),pow_zero,mul_one,pow_one] at hx
  have hd : g ∣ X^(3*p)-1 := by
    rw [eqChar,split3 w hw,mul_pow _ _ p,mul_pow _ _ p]
    exact (mul_dvd_mul (pow_dvd_pow _ (by omega : a ≤ p))
      (dvd_pow_self _ (by omega : p ≠ 0))).trans (dvd_mul_right _ _)
  have deg : g.natDegree = a+1 := by
    unfold g
    rw [←map_one (C : (ZMod p) →+* (ZMod p)[X]),natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _),natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one]
  have d := repDvd hd hx
  have root := (dvd_mul_right ((X-1)^a) (X-C w)).trans d
  have z (k : ℕ) (hk : k<a) : M x 1 0 k = 0 := by
    apply zeroM (by decide) _ (by decide)
    rw [pow_one]
    exact (pow_dvd_pow _ hk).trans root
  have r (i : ℕ) (hi : i<3) : M x 3 i 0 = w^2*M x 3 ((i+1)%3) 0 := by
    apply Scope9.rec3 hw 0 _ hi
    rw [pow_one]
    exact (mul_dvd_mul (dvd_pow_self _ (by omega : a ≠ 0)) (dvd_refl _)).trans d
  by_contra! bad
  have sz := sparse hd hx hne (by omega) (by omega)
  have small : (A x).card ≤ 2 := by
    by_contra! h
    have h6 := Scope9.fromRec hp hne r
      (recur (by omega) (z 0 (by omega)) (z 1 (by omega)) (z 2 (by omega)) r) (z 1 (by omega))
    omega
  have s := splitA x (by decide : 0 < 3)
  norm_num [sum_range_succ] at s
  have e (i : ℕ) (h : (S x 3 i).card = 0) : M x 3 i 0 = 0 := by simp [M,card_eq_zero.mp h]
  have r0 := r 0 (by decide)
  have r1 := r 1 (by decide)
  have r2 := r 2 (by decide)
  norm_num at r0 r1 r2
  have z0 : M x 3 0 0 = 0 := by
    rcases (show (S x 3 0).card = 0 ∨ (S x 3 1).card = 0 ∨ (S x 3 2).card = 0 by omega) with h|h|h
    · exact e _ h
    · rw [r0,e _ h,mul_zero]
    · rw [r0,r1,e _ h,mul_zero,mul_zero]
  have z2 : M x 3 2 0 = 0 := by rw [r2,z0,mul_zero]
  have z1 : M x 3 1 0 = 0 := by rw [r1,z2,mul_zero]
  have h6 := Scope9.bound6 hp hne (by intro i hi; interval_cases i <;> assumption) (z 1 (by omega))
  omega

open Bridge LB Blocks DirectNine in
theorem DirectNine.second {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) :
    pairMinEq (Perm3.family (3*p) w 2 1 0) 5 := by
  have hp := minPrime w hw
  have lo := low hw 2 (by decide) (by decide)
  refine ⟨lo,?_⟩
  have e : (X-1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:(ZMod p))
  have de : (X-1 : (ZMod p)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:(ZMod p))
  obtain ⟨x,h,ne,le⟩ := upper5 (n:=3*p) (by omega)
    (mul_ne_zero (pow_ne_zero 2 e) (X_sub_C_ne_zero w))
    (by rw [natDegree_mul (pow_ne_zero 2 e) (X_sub_C_ne_zero _),
      natDegree_pow,de,natDegree_X_sub_C])
  have mem : x ∈ Perm3.family (3*p) w 2 1 0 := by
    unfold Perm3.family
    rw [←fold3 (by omega),pow_zero,mul_one,pow_one]
    exact h
  exact ⟨x,mem,ne,le_antisymm le (lo x mem ne)⟩

open Bridge LB Blocks DirectNine in
lemma DirectNine.sorted {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (a b : ℕ)
    (hs : 4 ≤ a+b) (ha : b ≤ a) (hb : b ≠ 0)
    (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ Perm3.family (3*p) w a b 0) (ne : x ≠ 0) : 6 ≤ pairWeight x := by
  have hp := minPrime w hw
  have sub (c d : ℕ) (h : c ≤ a) (h' : d ≤ b) : x ∈ Perm3.family (3*p) w c d 0 := by
    unfold Perm3.family at hx ⊢
    rw [←fold3 (by omega),pow_zero,mul_one] at hx ⊢
    obtain ⟨q,e⟩ := mul_dvd_mul (pow_dvd_pow (X-1 : (ZMod p)[X]) h) (pow_dvd_pow (X-C w) h')
    rw [e,mul_comm _ q,Bridge.mul] at hx
    obtain ⟨z,rfl⟩ := hx
    exact ⟨_,(Perm3.assoc _ _ _).symm⟩
  by_cases h : 2 ≤ b
  · exact Scope9.lower220 hw x (sub 2 2 (by omega) h) ne
  · exact low hw 3 (by decide) (by decide) x (sub 3 1 (by omega) (by omega)) ne

open Bridge LB Blocks DirectNine in
theorem DirectNine.third {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (a b : ℕ)
    (hs : 4 ≤ a+b) (ha : a ≠ 0) (hb : b ≠ 0) (h1 : a+1 ≤ p) (h2 : b+1 ≤ p) :
    pairMinEq (Perm3.family (3*p) w a b 0) 6 := by
  have hp := minPrime w hw
  have lo (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ Perm3.family (3*p) w a b 0) (ne : x ≠ 0) : 6 ≤ pairWeight x := by
    by_cases h : b ≤ a
    · exact sorted hw a b hs h hb x hx ne
    have hn : 1 < 3*p := by omega
    obtain ⟨T,ht,wt,σ,u,hσ,hu,e⟩ := (Perm3.cyclic hn hw.pow_eq_one
      (by rw [pow_mul,hw.pow_eq_one,one_pow]) a b 0).trans (Perm3.reflect hn hw.pow_eq_one b 0 a)
    have hT : T x ∈ Perm3.family (3*p) w b a 0 := ht ▸ Set.mem_image_of_mem T hx
    rw [←wt]
    apply sorted hw b a (by omega) (by omega) ha _ hT
    intro z
    apply ne
    funext j
    obtain ⟨i,rfl⟩ := hσ.surjective j
    have hh := e x i
    rw [z,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hu i)
  obtain ⟨x,h,ne,le⟩ := upper6 w hw (by omega : a ≤ p) (by omega : b ≤ p)
  exact ⟨lo,x,h,ne,le_antisymm le (lo x h ne)⟩

open Bridge LB Blocks in
noncomputable def claim_9_ordered : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    (∀ (r2 : ℕ), 2 ≤ r2 → r2 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 0 r2 0 ω)) 4) ∧
    pairMinEq (codeOf (gen3p (n := 3 * p) 2 1 0 ω)) 5 ∧
    (∀ (r1 r2 : ℕ), 4 ≤ r1 + r2 → r1 ≠ 0 → r2 ≠ 0 → r1 + 1 ≤ p → r2 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 0 ω)) 6) ∧
    (∀ (r2 r3 : ℕ), 2 ≤ r2 + r3 → r2 + r3 ≤ 4 → r2 ≤ 2 → r3 ≤ r2 → r2 + 1 ≤ p → r3 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 2 r2 r3 ω)) 6)

open Bridge LB Blocks in
theorem prove_claim_9_ordered : claim_9_ordered := by
  intro p inst hp ho w hw hn
  exact ⟨fun r h g => HostNine.first ho w hw r h g,DirectNine.second hw,DirectNine.third hw,
    fun a b hs _ ha hb _ _ => Scope9.ordered_fourth hw a b ha hb hs⟩

-- Upper14


open Bridge LB Blocks in
lemma UpperFourteen.six (x : (Fin (3*p) → (ZMod p))) (a b c d : (Fin (3*p)))
    (h : ∀ i, x i ≠ 0 → i=a ∨ i=b ∨ i=c ∨ i=c+1 ∨ i=d ∨ i=d+1) :
    pairWeight x ≤ 10 := by
  let t : Finset (Fin (3*p)) := {a,a-1,b,b-1,c,c-1,c+1,d,d-1,d+1}
  have bound : t.card ≤ 10 := by
    unfold t
    repeat' (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
    simp
  apply le_trans _ bound
  apply card_le_card
  intro i hi
  have hh := (mem_filter.mp hi).2
  rw [cycShift_apply_finRotate,finRotate_apply] at hh
  have e : x i ≠ 0 ∨ x (i+1) ≠ 0 := by by_contra! bad; exact hh (Prod.ext bad.1 bad.2)
  simp only [t,mem_insert,mem_singleton]
  rcases e with h1|h1
  · rcases h _ h1 with e|e|e|e|e|e <;> simp only [e,or_true,true_or,eq_self]
  · have eq (j : (Fin (3*p))) (e : i+1=j) : i=j-1 := eq_sub_of_add_eq e
    rcases h _ h1 with e|e|e|e|e|e <;> have f := eq _ e <;> (try simp only [add_sub_cancel_right] at f) <;> simp only [f,or_true,true_or,eq_self]

open Bridge LB Blocks UpperFourteen in
lemma UpperFourteen.mon (_hp : 7 ≤ p) (a b c d : ℕ) (u v y z r s : (ZMod p))
    (ha : a=0) (hb : 0 < b ∧ b < 3*p) (hc : 0 < c ∧ c+1 < 3*p) (hd : 0 < d ∧ d+1 < 3*p)
    (hu : u ≠ 0) {g : (ZMod p)[X]}
    (dv : g ∣ monomial a u + monomial b v + monomial c y + monomial (c+1) z +
      monomial d r + monomial (d+1) s) : ¬pairMinEq (codeOf (foldN (3*p) g)) 11 := by
  let f := monomial a u + monomial b v + monomial c y + monomial (c+1) z +
      monomial d r + monomial (d+1) s
  have ne (k : ℕ) (hk : 0 < k) (hl : k<3*p) : (0:(Fin (3*p))) ≠ (k:(Fin (3*p))) := by
    intro h
    have e := congrArg Fin.val h
    rw [Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt hl] at e
    omega
  have nz : foldN (3*p) f ≠ 0 := by
    intro h
    have e := congrFun h 0
    simp only [f,map_add,Pi.add_apply,mono,ha,Nat.cast_zero,ite_true,Pi.zero_apply,
      ite_eq_right (ne b hb.1 hb.2),ite_eq_right (ne c hc.1 (by omega)),ite_eq_right (ne d hd.1 (by omega)),
      ite_eq_right (ne (c+1) (by omega) hc.2),ite_eq_right (ne (d+1) (by omega) hd.2),add_zero] at e
    exact hu e
  have le : pairWeight (foldN (3*p) f) ≤ 10 := by
    apply six _ a b c d
    intro i hi
    by_contra! h
    simp [f,mono,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2] at hi
  intro h
  exact (by decide : ¬11 ≤ 10) ((h.1 _ (Bridge.member dv) nz).trans le)

open Bridge LB Blocks UpperFourteen in
lemma UpperFourteen.frob (w : (ZMod p)) : (X-C w)^p = X^p-C w := by
  rw [sub_pow_char,←map_pow,ZMod.pow_card]

open Bridge LB Blocks UpperFourteen in
lemma UpperFourteen.one {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) {a b : ℕ} (ha : a≤p) (hb : b≤p) :
    ¬pairMinEq (Perm3.family (3*p) w a b 1) 11 := by
  have hp := minPrime w hw
  have wn : w ≠ 0 := by intro h; have := hw.pow_eq_one; simp [h] at this
  unfold Perm3.family
  rw [←fold3 (by omega),pow_one]
  apply mon hp 0 1 p (2*p) (-(w*w^2)) w ((1+w)*w^2) (-(1+w)) (-(w^2)) 1
    rfl (by omega) (by omega) (by omega) (neg_ne_zero.mpr (mul_ne_zero wn (pow_ne_zero _ wn)))
  apply dvd_trans (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ hb)) (dvd_refl _))
  rw [frob,sub_pow_char,one_pow]
  apply dvd_of_eq
  simp only [←C_mul_X_pow_eq_monomial,pow_add,show (X:(ZMod p)[X])^(2*p) = (X^p)^2 by rw [←pow_mul,mul_comm p],pow_zero,pow_one,
    map_mul,map_add,map_neg,map_one,map_pow]
  ring

open Bridge LB Blocks UpperFourteen in
lemma UpperFourteen.two {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) {a : ℕ} (ha : a ≤ p) :
    ¬pairMinEq (Perm3.family (3*p) w a 2 2) 11 := by
  have hp := minPrime w hw
  have wn := hw.ne_one (by decide)
  have rel : w^2+w+1 = 0 := by
    apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1)=0 by
      linear_combination hw.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr wn
  have rel' : (w^2)^2+w^2+1 = 0 := by linear_combination rel + w*hw.pow_eq_one
  have neq : w ≠ w^2 := by
    intro e
    apply wn
    have h : w^2=1 := by simpa only [pow_succ w 2,←e,←sq] using hw.pow_eq_one
    exact e.trans h
  let f : (ZMod p)[X] := 1-X^2+(1+2*X)*X^p
  have dbl (z : (ZMod p)) (hz : z^2+z+1=0) : (X-C z)^2 ∣ f := by
    have t := congrArg (C : (ZMod p) →+* (ZMod p)[X]) hz
    simp only [map_add,map_one,map_zero,map_pow] at t
    have e : f = -(X-C z)^2 + (1+2*X)*(X^p-C z) := by
      unfold f
      linear_combination t
    rw [e,←frob]
    exact dvd_add (dvd_neg.mpr (dvd_refl _)) (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have cop := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr neq))
  have d := cop.pow.mul_dvd (dbl w rel) (dbl _ rel')
  unfold Perm3.family
  rw [←fold3 (by omega),mul_assoc]
  apply mon hp 0 2 (p+1) (2*p) 1 (-1) 2 1 (-1) (-2) rfl (by omega) (by omega) (by omega) one_ne_zero
  apply dvd_trans (mul_dvd_mul (pow_dvd_pow _ ha) d)
  rw [sub_pow_char,one_pow]
  apply dvd_neg.mp
  apply dvd_of_eq
  unfold f
  simp only [←C_mul_X_pow_eq_monomial,pow_add,show (X:(ZMod p)[X])^(2*p) = (X^p)^2 by rw [←pow_mul,mul_comm p],
    pow_zero,pow_one,map_neg,map_one,map_ofNat]
  ring

-- Lower14


open Bridge LB Blocks in
lemma FiveThreeTwo.vanishAll {ι : Type} [DecidableEq ι] (s : Finset ι) (t : ι → (ZMod p))
    (ht : Set.InjOn t ↑s) (a : ι → (ZMod p))
    (h : ∀ k < s.card, ∑ i ∈ s, a i * (t i)^k = 0) :
    ∀ i ∈ s, a i = 0 := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j s hj ih =>
    have zero (i : ι) (hi : i ∈ s) : a i = 0 := by
      have d := ih (ht.mono (by intro x hx; exact mem_insert_of_mem hx))
        (fun l => a l * (t l - t j)) (by
          intro k hk
          have u := h k (by rw [card_insert_of_notMem hj]; omega)
          have v := h (k+1) (by rw [card_insert_of_notMem hj]; omega)
          rw [sum_insert hj] at u v
          change ∑ i ∈ s, a i * (t i-t j) * t i^k = 0
          rw [show (∑ i ∈ s, a i * (t i-t j) * t i^k) =
              (∑ i ∈ s, a i * t i^(k+1)) - t j * ∑ i ∈ s, a i * t i^k by
            rw [Finset.mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intros; ring]
          linear_combination v - (t j)*u) i hi
      exact (mul_eq_zero.mp d).resolve_right (sub_ne_zero.mpr (fun e =>
        hj (ht (mem_insert_of_mem hi) (mem_insert_self _ _) e ▸ hi)))
    intro i hi
    rcases mem_insert.mp hi with rfl|hs
    · have u := h 0 (by simp)
      rw [sum_insert hj,sum_eq_zero (fun l hl => by rw [zero l hl,zero_mul])] at u
      simpa using u
    · exact zero i hs

open Bridge LB Blocks FiveThreeTwo in
noncomputable def FiveThreeTwo.G (w : (ZMod p)) := (X-1)^5*(X-C w)^3*(X-C (w^2))^2

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.divides {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) : G w ∣ X^(3*p)-1 := by
  have hp := minPrime w hw
  rw [eqChar,split3 w hw,mul_pow,mul_pow]
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega))
    (pow_dvd_pow _ (by omega))) (pow_dvd_pow _ (by omega))

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.degree (w : (ZMod p)) : (G w).natDegree = 10 := by
  unfold G
  rw [←map_one (C : (ZMod p) →+* (ZMod p)[X])]
  have a := pow_ne_zero 5 (X_sub_C_ne_zero (1:(ZMod p)))
  have b := pow_ne_zero 3 (X_sub_C_ne_zero w)
  have c := pow_ne_zero 2 (X_sub_C_ne_zero (w^2))
  rw [natDegree_mul (mul_ne_zero a b) c,natDegree_mul a b]
  simp only [natDegree_pow,natDegree_X_sub_C]

open Bridge LB Blocks FiveThreeTwo in
structure FiveThreeTwo.Data (w : (ZMod p)) (x : (Fin (3*p) → (ZMod p))) : Prop where
  z : ∀ i < 3, M x 3 i 0 = 0
  u : ∀ i < 3, M x 3 i 1 = 0
  r : ∀ i < 3, M x 3 i 2 = w^2 * M x 3 ((i+1)%3) 2
  g : ∀ k < 5, M x 3 0 k + M x 3 1 k + M x 3 2 k = 0

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.data {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) {x : (Fin (3*p) → (ZMod p))}
    (hx : x ∈ codeOf (foldN (3*p) (G w))) : Data w x := by
  have d := repDvd (divides hw) hx
  have t : (X^3-1)^2 ∣ reprN x := by
    rw [split3 w hw,mul_pow,mul_pow]
    exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by decide : 2≤5))
      (pow_dvd_pow _ (by decide : 2≤3))) (dvd_refl _)).trans d
  refine ⟨fun i hi => zeroM (by decide : 0 < 3)
    ((pow_dvd_pow _ (by decide : 0+1 ≤ 2)).trans t) hi,
    fun i hi => zeroM (by decide : 0 < 3) t hi,?_,?_⟩
  · intro i hi
    apply Scope9.rec3 hw _ _ hi
    rw [mul_pow]
    exact (mul_dvd_mul (pow_dvd_pow _ (by decide : 2+1 ≤ 5)) (dvd_refl _)).trans
      ((dvd_mul_right _ _).trans d)
  · intro k hk
    have u : M x 1 0 k = 0 := by
      apply zeroM (by decide) _ (by decide)
      rw [pow_one]
      exact (pow_dvd_pow _ hk).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans d))
    rw [combine x (one_dvd 3) (by decide)] at u
    simpa [sum_range_succ] using u

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.shape {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) {x : (Fin (3*p) → (ZMod p))}
    (hx : x ∈ codeOf (foldN (3*p) (G w))) (ne : x ≠ 0) (wt : pairWeight x ≤ 11) :
    (A x).card = 9 ∧ (B x \ A x).card = 2 ∧ M x 3 0 2 ≠ 0 ∧
    ∀ i < 3, (S x 3 i).card = 3 := by
  have hp := minPrime w hw
  have hc := (Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) (by omega : 3 < p) Fact.out).symm
  have h := data hw hx
  have sm := sparse (divides hw) hx ne (by omega) (by rw [degree]; exact wt)
  have a := splitA x (by decide : 0 < 3)
  have b := splitWeight x (by decide : 0 < 3)
  have hd := dvd_mul_right 3 p
  have b0 := bounds x (by decide) hd (by decide : 0 < 3)
  have b1 := bounds x (by decide) hd (by decide : 1 < 3)
  have b2 := bounds x (by decide) hd (by decide : 2<3)
  have r0 := h.r 0 (by decide)
  have r1 := h.r 1 (by decide)
  have r2 := h.r 2 (by decide)
  norm_num [sum_range_succ] at a b b0 b1 b2 r0 r1 r2
  have many (i : ℕ) (hi : i<3) (hm : M x 3 i 2 = 0) :
      (S x 3 i).card = 0 ∨ 4 ≤ (S x 3 i).card :=
    or_iff_not_imp_left.mpr ((sizes hc (h.z i hi)).2.2.2 (h.u i hi) hm)
  have nn : M x 3 0 2 ≠ 0 := by
    intro e
    have z0 := many 0 (by decide) e
    have z2 := many 2 (by decide) (by rw [r2,e,mul_zero])
    have z1 := many 1 (by decide) (by rw [r1,r2,e,mul_zero,mul_zero])
    obtain ⟨i,hi,si⟩ := LB.nonempty x (by decide : 0 < 3) ne
    have le : (S x 3 i).card ≤ 5 := by interval_cases i <;> omega
    have all (k : ℕ) (hk : k < (S x 3 i).card) : M x 3 i k = 0 := by
      have g := h.g k (by omega)
      interval_cases i
      · have v1 : M x 3 1 k = 0 := by simp [M,card_eq_zero.mp (show (S x 3 1).card=0 by omega)]
        have v2 : M x 3 2 k = 0 := by simp [M,card_eq_zero.mp (show (S x 3 2).card=0 by omega)]
        simpa [v1,v2] using g
      · have v0 : M x 3 0 k = 0 := by simp [M,card_eq_zero.mp (show (S x 3 0).card=0 by omega)]
        have v2 : M x 3 2 k = 0 := by simp [M,card_eq_zero.mp (show (S x 3 2).card=0 by omega)]
        simpa [v0,v2] using g
      · have v0 : M x 3 0 k = 0 := by simp [M,card_eq_zero.mp (show (S x 3 0).card=0 by omega)]
        have v1 : M x 3 1 k = 0 := by simp [M,card_eq_zero.mp (show (S x 3 1).card=0 by omega)]
        simpa [v0,v1] using g
    obtain ⟨j,hj⟩ := card_pos.mp si
    apply (inS.mp hj).1
    exact vanishAll (S x 3 i) (fun j => (j.val:(ZMod p)))
      (fun _ ha _ hb e => Classical.byContradiction fun hh => inject hc ha hb hh e) x all j hj
  have n1 : M x 3 1 2 ≠ 0 := fun e => nn (by rw [r0,e,mul_zero])
  have n2 : M x 3 2 2 ≠ 0 := fun e => n1 (by rw [r1,e,mul_zero])
  have low (i : ℕ) (hi : i<3) (hm : M x 3 i 2 ≠ 0) : 3 ≤ (S x 3 i).card := by
    obtain ⟨o,z,t,_⟩ := sizes hc (h.z i hi)
    have u : (S x 3 i).card ≠ 2 := fun he => t he (h.u i hi)
    have v : (S x 3 i).card ≠ 0 := fun he => hm (z he).2
    omega
  have l0 := low 0 (by decide) nn
  have l1 := low 1 (by decide) n1
  have l2 := low 2 (by decide) n2
  refine ⟨by omega,?_,nn,?_⟩
  · rw [card_sdiff_of_subset (leftB x)]
    change pairWeight x - _ = 2
    omega
  · intro i hi; interval_cases i <;> omega

open Bridge LB Blocks FiveThreeTwo in
noncomputable def FiveThreeTwo.T (a b c : (ZMod p)) := a^2+b^2+c^2+a*b+a*c+b*c

open Bridge LB Blocks FiveThreeTwo in
noncomputable def FiveThreeTwo.Triple (x : (Fin (3*p) → (ZMod p))) (r : ℕ) (a b c : (ZMod p)) : Prop :=
    M x 3 r 3 = (a+b+c)*M x 3 r 2 ∧ M x 3 r 4 = T a b c*M x 3 r 2

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.triple {w : (ZMod p)} {x : (Fin (3*p) → (ZMod p))} (h : Data w x) {r : ℕ} (hr : r<3)
    (sz : (S x 3 r).card = 3) (a b c : ℕ) (ab : a<b) (bc : b<c)
    (ha : a ∈ (S x 3 r).image Fin.val) (hb : b ∈ (S x 3 r).image Fin.val)
    (hc : c ∈ (S x 3 r).image Fin.val) : Triple x r a b c := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  have ij : i ≠ j := by omega
  have ik : i ≠ k := by omega
  have jk : j ≠ k := by omega
  have eq : S x 3 r = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hi,insert_subset_iff.mpr ⟨hj,singleton_subset_iff.mpr hk⟩⟩
    · rw [sz,card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩]
  have z := h.z r hr
  have u := h.u r hr
  unfold Triple T
  simp [M,eq,ij,ik,jk] at z u ⊢
  let a : (ZMod p) := i.val
  let b : (ZMod p) := j.val
  let c : (ZMod p) := k.val
  constructor
  · linear_combination (a*b*c)*z - (a*b+a*c+b*c)*u
  · linear_combination ((a+b+c)*a*b*c)*z + (a*b*c-(a+b+c)*(a*b+a*c+b*c))*u

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.constraints {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) {x : (Fin (3*p) → (ZMod p))} (h : Data w x)
    (ne : M x 3 0 2 ≠ 0) {a b c d e f g i j : (ZMod p)}
    (h0 : Triple x 0 a b c) (h1 : Triple x 1 d e f) (h2 : Triple x 2 g i j) :
    (a+b+c)+w*(d+e+f)+w^2*(g+i+j) = 0 ∧
    T a b c+w*T d e f+w^2*T g i j = 0 := by
  have r0 := h.r 0 (by decide)
  have r2 := h.r 2 (by decide)
  norm_num at r0 r2
  have r1 : M x 3 1 2 = w * M x 3 0 2 := by rw [r0,←mul_assoc,←pow_succ',hw.pow_eq_one,one_mul]
  constructor
  · have e3 := h.g 3 (by decide)
    rw [h0.1,h1.1,h2.1,r1,r2] at e3
    apply (mul_eq_zero.mp _).resolve_right ne
    linear_combination e3
  · have e4 := h.g 4 (by decide)
    rw [h0.2,h1.2,h2.2,r1,r2] at e4
    apply (mul_eq_zero.mp _).resolve_right ne
    linear_combination e4

-- Runs14


open Bridge LB Blocks in
lemma Runs.weight (x : Fin n → (ZMod p)) (a : Fin n) :
    pairWeight (fun i => x (i+a)) = pairWeight x := by
  let y := fun i => x (i+a)
  have e : B x = (B y).image (fun i => i+a) := by
    ext i
    constructor
    · intro hi
      refine mem_image.mpr ⟨i-a,?_,sub_add_cancel _ _⟩
      simpa only [B,mem_filter,mem_univ,cycShift_apply_finRotate,finRotate_apply,y,
        add_right_comm (i-a) 1 a,sub_add_cancel] using hi
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simpa only [B,mem_filter,mem_univ,cycShift_apply_finRotate,finRotate_apply,y,
        add_right_comm j 1 a] using hj
  change (B y).card = (B x).card
  rw [e,card_image_of_injective _ (fun _ _ h => add_right_cancel h)]

open Bridge LB Blocks Runs in
lemma Runs.intervals (U : Finset ℕ) (sz : U.card = 9) (h0 : 0 ∈ U)
    (t : ℕ) (ht : t∈U) (pos : 0 < t) (gap : t-1∉U)
    (down : ∀ k ∈ U, 0 < k → k≠t → k-1 ∈ U) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 8 ∧ l<t ∧
      ∀ k, k<l ∨ (t≤k ∧ k+l<t+9) → k∈U := by
  let V := U.filter (· < t)
  have nv : V.Nonempty := ⟨0,mem_filter.mpr ⟨h0,pos⟩⟩
  let a := V.max' nv
  let b := U.max' ⟨t,ht⟩
  have ha : a ∈ V := max'_mem _ _
  have hb : b ∈ U := max'_mem _ _
  obtain ⟨ua,at'⟩ := mem_filter.mp ha
  have bt : t ≤ b := le_max' _ _ ht
  have low (i j : ℕ) (hj : j∈U) (ij : i≤j) (h : j<t ∨ t≤ i) : i∈U := by
    induction j, ij using Nat.le_induction with
    | base => exact hj
    | succ j _ ih => exact ih (down _ hj (by omega) (by omega)) (by omega)
  have bound : U ⊆ range (a+1) ∪ (range (b-t+1)).image (fun i => t+i) := by
    intro k hk
    by_cases e : k<t
    · have le : k ≤ a := le_max' V k (mem_filter.mpr ⟨hk,e⟩)
      exact mem_union_left _ (mem_range.mpr (by omega))
    · have le : k ≤ b := le_max' U k hk
      exact mem_union_right _ (mem_image.mpr ⟨k-t,mem_range.mpr (by omega),by omega⟩)
  have h := (card_le_card bound).trans (card_union_le _ _)
  have g := h.trans (Nat.add_le_add (le_refl _) card_image_le)
  rw [card_range,card_range] at g
  have neq : a ≠ t-1 := fun e => gap (e ▸ ua)
  refine ⟨min (a+1) 8,by omega,by omega,by omega,?_⟩
  intro k hk
  rcases hk with hk|hk
  · exact low _ a ua (by omega) (by omega)
  · exact low _ b hb (by omega) (by omega)

open Bridge LB Blocks Runs in
lemma Runs.obtainRuns {x : Fin n → (ZMod p)} (ha : (A x).card = 9) (hb : (B x \ A x).card = 2)
    (start : x 0 ≠ 0) (last : x (0-1) = 0) :
    ∃ t l : ℕ, 1 ≤ l ∧ l ≤ 8 ∧ l<t ∧
      ∀ k, k<l ∨ (t≤k ∧ k+l<t+9) → k ∈ (A x).image Fin.val := by
  let U := (A x).image Fin.val
  have cut (i : Fin n) : i ∈ B x \ A x ↔ x i = 0 ∧ x (i+1) ≠ 0 := by
    simp [B,memA,cycShift_apply_finRotate,finRotate_apply]
    tauto
  have endcut : 0-1 ∈ B x \ A x := (cut _).mpr ⟨last,by simpa using start⟩
  obtain ⟨q,r,neq,e⟩ := card_eq_two.mp hb
  have other : ∃ j : Fin n, j ≠ 0-1 ∧ B x \ A x = {0-1,j} := by
    rw [e,mem_insert,mem_singleton] at endcut
    rcases endcut with h|h
    · exact ⟨r,by rw [h]; exact Ne.symm neq,by rw [e,h]⟩
    · exact ⟨q,by rw [h]; exact neq,by rw [e,h,pair_comm]⟩
  obtain ⟨j,hj,eq⟩ := other
  have jp := (cut j).mp (by simp [eq])
  have he (i : Fin n) : i.val ∈ U ↔ x i ≠ 0 := by
    rw [←memA]
    constructor
    · intro hi
      obtain ⟨j,hj,hij⟩ := mem_image.mp hi
      exact Fin.ext hij ▸ hj
    · exact fun hi => mem_image_of_mem _ hi
  have jp0 : j+1 ≠ 0 := fun e => hj (eq_sub_of_add_eq e)
  have pos : 0 < (j+1).val := Nat.pos_of_ne_zero (fun h => jp0 (Fin.ext h))
  have pred (i : Fin n) (hi : 0 < i.val) : (i-1).val = i.val-1 := by
    have e : i-1 = ((i.val-1:ℕ):Fin n) := by
      apply sub_eq_iff_eq_add.mpr
      rw [←Nat.cast_one (R:=Fin n),←Nat.cast_add,Nat.sub_add_cancel hi]; simp
    rw [e,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have no : (j+1).val - 1 ∉ U := by
    rw [←pred _ pos,add_sub_cancel_right,he]
    exact fun h => h jp.1
  refine ⟨(j+1).val,intervals U (by unfold U; rw [card_image_of_injective _ Fin.val_injective,ha])
    (he 0 |>.mpr start) _ ((he _).mpr jp.2) pos no ?_⟩
  intro k hk kp kt
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  rw [←pred _ kp,he]
  intro z
  have h : i-1 ∈ B x \ A x := (cut _).mpr ⟨z,by rw [sub_add_cancel]; exact (memA _ _).mp hi⟩
  rw [eq,mem_insert,mem_singleton] at h
  rcases h with h|h
  · have f : i=0 := by simpa using congrArg (fun k : Fin n => k+1) h
    simp [f] at kp
  · exact kt (congrArg Fin.val (by rw [←h,sub_add_cancel]))

-- Cases14

variable {w : ZMod p} {x : Fin (3*p) → ZMod p} {l t : ℕ}


open Bridge LB Blocks FiveThreeTwo in
noncomputable def FiveThreeTwo.InRun (l t k : ℕ) := k<l ∨ t≤k ∧ k+l<t+9

open Bridge LB Blocks FiveThreeTwo in
structure FiveThreeTwo.Pattern (w : (ZMod p)) (x : (Fin (3*p) → (ZMod p))) (l t : ℕ) : Prop where
  hw : IsPrimitiveRoot w 3
  h : Data w x
  ne : M x 3 0 2 ≠ 0
  sz : ∀ r < 3, (S x 3 r).card = 3
  lt : l<t
  run : ∀ k, InRun l t k → k ∈ (A x).image Fin.val

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.Pattern.mem (h : Pattern w x l t) (k r : ℕ) (hk : InRun l t k ∧ k%3=r) :
    k ∈ (S x 3 r).image Fin.val := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (h.run k hk.1)
  exact mem_image.mpr ⟨i,inS.mpr ⟨(memA _ _).mp hi,hk.2⟩,rfl⟩

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.Pattern.tri (h : Pattern w x l t) (r a b c : ℕ)
    (e : r<3 ∧ a<b ∧ b<c ∧ (InRun l t a ∧ a%3=r) ∧ (InRun l t b ∧ b%3=r) ∧
     (InRun l t c ∧ c%3=r)) : Triple x r a b c := by
  obtain ⟨hr,ab,bc,ha,hb,hc⟩ := e
  exact triple h.h hr (h.sz _ hr) a b c ab bc (h.mem _ _ ha) (h.mem _ _ hb) (h.mem _ _ hc)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.Pattern.four (h : Pattern w x l t) (r a b c d : ℕ)
    (e : r<3 ∧ a<b ∧ b<c ∧ c<d ∧ (InRun l t a ∧ a%3=r) ∧ (InRun l t b ∧ b%3=r) ∧
     (InRun l t c ∧ c%3=r) ∧ (InRun l t d ∧ d%3=r)) : False := by
  obtain ⟨hr,ab,bc,cd,ha,hb,hc,hd⟩ := e
  have sub : ({a,b,c,d} : Finset ℕ) ⊆ (S x 3 r).image Fin.val :=
    insert_subset_iff.mpr ⟨h.mem _ _ ha,insert_subset_iff.mpr ⟨h.mem _ _ hb,
      insert_subset_iff.mpr ⟨h.mem _ _ hc,singleton_subset_iff.mpr (h.mem _ _ hd)⟩⟩⟩
  have le := (card_le_card sub).trans card_image_le
  have card : ({a,b,c,d} : Finset ℕ).card = 4 := by
    rw [card_insert_of_notMem (by simp; omega),card_eq_three.mpr ⟨b,c,d,by omega,by omega,by omega,rfl⟩]
  rw [card,h.sz _ hr] at le
  omega

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.constants (hw : IsPrimitiveRoot w 3) :
    w^2+w+1=0 ∧ 1+w ≠ 0 ∧ (3:(ZMod p))≠0 ∧ (6:(ZMod p))≠0 ∧ (9:(ZMod p))≠0 ∧ (15:(ZMod p))≠0 ∧ (27:(ZMod p))≠0 := by
  have hp := minPrime w hw
  have nz (m : ℕ) (hm : 0 < m) (hl : m<p) : (m:(ZMod p)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt hm hl
  have e : w^2+w+1=0 := by
    apply (mul_eq_zero.mp (show (w^2+w+1)*(w-1)=0 by
      linear_combination hw.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr (hw.ne_one (by decide))
  have ne : w ≠ 0 := by intro he; simp [he] at e
  have n2 : (2:(ZMod p))≠0 := by simpa using nz 2 (by decide) (by omega)
  have n3 : (3:(ZMod p))≠0 := by simpa using nz 3 (by decide) (by omega)
  have n5 : (5:(ZMod p))≠0 := by simpa using nz 5 (by decide) (by omega)
  refine ⟨e,?_,n3,?_,?_,?_,?_⟩
  · intro h; apply pow_ne_zero 2 ne; linear_combination e - h
  · convert mul_ne_zero n2 n3 using 1; norm_num
  · convert mul_ne_zero n3 n3 using 1; norm_num
  · convert mul_ne_zero n3 n5 using 1; norm_num
  · convert mul_ne_zero (mul_ne_zero n3 n3) n3 using 1; norm_num

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len1 (h : Pattern w x 1 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · exact h.four 0 0 t (t+3) (t+6) (by unfold InRun; omega)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 (t+2) (t+5) (by unfold InRun; omega))
      (h.tri 1 t (t+3) (t+6) (by unfold InRun; omega))
      (h.tri 2 (t+1) (t+4) (t+7) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n15
    linear_combination -(g - (12 + (3)*w + 3*(t:(ZMod p)))*f + (3)*(-3 + (0)*(t:(ZMod p)))*rel)
  · exact h.four 0 0 (t+1) (t+4) (t+7) (by unfold InRun; omega)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len2 (h : Pattern w x 2 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · exact h.four 0 0 t (t+3) (t+6) (by unfold InRun; omega)
  · exact h.four 1 1 t (t+3) (t+6) (by unfold InRun; omega)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 (t+1) (t+4) (by unfold InRun; omega))
      (h.tri 1 1 (t+2) (t+5) (by unfold InRun; omega))
      (h.tri 2 t (t+3) (t+6) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply mul_ne_zero n3 nw
    linear_combination -(g - (10 + (1)*w + 3*(t:(ZMod p)))*f + (1)*(-1 + (-1)*(t:(ZMod p)))*rel)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len3 (h : Pattern w x 3 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 t (t+3) (by unfold InRun; omega))
      (h.tri 1 1 (t+1) (t+4) (by unfold InRun; omega))
      (h.tri 2 2 (t+2) (t+5) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n27
    linear_combination ((-3 + (3)*w)*f - (3)*(-3 + (0)*(t:(ZMod p)))*rel)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 (t+2) (t+5) (by unfold InRun; omega))
      (h.tri 1 1 t (t+3) (by unfold InRun; omega))
      (h.tri 2 2 (t+1) (t+4) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n9
    linear_combination ((3 + (3)*w)*f - (3)*(-3 + (0)*(t:(ZMod p)))*rel)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 (t+1) (t+4) (by unfold InRun; omega))
      (h.tri 1 1 (t+2) (t+5) (by unfold InRun; omega))
      (h.tri 2 2 t (t+3) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n9
    linear_combination ((-3 + (-3)*w)*f - (-3)*(3 + (0)*(t:(ZMod p)))*rel)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len4 (h : Pattern w x 4 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · exact h.four 0 0 3 t (t+3) (by unfold InRun; omega)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 (t+2) (by unfold InRun; omega))
      (h.tri 1 1 t (t+3) (by unfold InRun; omega))
      (h.tri 2 2 (t+1) (t+4) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n6
    linear_combination -(g - (8 + (2)*w + 2*(t:(ZMod p)))*f + (2)*(-3 + (0)*(t:(ZMod p)))*rel)
  · exact h.four 0 0 3 (t+1) (t+4) (by unfold InRun; omega)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len5 (h : Pattern w x 5 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · exact h.four 0 0 3 t (t+3) (by unfold InRun; omega)
  · exact h.four 1 1 4 t (t+3) (by unfold InRun; omega)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 (t+1) (by unfold InRun; omega))
      (h.tri 1 1 4 (t+2) (by unfold InRun; omega))
      (h.tri 2 2 t (t+3) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply mul_ne_zero n6 nw
    linear_combination (g - (8 + (2)*w + 2*(t:(ZMod p)))*f + (2)*(2 + (-1)*(t:(ZMod p)))*rel)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len6 (h : Pattern w x 6 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 t (by unfold InRun; omega))
      (h.tri 1 1 4 (t+1) (by unfold InRun; omega))
      (h.tri 2 2 5 (t+2) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n27
    linear_combination ((-3 + (3)*w)*f - (3)*(-3 + (0)*(t:(ZMod p)))*rel)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 (t+2) (by unfold InRun; omega))
      (h.tri 1 1 4 t (by unfold InRun; omega))
      (h.tri 2 2 5 (t+1) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n9
    linear_combination ((0 + (3)*w)*f - (3)*(-3 + (0)*(t:(ZMod p)))*rel)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 (t+1) (by unfold InRun; omega))
      (h.tri 1 1 4 (t+2) (by unfold InRun; omega))
      (h.tri 2 2 5 t (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n9
    linear_combination ((-3 + (0)*w)*f - (0)*(0 + (0)*(t:(ZMod p)))*rel)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len7 (h : Pattern w x 7 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · exact h.four 0 0 3 6 t (by unfold InRun; omega)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 6 (by unfold InRun; omega))
      (h.tri 1 1 4 t (by unfold InRun; omega))
      (h.tri 2 2 5 (t+1) (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply n3
    linear_combination (g - (10 + (1)*w + 1*(t:(ZMod p)))*f + (1)*(-3 + (0)*(t:(ZMod p)))*rel)
  · exact h.four 0 0 3 6 (t+1) (by unfold InRun; omega)

open Bridge LB Blocks FiveThreeTwo in
lemma FiveThreeTwo.len8 (h : Pattern w x 8 t) : False := by
  have lt := h.lt
  obtain ⟨rel,nw,n3,n6,n9,n15,n27⟩ := constants h.hw
  have mod : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases mod with m|m|m
  · exact h.four 0 0 3 6 t (by unfold InRun; omega)
  · exact h.four 1 1 4 7 t (by unfold InRun; omega)
  · obtain ⟨f,g⟩ := constraints h.hw h.h h.ne
      (h.tri 0 0 3 6 (by unfold InRun; omega))
      (h.tri 1 1 4 7 (by unfold InRun; omega))
      (h.tri 2 2 5 t (by unfold InRun; omega))
    unfold T at g
    push_cast at f g
    rw [show w^2 = -w-1 by linear_combination rel] at f g
    apply mul_ne_zero n15 nw
    linear_combination (g - (12 + (3)*w + 1*(t:(ZMod p)))*f + (3)*(5 + (-1)*(t:(ZMod p)))*rel)

open Bridge LB Blocks FiveThreeTwo in
theorem FiveThreeTwo.lower532 (hw : IsPrimitiveRoot w 3) (x : (Fin (3*p) → (ZMod p))) (hx : x ∈ Perm3.family (3*p) w 5 3 2)
    (ne : x ≠ 0) : 12 ≤ pairWeight x := by
  have hp := minPrime w hw
  by_contra! bad
  obtain ⟨a,ha,hb⟩ := gap ne (by omega)
  let y := fun i => x (i+a)
  have start : y 0 ≠ 0 := by simpa [y] using (memA _ _).mp ha
  have last : y (0-1) = 0 := by
    rw [memA,not_not] at hb
    unfold y; rwa [show (0:Fin (3*p))-1+a=a-1 by abel]
  have hy : y ∈ codeOf (foldN (3*p) (G w)) := by
    unfold G
    rw [fold3 (by omega)]
    exact move hx a
  have yn : y ≠ 0 := fun h => start (congrFun h 0)
  have wt : pairWeight y ≤ 11 := by unfold y; rw [Runs.weight]; omega
  obtain ⟨sz,cut,z,sz3⟩ := shape hw hy yn wt
  obtain ⟨t,l,lo,hi,lt,run⟩ := Runs.obtainRuns sz cut start last
  have pat : Pattern w y l t := ⟨hw,data hw hy,z,sz3,lt,run⟩
  interval_cases l
  · exact len1 pat
  · exact len2 pat
  · exact len3 pat
  · exact len4 pat
  · exact len5 pat
  · exact len6 pat
  · exact len7 pat
  · exact len8 pat

-- Direct14


open Bridge LB Blocks in
lemma DirectFourteen.transfer {A B : Set (Fin (3*p) → (ZMod p))} (h : Perm3.Strong A B) (m : pairMinEq A 11) : pairMinEq B 11 := by
  obtain ⟨T,rfl,wt,σ,a,hs,ha,e⟩ := h
  have eq (x : (Fin (3*p) → (ZMod p))) : T x = 0 ↔ x = 0 := by
    constructor
    · intro hz
      funext j
      obtain ⟨i,rfl⟩ := hs.surjective j
      have f := e x i
      rw [hz,Pi.zero_apply] at f
      exact (mul_eq_zero.mp f.symm).resolve_left (ha i)
    · intro hz
      funext i
      simp [e,hz]
  constructor
  · rintro _ ⟨x,hx,rfl⟩ ne
    rw [wt]
    exact m.1 x hx (mt (eq x).mpr ne)
  · obtain ⟨x,hx,ne,w⟩ := m.2
    exact ⟨T x,Set.mem_image_of_mem _ hx,mt (eq x).mp ne,(wt x).trans w⟩

open Bridge LB Blocks DirectFourteen in
theorem DirectFourteen.sorted {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (a b c : ℕ) (hc : c≤b) (hb : b≤a)
    (ha : a≤p) (sum : a+b+c≤10) : ¬pairMinEq (Perm3.family (3*p) w a b c) 11 := by
  rcases claim14_sorted_classify hc hb sum with h|h|⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · interval_cases c
    · exact tri14_min_zero_not_pairMinEq11 w hw ha (by omega)
    · exact UpperFourteen.one hw ha (by omega)
  · exact tri14_max_le_four_not_pairMinEq11 w hw h (by omega) (by omega)
  · exact UpperFourteen.two hw ha
  · intro h
    obtain ⟨x,hx,ne,e⟩ := h.2
    have := FiveThreeTwo.lower532 hw x hx ne
    omega

open Bridge LB Blocks DirectFourteen in
theorem DirectFourteen.arbitrary {w : (ZMod p)} (hw : IsPrimitiveRoot w 3) (a b c : ℕ)
    (ha : a+1 ≤ p) (hb : b+1 ≤ p) (hc : c+1 ≤ p) (sum : a+b+c≤10) :
    ¬pairMinEq (Perm3.family (3*p) w a b c) 11 := by
  have hp := minPrime w hw
  have hn : 1 < 3*p := by omega
  have rot := Perm3.cyclic hn hw.pow_eq_one (by rw [pow_mul,hw.pow_eq_one,one_pow])
  have rev := Perm3.reflect hn hw.pow_eq_one
  intro m
  have first (u v z : ℕ) (hv : v≤u) (hz : z≤u) (hu : u≤p) (sm : u+v+z≤10)
      (q : pairMinEq (Perm3.family (3*p) w u v z) 11) : False := by
    rcases le_total z v with h|h
    · exact sorted hw u v z h hv hu sm q
    · exact sorted hw u z v h hz hu (by omega) (transfer (rev u v z) q)
  rcases (show (b≤a ∧ c≤a) ∨ (c≤b ∧ a≤b) ∨ (a≤c ∧ b≤c) by omega) with h|h|h
  · exact first a b c h.1 h.2 (by omega) sum m
  · exact first b c a h.1 h.2 (by omega) (by omega) (transfer (rot a b c) m)
  · exact first c a b h.1 h.2 (by omega) (by omega) (transfer ((rot a b c).trans (rot b c a)) m)

open Bridge LB Blocks in
theorem prove_snapshot_14 : snapshot_14 := by
  intro p inst hp ho w hw a b c ha hb hc hs hn
  have h := DirectFourteen.arbitrary hw a b c ha hb hc hs
  exact ⟨h,h⟩

-- Review16

local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem refute_snapshot_6 : ¬ snapshot_6 := by
  intro h
  have hp : Nat.Prime 3 := by decide
  have hodd : Odd 3 := ⟨1, rfl⟩
  have hl : 0 < 1 := by decide
  have hω : IsPrimitiveRoot (2 : ZMod 3) 2 := by
    refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 3) (by decide) (by decide) ?_
    intro l hl0 hl2
    have h1 : l = 1 := by omega
    subst h1
    decide
  have hord : IsPrimitiveRoot ((2 : ZMod 3) ^ 0) 1 :=
    ⟨by decide, fun l _ => one_dvd l⟩
  have hpair := h 3 hp hodd 1 hl (2 : ZMod 3) hω 0 0 1 1 1 2
    (by decide) (by decide) (by decide) hord hord (by decide) (by decide)
    ⟨by decide, by decide⟩ (by decide) (by decide) inferInstance
  obtain ⟨-, c, -, -, hwt⟩ := hpair
  have hle : pairWeight c ≤ 3 := by
    unfold pairWeight
    refine le_trans (Finset.card_le_univ _) ?_
    simp
  omega

theorem refute_snapshot_2 : ¬ snapshot_2 := by
  intro h
  have hp : Nat.Prime 5 := by decide
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hl : 2 < 4 := by decide
  have hω : IsPrimitiveRoot (2 : ZMod 5) 4 := by
    refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 5) (by decide) (by decide) ?_
    intro l hl0 hl4
    have h123 : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases h123 with rfl | rfl | rfl <;> decide
  obtain ⟨h1, -, -, -⟩ := h 5 hp hodd 4 hl (2 : ZMod 5) hω
  have h1' : pairMinEq (codeOf (genLp (n := 5) 4 0 0 (2 : ZMod 5))) 6 :=
    h1 inferInstance
  obtain ⟨-, c, -, -, hwt⟩ := h1'
  have hle : pairWeight c ≤ 5 := by
    unfold pairWeight
    refine le_trans (Finset.card_le_univ _) ?_
    simp
  omega
local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

open Bridge in
lemma root2seven : IsPrimitiveRoot (2:(ZMod 7)) 3 := by
  refine IsPrimitiveRoot.mk_of_lt 2 (by decide) (by decide) ?_
  intro l hl hr
  rcases (show l=1 ∨ l=2 by omega) with rfl|rfl <;> decide

open Bridge in
lemma root3seven : IsPrimitiveRoot (3:(ZMod 7)) 6 := by
  refine IsPrimitiveRoot.mk_of_lt 3 (by decide) (by decide) ?_
  intro l hl hr
  interval_cases l <;> decide

open Bridge in
theorem refute_snapshot_1 : ¬ snapshot_1 := by
  intro h
  exact Bridge.refute421 _ root2seven (h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance))

open Bridge in
theorem refute_snapshot_12 : ¬ snapshot_12 := by
  intro h
  exact Bridge.refute421 _ root2seven (h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance)
    4 2 (by decide) (by decide) (by decide) (by decide))

open Bridge in
theorem refute_snapshot_9 : ¬ snapshot_9 := Scope9.wide_reading_fails

open Bridge in
theorem refute_snapshot_11 : ¬ snapshot_11 := by
  intro h
  obtain ⟨x,hx,ne,le⟩ := DirectNine.upper6 2 root2seven (by decide : 3 ≤ 7) (by decide : 3 ≤ 7)
  have := (h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance) 3 0
    (by decide) (by decide) (by decide) (by decide)).1 x hx ne
  omega

open Bridge in
theorem refute_snapshot_13 : ¬ snapshot_13 := by
  intro h
  obtain ⟨x,hx,ne,le⟩ := DirectNine.upper6 2 root2seven (by decide : 4 ≤ 7) (by decide : 4 ≤ 7)
  have := ((h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance)).2 4 0
    (by decide) (by decide) (by decide) (by decide)).1 x hx ne
  omega

open Bridge in
lemma short42 (a b : ℕ) (ha : a≤7) (hb : b≤7) :
    ¬pairMinEq (codeOf (genLp (n:=42) 0 a b (3:(ZMod 7)))) 6 := by
  have f1 : X+1 ∣ (X:(ZMod 7)[X])^3+1 := by
    rw [show (X:(ZMod 7)[X])+1 = X-C (-1:(ZMod 7)) by simp]
    exact dvd_iff_isRoot.mpr (by simp only [IsRoot,eval_add,eval_pow,eval_X,eval_one]; decide)
  have f2 : X-C (3:(ZMod 7)) ∣ X^3+1 := dvd_iff_isRoot.mpr (by
    simp only [IsRoot,eval_add,eval_pow,eval_X,eval_one]; decide)
  have cop : IsCoprime ((X:(ZMod 7)[X])+1) (X-C (3:(ZMod 7))) := by
    rw [show (X:(ZMod 7)[X])+1 = X-C (-1:(ZMod 7)) by simp]
    exact isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by decide))
  have dv : (X+1)^a*(X-C (3:(ZMod 7)))^b ∣ X^21+1 := by
    have q := pow_dvd_pow_of_dvd (cop.mul_dvd f1 f2) 7
    rw [mul_pow,add_pow_char (X^3:(ZMod 7)[X]) 1 7,one_pow,←pow_mul] at q
    exact (mul_dvd_mul (pow_dvd_pow _ ha) (pow_dvd_pow _ hb)).trans q
  rw [←tri3_fold_genLp (by decide),pow_zero,one_mul]
  let y : Fin 42 → (ZMod 7) := fun i => (if i=21 then 1 else 0) + (if i=0 then 1 else 0)
  have eq : foldN 42 ((X:(ZMod 7)[X])^21+1) = y := by
    rw [map_add,←monomial_one_right_eq_X_pow,←monomial_zero_one]
    funext i
    rw [Pi.add_apply,mono,mono]
    simp [y]
  have m := member (n:=42) dv
  rw [eq] at m
  intro h
  have lo := h.1 y m (by intro e; have v := congrFun e 0; simp [y] at v)
  have le : pairWeight y = 4 := by unfold y; decide
  omega

open Bridge in
theorem refute_snapshot_4 : ¬ snapshot_4 := by
  intro h
  exact short42 3 1 (by decide) (by decide) (h 7 (by decide) ⟨3,rfl⟩ 6 (by decide)
    3 root3seven (by infer_instance) ⟨by decide⟩).2.1

open Bridge in
theorem refute_snapshot_5 : ¬ snapshot_5 := by
  intro h
  exact short42 2 2 (by decide) (by decide) (h 7 (by decide) ⟨3,rfl⟩ 6 (by decide)
    3 root3seven (by infer_instance) ⟨by decide⟩).2

open Bridge in
theorem refute_snapshot_15 : ¬ snapshot_15 := by
  intro h
  have m := h 7 (by decide) ⟨3,rfl⟩ 3 ⟨1,rfl⟩ (by decide) 2 root2seven (by infer_instance)
  unfold oldAmdsTarget at m
  rw [←tri3_fold_genLp (by decide),pow_one,pow_one] at m
  obtain ⟨x,hx,ne,le⟩ := DirectNine.upper6 2 root2seven (by decide : 2 ≤ 7) (by decide : 1 ≤ 7)
  rw [←fold3 (by decide),pow_zero,mul_one,pow_one] at hx
  have dv : (X-1)^2*(X-C (2:(ZMod 7))) ∣ reprN x := by
    apply LB.repDvd _ hx
    rw [LB.eqChar,LB.split3 _ root2seven,mul_pow,mul_pow]
    exact (mul_dvd_mul (pow_dvd_pow _ (by decide : 2≤7))
      (dvd_pow_self _ (by decide : (7:ℕ)≠0))).trans (dvd_mul_right _ _)
  have extra : X+1 ∣ (X:(ZMod 7)[X])^21+1 := by
    rw [show (X:(ZMod 7)[X])+1 = X-C (-1:(ZMod 7)) by simp]
    exact dvd_iff_isRoot.mpr (by simp only [IsRoot,eval_add,eval_pow,eval_X,eval_one]; decide)
  have mem := member (n:=3*7) (dvd_mul_of_dvd_right (mul_dvd_mul dv extra) (C (4:(ZMod 7))))
  rw [show (X-1)^2*(X-C (2:(ZMod 7)))*(X+1) = (X-1)^2*(X+1)*(X-C (2:(ZMod 7))) by ring] at mem
  have e : C (4:(ZMod 7))*(reprN x*(X^21+1)) =
      reprN x + (X^(3*7)-1)*(C (4:(ZMod 7))*reprN x) := by
    have f := congrArg (C : (ZMod 7) →+* (ZMod 7)[X]) (show (4:(ZMod 7))+4=1 by decide)
    rw [map_add,map_one] at f
    change C (4:(ZMod 7))*(reprN x*(X^21+1)) = reprN x + (X^21-1)*(C (4:(ZMod 7))*reprN x)
    linear_combination reprN x * f
  rw [e,map_add,Bridge.mul ((X:(ZMod 7)[X])^(3*7)-1),vanish,sectionN] at mem
  have z (u : Fin (3*7) → (ZMod 7)) : cycConv 0 u = 0 := by ext; simp [Bridge.conv]
  rw [z,add_zero] at mem
  have := m.1 x mem ne
  omega


-- Statements for review
def isMDS {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  pairMinEq C d ∧ Nat.card C = p^(n-d+2)

def isAMDS {n : ℕ} [NeZero n] {p : ℕ} (C : Set (Fin n → ZMod p)) (d : ℕ) : Prop :=
  pairMinEq C d ∧ Nat.card C = p^(n-d+1)

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    isMDS (code421 ω) 9

def claim_2 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l),
    (∀ (hn : NeZero p), isMDS (codeOf (genLp (n := p) 4 0 0 ω)) 6) ∧
    (∀ (hn : NeZero (l * p)), isMDS (codeOf (genLp (n := l * p) 3 0 1 ω)) 6) ∧
    (∀ (hn : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
      isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 2 1 1 ω)) 6) ∧
    (∀ (hn : NeZero (l * p)), isMDS (codeOf (genLp (n := l * p) 2 0 2 ω)) 6)

def claim_3 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l)
    (hn : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
    isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 2 1 1 ω)) 6 ∧
    isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 1 2 1 ω)) 6 ∧
    isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 1 1 2 ω)) 6

def claim_4 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l)
    (hn1 : NeZero (l * p))
    (hn2 : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
    isMDS (codeOf (genLp (n := l * p) 1 0 3 ω)) 6 ∧
    isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 0 3 1 ω)) 6 ∧
    isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 0 1 3 ω)) 6

def claim_5 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω l)
    (hn1 : NeZero (l * p))
    (hn2 : NeZero (if l % 2 = 0 then l * p else 2 * l * p)),
    isMDS (codeOf (genLp (n := l * p) 2 0 2 ω)) 6 ∧
    isMDS (codeOf (genLp (n := if l % 2 = 0 then l * p else 2 * l * p) 0 2 2 ω)) 6

def readingSixWithoutBound : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 0 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω (p - 1)) (t1 t2 m1 m2 r1 r2 : ℕ)
    (ht : t2 ≤ t1) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hord1 : IsPrimitiveRoot (ω ^ t1) m1) (hord2 : IsPrimitiveRoot (ω ^ t2) m2)
    (hlcm : Nat.lcm m1 m2 = l) (hgcd : Nat.gcd (t1 - t2) l = 1)
    (hrsum : 3 ≤ r1 + r2 ∧ r1 + r2 ≤ 4)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hn : NeZero (l * p)),
    ∃ d : ℕ, isMDS (codeOf (genA (n := l * p) t1 t2 r1 r2 ω)) d

def claim_6 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : 2 < l) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω (p - 1)) (t1 t2 m1 m2 r1 r2 : ℕ)
    (ht : t2 ≤ t1) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hord1 : IsPrimitiveRoot (ω ^ t1) m1) (hord2 : IsPrimitiveRoot (ω ^ t2) m2)
    (hlcm : Nat.lcm m1 m2 = l) (hgcd : Nat.gcd (t1 - t2) l = 1)
    (hrsum : 3 ≤ r1 + r2 ∧ r1 + r2 ≤ 4)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (hn : NeZero (l * p)),
    ∃ d : ℕ, isMDS (codeOf (genA (n := l * p) t1 t2 r1 r2 ω)) d

def claim_7 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (r1 r2 r3 : ℕ)
    (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    (hn : NeZero (3 * p)) (σ : Equiv.Perm (Fin 3)),
    Perm3.Strong (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω))
      (codeOf (gen3p (n := 3 * p) (![r1, r2, r3] (σ 0)) (![r1, r2, r3] (σ 1)) (![r1, r2, r3] (σ 2)) ω))

def claim_8 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (r1 r2 r3 : ℕ)
    (hord : r3 ≤ r2 ∧ r2 ≤ r1)
    (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    (hn : NeZero (3 * p)),
    ((r1 ≤ 5 ∧ 0 ≤ r2 - r3 ∧ r2 - r3 ≤ 1 ∧ r1 = r2 + r3) ∨
     (r1 < 5 ∧ 0 ≤ r2 - r3 ∧ r2 - r3 ≤ 1 ∧ r1 = r2 + r3 + 1)) →
    ∃ d : ℕ, isMDS (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) d

def claim_9 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    (∀ (r2 : ℕ), 2 ≤ r2 → r2 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 0 r2 0 ω)) 4) ∧
    pairMinEq (codeOf (gen3p (n := 3 * p) 2 1 0 ω)) 5 ∧
    (∀ (r1 r2 : ℕ), 4 ≤ r1 + r2 → r1 ≠ 0 → r2 ≠ 0 → r1 + 1 ≤ p → r2 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 0 ω)) 6) ∧
    (∀ (r2 r3 : ℕ), 2 ≤ r2 + r3 → r2 + r3 ≤ 4 → r2 ≤ 2 → r3 ≤ r2 → r2 + 1 ≤ p → r3 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 2 r2 r3 ω)) 6)

def claim_10 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)) (r1 : ℕ),
    3 ≤ r1 → r1 + 1 ≤ p →
    pairMinEq (codeOf (gen3p (n := 3 * p) r1 1 1 ω)) 7

def claim_11 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)) (r2 r3 : ℕ),
    3 ≤ r2 + r3 → r2 + r3 ≤ 6 → r2 ≤ 3 → r3 ≤ r2 → r2 + 1 ≤ p → r3 + 1 ≤ p →
    pairMinEq (codeOf (gen3p (n := 3 * p) 3 r2 r3 ω)) 8

def claim_12 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)) (r1 r2 : ℕ),
    4 ≤ r1 → r1 + 1 ≤ p → 2 ≤ r2 → r2 + 1 ≤ p → r2 ≤ r1 →
    pairMinEq (codeOf (gen3p (n := 3 * p) r1 r2 1 ω)) 9

def claim_13 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (hn : NeZero (3 * p)),
    (∀ (r1 : ℕ), 4 ≤ r1 → r1 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) r1 2 2 ω)) 10) ∧
    (∀ (r2 r3 : ℕ), 4 ≤ r2 + r3 → r2 + r3 ≤ 8 → r2 ≤ 4 → r3 ≤ r2 → r2 + 1 ≤ p → r3 + 1 ≤ p →
      pairMinEq (codeOf (gen3p (n := 3 * p) 4 r2 r3 ω)) 10)

def claim_14 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (ω : ZMod p)
    (hω : IsPrimitiveRoot ω 3) (r1 r2 r3 : ℕ)
    (h1 : r1 + 1 ≤ p) (h2 : r2 + 1 ≤ p) (h3 : r3 + 1 ≤ p)
    (hdeg : r1 + r2 + r3 ≤ 10) (hn : NeZero (3 * p)),
    ¬ isMDS (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) 11 ∧
    ¬ isAMDS (codeOf (gen3p (n := 3 * p) r1 r2 r3 ω)) 11

def claim_15 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (l : ℕ) (hl : Odd l) (hl3 : 3 ≤ l)
    (ω : ZMod p) (hω : IsPrimitiveRoot ω l) (hn : NeZero (l * p)),
    isAMDS (codeOf (genLp (n := l * p) 2 1 1 ω)) 7

def claim_16 : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (hp : Nat.Prime p) (hodd : Odd p) (hn : NeZero (4 * p)),
    isAMDS (codeOf (genC2 (n := 4 * p) (p := p))) 8

open Bridge LB in
lemma impossibleMds {q : ℕ} [Fact q.Prime] {N : ℕ} [NeZero N]
    {g : (ZMod q)[X]} (hg : g ∣ X^N-1) (hn : g.natDegree < N)
    (d : ℕ) (h : isMDS (codeOf (Bridge.foldN N g)) d) : d=g.natDegree+2 := by
  have hp : q.Prime := Fact.out
  have sz := h.2
  rw [Paper.count hn hg] at sz
  have e := (pow_right_strictMono₀ hp.one_lt).injective sz
  obtain ⟨x,_,_,hx⟩ := h.1.2
  have le : d ≤ N := by
    rw [←hx]
    unfold pairWeight
    exact (card_le_univ _).trans (by simp)
  omega

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  exact refute_snapshot_1 (fun q _ hp ho w hw hn => (h q hp ho w hw hn).1)

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  apply refute_snapshot_2
  intro q inst hp ho l hl w hw
  obtain ⟨a,b,c,d⟩ := h q hp ho l hl w hw
  exact ⟨fun hn => (a hn).1,fun hn => (b hn).1,fun hn => (c hn).1,fun hn => (d hn).1⟩

lemma meetsMds {q N : ℕ} [Fact q.Prime] [NeZero N] {g : Fin N → ZMod q} {d : ℕ}
    (h : Paper.Meets g d) : isMDS (codeOf g) d := ⟨(Paper.distance g d).mp h.1,h.2⟩

theorem prove_claim_3 : claim_3 := by
  intro q inst hp ho l hl z hz hn
  obtain ⟨a,b,c⟩ := Paper.mds3 q hp ho l hl z hz
  exact ⟨meetsMds a,meetsMds b,meetsMds c⟩

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  apply refute_snapshot_4
  intro q inst hp ho l hl z hz h1 h2
  obtain ⟨a,b,c⟩ := h q hp ho l hl z hz h1 h2
  exact ⟨a.1,b.1,c.1⟩

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  apply refute_snapshot_5
  intro q inst hp ho l hl z hz h1 h2
  obtain ⟨a,b⟩ := h q hp ho l hl z hz h1 h2
  exact ⟨a.1,b.1⟩

theorem counterSixWithoutBound : ¬ readingSixWithoutBound := by
  intro h
  have prim : IsPrimitiveRoot (2 : ZMod 5) 4 := by
    refine IsPrimitiveRoot.mk_of_lt 2 (by decide) (by decide) ?_
    intro j hj hk
    interval_cases j <;> decide
  have ord : IsPrimitiveRoot ((2:ZMod 5)^0) 1 := ⟨by decide,fun j _ => one_dvd j⟩
  obtain ⟨d,hd⟩ := h 5 (by decide) ⟨2,rfl⟩ 1 (by decide) 2 prim 0 0 1 1 2 2
    (by decide) (by decide) (by decide) ord ord (by decide) (by decide)
    ⟨by decide,by decide⟩ (by decide) (by decide) (by infer_instance)
  have gen : genA (n:=1*5) 0 0 2 2 (2:ZMod 5) =
      Bridge.foldN (1*5) ((X-1 : (ZMod 5)[X])^4) := by
    rw [show (X-1:(ZMod 5)[X])^4=(X-1)^2*(X-1)^2 by ring,Bridge.mul,Bridge.powN]
    have sub := Bridge.foldSub (n:=1*5) (by decide) (1:ZMod 5)
    simp only [map_one] at sub
    simp only [genA,pow_zero,sub]
  rw [gen] at hd
  have eq : ((X-1:(ZMod 5)[X])^4).natDegree = 4 := by
    have u : (X-1:(ZMod 5)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1:ZMod 5)
    rw [natDegree_pow,u,mul_one]
  have dv : (X-1:(ZMod 5)[X])^4 ∣ X^(1*5)-1 := by
    rw [LB.eqChar,pow_one]
    exact pow_dvd_pow _ (by decide)
  have he := impossibleMds dv (by omega) d hd
  obtain ⟨y,_,_,hy⟩ := hd.1.2
  have le : d ≤ 1*5 := by rw [←hy]; exact (card_le_univ _).trans (by simp)
  omega

theorem prove_claim_7 : claim_7 := by
  intro q inst hp ho z hz a b c ha hb hc hn perm
  exact Perm3.allPermutations z hz a b c perm

theorem refute_claim_8 : ¬ claim_8 := by
  intro h
  obtain ⟨d,hd⟩ := h 7 (by decide) ⟨3,rfl⟩ 2 root2seven 4 2 1
    (by decide) (by decide) (by decide) (by decide) (by infer_instance) (by decide)
  let g : (ZMod 7)[X] := (X-1)^4*(X-C 2)^2*(X-C ((2:ZMod 7)^2))^1
  have dv : g ∣ X^(3*7)-1 := by
    rw [LB.eqChar,LB.split3 _ root2seven,mul_pow,mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by decide : 4≤7))
      (pow_dvd_pow _ (by decide : 2≤7))) (pow_dvd_pow _ (by decide : 1 ≤ 7))
  have deg : g.natDegree = 7 := by
    unfold g
    rw [←map_one (C : ZMod 7 →+* (ZMod 7)[X])]
    have a := pow_ne_zero 4 (X_sub_C_ne_zero (1:ZMod 7))
    have b := pow_ne_zero 2 (X_sub_C_ne_zero (2:ZMod 7))
    have c := pow_ne_zero 1 (X_sub_C_ne_zero ((2:ZMod 7)^2))
    rw [natDegree_mul (mul_ne_zero a b) c,natDegree_mul a b]
    simp only [natDegree_pow,natDegree_X_sub_C]
  have ht := hd
  rw [←Bridge.fold3 (by decide)] at ht
  have eq := impossibleMds dv (by omega) d ht
  rw [show d=9 by omega] at hd
  exact Bridge.refute421 _ root2seven hd.1

theorem prove_claim_9 : claim_9 := prove_claim_9_ordered
theorem prove_claim_10 : claim_10 := prove_snapshot_10

theorem refute_claim_11 : ¬ claim_11 := by
  intro h
  obtain ⟨x,hx,ne,le⟩ := DirectNine.upper6 2 root2seven (by decide : 3 ≤ 7) (by decide : 3 ≤ 7)
  have := (h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance) 3 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1 x hx ne
  omega

theorem refute_claim_12 : ¬ claim_12 := by
  intro h
  exact Bridge.refute421 _ root2seven (h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance)
    4 2 (by decide) (by decide) (by decide) (by decide) (by decide))

theorem refute_claim_13 : ¬ claim_13 := by
  intro h
  obtain ⟨x,hx,ne,le⟩ := DirectNine.upper6 2 root2seven (by decide : 4 ≤ 7) (by decide : 4 ≤ 7)
  have := ((h 7 (by decide) ⟨3,rfl⟩ 2 root2seven (by infer_instance)).2 4 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).1 x hx ne
  omega

theorem prove_claim_14 : claim_14 := by
  intro q inst hp ho z hz a b c ha hb hc hs hn
  have lo := DirectFourteen.arbitrary hz a b c ha hb hc hs
  exact ⟨fun m => lo m.1,fun m => lo m.1⟩

theorem refute_claim_15 : ¬ claim_15 := by
  intro h
  apply refute_snapshot_15
  intro q inst hp ho l hl hl3 z hz hn
  exact (h q hp ho l hl hl3 z hz hn).1

theorem prove_claim_16 : claim_16 := by
  intro q inst hp ho hn
  have hq : 3 ≤ q := by obtain ⟨j,hj⟩ := ho; have := hp.two_le; omega
  refine ⟨prove_snapshot_16 q hp ho hn,?_⟩
  let g : (ZMod q)[X] := (X-1)^3*(X+1)^2*(X^2+1)
  have dv : g ∣ X^(4*q)-1 := by
    rw [LB.eqChar,show (X^4-1:(ZMod q)[X])=(X-1)*(X+1)*(X^2+1) by ring,mul_pow,mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ hq)
      (pow_dvd_pow _ (by omega))) (dvd_pow_self _ (by omega))
  have deg : g.natDegree = 7 := by
    have a : (X-1:(ZMod q)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:ZMod q)
    have b : (X+1:(ZMod q)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (-1:ZMod q)
    have c : (X^2+1:(ZMod q)[X]) ≠ 0 := by simpa using X_pow_sub_C_ne_zero (by decide : 0 < 2) (-1:ZMod q)
    have e : (X-1:(ZMod q)[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ZMod q)
    have f : (X+1:(ZMod q)[X]).natDegree=1 := by simpa using natDegree_X_sub_C (-1:ZMod q)
    have i : (X^2+1:(ZMod q)[X]).natDegree=2 := by simpa using natDegree_X_pow_sub_C (n:=2) (-1:ZMod q)
    unfold g
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)) c,
        natDegree_mul (pow_ne_zero _ a) (pow_ne_zero _ b),natDegree_pow,natDegree_pow,e,f,i]
  rw [←Bridge.fold4 (by omega),Paper.count (by change g.natDegree < 4*q; omega) dv]
  rw [deg,show 4*q-7=4*q-8+1 by omega]



noncomputable def Scope216.W (x : Fin n → (ZMod p)) (a : (ZMod p)) (i : Fin n) := x i * a^i.val
omit [NeZero n] in
open Bridge LB Blocks Scope216 in
lemma Scope216.nzW {x : Fin n → (ZMod p)} {a : (ZMod p)} (ha : a ≠ 0) {i : Fin n} (hi : i ∈ A x) :
    W x a i ≠ 0 := mul_ne_zero ((memA _ _).mp hi) (pow_ne_zero _ ha)

open Bridge LB Blocks Scope216 in
lemma Scope216.mom {x : Fin n → (ZMod p)} {a : (ZMod p)} {r : ℕ} (d : (X-C a)^r ∣ reprN x)
    (k : ℕ) (hk : k < r) : ∑ i ∈ A x, W x a i * (i.val:(ZMod p))^k = 0 := by
  have dv := divMoment k ((pow_dvd_pow _ hk).trans d)
  have h : (euler^[k] (reprN x)).eval a = 0 := dvd_iff_isRoot.mp dv
  rw [moment,eval_finsetSum] at h
  unfold A W
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl ?_) h
  intro i _
  by_cases he : x i = 0 <;> simp [he,eval_monomial]; ring

open Bridge LB Blocks Scope216 in
lemma Scope216.neighbor {x : Fin n → (ZMod p)} (h : pairWeight x < 2*(A x).card) :
    ∃ i : Fin n, i ∈ A x ∧ i+1 ∈ A x := by
  by_contra! he
  let R := (A x).image (fun i => i-1)
  have dis : Disjoint (A x) R := by
    rw [disjoint_left]
    intro j hj hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact he _ hj (by simpa using hi)
  have sub : A x ∪ R ⊆ B x := by
    apply union_subset (leftB x)
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩
    rw [cycShift_apply_finRotate,finRotate_apply,sub_add_cancel] at e
    exact (memA _ _ |>.mp hi) (congrArg Prod.snd e)
  have eq : R.card = (A x).card := card_image_of_injective _ (by
    intro i j h
    simpa using congrArg (fun k : Fin n => k+1) h)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,eq,←two_mul] at le
  exact h.not_ge le

open Bridge LB Blocks Scope216 in
lemma Scope216.moved (x : Fin n → (ZMod p)) (a : Fin n) :
    (A (fun i => x (i+a))).card = (A x).card := by
  have e : A x = (A (fun i => x (i+a))).image (fun i => i+a) := by
    ext i
    constructor
    · intro hi
      exact mem_image.mpr ⟨i-a,(memA _ _).mpr (by simpa using (memA _ _).mp hi),sub_add_cancel _ _⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (memA _ _).mpr ((memA (fun i => x (i+a)) j).mp hj)
  conv => rhs; rw [e]
  exact (card_image_of_injective _ (fun _ _ h => add_right_cancel h)).symm

open Bridge LB Blocks Scope216 in
lemma Scope216.triple {x : Fin n → (ZMod p)} (sz : (A x).card = 3) (hn : 1 < n)
    (z : 0 ∈ A x) (u : 1 ∈ A x) :
    ∃ k : Fin n, k ≠ 0 ∧ k ≠ 1 ∧ A x = {0,1,k} := by
  have ne : (0:Fin n) ≠ 1 := by
    intro he
    have e := congrArg Fin.val he
    simp at e; omega
  have m : 1 ∈ (A x).erase 0 := mem_erase.mpr ⟨Ne.symm ne,u⟩
  have sz' : (((A x).erase 0).erase 1).card = 1 := by
    rw [card_erase_of_mem m,card_erase_of_mem z,sz]
  obtain ⟨k,hk⟩ := card_eq_one.mp sz'
  have t : k ∈ ((A x).erase 0).erase 1 := by simp [hk]
  exact ⟨k,(mem_erase.mp (mem_erase.mp t).2).1,(mem_erase.mp t).1,by
    rw [←hk,insert_erase m,insert_erase z]⟩
variable {a b : ZMod p}

open Bridge LB Blocks Scope216 in
structure Scope216.Pair (a b : (ZMod p)) (l : ℕ) : Prop where
  hl : 2 ≤ l
  ha : a ≠ 0
  hb : b ≠ 0
  pa : a^l = 1
  pb : b^l = 1
  cp : l.Coprime p
  sep : ∀ k : ℕ, a^k = b^k → l ∣ k

open Bridge LB Blocks Scope216 in
lemma Scope216.Pair.swap (h : Pair a b l) : Pair b a l :=
  ⟨h.hl,h.hb,h.ha,h.pb,h.pa,h.cp,fun k e => h.sep k e.symm⟩

open Bridge LB Blocks Scope216 in
lemma Scope216.Pair.ne (h : Pair a b l) : a ≠ b := by
  intro e
  have := Nat.le_of_dvd (by decide : 0 < 1) (h.sep 1 (by rw [e]))
  have := h.hl
  omega

open Bridge LB Blocks Scope216 in
lemma Scope216.Pair.distinct (h : Pair a b l) {i j : Fin (l*p)} (he : i ≠ j)
    (cast : (i.val:(ZMod p)) = j.val) : a^i.val*b^j.val ≠ a^j.val*b^i.val := by
  intro cross
  wlog lt : i.val < j.val generalizing i j
  · exact this he.symm cast.symm cross.symm (by omega)
  have eq : a^(j.val-i.val) = b^(j.val-i.val) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i.val h.ha) (pow_ne_zero i.val h.hb))
    calc
      _ = a^j.val*b^i.val := by rw [mul_right_comm,←pow_add,Nat.add_sub_of_le lt.le]
      _ = a^i.val*b^j.val := cross.symm
      _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le lt.le]
  have pd : p ∣ j.val-i.val := by
    rw [←CharP.cast_eq_zero_iff (ZMod p) p,Nat.cast_sub lt.le,cast,sub_self]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    (h.cp.mul_dvd_of_dvd_of_dvd (h.sep _ eq) pd)

open Bridge LB Blocks Scope216 in
lemma Scope216.Pair.atLeastThree [NeZero (l*p)] (h : Pair a b l) {x : Fin (l*p) → (ZMod p)} (ne : x ≠ 0)
    (da : (X-C a)^2 ∣ reprN x) (db : (X-C b)^1 ∣ reprN x) :
    3 ≤ (A x).card := by
  have z := mom da 0 (by decide)
  have u := mom da 1 (by decide)
  have v := mom db 0 (by decide)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have mi := (memA x i).mpr hi
  have pos := card_pos.mpr (show (A x).Nonempty from ⟨_,mi⟩)
  by_contra! hs
  rcases (show (A x).card=1 ∨ (A x).card=2 by omega) with e|e
  · obtain ⟨k,hk⟩ := card_eq_one.mp e
    exact nzW h.ha (show k ∈ A x by simp [hk]) (by simpa [hk] using z)
  obtain ⟨j,k,jk,eq⟩ := card_eq_two.mp e
  have mj : j ∈ A x := by simp [eq]
  simp [eq,jk] at z u v
  have cast : (j.val:(ZMod p))=k.val := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (nzW h.ha mj)
    linear_combination u - (k.val:(ZMod p))*z
  apply mul_ne_zero ((memA _ _).mp mj) (sub_ne_zero.mpr (h.distinct jk cast))
  unfold W at z v
  linear_combination b^k.val*z - a^k.val*v

open Bridge LB Blocks Scope216 in
lemma Scope216.noThree {x : Fin n → (ZMod p)} (hn : 1 < n)
    (sz : (A x).card = 3) (z : 0 ∈ A x) (u : 1 ∈ A x)
    (ha : a ≠ 0) (ne : a ≠ b)
    (da : (X-C a)^2 ∣ reprN x)
    (hd : (X-C a)^3 ∣ reprN x ∨ (X-C b)^2 ∣ reprN x) : False := by
  obtain ⟨k,h0,h1,hk⟩ := triple sz hn z u
  have o : (0:Fin n) ≠ 1 := by
    intro he
    have e := congrArg Fin.val he
    simp at e; omega
  have f := mom da 0 (by decide)
  have g := mom da 1 (by decide)
  simp [W,hk,o,Ne.symm h0,Ne.symm h1,Nat.mod_eq_of_lt hn] at f g
  have t : (1:(ZMod p))-k.val ≠ 0 := by
    intro e
    apply (memA _ _).mp z
    rw [←sub_eq_zero.mp e] at g
    linear_combination f-g
  rcases hd with d|d
  · have q := mom d 2 (by decide)
    simp [W,hk,o,Ne.symm h0,Ne.symm h1,Nat.mod_eq_of_lt hn] at q
    apply mul_ne_zero t (mul_ne_zero ((memA _ _).mp u) ha)
    linear_combination q - (k.val:(ZMod p))*g
  · have v := mom d 0 (by decide)
    have q := mom d 1 (by decide)
    simp [W,hk,o,Ne.symm h0,Ne.symm h1,Nat.mod_eq_of_lt hn] at v q
    apply mul_ne_zero (mul_ne_zero t ((memA _ _).mp u)) (sub_ne_zero.mpr ne)
    linear_combination g - (k.val:(ZMod p))*f - q + (k.val:(ZMod p))*v

open Bridge LB Blocks Scope216 in
lemma Scope216.Pair.solve [NeZero (l*p)] (h : Pair a b l) {r s : ℕ}
    (hr : 2≤r) (hs : 1 ≤ s) (ht : r+s≤4) :
    Paper.Meets (foldN (l*p) ((X-C a)^r*(X-C b)^s)) (r+s+2) := by
  have hp : p.Prime := Fact.out
  have hl := h.hl
  have hp3 : 3≤p := by
    have t := hp.two_le
    have pd := Nat.le_of_dvd (by omega : 0 < p-1)
      (h.sep (p-1) (by rw [ZMod.pow_card_sub_one_eq_one h.ha,ZMod.pow_card_sub_one_eq_one h.hb]))
    omega
  have hn : 6 ≤ l*p := Nat.mul_le_mul hl hp3
  let g := (X-C a)^r*(X-C b)^s
  have gn : g≠0 := mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))
  have deg : g.natDegree=r+s := by
    unfold g
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,mul_one,mul_one]
  have dv : g ∣ X^(l*p)-1 := by
    have cop := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h.ne))
    have root (t : (ZMod p)) (e : t^l=1) : X-C t ∣ X^l-1 := dvd_iff_isRoot.mpr (by simp [IsRoot,e])
    rw [eqChar]
    have d := pow_dvd_pow_of_dvd (cop.mul_dvd (root _ h.pa) (root _ h.pb)) p
    rw [mul_pow] at d
    exact (mul_dvd_mul (pow_dvd_pow _ (by omega : r≤p)) (pow_dvd_pow _ (by omega : s≤p))).trans d
  refine ⟨(Paper.distance _ _).mpr ?_,?_⟩
  · have upper : ∃ x ∈ codeOf (foldN (l*p) g), x ≠ 0 ∧ pairWeight x ≤ r+s+2 := by
      rcases (show r+s=3 ∨ r+s=4 by omega) with e|e
      · rw [e]; exact DirectNine.upper5 (by omega) gn (by omega)
      · rw [e]; exact tri3_exists_mem_pairWeight_le_six (by omega) gn (by omega)
    have low (x : Fin (l*p) → (ZMod p)) (hx : x ∈ codeOf (foldN (l*p) g)) (ne : x ≠ 0) :
        r+s+2 ≤ pairWeight x := by
      have parts (y : Fin (l*p) → (ZMod p)) (hy : y ∈ codeOf (foldN (l*p) g)) :
          (X-C a)^r ∣ reprN y ∧ (X-C b)^s ∣ reprN y :=
        ⟨(dvd_mul_right _ _).trans (repDvd dv hy),(dvd_mul_left _ _).trans (repDvd dv hy)⟩
      obtain ⟨d,e⟩ := parts _ hx
      have three := h.atLeastThree ne ((pow_dvd_pow _ hr).trans d) ((pow_dvd_pow _ hs).trans e)
      by_contra! bad
      have sp := sparse dv hx ne (by omega) (by omega)
      obtain ⟨i,hi,hj⟩ := neighbor (x:=x) (by omega)
      let y := fun j => x (j+i)
      obtain ⟨dy,ey⟩ := parts y (move hx i)
      refine noThree (x:=y) (b:=b) (by omega) ?_ ?_ ?_ h.ha h.ne ((pow_dvd_pow _ hr).trans dy) ?_
      · unfold y; rw [moved]; omega
      · simpa [memA,y] using hi
      · simpa [memA,y,add_comm] using hj
      · by_cases f : 3≤r
        · exact Or.inl ((pow_dvd_pow _ f).trans dy)
        · exact Or.inr ((pow_dvd_pow _ (by omega : 2 ≤ s)).trans ey)
    obtain ⟨x,hx,ne,le⟩ := upper
    exact ⟨low,x,hx,ne,le_antisymm le (low x hx ne)⟩
  · rw [Paper.count (by omega) dv,deg,show l*p-(r+s)=l*p-(r+s+2)+2 by omega]

open Bridge LB Blocks Scope216 in
lemma Scope216.primitive (hl : 2 ≤ l) (hw : IsPrimitiveRoot w l) : Pair 1 w l := by
  have ne : w ≠ 0 := by
    intro e
    have := hw.pow_eq_one
    rw [e,zero_pow (by omega : l≠0)] at this
    exact zero_ne_one this
  have hp : p.Prime := Fact.out
  have d := hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one ne)
  have le := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) d
  exact ⟨hl,one_ne_zero,ne,one_pow _,hw.pow_eq_one,
    (Nat.coprime_of_lt_prime (by omega : l≠0) (by omega) hp).symm,
    fun k e => hw.dvd_of_pow_eq_one k (e.symm.trans (one_pow _))⟩

open Bridge LB Blocks Scope216 in
lemma Scope216.makePair (hp : p.Prime) (hl : 2≤l) (hw : IsPrimitiveRoot w (p-1))
    {t u m j : ℕ} (htu : u≤t) (hm : 0 < m) (hj : 0 < j)
    (ha : IsPrimitiveRoot (w^t) m) (hb : IsPrimitiveRoot (w^u) j)
    (eq : Nat.lcm m j=l) (cop : Nat.gcd (t-u) l=1) : Pair (w^t) (w^u) l := by
  have h2 := hp.two_le
  have ne : w≠0 := by
    intro e
    have := hw.pow_eq_one
    rw [e,zero_pow (by omega : p-1≠0)] at this
    exact zero_ne_one this
  have a := ha.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (pow_ne_zero t ne))
  have b := hb.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one (pow_ne_zero u ne))
  have dv : l ∣ p-1 := eq ▸ Nat.lcm_dvd a b
  have le := Nat.le_of_dvd (by omega : 0 < p-1) dv
  refine ⟨hl,pow_ne_zero _ ne,pow_ne_zero _ ne,?_,?_,
    (Nat.coprime_of_lt_prime (by omega : l≠0) (by omega) hp).symm,?_⟩
  · obtain ⟨s,e⟩ := (show m ∣ l by rw [←eq]; exact Nat.dvd_lcm_left _ _)
    rw [e,pow_mul,ha.pow_eq_one,one_pow]
  · obtain ⟨s,e⟩ := (show j ∣ l by rw [←eq]; exact Nat.dvd_lcm_right _ _)
    rw [e,pow_mul,hb.pow_eq_one,one_pow]
  · intro k h
    have e : w^((t-u)*k)=1 := by
      apply mul_right_cancel₀ (pow_ne_zero (u*k) ne)
      rw [one_mul,←pow_add,←Nat.add_mul,Nat.sub_add_cancel htu,pow_mul,h,pow_mul]
    exact (show (t-u).Coprime l from cop).symm.dvd_of_dvd_mul_left
      (dv.trans (hw.dvd_of_pow_eq_one _ e))

open Bridge LB Blocks Scope216 in
theorem Scope216.corrected6 (p : ℕ) [Fact p.Prime] (hp : p.Prime) (l : ℕ) (hl : 2≤l) (w : ZMod p)
    (hw : IsPrimitiveRoot w (p-1)) (t u m j r s : ℕ) (htu : u≤t) (hm : 0 < m) (hj : 0 < j)
    (ha : IsPrimitiveRoot (w^t) m) (hb : IsPrimitiveRoot (w^u) j)
    (eq : Nat.lcm m j=l) (cop : Nat.gcd (t-u) l=1) (tot : 3≤r+s ∧ r+s≤4)
    (hr : r≠0) (hs : s≠0) [NeZero (l*p)] :
    Paper.Meets (genA (n:=l*p) t u r s w) (r+s+2) := by
  have h := makePair hp hl hw htu hm hj ha hb eq cop
  have hn : 1 < l*p := by have := Nat.mul_le_mul hl hp.two_le; omega
  have ge : genA (n:=l*p) t u r s w =
      foldN (l*p) ((X-C (w^t))^r*(X-C (w^u))^s) := by
    rw [Bridge.mul,powN,powN,foldSub hn,foldSub hn]; rfl
  rw [ge]
  by_cases he : 2≤r
  · exact h.solve he (by omega) tot.2
  rw [mul_comm ((X-C (w^t))^r),Nat.add_comm r s]
  exact h.swap.solve (by omega) (by omega) (by omega)

open Bridge LB Blocks Scope216 in
lemma Scope216.pure [NeZero p] (hp : 7≤p) (w : (ZMod p)) :
    Paper.Meets (genLp (n:=p) 4 0 0 w) 6 := by
  rw [←tri3_fold_genLp (by omega),pow_zero,pow_zero,mul_one,mul_one]
  have gn : (X-1:(ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1:(ZMod p))
  have deg : ((X-1 : (ZMod p)[X])^4).natDegree = 4 := by
    have h : (X-1:(ZMod p)[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:(ZMod p))
    rw [natDegree_pow,h,mul_one]
  have dv : (X-1:(ZMod p)[X])^4 ∣ X^p-1 := by
    rw [show (X:(ZMod p)[X])^p-1=(X-1)^p by rw [sub_pow_char,one_pow]]
    exact pow_dvd_pow _ (by omega)
  refine ⟨(Paper.distance _ _).mpr ?_,?_⟩
  · have low (x : Fin p → (ZMod p)) (hx : x ∈ codeOf (foldN p ((X-1)^4))) (ne : x ≠ 0) :
        6 ≤ pairWeight x := by
      by_contra! bad
      have sz := sparse dv hx ne (by omega) (by omega)
      have d : (X-C (1:(ZMod p)))^4 ∣ reprN x := by simpa using repDvd dv hx
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      have inj : Set.InjOn (fun j : Fin p => (j.val:(ZMod p))) ↑(A x) := by
        intro a _ b _ eq
        apply Fin.ext
        simpa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using
          (ZMod.natCast_eq_natCast_iff _ _ p).mp eq
      have hi' := (memA x i).mpr hi
      exact nzW one_ne_zero hi' (FiveThreeTwo.vanishAll (A x) _ inj (W x 1)
        (fun k hk => mom d k (by omega)) _ hi')
    obtain ⟨x,hx,ne,le⟩ := tri3_exists_mem_pairWeight_le_six (n:=p) (by omega) (pow_ne_zero 4 gn) deg.le
    exact ⟨low,x,hx,ne,le_antisymm le (low _ hx ne)⟩
  · rw [Paper.count (by omega) dv,deg,show p-4=p-6+2 by omega]

open Bridge LB Blocks Scope216 in
theorem Scope216.corrected2 (p : ℕ) [Fact p.Prime] (hp : p.Prime) (ho : Odd p) (hp7 : 7≤p)
    (l : ℕ) (hl : 2<l) (w : ZMod p) (hw : IsPrimitiveRoot w l) [NeZero p] [NeZero (l*p)]
    [NeZero (if l%2=0 then l*p else 2*l*p)] :
    Paper.Meets (genLp (n:=p) 4 0 0 w) 6 ∧ Paper.Meets (genLp (n:=l*p) 3 0 1 w) 6 ∧
    Paper.Meets (genLp (n:=if l%2=0 then l*p else 2*l*p) 2 1 1 w) 6 ∧
    Paper.Meets (genLp (n:=l*p) 2 0 2 w) 6 := by
  have h := primitive hl.le hw
  have hn : 1 < l*p := by have := Nat.mul_le_mul hl.le hp7; omega
  refine ⟨pure hp7 w,?_,(Paper.mds3 p hp ho l hl w hw).1,?_⟩
  · rw [←tri3_fold_genLp hn,pow_zero,mul_one]
    simpa only [map_one] using h.solve (r:=3) (s:=1) (by decide) (by decide) (by decide)
  · rw [←tri3_fold_genLp hn,pow_zero,mul_one]
    simpa only [map_one] using h.solve (r:=2) (s:=2) (by decide) (by decide) (by decide)

open Bridge LB Blocks Scope216 in
theorem Scope216.printed15 {l p : ℕ} [Fact p.Prime] (hp : p.Prime) (ho : Odd p)
    (hl : 3≤l) (odd : Odd l) (w : ZMod p) (hw : IsPrimitiveRoot w l) [NeZero (l*p)] :
    Paper.Meets (genLp (n:=l*p) 2 1 1 w) 5 := by
  have h := primitive (by omega) hw
  have hn : 1 < l*p := by have := Nat.mul_le_mul hl hp.two_le; omega
  let g := (X-1)^2*(X-C w)
  have unit : X+1 ∣ (X:(ZMod p)[X])^(l*p)+1 := by
    rw [show (X:(ZMod p)[X])+1=X-C (-1:ZMod p) by simp]
    exact dvd_iff_isRoot.mpr (by simp [IsRoot,(odd.mul ho).neg_one_pow])
  have two : (2:ZMod p) ≠ 0 := by
    have hh : 2<p := by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega
    have : ((2:ℕ):ZMod p) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hh
    simpa using this
  have mem : foldN (l*p) g ∈ codeOf (foldN (l*p) (g*(X+1))) := by
    let c := C (2:ZMod p)⁻¹
    have e : c+c=1 := by
      have f : (2:ZMod p)⁻¹+(2:ZMod p)⁻¹=1 := by rw [←two_mul,mul_inv_cancel₀ two]
      simpa [c] using congrArg (C : ZMod p →+* (ZMod p)[X]) f
    have hm := Bridge.member (n:=l*p) (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl g) unit) c)
    have eq : c*(g*(X^(l*p)+1))=g+(X^(l*p)-1)*(c*g) := by linear_combination g*e
    rw [eq,map_add,Bridge.mul ((X:(ZMod p)[X])^(l*p)-1),vanish] at hm
    have z (v : Fin (l*p) → ZMod p) : cycConv 0 v=0 := by ext; simp [Bridge.conv]
    rwa [z,add_zero] at hm
  have sub {u v : Fin (l*p) → ZMod p} (m : u ∈ codeOf v) : codeOf u ⊆ codeOf v := by
    obtain ⟨q,rfl⟩ := m
    rintro _ ⟨r,rfl⟩
    exact ⟨_,(Perm3.assoc _ _ _).symm⟩
  have eq : codeOf (foldN (l*p) (g*(X+1))) = codeOf (foldN (l*p) g) := by
    exact Set.Subset.antisymm (sub (member (dvd_mul_right _ _))) (sub mem)
  have u : Paper.Meets (foldN (l*p) g) 5 := by
    simpa only [g,map_one,pow_one] using h.solve (r:=2) (s:=1) (by decide) (by decide) (by decide)
  rw [←tri3_fold_genLp hn,pow_one,pow_one,mul_right_comm,Paper.Meets,eq]
  exact u
variable [NeZero (l*p)]


open Bridge LB Blocks Scope216 in
lemma Scope216.fourAux {x : (Fin (l*p) → (ZMod p))} (hn : 1 < l*p) (sz : (A x).card=4)
    (h0 : 0 ∈ A x) (h1 : 1 ∈ A x) (d : (X-C (1:(ZMod p)))^4 ∣ reprN x) :
    ∃ j k : (Fin (l*p)), j≠0 ∧ j≠1 ∧ k≠0 ∧ k≠1 ∧ j≠k ∧ A x = {0,1,j,k} ∧
      (j.val:(ZMod p))=0 ∧ (k.val:(ZMod p))=1 := by
  have o : (0:(Fin (l*p))) ≠ 1 := by
    intro e; have := congrArg Fin.val e; change 0=1%(l*p) at this; rw [Nat.mod_eq_of_lt hn] at this; omega
  have m : 1 ∈ (A x).erase 0 := mem_erase.mpr ⟨Ne.symm o,h1⟩
  have sz' : (((A x).erase 0).erase 1).card = 2 := by rw [card_erase_of_mem m,card_erase_of_mem h0,sz]
  obtain ⟨j,k,jk,e⟩ := card_eq_two.mp sz'
  have q (i : (Fin (l*p))) (hi : i ∈ ({j,k}:Finset (Fin (l*p)))) : i≠0 ∧ i≠1 := by
    rw [←e] at hi
    exact ⟨(mem_erase.mp (mem_erase.mp hi).2).1,(mem_erase.mp hi).1⟩
  obtain ⟨j0,j1⟩ := q j (by simp)
  obtain ⟨k0,k1⟩ := q k (by simp)
  have eq : A x = {0,1,j,k} := by rw [←e,insert_erase m,insert_erase h0]
  have z := mom d 0 (by decide)
  have u := mom d 1 (by decide)
  have v := mom d 2 (by decide)
  have t := mom d 3 (by decide)
  simp [W,eq,o,j0.symm,k0.symm,j1.symm,k1.symm,jk,Nat.mod_eq_of_lt hn] at z u v t
  have zero : (j.val:(ZMod p))=0 ∨ (k.val:(ZMod p))=0 := by
    by_contra! h
    apply mul_ne_zero (mul_ne_zero ((memA _ _).mp h0) h.1) h.2
    linear_combination (j.val:(ZMod p))*k.val*z - ((j.val:(ZMod p))*k.val+j.val+k.val)*u + (1+(j.val:(ZMod p))+k.val)*v - t
  have one : (j.val:(ZMod p))=1 ∨ (k.val:(ZMod p))=1 := by
    by_contra! h
    apply mul_ne_zero (mul_ne_zero ((memA _ _).mp h1) (sub_ne_zero.mpr h.1)) (sub_ne_zero.mpr h.2)
    linear_combination t - ((j.val:(ZMod p))+k.val)*v + (j.val:(ZMod p))*k.val*u
  rcases zero with z'|z' <;> rcases one with o'|o'
  · exact (zero_ne_one (z'.symm.trans o')).elim
  · exact ⟨j,k,j0,j1,k0,k1,jk,eq,z',o'⟩
  · exact ⟨k,j,k0,k1,j0,j1,jk.symm,by rw [eq,pair_comm j k],z',o'⟩
  · exact (zero_ne_one (z'.symm.trans o')).elim

open Bridge LB Blocks Scope216 in
lemma Scope216.adjacent4 (hp : 3≤p) (hn : 1 < l*p) {x : (Fin (l*p) → (ZMod p))} (sz : (A x).card=4)
    (wt : pairWeight x ≤ 6) (j k : (Fin (l*p))) (j0 : j≠0) (k0 : k≠0) (k1 : k≠1)
    (jk : j≠k) (eq : A x={0,1,j,k}) (cj : (j.val:(ZMod p))=0) (ck : (k.val:(ZMod p))=1) :
    k=j+1 := by
  by_contra bad
  have two : (2:(ZMod p))≠0 := by
    have ne : ((2:ℕ):(ZMod p)) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (ZMod p) p]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simpa using ne
  have next (i : (Fin (l*p))) : ((i+1).val:(ZMod p)) = (i.val:(ZMod p))+1 := by
    simpa only [finRotate_apply] using rotate_cast (p:=p) (dvd_mul_left p l) i
  have zero (i : (Fin (l*p))) (ci : (i.val:(ZMod p))=0) : i-1∉A x := by
    intro h
    have e := next (i-1)
    rw [sub_add_cancel,ci] at e
    rw [eq,mem_insert,mem_insert,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h
    · rw [h] at e; simp at e
    · rw [h,show (1:(Fin (l*p))).val=1 from Nat.mod_eq_of_lt hn,Nat.cast_one] at e
      apply two; linear_combination -e
    · rw [h,cj] at e; simp at e
    · rw [h,ck] at e; apply two; linear_combination -e
  have no : k-1 ∉ A x := by
    intro h
    have e := next (k-1)
    rw [sub_add_cancel,ck] at e
    rw [eq,mem_insert,mem_insert,mem_insert,mem_singleton] at h
    rcases h with h|h|h|h
    · exact k1 (by simpa using sub_eq_iff_eq_add.mp h)
    · rw [h,show (1:(Fin (l*p))).val=1 from Nat.mod_eq_of_lt hn,Nat.cast_one] at e
      apply one_ne_zero (α:=(ZMod p)); linear_combination -e
    · exact bad (sub_eq_iff_eq_add.mp h)
    · rw [h,ck] at e; apply one_ne_zero (α:=(ZMod p)); linear_combination -e
  have gap' (i : (Fin (l*p))) (h : i∈A x) (hz : i-1∉A x) : i-1 ∈ B x \ A x := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun e => ?_⟩,hz⟩
    rw [cycShift_apply_finRotate,finRotate_apply,sub_add_cancel] at e
    exact (memA _ _ |>.mp h) (congrArg Prod.snd e)
  have sub : ({0,j,k}:Finset (Fin (l*p))).image (fun i => i-1) ⊆ B x \ A x := by
    intro i h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    apply gap' _ (by simp [eq]; simp at hr; tauto)
    simp at hr
    rcases hr with rfl|rfl|rfl
    · exact zero 0 (by simp)
    · exact zero _ cj
    · exact no
  have le := card_le_card sub
  rw [card_image_of_injective _ (by intro a b h; simpa using congrArg (fun i : (Fin (l*p)) => i+1) h),
    card_eq_three.mpr ⟨_,_,_,j0.symm,k0.symm,jk,rfl⟩,card_sdiff_of_subset (leftB x),sz] at le
  change 3 ≤ pairWeight x - 4 at le
  omega

open Bridge LB Blocks Scope216 in
lemma Scope216.small15 (h : Pair 1 w l) {x : (Fin (l*p) → (ZMod p))} (ne : x≠0)
    (d : (X-C (1:(ZMod p)))^4 ∣ reprN x) (f : (X-C w)^1 ∣ reprN x)
    (g : (X-C (w^2))^1 ∣ reprN x) : 4 ≤ (A x).card := by
  have low := h.atLeastThree ne ((pow_dvd_pow _ (by decide : 2≤4)).trans d) f
  by_contra! bad
  have sz : (A x).card=3 := by omega
  have z := mom d 0 (by decide)
  have u := mom d 1 (by decide)
  have v := mom d 2 (by decide)
  have inj : Set.InjOn (fun i : (Fin (l*p)) => w^i.val) ↑(A x) := by
    intro i hi j hj e
    by_contra ij
    have cast : (i.val:(ZMod p)) ≠ j.val := by
      intro c
      exact h.distinct ij c (by simpa using e.symm)
    have sub : ({i,j}:Finset (Fin (l*p))) ⊆ A x := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
    have one : (A x \ {i,j}).card=1 := by
      rw [card_sdiff_of_subset sub,sz,card_eq_two.mpr ⟨i,j,ij,rfl⟩]
    obtain ⟨k,hk⟩ := card_eq_one.mp one
    have eq : A x = {i,j,k} := by simpa [hk] using (union_sdiff_of_subset sub).symm
    have kn : k∈A x \ {i,j} := by simp [hk]
    have ik : i≠k := fun e => (mem_sdiff.mp kn).2 (by simp [e])
    have jk : j≠k := fun e => (mem_sdiff.mp kn).2 (by simp [e])
    simp [W,eq,ij,ik,jk] at z u v
    have ci : (i.val:(ZMod p))=k.val := by
      by_contra zz
      apply mul_ne_zero (mul_ne_zero ((memA x i).mp hi) (sub_ne_zero.mpr cast)) (sub_ne_zero.mpr zz)
      linear_combination v - ((j.val:(ZMod p))+k.val)*u + (j.val:(ZMod p))*k.val*z
    apply mul_ne_zero ((memA x j).mp hj) (sub_ne_zero.mpr (Ne.symm cast))
    rw [←ci] at u
    linear_combination u - (i.val:(ZMod p))*z
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  apply (memA x i).mp ((memA x i).mpr hi)
  apply FiveThreeTwo.vanishAll (A x) _ inj x _ i ((memA x i).mpr hi)
  intro k hk
  rw [sz] at hk
  interval_cases k
  · simpa [W] using z
  · simpa [W] using mom f 0 (by decide)
  · simpa only [W,pow_zero,mul_one,←pow_mul,mul_comm 2] using mom g 0 (by decide)


open Bridge LB Blocks Scope216 in
lemma Scope216.clash15 (hp : 3≤p) (hn : 1 < l*p) (h : Pair 1 w l) (odd : Odd l)
    {x : (Fin (l*p) → (ZMod p))} (sz : (A x).card=4) (wt : pairWeight x ≤ 6)
    (h0 : 0 ∈ A x) (h1 : 1 ∈ A x)
    (d : (X-C (1:(ZMod p)))^4 ∣ reprN x) (f : (X-C w)^1 ∣ reprN x)
    (g : (X-C (w^2))^1 ∣ reprN x) : False := by
  obtain ⟨j,k,j0,j1,k0,k1,jk,eq,cj,ck⟩ := fourAux hn sz h0 h1 d
  have ke := adjacent4 hp hn sz wt j k j0 k0 k1 jk eq cj ck
  have diff : w^j.val ≠ 1 := by
    intro e
    apply h.distinct j0 (by simpa using cj)
    simp [e]
  have diff' : (w^2)^j.val ≠ 1 := by
    intro e
    have cp : l.Coprime 2 := Nat.coprime_two_right.mpr odd
    rw [←pow_mul] at e
    have dv := cp.dvd_of_dvd_mul_left (h.sep (2*j.val) (by rw [one_pow,e]))
    obtain ⟨m,em⟩ := dv
    apply diff
    rw [em,pow_mul,h.pb,one_pow]
  have kv : k.val=j.val+1 := by
    have le : j.val+1 < l*p := by
      by_contra! bad
      have ee : j.val+1=l*p := by omega
      apply k0
      rw [ke]
      apply Fin.ext
      change (j.val+1%(l*p))%(l*p)=0
      rw [Nat.add_mod_mod,ee,Nat.mod_self]
    rw [ke]
    change (j.val+1%(l*p))%(l*p)=_
    rw [Nat.add_mod_mod,Nat.mod_eq_of_lt le]
  have z := mom d 0 (by decide)
  have u := mom d 1 (by decide)
  have a := mom f 0 (by decide)
  have b := mom g 0 (by decide)
  have o : (0:(Fin (l*p)))≠1 := by intro e; have := congrArg Fin.val e; change 0=1%(l*p) at this; rw [Nat.mod_eq_of_lt hn] at this; omega
  simp [W,eq,o,j0.symm,k0.symm,j1.symm,k1.symm,jk,Nat.mod_eq_of_lt hn,cj,ck] at z u a b
  rw [kv,pow_succ w j.val] at a
  rw [kv,pow_succ (w^2) j.val] at b
  have wa : x j + w*x k = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr diff)
    linear_combination a - z - (w-1)*u
  have wb : x j + w^2*x k = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr diff')
    linear_combination b - z - (w^2-1)*u
  have nw : w ≠ w^2 := by
    intro e
    apply h.ne
    exact mul_left_cancel₀ h.hb (by rw [mul_one,←sq]; exact e)
  apply mul_ne_zero (sub_ne_zero.mpr nw) ((memA x k).mp (by simp [eq]))
  linear_combination wa-wb



open Bridge LB Blocks Scope216 in
noncomputable def Scope216.proofGen (w : (ZMod p)) : (ZMod p)[X] := (X-C (1:(ZMod p)))^4*(X-C w)*(X-C (w^2))

open Bridge LB Blocks Scope216 in
lemma Scope216.proofDeg {w : (ZMod p)} : (proofGen w).natDegree = 6 := by
  unfold proofGen
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _))
    (X_sub_C_ne_zero _),natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
    natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C,natDegree_X_sub_C]

open Bridge LB Blocks Scope216 in
lemma Scope216.proofUpper (hp : 5≤p) (hl : 3≤l)
    (dv : proofGen w ∣ (X^p-1)*(X^(p-1)-1)) :
    ∃ x ∈ codeOf (foldN (l*p) (proofGen w)), x≠0 ∧ pairWeight x ≤ 7 := by
  let f : (ZMod p)[X] := (X^p-1)*(X^(p-1)-1)
  have ex : f = monomial (p+(p-1)) 1 - monomial p 1 - monomial (p-1) 1 + monomial 0 1 := by
    unfold f
    simp only [←C_mul_X_pow_eq_monomial,map_one,pow_zero,pow_add]
    ring
  have big := Nat.mul_le_mul_right p hl
  have nz (i : ℕ) (lo : 0 < i) (hi : i<l*p) : (0:(Fin (l*p))) ≠ (i:(Fin (l*p))) := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt hi] at h
    omega
  let x := foldN (l*p) f
  refine ⟨x,member dv,?_,?_⟩
  · intro he
    have e := congrFun he 0
    unfold x at e
    rw [ex,map_add,map_sub,map_sub,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
      mono,mono,mono,mono,ite_eq_right (nz _ (by omega) (by omega)),ite_eq_right (nz _ (by omega) (by omega)),
      ite_eq_right (nz _ (by omega) (by omega))] at e
    simp at e
  · let a : (Fin (l*p)) := ((p-1:ℕ):(Fin (l*p)))
    let b : (Fin (l*p)) := ((p+(p-1):ℕ):(Fin (l*p)))
    have succ : (p:(Fin (l*p)))=a+1 := by
      unfold a
      rw [←Nat.cast_one (R:=(Fin (l*p))),←Nat.cast_add,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have supp (i : (Fin (l*p))) (hi : x i≠0) : i=0 ∨ i=a ∨ i=a+1 ∨ i=b := by
      by_contra! bad
      unfold x at hi
      rw [ex,map_add,map_sub,map_sub,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
        mono,mono,mono,mono,succ] at hi
      unfold a b at bad
      unfold a at hi
      simp only [Nat.cast_zero,ite_eq_right bad.1,ite_eq_right bad.2.1,
        ite_eq_right bad.2.2.1,ite_eq_right bad.2.2.2,sub_zero,add_zero] at hi
      exact hi rfl
    let t : Finset (Fin (l*p)) := {0,0-1,a,a-1,a+1,b,b-1}
    have bound : t.card ≤ 7 := by
      unfold t
      repeat' (apply (card_insert_le _ _).trans; apply Nat.succ_le_succ)
      simp
    apply le_trans _ bound
    apply card_le_card
    intro i hi
    have e := (mem_filter.mp hi).2
    rw [cycShift_apply_finRotate,finRotate_apply] at e
    have pairs : x i ≠ 0 ∨ x (i+1) ≠ 0 := by by_contra! bad; exact e (Prod.ext bad.1 bad.2)
    simp only [t,mem_insert,mem_singleton]
    rcases pairs with h|h
    · rcases supp _ h with z|z|z|z <;> simp only [z,or_true,true_or,eq_self]
    · rcases supp _ h with z|z|z|z <;> have j := eq_sub_of_add_eq z <;>
        (try simp only [add_sub_cancel_right] at j) <;> simp only [j,or_true,true_or,eq_self]

open Bridge LB Blocks Scope216 in
theorem Scope216.corrected15 (hp : p.Prime) (hl : 3≤l) (odd : Odd l) (hw : IsPrimitiveRoot w l) :
    Paper.MinDist (codeOf (foldN (l*p) (proofGen w))) 7 ∧
    Nat.card (codeOf (foldN (l*p) (proofGen w))) = p^(l*p-7+1) := by
  have h := primitive (by omega) hw
  have le := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1)
    (hw.dvd_of_pow_eq_one _ (ZMod.pow_card_sub_one_eq_one h.hb))
  have hp5 : 5≤p := by
    have : p ≠ 4 := by intro e; rw [e] at hp; revert hp; decide
    omega
  have hn : 7 < l*p := by have := Nat.mul_le_mul hl hp5; omega
  have nw : w≠w^2 := by
    intro e
    apply h.ne
    exact mul_left_cancel₀ h.hb (by rw [mul_one,←sq]; exact e)
  have c1 := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h.ne))
  have c2 := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
    (show (1:(ZMod p)) ≠ w^2 from fun e => (Nat.not_dvd_of_pos_of_lt (by decide) hl
      (hw.dvd_of_pow_eq_one _ e.symm)))))
  have c3 := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr nw))
  have simple : (X-C (1:(ZMod p)))*(X-C w)*(X-C (w^2)) ∣ X^l-1 := by
    apply (c2.mul_left c3).mul_dvd (c1.mul_dvd _ _) <;> apply dvd_iff_isRoot.mpr <;>
      simp [IsRoot,h.pb,show (w^2)^l=1 by rw [←pow_mul,mul_comm,pow_mul,h.pb,one_pow]]
  have dv : proofGen w ∣ X^(l*p)-1 := by
    rw [eqChar]
    have b := pow_dvd_pow_of_dvd simple p
    rw [mul_pow,mul_pow] at b
    exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega : 4≤p)) (dvd_pow_self _ hp.ne_zero))
      (dvd_pow_self _ hp.ne_zero)).trans b
  have witness : proofGen w ∣ (X^p-1)*(X^(p-1)-1) := by
    unfold proofGen
    rw [mul_assoc]
    apply mul_dvd_mul
    · rw [map_one,show (X:(ZMod p)[X])^p-1 = (X-1)^p by rw [sub_pow_char,one_pow]]
      exact pow_dvd_pow _ (by omega)
    · apply c3.mul_dvd <;> apply dvd_iff_isRoot.mpr
      · simp [IsRoot,ZMod.pow_card_sub_one_eq_one h.hb]
      · simp [IsRoot,ZMod.pow_card_sub_one_eq_one (pow_ne_zero 2 h.hb)]
  have low (x : (Fin (l*p) → (ZMod p))) (hx : x ∈ codeOf (foldN (l*p) (proofGen w))) (ne : x ≠ 0) :
      7 ≤ pairWeight x := by
    by_contra! bad
    have parts (y : (Fin (l*p) → (ZMod p))) (hy : y ∈ codeOf (foldN (l*p) (proofGen w))) :
        (X-C (1:(ZMod p)))^4 ∣ reprN y ∧ (X-C w)^1 ∣ reprN y ∧ (X-C (w^2))^1 ∣ reprN y := by
      have z := repDvd dv hy
      unfold proofGen at z
      rw [pow_one,pow_one]
      exact ⟨(dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans z),
        (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans z),(dvd_mul_left _ _).trans z⟩
    obtain ⟨d,f,g⟩ := parts x hx
    have a := small15 h ne d f g
    have b := sparse dv hx ne (by omega) (by rw [proofDeg]; omega)
    obtain ⟨i,hi,hj⟩ := neighbor (x:=x) (by omega)
    let y := fun j => x (j+i)
    obtain ⟨dy,fy,gy⟩ := parts y (move hx i)
    refine clash15 (l:=l) (by omega) (by omega) h odd ?_ ?_ ?_ ?_ dy fy gy
    · unfold y; rw [moved]; omega
    · unfold y; rw [Runs.weight]; omega
    · simpa [memA,y] using hi
    · simpa [memA,y,add_comm] using hj
  obtain ⟨x,m,ne,wt⟩ := proofUpper hp5 hl witness
  refine ⟨(Paper.distance _ _).mpr ⟨low,x,m,ne,le_antisymm wt (low x m ne)⟩,?_⟩
  rw [Paper.count (by rw [proofDeg]; omega) dv,proofDeg,show l*p-6=l*p-7+1 by omega]

theorem prove_claim_6 : claim_6 := by
  intro q inst hp ho L hL z hz t u m1 m2 r s ht h1 h2 ha hb eq cp tot hr hs hn
  exact ⟨r+s+2,meetsMds (Scope216.corrected6 q hp L hL.le z hz t u m1 m2 r s ht
    h1 h2 ha hb eq cp tot hr hs)⟩

end Audit.A4197
