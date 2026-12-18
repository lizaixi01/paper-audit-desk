import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6802

open Classical

/- Lemma 2 model: a finite social graph with a distinguished seller, buyers with
optional (report, recipients) actions, and the IDM payment as a deterministic function. -/

noncomputable def exReport {n : ℕ} (a : Fin n → Option (ℝ × Finset (Fin n))) (i : Fin n) : ℝ :=
  match a i with
  | none => 0
  | some p => p.1

def exEdge {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (x y : Fin n) : Prop :=
  (x = s ∧ y ∈ neb s) ∨ ∃ v r, a x = some (v, r) ∧ y ∈ r

def exReceived {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (j : Fin n) : Prop :=
  Relation.ReflTransGen (exEdge neb s a) s j

def exReceivedWithout {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => x ≠ i ∧ y ≠ i ∧ exEdge neb s a x y) s j

def exCritical {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (i j : Fin n) : Prop :=
  i ≠ s ∧ j ≠ s ∧ i ≠ j ∧ a i ≠ none ∧ a j ≠ none ∧
    exReceived neb s a j ∧ ¬ exReceivedWithout neb s a i j

noncomputable def exD {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun j => exCritical neb s a i j))

noncomputable def exC {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  insert i (Finset.univ.filter (fun x => exCritical neb s a x i))

noncomputable def exNegD {n : ℕ} (s : Fin n) (D : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (fun j => j ≠ s)) \ D

noncomputable def exVStar {n : ℕ}
    (a : Fin n → Option (ℝ × Finset (Fin n))) (B : Finset (Fin n)) : ℝ :=
  (((B.filter (fun i => a i ≠ none)).image (fun i => exReport a i)).max).getD 0

noncomputable def exPickMaxNat {n : ℕ} (B : Finset (Fin n)) (f : Fin n → ℕ) (d : Fin n) : Fin n :=
  if h : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → f y ≤ f x then Classical.choose h else d

noncomputable def exPickMaxReal {n : ℕ} (B : Finset (Fin n)) (f : Fin n → ℝ) (d : Fin n) : Fin n :=
  if h : ∃ x, x ∈ B ∧ ∀ y, y ∈ B → f y ≤ f x then Classical.choose h else d

noncomputable def exParticipants {n : ℕ} (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i ≠ s ∧ a i ≠ none)

noncomputable def exNext {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (owner i : Fin n) : Fin n :=
  exPickMaxNat
    (Finset.univ.filter (fun y => y ∈ exC neb s a owner ∧ y ≠ i ∧ exD neb s a y ⊂ exD neb s a i))
    (fun y => (exD neb s a y).card) i

noncomputable def exWinner {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) : Fin n :=
  let m := exPickMaxReal (exParticipants s a) (fun i => exReport a i) s
  exPickMaxNat
    (Finset.univ.filter (fun x =>
      x ∈ exC neb s a m ∧ a x ≠ none ∧
      (x = m ∨ exReport a x = exVStar a (exNegD s (exD neb s a (exNext neb s a m x))))))
    (fun x => (exD neb s a x).card) m

noncomputable def exPayIDM {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) (i : Fin n) : ℝ :=
  let w := exWinner neb s a
  if i = w then exVStar a (exNegD s (exD neb s a i))
  else if i ∈ exC neb s a w then
    exVStar a (exNegD s (exD neb s a i)) -
      exVStar a (exNegD s (exD neb s a (exNext neb s a w i)))
  else 0

def exFeasible {n : ℕ} (neb : Fin n → Finset (Fin n)) (s : Fin n)
    (a : Fin n → Option (ℝ × Finset (Fin n))) : Prop :=
  (∀ i, i ≠ s → ¬ exReceived neb s a i → a i = none) ∧
  (∀ i, i ≠ s → ∀ v r, a i = some (v, r) → 0 ≤ v ∧ r ⊆ neb i)

noncomputable def exUpdateVal {n : ℕ}
    (a : Fin n → Option (ℝ × Finset (Fin n))) (i : Fin n) (newv : ℝ) :
    Fin n → Option (ℝ × Finset (Fin n)) :=
  fun j => if j = i then
    (match a j with
    | none => none
    | some p => some (newv, p.2))
  else a j

/-- Lemma 2: for every feasible profile and every buyer other than the seller,
the IDM payment of the buyer does not change when only her valuation report changes. -/
def claim_4 : Prop :=
  ∀ (n : ℕ) (s : Fin n) (neb : Fin n → Finset (Fin n)),
    (∀ i, i ∉ neb i ∧ neb i ≠ ∅) →
    ∀ (a : Fin n → Option (ℝ × Finset (Fin n))), exFeasible neb s a →
    ∀ i, i ≠ s →
    ∀ newv : ℝ, 0 ≤ newv →
    exPayIDM neb s (exUpdateVal a i newv) i = exPayIDM neb s a i

/- Theorem 3 model: the IDM and VCG payment rules as relations on report and
diffusion profiles, following the encoding of the frozen first version. -/

def stepSet {ι : Type*} [DecidableEq ι] (diff : ι → Finset ι) (S : Finset ι) : Finset ι :=
  S ∪ S.biUnion diff

def iterDiff {ι : Type*} [DecidableEq ι] (init : Finset ι) (diff : ι → Finset ι) : ℕ → Finset ι
  | 0 => init
  | n + 1 => stepSet diff (iterDiff init diff n)

def reachSet {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι) (diff : ι → Finset ι) : Finset ι :=
  (Finset.range (Fintype.card ι + 1)).biUnion (iterDiff init diff)

def dSet {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (i : ι) : Finset ι :=
  Finset.univ.filter (fun j => j = i ∨
    (j ∈ reachSet init diff ∧ j ∉ reachSet init (Function.update diff i ∅)))

noncomputable def topVal {ι : Type*} (S : Finset ι) (bid : ι → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h bid else 0

def IdmSeqGood {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (m : ι) (n : ℕ) (seq : ℕ → ι) : Prop :=
  0 < n ∧ seq (n - 1) = m ∧ m ∈ reachSet init diff ∧
    (∀ j ∈ reachSet init diff, bid j ≤ bid m) ∧
    (∀ k, k < n → m ∈ dSet init diff (seq k)) ∧
    (∀ x, m ∈ dSet init diff x → ∃ k, k < n ∧ seq k = x) ∧
    (∀ k1 k2, k1 < n → k2 < n → seq k1 = seq k2 → k1 = k2) ∧
    (∀ k, k + 1 < n → dSet init diff (seq (k + 1)) ⊆ dSet init diff (seq k))

def IdmWinnerIdx {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (n : ℕ) (seq : ℕ → ι) (wp : ℕ) : Prop :=
  wp < n ∧
    ((wp + 1 = n) ∨ bid (seq wp) =
      topVal (reachSet init diff \ dSet init diff (seq (wp + 1))) bid) ∧
    (∀ k, k < wp → bid (seq k) ≠
      topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid)

def IdmData {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (n : ℕ) (seq : ℕ → ι) (wp : ℕ) : Prop :=
  ∃ m, IdmSeqGood init diff bid m n seq ∧ IdmWinnerIdx init diff bid n seq wp

def IdmPayRel {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ) (seq : ℕ → ι) (wp : ℕ)
    (pay : ι → ℝ) : Prop :=
  ∀ i : ι,
    (i = seq wp ∧ pay i = topVal (reachSet init diff \ dSet init diff i) bid) ∨
    (∃ k, k < wp ∧ seq k = i ∧ pay i =
      topVal (reachSet init diff \ dSet init diff i) bid -
        topVal (reachSet init diff \ dSet init diff (seq (k + 1))) bid) ∨
    ((∀ k, k ≤ wp → seq k ≠ i) ∧ pay i = 0)

noncomputable def vcgWinner {ι : Type*} (S : Finset ι) (bid : ι → ℝ) : Option ι :=
  if h : S.Nonempty then
    some (Classical.choose (Finset.exists_max_image S bid h))
  else none

noncomputable def vcgAlloc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (bid : ι → ℝ) (i : ι) : ℝ :=
  if vcgWinner (reachSet init diff) bid = some i then 1 else 0

noncomputable def vcgPay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (init : Finset ι) (diff : ι → Finset ι) (bid : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ reachSet init diff then
    topVal (reachSet init diff \ dSet init diff i) bid -
      (topVal (reachSet init diff) bid -
        vcgAlloc init diff bid i * bid i)
  else 0

/-- Theorem 3: every IDM outcome (any critical sequence, winner position and
payment function satisfying the IDM rules) is weakly budget balanced and its
revenue is at least the VCG revenue. -/
def claim_7 : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (init : Finset ι)
    (diff : ι → Finset ι) (bid : ι → ℝ), (∀ j, 0 ≤ bid j) →
    (reachSet init diff).Nonempty →
    ∀ (n : ℕ) (seq : ℕ → ι) (wp : ℕ) (pay : ι → ℝ),
      IdmData init diff bid n seq wp →
      IdmPayRel init diff bid seq wp pay →
      0 ≤ ∑ i, pay i ∧ (∑ i, vcgPay init diff bid i) ≤ ∑ i, pay i

end Audit.A6802
