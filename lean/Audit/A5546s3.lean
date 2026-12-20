import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5546s3

open Set

def ranF (f : ℝ → ℝ) : Set ℝ := f '' Icc 0 1

def marked (K : Set ℕ) (c : ℕ → ℝ) : Set ℝ := c '' K

-- For an increasing generator, the right limit at 0 is this infimum.
noncomputable def rightF (f : ℝ → ℝ) : ℝ := sInf (f '' Ioc 0 1)

-- Use the pseudo-inverse formula of Section 2 with 0 as the bottom
-- of the unit interval, including when the defining set is empty.
noncomputable def tensor23 (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (sSup (insert 0 {z : ℝ | z ∈ Icc 0 1 ∧ f z < T x y}))

def semiF (M : Set ℝ) (op : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ M, ∀ y ∈ M, op x y ∈ M) ∧
  (∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, op (op x y) z = op x (op y z))

def conorm23 (T : ℝ → ℝ → ℝ) : Prop :=
  semiF (Icc 0 1) T ∧
  (∀ x ∈ Icc (0 : ℝ) 1, T x 0 = x) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, T x y = T y x) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, MonotoneOn (T x) (Icc 0 1)) ∧
  ContinuousOn (fun p : ℝ × ℝ => T p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)

-- In a continuous conorm, the open summand intervals are precisely
-- the components between successive idempotents (Proposition 2.1).
def summand23 (T : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ T a a = a ∧ T b b = b ∧
    (∀ x ∈ Ioo a b, T x x ≠ x) ∧ MapsTo f (Ioo 0 1) (Ioo a b)

def assoc23 (M : Set ℝ) (K : Set ℕ) (b c d : ℕ → ℝ) : Prop :=
  K.Nonempty ∧
  (∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (Icc (b i) (d i)) (Icc (b j) (d j))) ∧
  ((M = Icc 0 1 ∧ ∀ i ∈ K, b i = 1 ∧ c i = 1 ∧ d i = 1) ∨
   (M ≠ Icc 0 1 ∧
    (∀ i ∈ K, 0 ≤ b i ∧ b i < d i ∧ d i ≤ 1 ∧ c i ∈ Icc (b i) (d i)) ∧
    M = marked K c ∪ (Icc 0 1 \ ⋃ i ∈ K, Icc (b i) (d i))))

def Prem (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (b c d : ℕ → ℝ) : Prop :=
  MapsTo f (Icc 0 1) (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
  assoc23 (ranF f) K b c d ∧
  (0 < rightF f → 0 ∈ K ∧ b 0 = 0 ∧ c 0 = f 0 ∧ d 0 = rightF f) ∧
  (rightF f = 0 → 0 ∉ K) ∧
  conorm23 T ∧ T (rightF f) (rightF f) = rightF f ∧ summand23 T f ∧
  semiF (ranF f) (tensor23 f T)

def lowerPieces23 (K : Set ℕ) (b c : ℕ → ℝ) : Set ℝ :=
  {x | ∃ i ∈ K, i ≠ 0 ∧ b i ≤ x ∧ x ≤ c i}

def D0 (_f : ℝ → ℝ) (_T : ℝ → ℝ → ℝ) (K : Set ℕ) (_b c d : ℕ → ℝ) : Prop :=
  ∀ i ∈ K, i ≠ 0 → d i < 1 → c i < d i

def D1 (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (_b c _d : ℕ → ℝ) : Prop :=
  ∀ x ∈ ranF f, x ≠ 1 → ∀ y ∈ marked K c, y ≠ f 0 →
    T x y ∉ ranF f \ marked K c

def D2 (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (b c _d : ℕ → ℝ) : Prop :=
  ∀ x ∈ ranF f, x ≠ 1 → ∀ y ∈ lowerPieces23 K b c,
    T x y ∉ ranF f \ marked K c

def D3 (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (_b c d : ℕ → ℝ) : Prop :=
  ∀ x ∈ ranF f, ∀ y ∈ ranF f \ marked K c,
    ∀ i ∈ K, i ≠ 0 → d i < 1 → T x y ≠ d i

def D4 (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (_b c _d : ℕ → ℝ) : Prop :=
  semiF (marked K c) (tensor23 f T)

def D5 (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (b c _d : ℕ → ℝ) : Prop :=
  ∀ x ∈ (ranF f \ {1}) ∪ lowerPieces23 K b c, ∀ y ∈ lowerPieces23 K b c,
    T x y ∉ ranF f \ marked K c

def claim_1 : Prop :=
  ∀ (f : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (K : Set ℕ) (b c d : ℕ → ℝ),
    Prem f T K b c d →
    D0 f T K b c d ∧
    D1 f T K b c d ∧
    D2 f T K b c d ∧
    D3 f T K b c d ∧
    D4 f T K b c d ∧
    D5 f T K b c d

end Audit.A5546s3
