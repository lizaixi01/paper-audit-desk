import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s23

noncomputable def colonBy {R : Type*} [CommRing R] (J : Ideal R) (c : R) : Ideal R where
  carrier := {a | a * c ∈ J}
  add_mem' := by
    intro x y hx hy
    show (x + y) * c ∈ J
    rw [add_mul]
    exact J.add_mem hx hy
  zero_mem' := by
    show (0 : R) * c ∈ J
    simp
  smul_mem' := by
    intro a x hx
    show (a • x) * c ∈ J
    have h : (a • x) * c = a * (x * c) := by
      rw [smul_eq_mul]
      ring
    rw [h]
    exact J.mul_mem_left a hx

noncomputable def edgeIdeal {V : Type*} {K : Type*} [Field K] (G : SimpleGraph V) :
    Ideal (MvPolynomial V K) :=
  Ideal.span {r | ∃ x y, G.Adj x y ∧ r = MvPolynomial.X x * MvPolynomial.X y}

noncomputable def assSet {V : Type*} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) (t : ℕ) : Set (Ideal (MvPolynomial V K)) :=
  {p | p.IsPrime ∧ ∃ c : MvPolynomial V K, p = colonBy (I ^ t) c}

noncomputable def minSet {V : Type*} {K : Type*} [CommRing K] (I : Ideal (MvPolynomial V K)) :
    Set (Ideal (MvPolynomial V K)) :=
  {p | p.IsPrime ∧ I ≤ p ∧ ∀ q : Ideal (MvPolynomial V K),
    q.IsPrime → I ≤ q → q ≤ p → q = p}

def isBipartitePaper {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ x y : V, G.Adj x y → c x ≠ c y

def isCycleEmb {V : Type*} (G : SimpleGraph V) (L : ℕ) (f : ZMod L → V) : Prop :=
  Function.Injective f ∧ ∀ i : ZMod L, G.Adj (f i) (f (i + 1))

def cycleLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ f : ZMod L → V, isCycleEmb G L f

def smallestOddCycleLen {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  cycleLen G (2 * k + 1) ∧ ∀ L : ℕ, Odd L → cycleLen G L → 2 * k + 1 ≤ L

def hasUniqueOddCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (L : ℕ) (f : ZMod L → V), Odd L ∧ isCycleEmb G L f ∧
    ∀ (L' : ℕ) (f' : ZMod L' → V), Odd L' → isCycleEmb G L' f' →
      Set.range f' = Set.range f

noncomputable def leafCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun x => G.degree x = 1)).card

noncomputable def assStar {V : Type*} {K : Type*} [Field K] (G : SimpleGraph V)
    (I : Ideal (MvPolynomial V K)) (t : ℕ) : Set (Ideal (MvPolynomial V K)) :=
  {p | p ∈ assSet I t ∧ p ∉ minSet I ∧
    ∃ (k : ℕ) (f : ZMod (2 * k + 1) → V), isCycleEmb G (2 * k + 1) f ∧
      k + 1 ≤ t ∧ ∀ i : ZMod (2 * k + 1), MvPolynomial.X (f i) ∈ p}

def isIndexOfStability {V : Type*} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial V K)) (N : ℕ) : Prop :=
  0 < N ∧ (∀ t : ℕ, N ≤ t → assSet I t = assSet I N) ∧
    ∀ M : ℕ, 0 < M → (∀ t : ℕ, M ≤ t → assSet I t = assSet I M) → N ≤ M

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Type) [Field K],
    G.Connected → ¬ isBipartitePaper G →
    ∀ (N : ℕ), isIndexOfStability (edgeIdeal G (K := K)) N →
      let I := edgeIdeal G (K := K)
      (assSet I N = minSet I ∪ assStar G I N) ∧
      (∀ k : ℕ, smallestOddCycleLen G k →
        N ≤ Fintype.card V - k - leafCount G) ∧
      (hasUniqueOddCycle G →
        (∀ t : ℕ, 1 ≤ t → assSet I t = minSet I ∪ assStar G I t) ∧
        ∀ t : ℕ, assSet I t ⊆ assSet I (t + 1)) ∧
      (∀ (p : Ideal (MvPolynomial V K)) (N₀ : ℕ),
        p ∈ assSet I N → 0 < N₀ → p ∈ assStar G I N₀ →
        (∀ M : ℕ, 0 < M → p ∈ assStar G I M → N₀ ≤ M) →
        ∀ t : ℕ, N₀ ≤ t → p ∈ assSet I t)

end Audit.A3561s23
