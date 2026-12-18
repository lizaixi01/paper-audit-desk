import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s34

structure ProbDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  total : (Finset.univ : Finset α).sum prob = 1

def ProbDist.mass {α : Type*} [Fintype α] (D : ProbDist α) (S : Finset α) : ℝ :=
  S.sum D.prob

abbrev X (d : ℕ) : Type := Fin d → Bool

abbrev Hyp (d : ℕ) : Type := X d → Bool

abbrev Database (d n : ℕ) : Type := Fin n → (X d × Bool)

abbrev Learner (d n : ℕ) : Type := Database d n → ProbDist (Hyp d)

def parityConcept (d : ℕ) (r x : X d) : Bool :=
  decide (((Finset.univ : Finset (Fin d)).sum (fun i =>
    if r i && x i then (1 : ℕ) else 0)) % 2 = 1)

def trueError {d : ℕ} (D : ProbDist (X d)) (c h : Hyp d) : ℝ :=
  (Finset.univ : Finset (X d)).sum (fun x =>
    D.prob x * (if h x = c x then (0 : ℝ) else 1))

def sampleProbability (d n : ℕ) (D : ProbDist (X d)) (v : Fin n → X d) : ℝ :=
  (Finset.univ : Finset (Fin n)).prod (fun i => D.prob (v i))

def sampleDatabase {d n : ℕ} (v : Fin n → X d) (c : Hyp d) : Database d n :=
  fun i => (v i, c (v i))

noncomputable def outputGoodMass (d n : ℕ) (D : ProbDist (X d)) (c : Hyp d) (α : ℝ)
    (alg : Learner d n) (v : Fin n → X d) : ℝ := by
  classical
  exact (Finset.univ : Finset (Hyp d)).sum (fun h =>
    if trueError D c h ≤ α then (alg (sampleDatabase v c)).prob h else (0 : ℝ))

noncomputable def pacSuccessProbability (d n : ℕ) (D : ProbDist (X d)) (c : Hyp d)
    (α : ℝ) (alg : Learner d n) : ℝ :=
  (Finset.univ : Finset (Fin n → X d)).sum (fun v =>
    sampleProbability d n D v * outputGoodMass d n D c α alg v)

def PACUtility (d n : ℕ) (α β : ℝ) (alg : Learner d n) : Prop :=
  ∀ (r : X d) (D : ProbDist (X d)),
    pacSuccessProbability d n D (parityConcept d r) α alg ≥ 1 - β

def Neighbor {d n : ℕ} (z z' : Database d n) : Prop :=
  ∃ i : Fin n, z i ≠ z' i ∧ ∀ j : Fin n, j ≠ i → z j = z' j

def DifferentialPrivacy (d n : ℕ) (eps : ℝ) (alg : Learner d n) : Prop :=
  ∀ z z' : Database d n, Neighbor z z' → ∀ S : Finset (Hyp d),
    ProbDist.mass (alg z) S ≤ Real.exp eps * ProbDist.mass (alg z') S

def ParityPACSampleSufficient (d n : ℕ) (α β : ℝ) : Prop :=
  ∃ alg : Learner d n, PACUtility d n α β alg

def PrivateParityPACSampleSufficient (d n : ℕ) (eps α β : ℝ) : Prop :=
  ∃ alg : Learner d n, DifferentialPrivacy d n eps alg ∧ PACUtility d n α β alg

def NonPrivateParitySufficientWithin (d : ℕ) (α β B : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ B ∧ ParityPACSampleSufficient d n α β

def PrivateParitySufficientWithin (d : ℕ) (eps α β B : ℝ) : Prop :=
  ∃ n : ℕ, (n : ℝ) ≤ B ∧ PrivateParityPACSampleSufficient d n eps α β

def claim_1 : Prop :=
  ∃ C_non C_priv C_ratio : ℝ,
    0 < C_non ∧ 0 < C_priv ∧ 0 < C_ratio ∧
      ∀ (d : ℕ) (α β eps : ℝ),
        0 < α ∧ α < 1 / 2 ∧ 0 < β ∧ β < 1 / 2 ∧ 0 < eps →
          let L : ℝ := Real.log (1 / β);
          let B_non : ℝ := C_non * (((d : ℝ) + L) / α);
          let B_priv : ℝ := C_priv * (((d : ℝ) * L) / (eps * α));
          NonPrivateParitySufficientWithin d α β B_non ∧
          PrivateParitySufficientWithin d eps α β B_priv ∧
          B_priv ≤ C_ratio * (L / eps) * B_non

end Audit.A3766s34
