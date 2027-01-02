import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s56

noncomputable def expVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P

noncomputable def covVal {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expVal P X) * (Y ω - expVal P Y) ∂P

noncomputable def topKSubmodel {p : ℕ} (k : ℕ) (v : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter (fun i =>
    (Finset.univ.filter (fun j => |v i| < |v j| ∨ (|v i| = |v j| ∧ j < i))).card < k)

noncomputable def sisSelect {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (d : ℕ) : Finset (Fin p) :=
  topKSubmodel d (X.transpose.mulVec y)

noncomputable def lassoObj {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (beta : Fin p → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (y i - dotProduct (X i) beta) ^ 2 +
    lam * ∑ j : Fin p, |beta j|

def isLassoSubmodel {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (d : ℕ) (S : Finset (Fin p)) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ ∃ bhat : Fin p → ℝ,
    (∀ beta : Fin p → ℝ, lassoObj X y lam bhat ≤ lassoObj X y lam beta) ∧
    S ⊆ Finset.univ.filter (fun j => bhat j ≠ 0) ∧
    S.card = min d p

noncomputable def scadDeriv (a lam t : ℝ) : ℝ :=
  if t ≤ lam then lam else max 0 (a * lam - t) / (a - 1)

noncomputable def scadPenalty (a lam t : ℝ) : ℝ :=
  if t ≤ lam then lam * t
  else if t ≤ a * lam then (2 * a * lam * t - t ^ 2 - lam ^ 2) / (2 * (a - 1))
  else (a + 1) * lam ^ 2 / 2

noncomputable def scadObj {n : ℕ} {D : Type} [Fintype D]
    (X : Matrix (Fin n) D ℝ) (y : Fin n → ℝ) (a lam : ℝ) (beta : D → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (y i - dotProduct (X i) beta) ^ 2 +
    ∑ j : D, scadPenalty a lam |beta j|

def isIsisScadTrace {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (targetSize : ℕ) (S : Finset (Fin p)) : Prop :=
  let d0 : ℕ := Nat.floor ((n : ℝ) / Real.log (n : ℝ))
  ∃ (L : ℕ) (A : Fin L → Finset (Fin p)) (r : Fin (L + 1) → Fin n → ℝ),
    r 0 = y ∧
    (∀ i j : Fin L, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ m : Fin L,
      let prevUsed : Finset (Fin p) :=
        (Finset.univ.filter (fun k : Fin L => k.1 < m.1)).biUnion A
      let cand : Finset (Fin p) :=
        Finset.univ.filter (fun j => j ∉ prevUsed ∧
          j ∈ topKSubmodel d0 (X.transpose.mulVec (r ⟨m.1, Nat.lt_succ_of_lt m.2⟩)))
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ bhat : cand → ℝ,
        let Xcand : Matrix (Fin n) cand ℝ := Matrix.of (fun row j => X row j.1)
        (∀ beta : cand → ℝ,
          scadObj Xcand (r ⟨m.1, Nat.lt_succ_of_lt m.2⟩) (37 / 10) lam bhat ≤
            scadObj Xcand (r ⟨m.1, Nat.lt_succ_of_lt m.2⟩) (37 / 10) lam beta) ∧
        A m ⊆ (cand.attach.filter (fun j => bhat j ≠ 0)).image Subtype.val ∧
        (A m).Nonempty ∧
        let usedAfter : Finset (Fin p) := prevUsed ∪ A m
        let Xused : Matrix (Fin n) usedAfter ℝ := Matrix.of (fun row j => X row j.1)
        ∃ bReg : usedAfter → ℝ,
          (∀ b : usedAfter → ℝ,
            ∑ row : Fin n, (y row - dotProduct (Xused row) bReg) ^ 2 ≤
              ∑ row : Fin n, (y row - dotProduct (Xused row) b) ^ 2) ∧
          r ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ = y - Xused.mulVec bReg) ∧
    S = Finset.univ.biUnion A ∧
    S.card = min targetSize p

noncomputable def exampleIICovMatrix (p : ℕ) (rho : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of (fun i j =>
    if i = j then 1
    else if i.1 = 3 ∨ j.1 = 3 then Real.sqrt rho
    else rho)

def isCenteredGaussianVec {Ω : Type} [MeasurableSpace Ω] {p : ℕ}
    (P : MeasureTheory.Measure Ω) (x : Ω → Fin p → ℝ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Measurable x ∧
  (∀ i : Fin p, MeasureTheory.MemLp (fun ω => x ω i) 2 P ∧ expVal P (fun ω => x ω i) = 0) ∧
  (∀ i j : Fin p, covVal P (fun ω => x ω i) (fun ω => x ω j) = Sigma i j) ∧
  (∀ u : Fin p → ℝ,
    let variance : ℝ := dotProduct u (Sigma.mulVec u)
    ∃ hv : 0 ≤ variance,
      MeasureTheory.Measure.map (fun ω => dotProduct u (x ω)) P =
        ProbabilityTheory.gaussianReal 0 ⟨variance, hv⟩)

noncomputable def exampleIIResp {p : ℕ} (hp : 4 ≤ p) (rho : ℝ)
    (x : Fin p → ℝ) (e : ℝ) : ℝ :=
  5 * x ⟨0, lt_of_lt_of_le (by decide) hp⟩ +
  5 * x ⟨1, lt_of_lt_of_le (by decide) hp⟩ +
  5 * x ⟨2, lt_of_lt_of_le (by decide) hp⟩ -
  15 * Real.sqrt rho * x ⟨3, lt_of_lt_of_le (by decide) hp⟩ + e

noncomputable def inclRate {p : ℕ} (trueSet : Finset (Fin p))
    (sel : Fin 200 → Finset (Fin p)) : ℝ :=
  ((Finset.univ.filter (fun k : Fin 200 => trueSet ⊆ sel k)).card : ℝ) / 200

noncomputable def table5Configs : Fin 6 → ℕ × ℕ × ℝ × ℝ × ℝ
  | 0 => (100, 20, 5 / 200, 0, 1)
  | 1 => (100, 50, 98 / 200, 72 / 200, 1)
  | 2 => (100, 70, 148 / 200, 183 / 200, 1)
  | 3 => (1000, 20, 0, 0, 1)
  | 4 => (1000, 50, 0, 0, 1)
  | 5 => (1000, 70, 0, 0, 1)

def claim_1 : Prop :=
  (∀ cfg : Fin 6,
    let p := (table5Configs cfg).1
    let n := (table5Configs cfg).2.1
    let sisTab := (table5Configs cfg).2.2.1
    let lassoTab := (table5Configs cfg).2.2.2.1
    let isisTab := (table5Configs cfg).2.2.2.2
    ∃ (hp : 4 ≤ p)
      (X : Fin 200 → Matrix (Fin n) (Fin p) ℝ)
      (eps : Fin 200 → Fin n → ℝ)
      (selLasso selIsis : Fin 200 → Finset (Fin p)),
      let y : Fin 200 → Fin n → ℝ :=
        fun k r => exampleIIResp hp (1 / 2) (X k r) (eps k r)
      let trueSet : Finset (Fin p) :=
        {⟨0, lt_of_lt_of_le (by decide) hp⟩, ⟨1, lt_of_lt_of_le (by decide) hp⟩,
         ⟨2, lt_of_lt_of_le (by decide) hp⟩, ⟨3, lt_of_lt_of_le (by decide) hp⟩}
      (∀ k : Fin 200,
        isLassoSubmodel (X k) (y k) (n - 1) (selLasso k) ∧
        isIsisScadTrace (X k) (y k) (n - 1) (selIsis k)) ∧
      inclRate trueSet (fun k => sisSelect (X k) (y k) (n - 1)) = sisTab ∧
      inclRate trueSet selLasso = lassoTab ∧
      inclRate trueSet selIsis = isisTab ∧
      isisTab = 1 ∧
      sisTab < isisTab ∧
      lassoTab < isisTab) ∧
  ((∑ cfg : Fin 6, (table5Configs cfg).2.2.1) / 6 >
    (∑ cfg : Fin 6, (table5Configs cfg).2.2.2.1) / 6)

end Audit.A10236s56
