import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8731

open scoped BigOperators

def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

def IsBinaryVec {d : ℕ} (a : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, a i = 0 ∨ a i = 1

def IsCombinatorialSet {d : ℕ} (m : ℕ) (A : Finset (Fin d → ℝ)) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, IsBinaryVec a ∧ ∑ i : Fin d, a i = (m : ℝ)

def SamePrefix {α : Type} {n : ℕ} (k : ℕ) (a b : Fin n → α) : Prop :=
  ∀ s : Fin n, s.val < k → a s = b s

def IsAdversary {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (z : Fin n → (Fin n → A) → (Fin d → ℝ)) : Prop :=
  (∀ t a b, SamePrefix t.val a b → z t a = z t b) ∧
  (∀ t a i, 0 ≤ z t a i ∧ z t a i ≤ 1)

noncomputable def exp2StepProb {d : ℕ} (A : Finset (Fin d → ℝ)) (η : ℝ)
    (L : Fin d → ℝ) (a : Fin d → ℝ) : ℝ :=
  Real.exp (-η * dot a L) / ∑ b ∈ A, Real.exp (-η * dot b L)

def exp2CumLoss {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (z : Fin n → (Fin n → A) → (Fin d → ℝ)) (traj : Fin n → A) (t : Fin n) : Fin d → ℝ :=
  fun i => ∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < t.val), z s traj i

noncomputable def exp2TrajProb {d n : ℕ} (A : Finset (Fin d → ℝ)) (η : ℝ)
    (z : Fin n → (Fin n → A) → (Fin d → ℝ)) (traj : Fin n → A) : ℝ :=
  ∏ t : Fin n, exp2StepProb A η (exp2CumLoss z traj t) (traj t).val

noncomputable def exp2Regret {d n : ℕ} (A : Finset (Fin d → ℝ)) (hA : A.Nonempty) (η : ℝ)
    (z : Fin n → (Fin n → A) → (Fin d → ℝ)) : ℝ :=
  (∑ traj : Fin n → A,
    exp2TrajProb A η z traj * ∑ t : Fin n, dot (traj t).val (z t traj)) -
  A.inf' hA (fun a =>
    ∑ traj : Fin n → A,
      exp2TrajProb A η z traj * ∑ t : Fin n, dot a (z t traj))

noncomputable def grad {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => fderiv ℝ F x (Pi.single i 1)

def IsLegendre {d : ℕ} (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ) : Prop :=
  IsOpen D ∧ Convex ℝ D ∧ D.Nonempty ∧
  ContinuousOn F (closure D) ∧
  StrictConvexOn ℝ D F ∧
  ContDiffOn ℝ 1 F D ∧
  ∀ x₀ ∈ closure D \ D, Filter.Tendsto (fun x => ‖grad F x‖) (nhdsWithin x₀ D) Filter.atTop

noncomputable def bregman {d : ℕ} (F : (Fin d → ℝ) → ℝ) (x y : Fin d → ℝ) : ℝ :=
  F x - F y - dot (x - y) (grad F y)

noncomputable def dualDomain {d : ℕ} (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ) :
    Set (Fin d → ℝ) :=
  grad F '' D

noncomputable def fenchelDualEReal {d : ℕ} (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ)
    (u : Fin d → ℝ) : EReal :=
  ⨆ x ∈ closure D, ((dot x u - F x : ℝ) : EReal)

noncomputable def fenchelDual {d : ℕ} (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ)
    (u : Fin d → ℝ) : ℝ :=
  (fenchelDualEReal D F u).toReal

noncomputable def fenchelBidualEReal {d : ℕ} (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : EReal :=
  ⨆ u : Fin d → ℝ, ((dot x u : ℝ) : EReal) - fenchelDualEReal D F u

def trajProb {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ) (traj : Fin n → A) : ℝ :=
  ∏ t : Fin n, p t traj (traj t)

def expVal {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (p : Fin n → (Fin n → A) → A → ℝ) (f : (Fin n → A) → ℝ) : ℝ :=
  ∑ traj : Fin n → A, trajProb p traj * f traj

noncomputable def osmdRegret {d n : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (p : Fin n → (Fin n → A) → A → ℝ)
    (z : Fin n → (Fin n → A) → (Fin d → ℝ)) : ℝ :=
  expVal p (fun traj => ∑ t : Fin n, dot (traj t).val (z t traj)) -
  A.inf' hA (fun a => expVal p (fun traj => ∑ t : Fin n, dot a (z t traj)))

structure OSMDRun {d n : ℕ} (A : Finset (Fin d → ℝ)) (D : Set (Fin d → ℝ))
    (F : (Fin d → ℝ) → ℝ) (η : ℝ) where
  x : Fin n → (Fin n → A) → (Fin d → ℝ)
  p : Fin n → (Fin n → A) → A → ℝ
  z : Fin n → (Fin n → A) → (Fin d → ℝ)
  zHat : Fin n → (Fin n → A) → (Fin d → ℝ)
  x_nonant : ∀ t a b, SamePrefix t.val a b → x t a = x t b
  p_nonant : ∀ t a b, SamePrefix t.val a b → p t a = p t b
  z_adv : IsAdversary z
  zHat_nonant : ∀ t a b, SamePrefix (t.val + 1) a b → zHat t a = zHat t b
  x_mem : ∀ t traj, x t traj ∈ convexHull ℝ (A : Set (Fin d → ℝ)) ∧ x t traj ∈ D
  p_nonneg : ∀ t traj a, 0 ≤ p t traj a
  p_sum_one : ∀ t traj, ∑ a : A, p t traj a = 1
  p_mean : ∀ t traj, (∑ a : A, p t traj a • a.val) = x t traj
  zHat_unbiased : ∀ t traj, (∑ a : A, p t traj a • zHat t (Function.update traj t a)) = z t traj
  x_init_min : ∀ (h0 : 0 < n) traj y, y ∈ convexHull ℝ (A : Set (Fin d → ℝ)) →
    F (x ⟨0, h0⟩ traj) ≤ F y
  consistent : ∀ t traj, grad F (x t traj) - η • zHat t traj ∈ dualDomain D F
  x_step_proj : ∀ (t : Fin n) (ht : t.val + 1 < n) traj w,
    w ∈ D → grad F w = grad F (x t traj) - η • zHat t traj →
    ∀ y ∈ convexHull ℝ (A : Set (Fin d → ℝ)),
      bregman F (x ⟨t.val + 1, ht⟩ traj) w ≤ bregman F y w

def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | ∀ i : Fin d, 0 < x i}

noncomputable def negEntropy {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i * Real.log (x i) - x i)

def IsSemiBanditEstimate {d n : ℕ} {A : Finset (Fin d → ℝ)} {D : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ} {η : ℝ} (run : OSMDRun (n := n) A D F η) : Prop :=
  ∀ t traj i, run.zHat t traj i = run.z t traj i * (traj t).val i / run.x t traj i

def potDom (a : Option ℝ) : Set ℝ :=
  match a with
  | none => Set.univ
  | some a₀ => Set.Iio a₀

def potLimFilter (a : Option ℝ) : Filter ℝ :=
  match a with
  | none => Filter.atTop
  | some a₀ => nhdsWithin a₀ (Set.Iio a₀)

noncomputable def potInv (a : Option ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn ψ (potDom a)

def IsPotential (a : Option ℝ) (ψ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ (potDom a) ψ ∧
  ContDiffOn ℝ 1 ψ (potDom a) ∧
  (∀ x ∈ potDom a, 0 < ψ x) ∧
  (∀ x ∈ potDom a, 0 < deriv ψ x) ∧
  Filter.Tendsto ψ Filter.atBot (nhds 0) ∧
  Filter.Tendsto ψ (potLimFilter a) Filter.atTop ∧
  MeasureTheory.IntegrableOn (fun s => |potInv a ψ s|) (Set.Ioc 0 1)

noncomputable def potF (a : Option ℝ) (ψ : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∫ s in (0 : ℝ)..(x i), potInv a ψ s

noncomputable def infPotential (q : ℝ) (x : ℝ) : ℝ :=
  (-x) ^ (-q)

structure BanditStrategy {d : ℕ} (A : Finset (Fin d → ℝ)) (n : ℕ) where
  prob : (t : Fin n) → (Fin t.val → A × ℝ) → A → ℝ
  prob_nonneg : ∀ t hist a, 0 ≤ prob t hist a
  prob_sum_one : ∀ t hist, ∑ a : A, prob t hist a = 1

def boolVec {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then 1 else 0

def banditJointProb {d n : ℕ} {A : Finset (Fin d → ℝ)}
    (strat : BanditStrategy A n) (adv : (Fin n → Fin d → Bool) → ℝ)
    (a : Fin n → A) (z : Fin n → Fin d → Bool) : ℝ :=
  adv z * ∏ t : Fin n,
    strat.prob t
      (fun s : Fin t.val =>
        let idx : Fin n := ⟨s.val, lt_trans s.isLt t.isLt⟩
        (a idx, dot (a idx).val (boolVec (z idx))))
      (a t)

noncomputable def banditRegret {d n : ℕ} {A : Finset (Fin d → ℝ)} (hA : A.Nonempty)
    (strat : BanditStrategy A n) (adv : (Fin n → Fin d → Bool) → ℝ) : ℝ :=
  (∑ z : Fin n → Fin d → Bool, ∑ a : Fin n → A,
    banditJointProb strat adv a z * ∑ t : Fin n, dot (a t).val (boolVec (z t))) -
  A.inf' hA (fun b =>
    ∑ z : Fin n → Fin d → Bool, adv z * ∑ t : Fin n, dot b (boolVec (z t)))

def bernSumPMF {N : ℕ} (ps : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ b : Fin N → Bool,
    (if (Finset.univ.filter (fun i => b i = true)).card = k then (1 : ℝ) else 0) *
    ∏ i : Fin N, if b i then ps i else 1 - ps i

noncomputable def klDivNat (N : ℕ) (P Q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), if P k = 0 then 0 else P k * Real.log (P k / Q k)

def claim_1 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → d ≤ n →
    ∃ (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
      (∀ a ∈ A, IsBinaryVec a) ∧
      ∀ η : ℝ, 0 < η →
        ∀ M : ℝ, (∀ z : Fin n → (Fin n → A) → (Fin d → ℝ),
          IsAdversary z → exp2Regret A hA η z ≤ M) →
          (0.01 : ℝ) * ((d : ℝ) ^ ((3 : ℝ) / 2)) * Real.sqrt (n : ℝ) ≤ M

def claim_2 : Prop :=
  ∀ (d : ℕ) (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ),
    IsLegendre D F →
    (∀ x ∈ closure D, fenchelBidualEReal D F x = (F x : EReal)) ∧
    DifferentiableOn ℝ (fenchelDual D F) (dualDomain D F) ∧
    (∀ x ∈ D, grad (fenchelDual D F) (grad F x) = x) ∧
    (∀ x ∈ D, ∀ y ∈ D, bregman F x y = bregman (fenchelDual D F) (grad F y) (grad F x))

def claim_3 : Prop :=
  ∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    ∀ (hn : 1 ≤ n), IsCombinatorialSet m A →
    ∀ (D : Set (Fin d → ℝ)) (F : (Fin d → ℝ) → ℝ) (η : ℝ),
      0 < η → IsLegendre D F → (A : Set (Fin d → ℝ)) ⊆ closure D →
      ∀ (run : OSMDRun (n := n) A D F η),
        osmdRegret hA run.p run.z ≤
          (A.sup' hA F - F (run.x ⟨0, by omega⟩ (fun _ => ⟨hA.choose, hA.choose_spec⟩))) / η +
          (1 / η) * ∑ t : Fin n,
            expVal run.p (fun traj =>
              bregman (fenchelDual D F)
                (grad F (run.x t traj) - η • run.zHat t traj)
                (grad F (run.x t traj)))

def claim_4 : Prop :=
  (∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m ≤ d → 1 ≤ n → IsCombinatorialSet m A →
    ∀ (η : ℝ), 0 < η →
      ∀ (run : OSMDRun (n := n) A (posOrthant d) negEntropy η),
        (∀ t traj i, 0 ≤ run.zHat t traj i) →
        osmdRegret hA run.p run.z ≤
          ((m : ℝ) * Real.log ((d : ℝ) / (m : ℝ))) / η +
          (η / 2) * ∑ t : Fin n, ∑ i : Fin d,
            expVal run.p (fun traj => run.x t traj i * (run.zHat t traj i) ^ 2)) ∧
  (∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m < d → 1 ≤ n → IsCombinatorialSet m A →
    let η : ℝ := Real.sqrt (2 * ((m : ℝ) * Real.log ((d : ℝ) / (m : ℝ))) / ((n : ℝ) * (d : ℝ)))
    ∀ (run : OSMDRun (n := n) A (posOrthant d) negEntropy η),
      IsSemiBanditEstimate run →
      osmdRegret hA run.p run.z ≤
        Real.sqrt (2 * (m : ℝ) * (d : ℝ) * (n : ℝ) * Real.log ((d : ℝ) / (m : ℝ))))

def claim_5 : Prop :=
  ∀ (d : ℕ) (a : Option ℝ) (ψ : ℝ → ℝ),
    IsPotential a ψ →
    IsLegendre (posOrthant d) (potF a ψ) ∧
    dualDomain (posOrthant d) (potF a ψ) = {u : Fin d → ℝ | ∀ i, u i ∈ potDom a} ∧
    ∀ u v : Fin d → ℝ,
      (∀ i, u i ∈ potDom a) → (∀ i, v i ∈ potDom a) → (∀ i, u i ≤ v i) →
      bregman (fenchelDual (posOrthant d) (potF a ψ)) u v ≤
        (1 / 2 : ℝ) * ∑ i : Fin d, deriv ψ (v i) * (u i - v i) ^ 2

def claim_6 : Prop :=
  (∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m ≤ d → ∀ (hn : 1 ≤ n), IsCombinatorialSet m A →
    ∀ (a : Option ℝ) (ψ : ℝ → ℝ), IsPotential a ψ →
    ∀ (η : ℝ), 0 < η →
      ∀ (run : OSMDRun (n := n) A (posOrthant d) (potF a ψ) η),
        (∀ t traj i, 0 ≤ run.zHat t traj i) →
        osmdRegret hA run.p run.z ≤
          (A.sup' hA (potF a ψ) -
            potF a ψ (run.x ⟨0, by omega⟩ (fun _ => ⟨hA.choose, hA.choose_spec⟩))) / η +
          (η / 2) * ∑ t : Fin n, ∑ i : Fin d,
            expVal run.p (fun traj =>
              (run.zHat t traj i) ^ 2 / deriv (potInv a ψ) (run.x t traj i))) ∧
  (∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m ≤ d → 1 ≤ n → IsCombinatorialSet m A →
    ∀ (q : ℝ), 1 < q →
      let η : ℝ := Real.sqrt ((2 / (q - 1)) *
        ((m : ℝ) ^ (1 - 2 / q) / (d : ℝ) ^ (1 - 2 / q)) * (1 / (n : ℝ)))
      ∀ (run : OSMDRun (n := n) A (posOrthant d) (potF (some 0) (infPotential q)) η),
        IsSemiBanditEstimate run →
        osmdRegret hA run.p run.z ≤
          q * Real.sqrt ((2 / (q - 1)) * (m : ℝ) * (d : ℝ) * (n : ℝ))) ∧
  (∀ (d m n : ℕ) (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
    1 ≤ d → 1 ≤ m → m ≤ d → 1 ≤ n → IsCombinatorialSet m A →
    let η : ℝ := Real.sqrt (2 / (n : ℝ))
    ∀ (run : OSMDRun (n := n) A (posOrthant d) (potF (some 0) (infPotential 2)) η),
      IsSemiBanditEstimate run →
      osmdRegret hA run.p run.z ≤
        2 * Real.sqrt (2 * (m : ℝ) * (d : ℝ) * (n : ℝ)))

def claim_7 : Prop :=
  ∀ (d m n : ℕ), 1 ≤ m → 2 * m ≤ d → d ≤ n →
    ∃ (A : Finset (Fin d → ℝ)) (hA : A.Nonempty),
      IsCombinatorialSet m A ∧
      ∀ strat : BanditStrategy A n,
        ∃ adv : (Fin n → Fin d → Bool) → ℝ,
          (∀ z, 0 ≤ adv z) ∧
          (∑ z : Fin n → Fin d → Bool, adv z = 1) ∧
          (0.02 : ℝ) * (m : ℝ) * Real.sqrt ((d : ℝ) * (n : ℝ)) ≤ banditRegret hA strat adv

def claim_8 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ c : ℝ, 1 ≤ c → c ≤ 2 →
    (∑ i ∈ Finset.range (k + 1), (1 - (i : ℝ) / (k : ℝ)) * ((Nat.choose k i : ℝ) ^ 2) * c ^ i) /
      (∑ i ∈ Finset.range (k + 1), ((Nat.choose k i : ℝ) ^ 2) * c ^ i) ≥ 1 / 3

def claim_9 : Prop :=
  ∀ (n ℓ : ℕ), 1 ≤ n → n ≤ 2 * ℓ → ℓ ≤ n →
    ∀ (p p' q : ℝ) (ps : Fin n → ℝ),
      0 < p → p < 1 → 0 < p' → p' < 1 →
      (q = p ∨ q = p') →
      (∀ i : Fin n, 0 < ps i ∧ ps i < 1) →
      (∀ i : Fin n, i.val < ℓ → ps i = q) →
      (∀ i j : Fin n, ℓ ≤ i.val → ℓ ≤ j.val → ps i = ps j) →
      klDivNat (n + 1) (bernSumPMF (Fin.cons p ps)) (bernSumPMF (Fin.cons p' ps)) ≤
        2 * (p' - p) ^ 2 / ((1 - p') * ((n : ℝ) + 2) * q)

def claim_10 : Prop :=
  ∀ x x₀ : ℝ, 0 < x₀ → x₀ < 1 → x₀ ≤ x →
    -Real.log x ≤ -(x - 1) + (x - 1) ^ 2 / (2 * x₀)

end Audit.A8731
