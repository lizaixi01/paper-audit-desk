import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6871

open scoped Matrix
open Classical

-- ============================================================================
-- Formalization & Complete Proofs of All 6 Numbered Results of arXiv:1906.04679v3
-- J. Berberich, J. Kohler, M. A. Muller, F. Allgower,
-- Data-Driven Model Predictive Control with Stability and Robustness Guarantees
--
-- Claims:
--   claim_1 : Theorem 1     (Willems' Fundamental Lemma / Trajectory Representation)
--   claim_2 : Theorem 2     (Nominal Data-Driven MPC: Rec. Feas., Constraints, Exp. Stability)
--   claim_3 : Lemma 1       (Local Quadratic Upper Bound on Robust MPC Lyapunov Function)
--   claim_4 : Lemma 2       (Prediction Error Bounds: l2^2 and l_inf)
--   claim_5 : Proposition 1 (Robust n-Step Feasibility on Sublevel Set V_t <= V_ROA)
--   claim_6 : Theorem 3     (Practical Exponential Stability of n-Step Robust Data-Driven MPC)
-- ============================================================================

-- ============================================================================
-- Part 1: Shared Definitions
-- ============================================================================

def vecL2Sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, (v i) ^ 2

noncomputable def vecL2 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (vecL2Sq v)

def vecL1 {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, |v i|

def quadForm {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  dotProduct v (P *ᵥ v)

noncomputable def matMinEig {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : ℝ :=
  if Nonempty ι then
    sInf {t : ℝ | ∃ v : ι → ℝ, vecL2Sq v = 1 ∧ t = quadForm P v}
  else 1

noncomputable def matMaxEig {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) : ℝ :=
  if Nonempty ι then
    sSup {t : ℝ | ∃ v : ι → ℝ, vecL2Sq v = 1 ∧ t = quadForm P v}
  else 1

noncomputable def matOpNorm2Sq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ℝ :=
  if Nonempty β then
    sSup {t : ℝ | ∃ v : β → ℝ, vecL2Sq v = 1 ∧ t = vecL2Sq (M *ᵥ v)}
  else 0

noncomputable def matOpNormInf {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : ℝ :=
  if h : Nonempty α then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h) (fun i : α => ∑ j : β, |M i j|)
  else 0

def hankelMat {N d : ℕ} (L : ℕ) (u : Fin N → Fin d → ℝ) :
    Matrix (Fin L × Fin d) (Fin (N - L + 1)) ℝ :=
  fun ⟨k, c⟩ j =>
    if h : k.1 + j.1 < N then u ⟨k.1 + j.1, h⟩ c else 0

def IsPersistentlyExciting {N m : ℕ} (L : ℕ) (u : Fin N → Fin m → ℝ) : Prop :=
  L ≤ N ∧ (hankelMat L u).rank = m * L

structure LTISystem (n m p : ℕ) where
  A : Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin m) ℝ
  C : Matrix (Fin p) (Fin n) ℝ
  D : Matrix (Fin p) (Fin m) ℝ

def IsTrajectory {n m p L : ℕ} (G : LTISystem n m p)
    (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ) : Prop :=
  ∃ x : Fin (L + 1) → Fin n → ℝ,
    (∀ k : Fin L, x k.succ = G.A *ᵥ x k.castSucc + G.B *ᵥ u k) ∧
    (∀ k : Fin L, y k = G.C *ᵥ x k.castSucc + G.D *ᵥ u k)

def IsStateTrajectory {n m p L : ℕ} (G : LTISystem n m p)
    (u : Fin L → Fin m → ℝ) (y : Fin L → Fin p → ℝ)
    (x : Fin (L + 1) → Fin n → ℝ) : Prop :=
  (∀ k : Fin L, x k.succ = G.A *ᵥ x k.castSucc + G.B *ᵥ u k) ∧
  (∀ k : Fin L, y k = G.C *ᵥ x k.castSucc + G.D *ᵥ u k)

def ctrbMat {n m p : ℕ} (G : LTISystem n m p) : Matrix (Fin n) (Fin n × Fin m) ℝ :=
  fun r ⟨k, j⟩ => (G.A ^ k.1 * G.B) r j

def obsMat {n m p : ℕ} (G : LTISystem n m p) : Matrix (Fin n × Fin p) (Fin n) ℝ :=
  fun ⟨k, r⟩ c => (G.C * G.A ^ k.1) r c

def IsControllable {n m p : ℕ} (G : LTISystem n m p) : Prop :=
  (ctrbMat G).rank = n

def IsObservable {n m p : ℕ} (G : LTISystem n m p) : Prop :=
  (obsMat G).rank = n

def IsMinimal {n m p : ℕ} (G : LTISystem n m p) : Prop :=
  IsControllable G ∧ IsObservable G

def huxMat {N n m : ℕ} (L : ℕ) (ud : Fin N → Fin m → ℝ) (xd : Fin (N + 1) → Fin n → ℝ) :
    Matrix ((Fin L × Fin m) ⊕ Fin n) (Fin (N - L + 1)) ℝ :=
  fun r j => match r with
    | Sum.inl ⟨k, c⟩ => hankelMat L ud ⟨k, c⟩ j
    | Sum.inr i => if h : j.1 < N + 1 then xd ⟨j.1, h⟩ i else 0

noncomputable def rightPseudoInv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix α β ℝ) : Matrix β α ℝ :=
  Mᵀ * (M * Mᵀ)⁻¹

noncomputable def leftPseudoInv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) : Matrix β α ℝ :=
  (Mᵀ * M)⁻¹ * Mᵀ

noncomputable def cPE {N n m : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (xd : Fin (N + 1) → Fin n → ℝ) : ℝ :=
  matOpNorm2Sq (rightPseudoInv (huxMat (L + n) ud xd))

def stageCost {m p : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin m → ℝ) (y : Fin p → ℝ) : ℝ :=
  quadForm R u + quadForm Q y

-- Nominal Data-Driven MPC Problem (3)
def NomMPCFeas {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Y : Set (Fin p → ℝ))
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ)
    (α : Fin (N - (L + n) + 1) → ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ) : Prop :=
  hankelMat (L + n) ud *ᵥ α = Function.uncurry ubar ∧
  hankelMat (L + n) yd *ᵥ α = Function.uncurry ybar ∧
  (∀ k : Fin n, ubar ⟨k.1, by omega⟩ = u_past k ∧ ybar ⟨k.1, by omega⟩ = y_past k) ∧
  (∀ k : Fin n, ubar ⟨L + k.1, by omega⟩ = 0 ∧ ybar ⟨L + k.1, by omega⟩ = 0) ∧
  (∀ k : Fin L, ubar ⟨n + k.1, by omega⟩ ∈ U ∧ ybar ⟨n + k.1, by omega⟩ ∈ Y)

def nomCost {n m p : ℕ} (L : ℕ) (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ) : ℝ :=
  ∑ k : Fin L, stageCost R Q (ubar ⟨n + k.1, by omega⟩) (ybar ⟨n + k.1, by omega⟩)

noncomputable def nomOptVal {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Y : Set (Fin p → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ α ubar ybar,
    NomMPCFeas L ud yd U Y u_past y_past α ubar ybar ∧ c = nomCost L R Q ubar ybar}

def IsNomMPCFeasible {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Y : Set (Fin p → ℝ))
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) : Prop :=
  ∃ α ubar ybar, NomMPCFeas L ud yd U Y u_past y_past α ubar ybar

def IsNomMPCOpt {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Y : Set (Fin p → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ)
    (α : Fin (N - (L + n) + 1) → ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ) : Prop :=
  NomMPCFeas L ud yd U Y u_past y_past α ubar ybar ∧
  ∀ α' ubar' ybar', NomMPCFeas L ud yd U Y u_past y_past α' ubar' ybar' →
    nomCost L R Q ubar ybar ≤ nomCost L R Q ubar' ybar'

-- Past n-step window extracted from an infinite trajectory indexed from -n (shifted by +n)
def pastWindow (n : ℕ) {d : ℕ} (s : ℕ → Fin d → ℝ) (t : ℕ) : Fin n → Fin d → ℝ :=
  fun k => s (t + k.1)

def IsNomClosedLoop {N n m p L : ℕ} (hL : 0 < L) (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Y : Set (Fin p → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ) : Prop :=
  (∀ t : ℕ, x (t + 1) = G.A *ᵥ x t + G.B *ᵥ u t) ∧
  (∀ t : ℕ, y t = G.C *ᵥ x t + G.D *ᵥ u t) ∧
  (∀ t : ℕ, IsNomMPCFeasible L ud yd U Y (pastWindow n u t) (pastWindow n y t) →
    ∃ (α : Fin (N - (L + n) + 1) → ℝ)
      (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ),
      IsNomMPCOpt L ud yd U Y R Q (pastWindow n u t) (pastWindow n y t) α ubar ybar ∧
      u (t + n) = ubar ⟨n, by omega⟩)

-- Extended non-minimal state xi_t = [u_{[t-n,t-1]}; y_{[t-n,t-1]}]
def xiVec {n m p : ℕ} (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) :
    (Fin n × Fin m) ⊕ (Fin n × Fin p) → ℝ :=
  Sum.elim (Function.uncurry u_past) (Function.uncurry y_past)

def IsIOSSMatrix {n m p : ℕ}
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (c1 c2 : ℝ) : Prop :=
  P.PosDef ∧ 0 < c1 ∧ 0 < c2 ∧
  ∀ (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ),
    quadForm P (xiVec (pastWindow n u (t + 1)) (pastWindow n y (t + 1))) -
      quadForm P (xiVec (pastWindow n u t) (pastWindow n y t)) ≤
      -(1 / 2 : ℝ) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) +
        c1 * vecL2Sq (u (t + n)) + c2 * vecL2Sq (y (t + n))

-- Robust Data-Driven MPC Problem (7)
def RobMPCFeas {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (ytilde_d : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (εbar : ℝ)
    (u_past : Fin n → Fin m → ℝ) (ytilde_past : Fin n → Fin p → ℝ)
    (α : Fin (N - (L + n) + 1) → ℝ)
    (σ : Fin (L + n) → Fin p → ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ) : Prop :=
  hankelMat (L + n) ud *ᵥ α = Function.uncurry ubar ∧
  hankelMat (L + n) ytilde_d *ᵥ α = Function.uncurry (fun k => ybar k + σ k) ∧
  (∀ k : Fin n, ubar ⟨k.1, by omega⟩ = u_past k ∧ ybar ⟨k.1, by omega⟩ = ytilde_past k) ∧
  (∀ k : Fin n, ubar ⟨L + k.1, by omega⟩ = 0 ∧ ybar ⟨L + k.1, by omega⟩ = 0) ∧
  (∀ k : Fin L, ubar ⟨n + k.1, by omega⟩ ∈ U) ∧
  (∀ k : Fin (L + n), ‖σ k‖ ≤ εbar * (1 + vecL1 α))

def robCost {N n m p : ℕ} (L : ℕ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (lam_α lam_σ εbar : ℝ)
    (α : Fin (N - (L + n) + 1) → ℝ) (σ : Fin (L + n) → Fin p → ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ) : ℝ :=
  (∑ k : Fin L, stageCost R Q (ubar ⟨n + k.1, by omega⟩) (ybar ⟨n + k.1, by omega⟩)) +
    lam_α * εbar * vecL2Sq α + lam_σ * vecL2Sq (Function.uncurry σ)

def IsRobMPCFeasible {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (ytilde_d : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (εbar : ℝ)
    (u_past : Fin n → Fin m → ℝ) (ytilde_past : Fin n → Fin p → ℝ) : Prop :=
  ∃ α σ ubar ybar, RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α σ ubar ybar

noncomputable def robOptVal {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (ytilde_d : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (lam_α lam_σ εbar : ℝ)
    (u_past : Fin n → Fin m → ℝ) (ytilde_past : Fin n → Fin p → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ α σ ubar ybar,
    RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α σ ubar ybar ∧
    c = robCost L R Q lam_α lam_σ εbar α σ ubar ybar}

def IsRobMPCOpt {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (ytilde_d : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (lam_α lam_σ εbar : ℝ)
    (u_past : Fin n → Fin m → ℝ) (ytilde_past : Fin n → Fin p → ℝ)
    (α : Fin (N - (L + n) + 1) → ℝ) (σ : Fin (L + n) → Fin p → ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ) : Prop :=
  RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α σ ubar ybar ∧
  ∀ α' σ' ubar' ybar', RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α' σ' ubar' ybar' →
    robCost L R Q lam_α lam_σ εbar α σ ubar ybar ≤ robCost L R Q lam_α lam_σ εbar α' σ' ubar' ybar'

noncomputable def lyapV {N n m p : ℕ} (L : ℕ)
    (ud : Fin N → Fin m → ℝ) (ytilde_d : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (lam_α lam_σ εbar γ : ℝ)
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ)
    (ytilde_past : Fin n → Fin p → ℝ) : ℝ :=
  robOptVal L ud ytilde_d U R Q lam_α lam_σ εbar u_past ytilde_past +
    γ * quadForm P (xiVec u_past y_past)

def IsRobNStepClosedLoop {N n m p L : ℕ} (hL : n ≤ L) (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (ytilde_d : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (lam_α lam_σ εbar : ℝ)
    (ε : ℕ → Fin p → ℝ)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ) : Prop :=
  (∀ t : ℕ, x (t + 1) = G.A *ᵥ x t + G.B *ᵥ u t) ∧
  (∀ t : ℕ, y t = G.C *ᵥ x t + G.D *ᵥ u t) ∧
  (∀ k : ℕ,
    let t := k * n
    let ytilde : ℕ → Fin p → ℝ := fun j => y j + ε j
    IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u t) (pastWindow n ytilde t) →
    ∃ (α : Fin (N - (L + n) + 1) → ℝ) (σ : Fin (L + n) → Fin p → ℝ)
      (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ),
      IsRobMPCOpt L ud ytilde_d U R Q lam_α lam_σ εbar (pastWindow n u t) (pastWindow n ytilde t) α σ ubar ybar ∧
      ∀ j : Fin n, u (t + n + j.1) = ubar ⟨n + j.1, by omega⟩)

-- ============================================================================
-- Part 2: Formalized Claims (All 6 Numbered Results of 1906.04679v3)
-- ============================================================================

-- Claim 1: Theorem 1 (Willems' Fundamental Lemma)
def claim_1 : Prop :=
  ∀ {n m p N L : ℕ} (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (ubar : Fin L → Fin m → ℝ) (ybar : Fin L → Fin p → ℝ),
    IsMinimal G →
    IsTrajectory G ud yd →
    IsPersistentlyExciting (L + n) ud →
    (IsTrajectory G ubar ybar ↔
      ∃ α : Fin (N - L + 1) → ℝ,
        hankelMat L ud *ᵥ α = Function.uncurry ubar ∧
        hankelMat L yd *ᵥ α = Function.uncurry ybar)

-- Claim 2: Theorem 2 (Nominal Data-Driven MPC with Terminal Equality Constraints)
def claim_2 : Prop :=
  ∀ {n m p N L : ℕ} (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Y : Set (Fin p → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (cu : ℝ),
    ∀ (hn : 0 < n),
    IsMinimal G →
    IsTrajectory G ud yd →
    IsClosed U → IsClosed Y →
    (0 : Fin m → ℝ) ∈ interior U → (0 : Fin p → ℝ) ∈ interior Y →
    R.PosDef → Q.PosDef →
    0 < cu →
    -- Assumption 1: Quadratic upper bound on optimal value function
    (∀ (u0 : Fin n → Fin m → ℝ) (y0 : Fin n → Fin p → ℝ) (x0 : Fin (n + 1) → Fin n → ℝ),
      IsStateTrajectory G u0 y0 x0 →
      IsNomMPCFeasible L ud yd U Y u0 y0 →
      nomOptVal L ud yd U Y R Q u0 y0 ≤ cu * vecL2Sq (x0 ⟨n, by omega⟩)) →
    -- Assumption 2: Persistence of excitation of order L + 2n
    IsPersistentlyExciting (L + 2 * n) ud →
    -- Assumption 3: L >= n
    ∀ (hL : n ≤ L),
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ),
        IsNomClosedLoop (by omega : 0 < L) G ud yd U Y R Q u y x →
        IsNomMPCFeasible L ud yd U Y (pastWindow n u 0) (pastWindow n y 0) →
        -- (i) Recursive feasibility
        (∀ t : ℕ, IsNomMPCFeasible L ud yd U Y (pastWindow n u t) (pastWindow n y t)) ∧
        -- (ii) Constraint satisfaction for t >= 0 (shifted by +n)
        (∀ t : ℕ, u (t + n) ∈ U ∧ y (t + n) ∈ Y) ∧
        -- (iii) Exponential stability of x^s = 0
        (∀ t : ℕ, vecL2 (x (t + n)) ≤ C * ρ ^ t * vecL2 (x n))

-- Claim 3: Lemma 1 (Local Upper Bound on Robust MPC Lyapunov Function)
def claim_3 : Prop :=
  ∀ {n m p N L : ℕ} (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ) (εd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (lam_α lam_σ εbar γ : ℝ),
    ∀ (hn : 0 < n),
    IsMinimal G →
    IsTrajectory G ud yd →
    IsPersistentlyExciting (L + 2 * n) ud →
    2 * n ≤ L →
    (0 : Fin m → ℝ) ∈ interior U →
    R.PosDef → Q.PosDef → P.PosDef →
    0 < lam_α → 0 < lam_σ → 0 < εbar → 0 < γ →
    (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
    let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
    ∃ c3 δ : ℝ, 0 < c3 ∧ 0 < δ ∧
      ∀ (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) (ε_past : Fin n → Fin p → ℝ),
        IsTrajectory G u_past y_past →
        (∀ k : Fin n, ‖ε_past k‖ ≤ εbar) →
        vecL2 (xiVec u_past y_past) ≤ δ →
        let ytilde_past : Fin n → Fin p → ℝ := fun k => y_past k + ε_past k
        IsRobMPCFeasible L ud ytilde_d U εbar u_past ytilde_past ∧
        γ * matMinEig P * vecL2Sq (xiVec u_past y_past) ≤
          lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ u_past y_past ytilde_past ∧
        lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ u_past y_past ytilde_past ≤
          c3 * vecL2Sq (xiVec u_past y_past) + 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ

-- Claim 4: Lemma 2 (Prediction Error Bounds)
def claim_4 : Prop :=
  ∀ {n m p N L : ℕ} (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ) (εd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (εbar : ℝ)
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) (ε_past : Fin n → Fin p → ℝ)
    (α : Fin (N - (L + n) + 1) → ℝ) (σ : Fin (L + n) → Fin p → ℝ)
    (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ)
    (yhat : Fin (L + n) → Fin p → ℝ)
    (Φdag : Matrix (Fin n) (Fin n × Fin p) ℝ)
    (ρ2 ρinf : ℕ → ℝ),
    0 < n →
    L + n ≤ N →
    IsMinimal G →
    IsTrajectory G ud yd →
    0 ≤ εbar →
    (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
    (∀ k : Fin n, ‖ε_past k‖ ≤ εbar) →
    Φdag * obsMat G = 1 →
    (∀ j : ℕ, matOpNorm2Sq (G.C * G.A ^ j * Φdag) ≤ ρ2 j) →
    (∀ j : ℕ, matOpNormInf (G.C * G.A ^ j * Φdag) ≤ ρinf j) →
    RobMPCFeas L ud (fun k => yd k + εd k) U εbar u_past (fun k => y_past k + ε_past k) α σ ubar ybar →
    IsTrajectory G ubar yhat →
    (∀ k : Fin n, yhat ⟨k.1, by omega⟩ = y_past k) →
    let c5 : ℝ := (p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)
    ∀ k : Fin L,
      vecL2Sq (yhat ⟨n + k.1, by omega⟩ - ybar ⟨n + k.1, by omega⟩) ≤
        8 * c5 * εbar ^ 2 * vecL2Sq α + 2 * vecL2Sq (σ ⟨n + k.1, by omega⟩) +
        ρ2 (n + k.1) *
          (16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq α + (p : ℝ)) +
            4 * ∑ j : Fin n, vecL2Sq (σ ⟨j.1, by omega⟩)) ∧
      ‖yhat ⟨n + k.1, by omega⟩ - ybar ⟨n + k.1, by omega⟩‖ ≤
        εbar * vecL1 α + ‖σ ⟨n + k.1, by omega⟩‖ +
        ρinf (n + k.1) *
          (εbar * (vecL1 α + 1) + ‖fun j : Fin n => σ ⟨j.1, by omega⟩‖)

-- Claim 5: Proposition 1 (Robust n-Step Recursive Feasibility on Sublevel Set)
def claim_5 : Prop :=
  ∀ {n m p N L : ℕ} (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (lam_α lam_σ γ VROA : ℝ),
    ∀ (hn : 0 < n),
    IsMinimal G →
    IsTrajectory G ud yd →
    IsPersistentlyExciting (L + 2 * n) ud →
    ∀ (h2n : 2 * n ≤ L),
    IsClosed U →
    (0 : Fin m → ℝ) ∈ interior U →
    R.PosDef → Q.PosDef → P.PosDef →
    0 < lam_α → 0 < lam_σ → 0 < γ → 0 < VROA →
    ∃ εbar0 : ℝ, 0 < εbar0 ∧
      ∀ (εbar : ℝ) (εd : Fin N → Fin p → ℝ) (ε : ℕ → Fin p → ℝ)
        (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ),
        0 < εbar → εbar ≤ εbar0 →
        (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
        (∀ j : ℕ, ‖ε j‖ ≤ εbar) →
        (∀ j : ℕ, x (j + 1) = G.A *ᵥ x j + G.B *ᵥ u j) →
        (∀ j : ℕ, y j = G.C *ᵥ x j + G.D *ᵥ u j) →
        let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
        let ytilde : ℕ → Fin p → ℝ := fun j => y j + ε j
        (∃ (α : Fin (N - (L + n) + 1) → ℝ) (σ : Fin (L + n) → Fin p → ℝ)
          (ubar : Fin (L + n) → Fin m → ℝ) (ybar : Fin (L + n) → Fin p → ℝ),
          IsRobMPCOpt L ud ytilde_d U R Q lam_α lam_σ εbar (pastWindow n u t) (pastWindow n ytilde t) α σ ubar ybar ∧
          (∀ j : Fin n, u (t + n + j.1) = ubar ⟨n + j.1, by omega⟩)) →
        lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n ytilde t) ≤ VROA →
        IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u (t + n)) (pastWindow n ytilde (t + n))

-- Claim 6: Theorem 3 (Practical Exponential Stability of n-Step Robust Data-Driven MPC)
def claim_6 : Prop :=
  ∀ {n m p N L : ℕ} (G : LTISystem n m p)
    (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (c1 c2 : ℝ),
    ∀ (hn : 0 < n) (h2n : 2 * n ≤ L),
    L + 2 * n ≤ N →
    IsMinimal G →
    IsClosed U →
    (0 : Fin m → ℝ) ∈ interior U →
    R.PosDef → Q.PosDef →
    IsIOSSMatrix P c1 c2 →
    ∃ γ : ℝ, 0 < γ ∧
      ∀ VROA : ℝ, 0 < VROA →
        ∃ (lam_α_lo lam_α_hi lam_σ_lo lam_σ_hi : ℝ),
          0 < lam_α_lo ∧ lam_α_lo ≤ lam_α_hi ∧ 0 < lam_σ_lo ∧ lam_σ_lo ≤ lam_σ_hi ∧
          ∀ (lam_α lam_σ : ℝ), lam_α_lo ≤ lam_α → lam_α ≤ lam_α_hi → lam_σ_lo ≤ lam_σ → lam_σ ≤ lam_σ_hi →
            ∃ (εbar0 cpe_bar ρ : ℝ) (β : ℝ → ℝ),
              0 < εbar0 ∧ 0 < cpe_bar ∧ 0 < ρ ∧ ρ < 1 ∧
              ContinuousOn β (Set.Icc 0 εbar0) ∧
              StrictMonoOn β (Set.Icc 0 εbar0) ∧
              β 0 = 0 ∧
              (∀ e ∈ Set.Icc 0 εbar0, β e ∈ Set.Icc 0 VROA) ∧
              ∀ (εbar : ℝ) (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
                (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ)
                (ε : ℕ → Fin p → ℝ)
                (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ),
                0 < εbar → εbar ≤ εbar0 →
                IsStateTrajectory G ud yd xd →
                IsPersistentlyExciting (L + 2 * n) ud →
                cPE L ud xd * εbar ≤ cpe_bar →
                (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
                (∀ j : ℕ, ‖ε j‖ ≤ εbar) →
                let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
                let ytilde : ℕ → Fin p → ℝ := fun j => y j + ε j
                IsRobNStepClosedLoop (by omega : n ≤ L) G ud ytilde_d U R Q lam_α lam_σ εbar ε u y x →
                IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u 0) (pastWindow n ytilde 0) →
                lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u 0) (pastWindow n y 0) (pastWindow n ytilde 0) ≤ VROA →
                ∀ k : ℕ,
                  let t := k * n
                  IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u t) (pastWindow n ytilde t) ∧
                  lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n ytilde t) ≤ VROA ∧
                  max (lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n ytilde t) - β εbar) 0 ≤
                    ρ ^ k * max (lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u 0) (pastWindow n y 0) (pastWindow n ytilde 0) - β εbar) 0

-- ============================================================================
-- Part 3: Shared Linear Algebra, Norm Inequalities & LTI Helpers
-- ============================================================================

private lemma vecL2Sq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ vecL2Sq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecL2Sq_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    vecL2Sq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [vecL2Sq]

private lemma vecL2Sq_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    vecL2Sq (c • v) = c ^ 2 * vecL2Sq v := by
  simp only [vecL2Sq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma vecL2_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ vecL2 v :=
  Real.sqrt_nonneg _

private lemma vecL2_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (vecL2 v) ^ 2 = vecL2Sq v :=
  Real.sq_sqrt (vecL2Sq_nonneg v)

private lemma vecL2Sq_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Sq v = dotProduct v v := by
  simp only [vecL2Sq, dotProduct, sq]

private lemma vecL1_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ vecL1 v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma vecL1_le_sqrt_card_mul_vecL2 {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL1 v ≤ Real.sqrt (Fintype.card ι : ℝ) * vecL2 v := by
  have hsq : (vecL1 v) ^ 2 ≤ (Fintype.card ι : ℝ) * vecL2Sq v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) (fun i => |v i|)
    simpa [vecL1, vecL2Sq, sq_abs] using hcs
  have h1 : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * vecL2 v :=
    mul_nonneg (Real.sqrt_nonneg _) (vecL2_nonneg v)
  rw [← Real.sqrt_sq (vecL1_nonneg v)]
  calc Real.sqrt ((vecL1 v) ^ 2)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * vecL2Sq v) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card ι : ℝ) * vecL2 v := Real.sqrt_mul (Nat.cast_nonneg _) _

private lemma vecL2Sq_le_card_mul_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecL2Sq v ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  calc vecL2Sq v = ∑ i : ι, (v i) ^ 2 := rfl
    _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |v i| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
      nlinarith [sq_abs (v i), abs_nonneg (v i), norm_nonneg v]
    _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by simp

private lemma norm_le_vecL2 {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ vecL2 v := by
  rw [pi_norm_le_iff_of_nonneg (vecL2_nonneg v)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private lemma vecL2Sq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    vecL2Sq (a + b) ≤ 2 * vecL2Sq a + 2 * vecL2Sq b := by
  simp only [vecL2Sq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (a i - b i)]

private lemma vecL2Sq_sub_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    vecL2Sq (a - b) ≤ 2 * vecL2Sq a + 2 * vecL2Sq b := by
  simp only [vecL2Sq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (a i + b i)]

private lemma vecL2Sq_three_8_3 {ι : Type*} [Fintype ι] (a b c : ι → ℝ) :
    vecL2Sq (a + b + c) ≤ (8 / 3 : ℝ) * vecL2Sq a + 8 * vecL2Sq b + 2 * vecL2Sq c := by
  simp only [vecL2Sq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (a i - 3 * b i), sq_nonneg (2 * a i - (3 / 2 : ℝ) * c i),
    sq_nonneg (2 * b i - (1 / 2 : ℝ) * c i)]

private lemma vecL2Sq_three_6_6 {ι : Type*} [Fintype ι] (a b c : ι → ℝ) :
    vecL2Sq (a + b + c) ≤ 6 * vecL2Sq a + 6 * vecL2Sq b + (3 / 2 : ℝ) * vecL2Sq c := by
  simp only [vecL2Sq, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (a i - b i), sq_nonneg (2 * a i - (1 / 2 : ℝ) * c i),
    sq_nonneg (2 * b i - (1 / 2 : ℝ) * c i)]

private lemma vecL2Sq_neg {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    vecL2Sq (-a) = vecL2Sq a := by
  simp [vecL2Sq]

private lemma vecL2Sq_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℝ) (b : β → ℝ) :
    vecL2Sq (Sum.elim a b) = vecL2Sq a + vecL2Sq b := by
  simp [vecL2Sq, Fintype.sum_sum_type]

private lemma vecL2Sq_uncurry {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    vecL2Sq (Function.uncurry f) = ∑ i : α, vecL2Sq (f i) := by
  simp [vecL2Sq, Fintype.sum_prod_type]

private lemma vecL2Sq_continuous {ι : Type*} [Fintype ι] :
    Continuous (fun v : ι → ℝ => vecL2Sq v) := by
  unfold vecL2Sq
  fun_prop

private lemma quadForm_continuous {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ => quadForm P v) := by
  unfold quadForm dotProduct Matrix.mulVec
  fun_prop

private lemma isCompact_unitSphere {ι : Type*} [Fintype ι] :
    IsCompact {v : ι → ℝ | vecL2Sq v = 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_eq vecL2Sq_continuous continuous_const) ?_
  intro v hv i _
  have hi : (v i) ^ 2 ≤ 1 := by
    calc (v i) ^ 2 ≤ vecL2Sq v := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      _ = 1 := hv
  constructor <;> nlinarith

private lemma unitSphere_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ({v : ι → ℝ | vecL2Sq v = 1}).Nonempty := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i0 1, ?_⟩
  simp [vecL2Sq, Pi.single_apply]

private lemma quadForm_smul {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (c : ℝ) (v : ι → ℝ) :
    quadForm P (c • v) = c ^ 2 * quadForm P v := by
  simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private lemma sum_fin_eq_sum_range_dite {n : ℕ} (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = ∑ k ∈ Finset.range n, if hk : k < n then f ⟨k, hk⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) n]
  refine Finset.sum_congr rfl fun k _ => by rw [dif_pos k.2]

private lemma finset_le_sum_nonneg {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (i : ι) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

private lemma posDef_transpose_eq {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : Pᵀ = P := by
  have h := hP.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma posDef_pos_vec {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {v : ι → ℝ} (hv : v ≠ 0) : 0 < quadForm P v := by
  simpa [quadForm] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hv

private lemma posDef_of_symm_pos {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hsym : Pᵀ = P) (hpos : ∀ v : ι → ℝ, v ≠ 0 → 0 < quadForm P v) : P.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsym,
     fun x hx => by simpa [quadForm] using hpos x hx⟩

private lemma posDef_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) : IsUnit P.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v1 v2 h12
  have h0 : P *ᵥ (v1 - v2) = 0 := by rw [Matrix.mulVec_sub, h12, sub_self]
  by_contra hne
  have hsub : v1 - v2 ≠ 0 := sub_ne_zero.mpr hne
  have hpos := posDef_pos_vec hP hsub
  have hq0 : quadForm P (v1 - v2) = 0 := by unfold quadForm; rw [h0, dotProduct_zero]
  linarith

private lemma dotProduct_mulVec_left {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    dotProduct (A *ᵥ u) v = dotProduct u (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma dotProduct_mulVec_transpose_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u v : κ → ℝ) :
    dotProduct u ((Aᵀ * A) *ᵥ v) = dotProduct (A *ᵥ u) (A *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left]

private lemma dotProduct_symm_mulVec {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hPT : Pᵀ = P) (a b : ι → ℝ) :
    dotProduct b (P *ᵥ a) = dotProduct a (P *ᵥ b) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPT, dotProduct_comm]

private lemma matMinEig_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : 0 < matMinEig P := by
  unfold matMinEig
  split_ifs with hne
  · haveI : Nonempty ι := hne
    have hcomp := isCompact_unitSphere (ι := ι)
    have hneS := unitSphere_nonempty (ι := ι)
    obtain ⟨v0, hv0, hmin⟩ := hcomp.exists_isMinOn hneS (quadForm_continuous P).continuousOn
    have hleast : IsLeast {t : ℝ | ∃ v : ι → ℝ, vecL2Sq v = 1 ∧ t = quadForm P v} (quadForm P v0) := by
      refine ⟨⟨v0, hv0, rfl⟩, ?_⟩
      rintro t ⟨v, hv, rfl⟩
      exact hmin hv
    rw [hleast.csInf_eq]
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have : vecL2Sq v0 = 0 := by simp [h0, vecL2Sq]
      linarith [show vecL2Sq v0 = 1 from hv0]
    exact posDef_pos_vec hP hv0_ne
  · norm_num

private lemma matMinEig_le_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    matMinEig P * vecL2Sq v ≤ quadForm P v := by
  by_cases hne : Nonempty ι
  · haveI : Nonempty ι := hne
    by_cases hv : v = 0
    · subst hv; simp [vecL2Sq, quadForm]
    · have hv_pos : 0 < vecL2Sq v := lt_of_le_of_ne (vecL2Sq_nonneg v) (fun h => hv (vecL2Sq_eq_zero.mp h.symm))
      have hnorm_pos : 0 < vecL2 v := Real.sqrt_pos.mpr hv_pos
      let u : ι → ℝ := (vecL2 v)⁻¹ • v
      have hu : vecL2Sq u = 1 := by
        rw [vecL2Sq_smul, inv_pow, vecL2_sq, inv_mul_cancel₀ hv_pos.ne']
      have hcomp := isCompact_unitSphere (ι := ι)
      have hneS := unitSphere_nonempty (ι := ι)
      obtain ⟨v0, hv0, hmin⟩ := hcomp.exists_isMinOn hneS (quadForm_continuous P).continuousOn
      have hleast : IsLeast {t : ℝ | ∃ w : ι → ℝ, vecL2Sq w = 1 ∧ t = quadForm P w} (quadForm P v0) :=
        ⟨⟨v0, hv0, rfl⟩, fun _ ⟨w, hw, ht⟩ => ht ▸ hmin hw⟩
      have hmin_eq : matMinEig P = quadForm P v0 := by
        simp [matMinEig, hne, hleast.csInf_eq]
      have hle : quadForm P v0 ≤ quadForm P u := hmin hu
      rw [quadForm_smul, inv_pow, vecL2_sq] at hle
      rw [hmin_eq]
      have hmul := mul_le_mul_of_nonneg_left hle hv_pos.le
      have hcancel : vecL2Sq v * ((vecL2Sq v)⁻¹ * quadForm P v) = quadForm P v := by
        field_simp [hv_pos.ne']
      linarith
  · haveI : IsEmpty ι := not_nonempty_iff.mp hne
    simp [vecL2Sq, quadForm]

private lemma quadForm_le_matMaxEig {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (v : ι → ℝ) :
    quadForm P v ≤ matMaxEig P * vecL2Sq v := by
  by_cases hne : Nonempty ι
  · haveI : Nonempty ι := hne
    by_cases hv : v = 0
    · subst hv; simp [vecL2Sq, quadForm]
    · have hv_pos : 0 < vecL2Sq v := lt_of_le_of_ne (vecL2Sq_nonneg v) (fun h => hv (vecL2Sq_eq_zero.mp h.symm))
      let u : ι → ℝ := (vecL2 v)⁻¹ • v
      have hu : vecL2Sq u = 1 := by
        rw [vecL2Sq_smul, inv_pow, vecL2_sq, inv_mul_cancel₀ hv_pos.ne']
      have hcomp := isCompact_unitSphere (ι := ι)
      have hneS := unitSphere_nonempty (ι := ι)
      obtain ⟨v0, hv0, hmax⟩ := hcomp.exists_isMaxOn hneS (quadForm_continuous P).continuousOn
      have hgreat : IsGreatest {t : ℝ | ∃ w : ι → ℝ, vecL2Sq w = 1 ∧ t = quadForm P w} (quadForm P v0) :=
        ⟨⟨v0, hv0, rfl⟩, fun _ ⟨w, hw, ht⟩ => ht ▸ hmax hw⟩
      have hmax_eq : matMaxEig P = quadForm P v0 := by
        simp [matMaxEig, hne, hgreat.csSup_eq]
      have hle : quadForm P u ≤ quadForm P v0 := hmax hu
      rw [quadForm_smul, inv_pow, vecL2_sq] at hle
      rw [hmax_eq]
      have hmul := mul_le_mul_of_nonneg_left hle hv_pos.le
      have hcancel : vecL2Sq v * ((vecL2Sq v)⁻¹ * quadForm P v) = quadForm P v := by
        field_simp [hv_pos.ne']
      linarith
  · haveI : IsEmpty ι := not_nonempty_iff.mp hne
    simp [vecL2Sq, quadForm]

private lemma matMaxEig_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : 0 < matMaxEig P := by
  by_cases hne : Nonempty ι
  · haveI : Nonempty ι := hne
    obtain ⟨v, hv⟩ := unitSphere_nonempty (ι := ι)
    have h1 := matMinEig_pos hP
    have h2 := matMinEig_le_quadForm P v
    have h3 := quadForm_le_matMaxEig P v
    rw [hv, mul_one] at h2 h3
    linarith
  · simp [matMaxEig, hne]

private lemma quadForm_nonneg_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (v : ι → ℝ) :
    0 ≤ quadForm P v :=
  le_trans (mul_nonneg (matMinEig_pos hP).le (vecL2Sq_nonneg v)) (matMinEig_le_quadForm P v)

private lemma matOpNorm2Sq_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) : 0 ≤ matOpNorm2Sq M := by
  unfold matOpNorm2Sq
  split_ifs with hne
  · haveI : Nonempty β := hne
    have hcomp := isCompact_unitSphere (ι := β)
    have hneS := unitSphere_nonempty (ι := β)
    have hcont : Continuous (fun v : β → ℝ => vecL2Sq (M *ᵥ v)) := by
      unfold vecL2Sq Matrix.mulVec dotProduct
      fun_prop
    obtain ⟨v0, hv0, hmax⟩ := hcomp.exists_isMaxOn hneS hcont.continuousOn
    have hgreat : IsGreatest {t : ℝ | ∃ w : β → ℝ, vecL2Sq w = 1 ∧ t = vecL2Sq (M *ᵥ w)}
        (vecL2Sq (M *ᵥ v0)) :=
      ⟨⟨v0, hv0, rfl⟩, fun _ ⟨w, hw, ht⟩ => ht ▸ hmax hw⟩
    rw [hgreat.csSup_eq]
    exact vecL2Sq_nonneg _
  · exact le_rfl

private lemma vecL2Sq_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    vecL2Sq (M *ᵥ v) ≤ matOpNorm2Sq M * vecL2Sq v := by
  by_cases hne : Nonempty β
  · haveI : Nonempty β := hne
    by_cases hv : v = 0
    · subst hv; simp [vecL2Sq]
    · have hv_pos : 0 < vecL2Sq v := lt_of_le_of_ne (vecL2Sq_nonneg v) (fun h => hv (vecL2Sq_eq_zero.mp h.symm))
      let u : β → ℝ := (vecL2 v)⁻¹ • v
      have hu : vecL2Sq u = 1 := by
        rw [vecL2Sq_smul, inv_pow, vecL2_sq, inv_mul_cancel₀ hv_pos.ne']
      have hcomp := isCompact_unitSphere (ι := β)
      have hneS := unitSphere_nonempty (ι := β)
      have hcont : Continuous (fun w : β → ℝ => vecL2Sq (M *ᵥ w)) := by
        unfold vecL2Sq Matrix.mulVec dotProduct
        fun_prop
      obtain ⟨v0, hv0, hmax⟩ := hcomp.exists_isMaxOn hneS hcont.continuousOn
      have hgreat : IsGreatest {t : ℝ | ∃ w : β → ℝ, vecL2Sq w = 1 ∧ t = vecL2Sq (M *ᵥ w)}
          (vecL2Sq (M *ᵥ v0)) :=
        ⟨⟨v0, hv0, rfl⟩, fun _ ⟨w, hw, ht⟩ => ht ▸ hmax hw⟩
      have hnorm_eq : matOpNorm2Sq M = vecL2Sq (M *ᵥ v0) := by
        simp [matOpNorm2Sq, hne, hgreat.csSup_eq]
      have hle : vecL2Sq (M *ᵥ u) ≤ vecL2Sq (M *ᵥ v0) := hmax hu
      rw [Matrix.mulVec_smul, vecL2Sq_smul, inv_pow, vecL2_sq] at hle
      rw [hnorm_eq]
      have hmul := mul_le_mul_of_nonneg_left hle hv_pos.le
      have hcancel : vecL2Sq v * ((vecL2Sq v)⁻¹ * vecL2Sq (M *ᵥ v)) = vecL2Sq (M *ᵥ v) := by
        field_simp [hv_pos.ne']
      linarith
  · haveI : IsEmpty β := not_nonempty_iff.mp hne
    have hmv : M *ᵥ v = 0 := by ext i; simp [Matrix.mulVec, dotProduct]
    simp [hmv, vecL2Sq]

private lemma matOpNormInf_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : 0 ≤ matOpNormInf M := by
  unfold matOpNormInf
  split_ifs with h
  · obtain ⟨i0⟩ := h
    exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.le_sup' (f := fun r : α => ∑ j : β, |M r j|) (Finset.mem_univ i0))
  · exact le_rfl

private lemma norm_mulVec_le_matOpNormInf {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) :
    ‖M *ᵥ v‖ ≤ matOpNormInf M * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matOpNormInf_nonneg M) (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs]
  have h1 : |(M *ᵥ v) i| ≤ (∑ j : β, |M i j|) * ‖v‖ := by
    calc |(M *ᵥ v) i| = |∑ j : β, M i j * v j| := rfl
      _ ≤ ∑ j : β, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : β, |M i j| * |v j| := by simp [abs_mul]
      _ ≤ ∑ j : β, |M i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
      _ = (∑ j : β, |M i j|) * ‖v‖ := by rw [← Finset.sum_mul]
  have h2 : ∑ j : β, |M i j| ≤ matOpNormInf M := by
    unfold matOpNormInf
    rw [dif_pos ⟨i⟩]
    exact Finset.le_sup' (f := fun r : α => ∑ j : β, |M r j|) (Finset.mem_univ i)
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))

-- Matrix rank, full row/column rank, and Moore-Penrose right/left inverses
private lemma rank_eq_card_rows_iff_transpose_inj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℝ) :
    M.rank = Fintype.card α ↔ ∀ w : α → ℝ, Mᵀ *ᵥ w = 0 → w = 0 := by
  constructor
  · intro hrank w hw
    have htop : LinearMap.range M.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, Module.finrank_pi] using hrank)
    have hsurj : Function.Surjective M.mulVecLin := LinearMap.range_eq_top.mp htop
    obtain ⟨v, hv⟩ := hsurj w
    have hdot : vecL2Sq w = 0 := by
      rw [vecL2Sq_eq_dot]
      conv_lhs => arg 2; rw [← hv]
      change dotProduct w (M *ᵥ v) = 0
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw, zero_dotProduct]
    exact vecL2Sq_eq_zero.mp hdot
  · intro hinj
    have hMMt_inj : Function.Injective (M * Mᵀ).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hdot : vecL2Sq (Mᵀ *ᵥ w) = 0 := by
        have h1 : dotProduct w ((M * Mᵀ) *ᵥ w) = vecL2Sq (Mᵀ *ᵥ w) := by
          rw [vecL2Sq_eq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [← h1, show (M * Mᵀ) *ᵥ w = 0 from hw, dotProduct_zero]
      exact hinj w (vecL2Sq_eq_zero.mp hdot)
    have hMMt_surj : Function.Surjective (M * Mᵀ).mulVecLin :=
      LinearMap.injective_iff_surjective.mp hMMt_inj
    have hsurj : Function.Surjective M.mulVecLin := by
      intro w
      obtain ⟨y, hy⟩ := hMMt_surj w
      refine ⟨Mᵀ *ᵥ y, ?_⟩
      change M *ᵥ (Mᵀ *ᵥ y) = w
      rw [Matrix.mulVec_mulVec]
      exact hy
    have htop : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [Matrix.rank, htop, finrank_top, Module.finrank_pi]

private lemma mul_rightPseudoInv_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α β ℝ}
    (hrank : M.rank = Fintype.card α) :
    M * rightPseudoInv M = 1 := by
  have hinj : ∀ w : α → ℝ, Mᵀ *ᵥ w = 0 → w = 0 :=
    (rank_eq_card_rows_iff_transpose_inj M).mp hrank
  have hMMt_inj : Function.Injective (M * Mᵀ).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hdot : vecL2Sq (Mᵀ *ᵥ w) = 0 := by
      have h1 : dotProduct w ((M * Mᵀ) *ᵥ w) = vecL2Sq (Mᵀ *ᵥ w) := by
        rw [vecL2Sq_eq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [← h1, show (M * Mᵀ) *ᵥ w = 0 from hw, dotProduct_zero]
    exact hinj w (vecL2Sq_eq_zero.mp hdot)
  have hdet : IsUnit (M * Mᵀ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hMMt_inj
  unfold rightPseudoInv
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

private lemma leftPseudoInv_mul_eq_one {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {M : Matrix α β ℝ}
    (hrank : M.rank = Fintype.card β) :
    leftPseudoInv M * M = 1 := by
  have hker_fin : Module.finrank ℝ (LinearMap.ker M.mulVecLin) = 0 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_pi] at hrn
    change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card β at hrn
    omega
  have hker : LinearMap.ker M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker_fin
  have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have hMtM_inj : Function.Injective (Mᵀ * M).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hdot : vecL2Sq (M *ᵥ w) = 0 := by
      have h1 : dotProduct w ((Mᵀ * M) *ᵥ w) = vecL2Sq (M *ᵥ w) := by
        rw [vecL2Sq_eq_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
      rw [← h1, show (Mᵀ * M) *ᵥ w = 0 from hw, dotProduct_zero]
    exact hinj (by simpa using vecL2Sq_eq_zero.mp hdot)
  have hdet : IsUnit (Mᵀ * M).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hMtM_inj
  unfold leftPseudoInv
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

private lemma hankelMat_apply_lt {N d L : ℕ} (u : Fin N → Fin d → ℝ)
    (k : Fin L) (c : Fin d) (j : Fin (N - L + 1)) (h : k.1 + j.1 < N) :
    hankelMat L u (k, c) j = u ⟨k.1 + j.1, h⟩ c := by
  simp [hankelMat, h]

private lemma hankelMat_mulVec_apply {N d L : ℕ} (hLN : L ≤ N)
    (u : Fin N → Fin d → ℝ) (α : Fin (N - L + 1) → ℝ) (k : Fin L) (c : Fin d) :
    (hankelMat L u *ᵥ α) (k, c) =
      ∑ j : Fin (N - L + 1), u ⟨k.1 + j.1, by omega⟩ c * α j := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hankelMat_apply_lt]

private lemma hankelMat_noise_norm_le {N p L : ℕ} (hLN : L ≤ N)
    {εd : Fin N → Fin p → ℝ} {εbar : ℝ} (hε0 : 0 ≤ εbar)
    (hε : ∀ k : Fin N, ‖εd k‖ ≤ εbar)
    (α : Fin (N - L + 1) → ℝ) (k : Fin L) :
    ‖fun c : Fin p => (hankelMat L εd *ᵥ α) (k, c)‖ ≤ εbar * vecL1 α := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε0 (vecL1_nonneg α))]
  intro c
  rw [Real.norm_eq_abs, hankelMat_mulVec_apply hLN]
  calc |∑ j : Fin (N - L + 1), εd ⟨k.1 + j.1, by omega⟩ c * α j|
      ≤ ∑ j : Fin (N - L + 1), |εd ⟨k.1 + j.1, by omega⟩ c * α j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (N - L + 1), |εd ⟨k.1 + j.1, by omega⟩ c| * |α j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin (N - L + 1), εbar * |α j| := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 : |εd ⟨k.1 + j.1, by omega⟩ c| ≤ ‖εd ⟨k.1 + j.1, by omega⟩‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (εd ⟨k.1 + j.1, by omega⟩) c
      exact le_trans h1 (hε _)
    _ = εbar * vecL1 α := by rw [← Finset.mul_sum]; rfl

private lemma hankelMat_noise_l2Sq_block_le {N p L : ℕ} (hLN : L ≤ N)
    {εd : Fin N → Fin p → ℝ} {εbar : ℝ} (hε0 : 0 ≤ εbar)
    (hε : ∀ k : Fin N, ‖εd k‖ ≤ εbar)
    (α : Fin (N - L + 1) → ℝ) (k : Fin L) :
    vecL2Sq (fun c : Fin p => (hankelMat L εd *ᵥ α) (k, c)) ≤
      (p : ℝ) * ((N - L + 1 : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α := by
  have h1 := vecL2Sq_le_card_mul_norm_sq (fun c : Fin p => (hankelMat L εd *ᵥ α) (k, c))
  rw [Fintype.card_fin] at h1
  have h2 := hankelMat_noise_norm_le hLN hε0 hε α k
  have h3 := vecL1_le_sqrt_card_mul_vecL2 α
  rw [Fintype.card_fin] at h3
  have h4 : ‖fun c : Fin p => (hankelMat L εd *ᵥ α) (k, c)‖ ^ 2 ≤
      ((N - L + 1 : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α := by
    have hsq : (εbar * vecL1 α) ^ 2 ≤ ((N - L + 1 : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α := by
      have hcs : (vecL1 α) ^ 2 ≤ ((N - L + 1 : ℕ) : ℝ) * vecL2Sq α := by
        have h := mul_self_le_mul_self (vecL1_nonneg α) h3
        rw [← sq] at h
        have hrhs : (Real.sqrt ((N - L + 1 : ℕ) : ℝ) * vecL2 α) *
            (Real.sqrt ((N - L + 1 : ℕ) : ℝ) * vecL2 α) =
            ((N - L + 1 : ℕ) : ℝ) * vecL2Sq α := by
          calc _ = (Real.sqrt ((N - L + 1 : ℕ) : ℝ)) ^ 2 * (vecL2 α) ^ 2 := by ring
            _ = ((N - L + 1 : ℕ) : ℝ) * vecL2Sq α := by rw [Real.sq_sqrt (Nat.cast_nonneg _), vecL2_sq]
        linarith
      nlinarith [sq_nonneg εbar]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h2 2) hsq
  calc vecL2Sq (fun c : Fin p => (hankelMat L εd *ᵥ α) (k, c))
      ≤ (p : ℝ) * ‖fun c : Fin p => (hankelMat L εd *ᵥ α) (k, c)‖ ^ 2 := h1
    _ ≤ (p : ℝ) * (((N - L + 1 : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α) :=
        mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = (p : ℝ) * ((N - L + 1 : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α := by ring

-- LTI State Evolution & Trajectory Lemmas
private lemma lti_state_formula {n m p L : ℕ} {G : LTISystem n m p}
    {u : Fin L → Fin m → ℝ} {y : Fin L → Fin p → ℝ} {x : Fin (L + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x) :
    ∀ (k : ℕ) (hk : k ≤ L),
      x ⟨k, by omega⟩ =
        G.A ^ k *ᵥ x 0 +
          ∑ r ∈ Finset.range k,
            if hr : r < L then (G.A ^ (k - 1 - r) * G.B) *ᵥ u ⟨r, hr⟩ else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hstep := htraj.1 ⟨k, by omega⟩
    change x ⟨k + 1, by omega⟩ = G.A *ᵥ x ⟨k, by omega⟩ + G.B *ᵥ u ⟨k, by omega⟩ at hstep
    rw [hstep, ih (by omega), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, dif_pos (by omega : k < L)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    rw [Matrix.mulVec_sum, add_assoc]
    congr 1
    refine congrArg (· + G.B *ᵥ u ⟨k, by omega⟩) ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k := Finset.mem_range.mp hr
    rw [dif_pos (by omega : r < L), dif_pos (by omega : r < L)]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have hexp : k - 1 - r + 1 = k - r := by omega
    rw [hexp]

private lemma lti_state_shift_formula {n m p L : ℕ} {G : LTISystem n m p}
    {u : Fin L → Fin m → ℝ} {y : Fin L → Fin p → ℝ} {x : Fin (L + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x) (j s : ℕ) (hjs : j + s ≤ L) :
    x ⟨j + s, by omega⟩ =
      G.A ^ s *ᵥ x ⟨j, by omega⟩ +
        ∑ r ∈ Finset.range s,
          if hr : j + r < L then (G.A ^ (s - 1 - r) * G.B) *ᵥ u ⟨j + r, hr⟩ else 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep := htraj.1 ⟨j + s, by omega⟩
    have hidx : (⟨j + (s + 1), by omega⟩ : Fin (L + 1)) = ⟨j + s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    change x ⟨j + s + 1, by omega⟩ = G.A *ᵥ x ⟨j + s, by omega⟩ + G.B *ᵥ u ⟨j + s, by omega⟩ at hstep
    rw [hstep, ih (by omega), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, dif_pos (by omega : j + s < L)]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    rw [Matrix.mulVec_sum, add_assoc]
    congr 1
    refine congrArg (· + G.B *ᵥ u ⟨j + s, by omega⟩) ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrs : r < s := Finset.mem_range.mp hr
    rw [dif_pos (by omega : j + r < L), dif_pos (by omega : j + r < L)]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have hexp : s - 1 - r + 1 = s - r := by omega
    rw [hexp]

private lemma lti_unique_state_from_init {n m p L : ℕ} {G : LTISystem n m p}
    {u : Fin L → Fin m → ℝ} {y1 y2 : Fin L → Fin p → ℝ}
    {x1 x2 : Fin (L + 1) → Fin n → ℝ}
    (h1 : IsStateTrajectory G u y1 x1) (h2 : IsStateTrajectory G u y2 x2)
    (hx0 : x1 0 = x2 0) :
    x1 = x2 ∧ y1 = y2 := by
  have hx : ∀ k : Fin (L + 1), x1 k = x2 k := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact hx0
    | succ k ih =>
      have s1 := h1.1 ⟨k, by omega⟩
      have s2 := h2.1 ⟨k, by omega⟩
      change x1 ⟨k + 1, hk⟩ = G.A *ᵥ x1 ⟨k, by omega⟩ + G.B *ᵥ u ⟨k, by omega⟩ at s1
      change x2 ⟨k + 1, hk⟩ = G.A *ᵥ x2 ⟨k, by omega⟩ + G.B *ᵥ u ⟨k, by omega⟩ at s2
      rw [s1, s2, ih (by omega)]
  refine ⟨funext hx, funext fun k => ?_⟩
  rw [h1.2 k, h2.2 k, hx k.castSucc]

private lemma lti_zero_input_obs {n m p L : ℕ} {G : LTISystem n m p}
    {u : Fin L → Fin m → ℝ} {y : Fin L → Fin p → ℝ} {x : Fin (L + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x)
    (hu0 : ∀ k : Fin L, u k = 0) :
    ∀ k : Fin L, y k = (G.C * G.A ^ k.1) *ᵥ x 0 := by
  intro k
  have hx := lti_state_formula htraj k.1 (by omega)
  have hsum : (∑ r ∈ Finset.range k.1,
      if hr : r < L then (G.A ^ (k.1 - 1 - r) * G.B) *ᵥ u ⟨r, hr⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrL : r < L := by have := Finset.mem_range.mp hr; omega
    rw [dif_pos hrL, hu0 ⟨r, hrL⟩, Matrix.mulVec_zero]
  rw [hsum, add_zero] at hx
  rw [htraj.2 k, hu0 k, Matrix.mulVec_zero, add_zero]
  change G.C *ᵥ x ⟨k.1, by omega⟩ = _
  rw [hx, Matrix.mulVec_mulVec]

private lemma lti_obs_zero_input_eq {n m p : ℕ} {G : LTISystem n m p}
    {u : Fin n → Fin m → ℝ} {y : Fin n → Fin p → ℝ} {x : Fin (n + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x)
    (hu0 : ∀ k : Fin n, u k = 0) :
    obsMat G *ᵥ x 0 = Function.uncurry y := by
  ext ⟨k, r⟩
  have hy := lti_zero_input_obs htraj hu0 k
  have h1 : (obsMat G *ᵥ x 0) (k, r) = ((G.C * G.A ^ k.1) *ᵥ x 0) r := by
    simp [obsMat, Matrix.mulVec, dotProduct]
  rw [h1, ← hy]; rfl

private lemma lti_state_sub {n m p L : ℕ} {G : LTISystem n m p}
    {u1 u2 : Fin L → Fin m → ℝ} {y1 y2 : Fin L → Fin p → ℝ}
    {x1 x2 : Fin (L + 1) → Fin n → ℝ}
    (h1 : IsStateTrajectory G u1 y1 x1) (h2 : IsStateTrajectory G u2 y2 x2) :
    IsStateTrajectory G (fun k => u1 k - u2 k) (fun k => y1 k - y2 k) (fun k => x1 k - x2 k) := by
  constructor
  · intro k
    simp only [h1.1 k, h2.1 k, Matrix.mulVec_sub]
    abel
  · intro k
    simp only [h1.2 k, h2.2 k, Matrix.mulVec_sub]
    abel

private lemma lti_hankel_isStateTrajectory {n m p N L : ℕ} {G : LTISystem n m p}
    (hLN : L ≤ N)
    {ud : Fin N → Fin m → ℝ} {yd : Fin N → Fin p → ℝ} {xd : Fin (N + 1) → Fin n → ℝ}
    (hd : IsStateTrajectory G ud yd xd) (α : Fin (N - L + 1) → ℝ) :
    IsStateTrajectory G
      (fun k c => (hankelMat L ud *ᵥ α) (k, c))
      (fun k c => (hankelMat L yd *ᵥ α) (k, c))
      (fun k i => ∑ j : Fin (N - L + 1), α j * xd ⟨k.1 + j.1, by omega⟩ i) := by
  constructor
  · intro k
    ext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hstep : ∀ j : Fin (N - L + 1),
        xd ⟨k.1 + 1 + j.1, by omega⟩ i =
          (∑ l : Fin n, G.A i l * xd ⟨k.1 + j.1, by omega⟩ l) +
          (∑ l : Fin m, G.B i l * ud ⟨k.1 + j.1, by omega⟩ l) := by
      intro j
      have h := congrFun (hd.1 ⟨k.1 + j.1, by omega⟩) i
      simpa [Matrix.mulVec, dotProduct, Nat.add_right_comm] using h
    simp_rw [Fin.val_succ, hstep, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun j _ => by simp only [Fin.val_castSucc]; ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun j _ => by
        rw [hankelMat_apply_lt ud k l j (by omega : k.1 + j.1 < N)]; ring
  · intro k
    ext i
    dsimp only
    rw [hankelMat_mulVec_apply hLN]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hstep : ∀ j : Fin (N - L + 1),
        yd ⟨k.1 + j.1, by omega⟩ i =
          (∑ l : Fin n, G.C i l * xd ⟨k.1 + j.1, by omega⟩ l) +
          (∑ l : Fin m, G.D i l * ud ⟨k.1 + j.1, by omega⟩ l) := by
      intro j
      have h := congrFun (hd.2 ⟨k.1 + j.1, by omega⟩) i
      simpa [Matrix.mulVec, dotProduct] using h
    simp_rw [hstep, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [Fin.val_castSucc]; ring
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [hankelMat_apply_lt ud k l j (by omega : k.1 + j.1 < N)]; ring

-- Observability implies unique state reconstruction from any n-step trajectory
private lemma lti_obs_state_unique {n m p : ℕ} {G : LTISystem n m p}
    (hobs : IsObservable G)
    {u : Fin n → Fin m → ℝ} {y : Fin n → Fin p → ℝ}
    {x1 x2 : Fin (n + 1) → Fin n → ℝ}
    (h1 : IsStateTrajectory G u y x1) (h2 : IsStateTrajectory G u y x2) :
    x1 = x2 := by
  have hsub := lti_state_sub h1 h2
  have hu0 : ∀ k : Fin n, (fun j => u j - u j) k = 0 := fun k => sub_self _
  have hy0 : ∀ k : Fin n, (fun j => y j - y j) k = 0 := fun k => sub_self _
  have hobs_eq := lti_obs_zero_input_eq hsub hu0
  have hzero : obsMat G *ᵥ (x1 0 - x2 0) = 0 := by
    rw [hobs_eq]
    ext ⟨k, r⟩; exact congrFun (hy0 k) r
  have hleft := leftPseudoInv_mul_eq_one (hobs.trans (Fintype.card_fin n).symm)
  have hx0_sub : x1 0 - x2 0 = 0 := by
    calc x1 0 - x2 0 = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (x1 0 - x2 0) := by simp
      _ = (leftPseudoInv (obsMat G) * obsMat G) *ᵥ (x1 0 - x2 0) := by rw [hleft]
      _ = leftPseudoInv (obsMat G) *ᵥ (obsMat G *ᵥ (x1 0 - x2 0)) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact (lti_unique_state_from_init h1 h2 (sub_eq_zero.mp hx0_sub)).1

-- Linear reconstruction of initial state x_0 and final state x_n from xi = (u_past, y_past)
private noncomputable def obsInputToeplitz {n m p : ℕ} (G : LTISystem n m p) :
    Matrix (Fin n × Fin p) (Fin n × Fin m) ℝ :=
  fun ⟨k, r⟩ ⟨j, c⟩ =>
    if h : j.1 < k.1 then (G.C * G.A ^ (k.1 - 1 - j.1) * G.B) r c
    else if j = k then G.D r c
    else 0

private lemma lti_obs_output_eq {n m p : ℕ} {G : LTISystem n m p}
    {u : Fin n → Fin m → ℝ} {y : Fin n → Fin p → ℝ} {x : Fin (n + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x) :
    Function.uncurry y = obsMat G *ᵥ x 0 + obsInputToeplitz G *ᵥ Function.uncurry u := by
  ext ⟨k, r⟩
  have hxk := lti_state_formula htraj k.1 (by omega)
  have hyk := congrFun (htraj.2 k) r
  change y k r = (G.C *ᵥ x ⟨k.1, by omega⟩) r + (G.D *ᵥ u k) r at hyk
  rw [hxk, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_sum] at hyk
  simp only [Function.uncurry_apply_pair, Pi.add_apply] at hyk ⊢
  rw [hyk]
  have h1 : (obsMat G *ᵥ x 0) (k, r) = ((G.C * G.A ^ k.1) *ᵥ x 0) r := by
    simp [obsMat, Matrix.mulVec, dotProduct]
  rw [h1, add_assoc]
  congr 1
  simp only [obsInputToeplitz, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Function.uncurry_apply_pair]
  have hsplit : ∑ j : Fin n, ∑ c : Fin m,
      (if h : j.1 < k.1 then (G.C * G.A ^ (k.1 - 1 - j.1) * G.B) r c
        else if j = k then G.D r c else 0) * u j c =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1),
        ((G.C * G.A ^ (k.1 - 1 - j.1) * G.B) *ᵥ u j) r) +
      (G.D *ᵥ u k) r := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun j : Fin n => j.1 < k.1)) ∪
        ({k} ∪ Finset.univ.filter (fun j : Fin n => k.1 < j.1)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy j.1 k.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    conv_lhs => rw [hpart]
    rw [Finset.sum_union, Finset.sum_union]
    · have hgt : ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.1 < j.1),
          ∑ c : Fin m, (if h : j.1 < k.1 then (G.C * G.A ^ (k.1 - 1 - j.1) * G.B) r c
            else if j = k then G.D r c else 0) * u j c = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hlt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
        have hnot1 : ¬ j.1 < k.1 := by omega
        have hnot2 : j ≠ k := fun h => by subst h; omega
        simp [hnot1, hnot2]
      rw [hgt, add_zero, Finset.sum_singleton]
      have hnotk : ¬ k.1 < k.1 := lt_irrefl _
      simp only [dif_neg hnotk, ite_true]
      refine congrArg₂ (· + ·) ?_ (by simp [Matrix.mulVec, dotProduct])
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      simp [hlt, Matrix.mulVec, dotProduct]
    · simp only [Finset.disjoint_singleton_left, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1' := (Finset.mem_filter.mp hj1).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
      rcases hj2 with rfl | h2' <;> omega
  rw [hsplit]
  simp only [Finset.sum_apply]
  congr 1
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2
  refine Finset.sum_nbij (fun j : ℕ => if hj : j < n then (⟨j, hj⟩ : Fin n) else ⟨0, hn_pos⟩) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < k.1 := Finset.mem_range.mp hj
    rw [dif_pos (by omega : j < n)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
  · intro a ha b hb h
    have ha' : a < k.1 := Finset.mem_range.mp ha
    have hb' : b < k.1 := Finset.mem_range.mp hb
    dsimp only at h
    rw [dif_pos (by omega : a < n), dif_pos (by omega : b < n)] at h
    exact congrArg Fin.val h
  · intro j hj
    have hj' : j.1 < k.1 := (Finset.mem_filter.mp hj).2
    refine ⟨j.1, Finset.mem_range.mpr hj', ?_⟩
    dsimp only
    rw [dif_pos j.2]
  · intro j hj
    have hj' : j < k.1 := Finset.mem_range.mp hj
    rw [dif_pos (by omega : j < n), dif_pos (by omega : j < n), Matrix.mulVec_mulVec, ← Matrix.mul_assoc]

private noncomputable def initStateFromXiMat {n m p : ℕ} (G : LTISystem n m p) :
    Matrix (Fin n) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ :=
  Matrix.fromCols (-(leftPseudoInv (obsMat G) * obsInputToeplitz G)) (leftPseudoInv (obsMat G))

private lemma lti_x0_eq_initStateFromXi {n m p : ℕ} {G : LTISystem n m p}
    (hobs : IsObservable G)
    {u : Fin n → Fin m → ℝ} {y : Fin n → Fin p → ℝ} {x : Fin (n + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x) :
    x 0 = initStateFromXiMat G *ᵥ xiVec u y := by
  have hleft := leftPseudoInv_mul_eq_one (hobs.trans (Fintype.card_fin n).symm)
  have hy := lti_obs_output_eq htraj
  have hobs_x0 : obsMat G *ᵥ x 0 = Function.uncurry y - obsInputToeplitz G *ᵥ Function.uncurry u := by
    rw [hy]; abel
  calc x 0 = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x 0 := by simp
    _ = (leftPseudoInv (obsMat G) * obsMat G) *ᵥ x 0 := by rw [hleft]
    _ = leftPseudoInv (obsMat G) *ᵥ (obsMat G *ᵥ x 0) := by rw [← Matrix.mulVec_mulVec]
    _ = leftPseudoInv (obsMat G) *ᵥ (Function.uncurry y - obsInputToeplitz G *ᵥ Function.uncurry u) := by
        rw [hobs_x0]
    _ = (-(leftPseudoInv (obsMat G) * obsInputToeplitz G)) *ᵥ Function.uncurry u +
        leftPseudoInv (obsMat G) *ᵥ Function.uncurry y := by
        rw [Matrix.mulVec_sub, Matrix.neg_mulVec, Matrix.mulVec_mulVec]; abel
    _ = initStateFromXiMat G *ᵥ xiVec u y := by
        unfold initStateFromXiMat xiVec
        ext r
        simp [Matrix.fromCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private noncomputable def endStateFromXiMat {n m p : ℕ} (G : LTISystem n m p) :
    Matrix (Fin n) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ :=
  let ctrbRev : Matrix (Fin n) (Fin n × Fin m) ℝ :=
    fun r ⟨j, c⟩ => (G.A ^ (n - 1 - j.1) * G.B) r c
  G.A ^ n * initStateFromXiMat G + Matrix.fromCols ctrbRev 0

private lemma lti_xn_eq_endStateFromXi {n m p : ℕ} {G : LTISystem n m p}
    (hobs : IsObservable G)
    {u : Fin n → Fin m → ℝ} {y : Fin n → Fin p → ℝ} {x : Fin (n + 1) → Fin n → ℝ}
    (htraj : IsStateTrajectory G u y x) :
    x ⟨n, by omega⟩ = endStateFromXiMat G *ᵥ xiVec u y := by
  have hx := lti_state_formula htraj n le_rfl
  rw [lti_x0_eq_initStateFromXi hobs htraj] at hx
  rw [hx]
  unfold endStateFromXiMat xiVec
  rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have hfc : Matrix.fromCols (fun r (p : Fin n × Fin m) => (G.A ^ (n - 1 - p.1.1) * G.B) r p.2) 0 *ᵥ
      Sum.elim (Function.uncurry u) (Function.uncurry y) =
      (fun r (p : Fin n × Fin m) => (G.A ^ (n - 1 - p.1.1) * G.B) r p.2) *ᵥ Function.uncurry u := by
    ext r; simp [Matrix.fromCols, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hfc]
  congr 1
  ext r
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [sum_fin_eq_sum_range_dite]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp [dif_pos hjn, Matrix.mulVec, dotProduct]

-- Controllability gives a linear deadbeat controller steering any x_0 to 0 in n steps
private noncomputable def ctrbRevMat {n m p : ℕ} (G : LTISystem n m p) :
    Matrix (Fin n) (Fin n × Fin m) ℝ :=
  fun r ⟨j, c⟩ => (G.A ^ (n - 1 - j.1) * G.B) r c

private lemma ctrbRevMat_rank {n m p : ℕ} {G : LTISystem n m p} (hctrb : IsControllable G) :
    (ctrbRevMat G).rank = Fintype.card (Fin n) := by
  rw [rank_eq_card_rows_iff_transpose_inj]
  have h1 := (rank_eq_card_rows_iff_transpose_inj (ctrbMat G)).mp
    (by simpa [IsControllable, Fintype.card_fin] using hctrb)
  intro w hw
  apply h1 w
  ext ⟨k, j⟩
  have hrev := congrFun hw (⟨n - 1 - k.1, by omega⟩, j)
  have heq : n - 1 - (n - 1 - k.1) = k.1 := by omega
  simpa [ctrbMat, ctrbRevMat, Matrix.mulVec, dotProduct, heq] using hrev

private noncomputable def deadbeatMat {n m p : ℕ} (G : LTISystem n m p) :
    Matrix (Fin n × Fin m) (Fin n) ℝ :=
  -(rightPseudoInv (ctrbRevMat G) * G.A ^ n)

private lemma lti_deadbeat_steers_zero {n m p : ℕ} {G : LTISystem n m p}
    (hctrb : IsControllable G) (x0 : Fin n → ℝ) :
    ∃ (u : Fin n → Fin m → ℝ) (y : Fin n → Fin p → ℝ) (x : Fin (n + 1) → Fin n → ℝ),
      IsStateTrajectory G u y x ∧
      x 0 = x0 ∧
      x ⟨n, by omega⟩ = 0 ∧
      Function.uncurry u = deadbeatMat G *ᵥ x0 := by
  let u : Fin n → Fin m → ℝ := fun j c => (deadbeatMat G *ᵥ x0) (j, c)
  let x : Fin (n + 1) → Fin n → ℝ := fun k =>
    G.A ^ k.1 *ᵥ x0 +
      ∑ r ∈ Finset.range k.1,
        if hr : r < n then (G.A ^ (k.1 - 1 - r) * G.B) *ᵥ u ⟨r, hr⟩ else 0
  let y : Fin n → Fin p → ℝ := fun k => G.C *ᵥ x k.castSucc + G.D *ᵥ u k
  have htraj : IsStateTrajectory G u y x := by
    refine ⟨fun k => ?_, fun k => rfl⟩
    dsimp only [x]
    rw [Fin.val_succ, Fin.val_castSucc, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, dif_pos k.2]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mulVec_sum]
    rw [add_assoc]
    congr 1
    refine congrArg (· + G.B *ᵥ u k) ?_
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k.1 := Finset.mem_range.mp hr
    rw [dif_pos (by omega : r < n), dif_pos (by omega : r < n)]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have hexp : k.1 - 1 - r + 1 = k.1 - r := by omega
    rw [hexp]
  have hx0 : x 0 = x0 := by simp [x]
  have hxn : x ⟨n, by omega⟩ = 0 := by
    have hright := mul_rightPseudoInv_eq_one (ctrbRevMat_rank hctrb)
    have hsum : (∑ r ∈ Finset.range n,
        if hr : r < n then (G.A ^ (n - 1 - r) * G.B) *ᵥ u ⟨r, hr⟩ else 0) =
        ctrbRevMat G *ᵥ Function.uncurry u := by
      ext row
      simp only [Finset.sum_apply, ctrbRevMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [sum_fin_eq_sum_range_dite]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j < n := Finset.mem_range.mp hj
      simp [dif_pos hjn, Matrix.mulVec, dotProduct]
    have hu_eq : Function.uncurry u = deadbeatMat G *ᵥ x0 := by ext ⟨j, c⟩; rfl
    change G.A ^ n *ᵥ x0 + (∑ r ∈ Finset.range n,
      if hr : r < n then (G.A ^ (n - 1 - r) * G.B) *ᵥ u ⟨r, hr⟩ else 0) = 0
    rw [hsum, hu_eq]
    unfold deadbeatMat
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hright,
      Matrix.one_mul, add_neg_cancel]
  exact ⟨u, y, x, htraj, hx0, hxn, by ext ⟨j, c⟩; rfl⟩

-- Willems' Full-Row-Rank Lemma (core engine for Theorem 1, Lemma 1, Prop 1, Theorem 3)
private lemma willems_hux_full_row_rank {n m p N L : ℕ} {G : LTISystem n m p}
    (hctrb : IsControllable G)
    {ud : Fin N → Fin m → ℝ} {yd : Fin N → Fin p → ℝ} {xd : Fin (N + 1) → Fin n → ℝ}
    (hd : IsStateTrajectory G ud yd xd)
    (hpe : IsPersistentlyExciting (L + n) ud) :
    (huxMat L ud xd).rank = Fintype.card ((Fin L × Fin m) ⊕ Fin n) := by
  have hLN_n : L + n ≤ N := hpe.1
  have hLN : L ≤ N := by omega
  have hpe_inj : ∀ ψ : Fin (L + n) × Fin m → ℝ, (hankelMat (L + n) ud)ᵀ *ᵥ ψ = 0 → ψ = 0 := by
    have hcard : Fintype.card (Fin (L + n) × Fin m) = m * (L + n) := by
      simp [Fintype.card_prod, Nat.mul_comm]
    exact (rank_eq_card_rows_iff_transpose_inj (hankelMat (L + n) ud)).mp (hpe.2.trans hcard.symm)
  rw [rank_eq_card_rows_iff_transpose_inj]
  intro w hw
  let η : Fin L → Fin m → ℝ := fun k c => w (Sum.inl (k, c))
  let ξ : Fin n → ℝ := fun i => w (Sum.inr i)
  have heq_col : ∀ j : Fin (N - L + 1),
      (∑ k : Fin L, dotProduct (η k) (ud ⟨j.1 + k.1, by omega⟩)) +
        dotProduct ξ (xd ⟨j.1, by omega⟩) = 0 := by
    intro j
    have hj := congrFun hw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type] at hj
    convert hj using 1
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dotProduct, huxMat, hankelMat_apply_lt ud k _ j (by omega : k.1 + j.1 < N)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hidx : (⟨j.1 + k.1, by omega⟩ : Fin N) = ⟨k.1 + j.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; ring
    · simp only [dotProduct, huxMat, dif_pos (by omega : j.1 < N + 1)]
      refine Finset.sum_congr rfl fun i _ => by ring
  -- Linear dependence of {(A^T)^s xi}_{s=0}^n in R^n
  have hdep : ∃ coeff : Fin (n + 1) → ℝ, coeff ≠ 0 ∧
      ∑ s : Fin (n + 1), coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ) = 0 := by
    by_contra hno
    push Not at hno
    have hli : LinearIndependent ℝ (fun s : Fin (n + 1) => (G.A ^ s.1)ᵀ *ᵥ ξ) := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum
      by_contra hc
      exact hno coeff (fun h => hc (fun i => congrFun h i)) hsum
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at hcard
    omega
  obtain ⟨coeff, hcoeff_ne, hcoeff_sum⟩ := hdep
  let S_nz : Finset (Fin (n + 1)) := Finset.univ.filter (fun s => coeff s ≠ 0)
  have hS_ne : S_nz.Nonempty := by
    by_contra hemp
    apply hcoeff_ne
    funext s
    by_contra hs
    exact hemp ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  let d_fin : Fin (n + 1) := S_nz.max' hS_ne
  let d : ℕ := d_fin.1
  have hd_le : d ≤ n := by omega
  have hd_ne : coeff d_fin ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
  have hcoeff_gt : ∀ s : Fin (n + 1), d < s.1 → coeff s = 0 := by
    intro s hs
    by_contra hne
    have hle : s ≤ d_fin := Finset.le_max' S_nz s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne⟩)
    exact absurd hle (not_le.mpr hs)
  -- Helper: show η = 0 and ξ = 0
  have hηξ : η = 0 ∧ ξ = 0 := by
    by_cases hd0 : d = 0
    · have hξ0 : ξ = 0 := by
        have hsum0 : coeff d_fin • ξ = 0 := by
          have h1 := hcoeff_sum
          have heq_single : ∑ s : Fin (n + 1), coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ) =
              coeff d_fin • ((G.A ^ d_fin.1)ᵀ *ᵥ ξ) := by
            refine Finset.sum_eq_single d_fin (fun s _ hsd => ?_) (fun h => absurd (Finset.mem_univ _) h)
            have hs_gt : d < s.1 := by
              have : s.1 ≠ d := fun heq => hsd (Fin.ext heq)
              omega
            rw [hcoeff_gt s hs_gt, zero_smul]
          rw [heq_single] at h1
          have hd_eq : d_fin.1 = 0 := hd0
          rw [hd_eq, pow_zero, Matrix.transpose_one, Matrix.one_mulVec] at h1
          exact h1
        exact (smul_eq_zero.mp hsum0).resolve_left hd_ne
      have hη0 : η = 0 := by
        let ψ : Fin (L + n) × Fin m → ℝ := fun ⟨t, c⟩ =>
          if ht : t.1 < L then η ⟨t.1, ht⟩ c else 0
        have hψ0 : (hankelMat (L + n) ud)ᵀ *ᵥ ψ = 0 := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
            Fintype.sum_prod_type]
          have hcol := heq_col ⟨j.1, by omega⟩
          rw [hξ0, zero_dotProduct, add_zero] at hcol
          rw [← hcol]
          have hsplit : ∑ t : Fin (L + n), ∑ c : Fin m,
              hankelMat (L + n) ud (t, c) j * ψ (t, c) =
              ∑ k : Fin L, dotProduct (η k) (ud ⟨j.1 + k.1, by omega⟩) := by
            rw [sum_fin_eq_sum_range_dite, Finset.sum_range_add]
            have htail : ∑ t ∈ Finset.range n,
                (if ht : L + t < L + n then
                  ∑ c : Fin m, hankelMat (L + n) ud (⟨L + t, ht⟩, c) j * ψ (⟨L + t, ht⟩, c) else 0) = 0 := by
              refine Finset.sum_eq_zero fun t ht => ?_
              have ht' : L + t < L + n := by have := Finset.mem_range.mp ht; omega
              rw [dif_pos ht']
              refine Finset.sum_eq_zero fun c _ => ?_
              have hnot : ¬ (L + t < L) := by omega
              simp [ψ, hnot]
            rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [dif_pos (by omega : k.1 < L + n)]
            simp only [dotProduct, ψ, dif_pos k.2]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hankelMat_apply_lt ud ⟨k.1, by omega⟩ c j (by omega : k.1 + j.1 < N)]
            have hidx : (⟨k.1 + j.1, by omega⟩ : Fin N) = ⟨j.1 + k.1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]; ring
          exact hsplit
        have hψ_eq := hpe_inj ψ hψ0
        funext k c
        have h := congrFun hψ_eq (⟨k.1, by omega⟩, c)
        simpa [ψ, dif_pos k.2] using h
      exact ⟨hη0, hξ0⟩
    · -- d >= 1: form combined input vector ψ of length L + n
      have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      let ψ : Fin (L + n) × Fin m → ℝ := fun ⟨t, c⟩ =>
        (∑ s : Fin (n + 1), if hsk : s.1 ≤ t.1 ∧ t.1 - s.1 < L then
            coeff s * η ⟨t.1 - s.1, hsk.2⟩ c else 0) +
        (∑ s : Fin (n + 1), if hts : t.1 < s.1 then
            coeff s * ((G.A ^ (s.1 - 1 - t.1) * G.B)ᵀ *ᵥ ξ) c else 0)
      have hψ_zero_mul : (hankelMat (L + n) ud)ᵀ *ᵥ ψ = 0 := by
        ext j
        have hcomb : ∑ s : Fin (n + 1), coeff s *
            ((∑ k : Fin L, dotProduct (η k) (ud ⟨j.1 + s.1 + k.1, by omega⟩)) +
              dotProduct ξ (xd ⟨j.1 + s.1, by omega⟩)) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [heq_col ⟨j.1 + s.1, by omega⟩, mul_zero]
        have hshift_sum : ∑ s : Fin (n + 1), coeff s * dotProduct ξ (xd ⟨j.1 + s.1, by omega⟩) =
            ∑ s : Fin (n + 1), coeff s * ∑ r ∈ Finset.range s.1,
              if hr : j.1 + r < N then
                dotProduct ((G.A ^ (s.1 - 1 - r) * G.B)ᵀ *ᵥ ξ) (ud ⟨j.1 + r, hr⟩) else 0 := by
          have hexp : ∀ s : Fin (n + 1),
              dotProduct ξ (xd ⟨j.1 + s.1, by omega⟩) =
                dotProduct ((G.A ^ s.1)ᵀ *ᵥ ξ) (xd ⟨j.1, by omega⟩) +
                ∑ r ∈ Finset.range s.1,
                  if hr : j.1 + r < N then
                    dotProduct ((G.A ^ (s.1 - 1 - r) * G.B)ᵀ *ᵥ ξ) (ud ⟨j.1 + r, hr⟩) else 0 := by
            intro s
            rw [lti_state_shift_formula hd j.1 s.1 (by omega), dotProduct_add,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_sum]
            congr 1
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr' : r < s.1 := Finset.mem_range.mp hr
            rw [dif_pos (by omega : j.1 + r < N), dif_pos (by omega : j.1 + r < N),
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          simp_rw [hexp, mul_add, Finset.sum_add_distrib]
          have hcancel : ∑ s : Fin (n + 1), coeff s * dotProduct ((G.A ^ s.1)ᵀ *ᵥ ξ) (xd ⟨j.1, by omega⟩) = 0 := by
            have h1 : ∑ s : Fin (n + 1), coeff s * dotProduct ((G.A ^ s.1)ᵀ *ᵥ ξ) (xd ⟨j.1, by omega⟩) =
                dotProduct (∑ s : Fin (n + 1), coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ)) (xd ⟨j.1, by omega⟩) := by
              rw [sum_dotProduct]
              refine Finset.sum_congr rfl fun s _ => by rw [smul_dotProduct, smul_eq_mul]
            rw [h1, hcoeff_sum, zero_dotProduct]
          rw [hcancel, zero_add]
        simp_rw [mul_add, Finset.sum_add_distrib] at hcomb
        rw [hshift_sum] at hcomb
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
          Fintype.sum_prod_type]
        rw [← hcomb]
        have hhk : ∀ (t : Fin (L + n)) (c : Fin m),
            hankelMat (L + n) ud (t, c) j = ud ⟨t.1 + j.1, by omega⟩ c :=
          fun t c => hankelMat_apply_lt ud t c j (by omega)
        simp_rw [hhk, ψ, mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum]
          trans (∑ s : Fin (n + 1), ∑ t : Fin (L + n), ∑ c : Fin m,
            ud ⟨t.1 + j.1, by omega⟩ c *
              if hsk : s.1 ≤ t.1 ∧ t.1 - s.1 < L then coeff s * η ⟨t.1 - s.1, hsk.2⟩ c else 0)
          · refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
            exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun s _ => ?_
            have hfilt : ∑ t : Fin (L + n), ∑ c : Fin m,
                ud ⟨t.1 + j.1, by omega⟩ c *
                  (if hsk : s.1 ≤ t.1 ∧ t.1 - s.1 < L then coeff s * η ⟨t.1 - s.1, hsk.2⟩ c else 0) =
                ∑ t ∈ Finset.univ.filter (fun t : Fin (L + n) => s.1 ≤ t.1 ∧ t.1 - s.1 < L),
                  ∑ c : Fin m, ud ⟨t.1 + j.1, by omega⟩ c *
                    (if hsk : s.1 ≤ t.1 ∧ t.1 - s.1 < L then coeff s * η ⟨t.1 - s.1, hsk.2⟩ c else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases hsk : s.1 ≤ t.1 ∧ t.1 - s.1 < L
              · simp [hsk]
              · simp [hsk]
            rw [hfilt]
            refine (Finset.sum_nbij (fun k : Fin L => (⟨s.1 + k.1, by omega⟩ : Fin (L + n)))
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩)
              (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (fun t ht => by
                have hsk := (Finset.mem_filter.mp ht).2
                exact ⟨⟨t.1 - s.1, hsk.2⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              (fun k _ => by
                have hsk : s.1 ≤ s.1 + k.1 ∧ s.1 + k.1 - s.1 < L := ⟨by omega, by omega⟩
                simp only [dotProduct, Finset.mul_sum, dif_pos hsk]
                refine Finset.sum_congr rfl fun c _ => ?_
                have hk_eq : (⟨s.1 + k.1 - s.1, hsk.2⟩ : Fin L) = k := Fin.ext (by dsimp; omega)
                have hidx : (⟨j.1 + s.1 + k.1, by omega⟩ : Fin N) = ⟨s.1 + k.1 + j.1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hk_eq, hidx]; ring)).symm
        · simp_rw [Finset.mul_sum]
          trans (∑ s : Fin (n + 1), ∑ t : Fin (L + n), ∑ c : Fin m,
            ud ⟨t.1 + j.1, by omega⟩ c *
              if hts : t.1 < s.1 then coeff s * ((G.A ^ (s.1 - 1 - t.1) * G.B)ᵀ *ᵥ ξ) c else 0)
          · refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
            exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun s _ => ?_
            have hfilt : ∑ t : Fin (L + n), ∑ c : Fin m,
                ud ⟨t.1 + j.1, by omega⟩ c *
                  (if hts : t.1 < s.1 then coeff s * ((G.A ^ (s.1 - 1 - t.1) * G.B)ᵀ *ᵥ ξ) c else 0) =
                ∑ t ∈ Finset.univ.filter (fun t : Fin (L + n) => t.1 < s.1),
                  ∑ c : Fin m, ud ⟨t.1 + j.1, by omega⟩ c *
                    (if hts : t.1 < s.1 then coeff s * ((G.A ^ (s.1 - 1 - t.1) * G.B)ᵀ *ᵥ ξ) c else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases hts : t.1 < s.1
              · simp [hts]
              · simp [hts]
            rw [hfilt]
            refine (Finset.sum_nbij
              (fun r : ℕ => if hr : r < L + n then (⟨r, hr⟩ : Fin (L + n)) else ⟨0, by omega⟩)
              (fun r hr => by
                have hts : r < s.1 := Finset.mem_range.mp hr
                rw [dif_pos (by omega : r < L + n)]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hts⟩)
              (fun a ha b hb h => by
                have ha' : a < s.1 := Finset.mem_range.mp ha
                have hb' : b < s.1 := Finset.mem_range.mp hb
                dsimp only at h
                rw [dif_pos (by omega : a < L + n), dif_pos (by omega : b < L + n)] at h
                exact congrArg Fin.val h)
              (fun t ht => by
                have hts : t.1 < s.1 := (Finset.mem_filter.mp ht).2
                refine ⟨t.1, Finset.mem_range.mpr hts, ?_⟩
                dsimp only
                rw [dif_pos t.2])
              (fun r hr => by
                have hts : r < s.1 := Finset.mem_range.mp hr
                rw [dif_pos (by omega : r < L + n), dif_pos (by omega : j.1 + r < N)]
                simp only [dotProduct, Finset.mul_sum, dif_pos hts]
                refine Finset.sum_congr rfl fun c _ => ?_
                have hidx : (⟨j.1 + r, by omega⟩ : Fin N) = ⟨r + j.1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; ring)).symm
      have hψ_eq : ψ = 0 := hpe_inj ψ hψ_zero_mul
      -- Step 7a: η = 0 by downward induction on k < L
      have hη_aux : ∀ q : ℕ, ∀ k : Fin L, L - 1 - k.1 = q → η k = 0 := by
        intro q
        induction q using Nat.strong_induction_on with
        | ind q ih =>
          intro k hk
          funext c
          have hzero := congrFun hψ_eq (⟨k.1 + d, by omega⟩, c)
          simp only [ψ, Pi.zero_apply] at hzero
          have h2nd : ∑ s : Fin (n + 1),
              (if hts : k.1 + d < s.1 then
                coeff s * ((G.A ^ (s.1 - 1 - (k.1 + d)) * G.B)ᵀ *ᵥ ξ) c else 0) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            by_cases hts : k.1 + d < s.1
            · rw [dif_pos hts, hcoeff_gt s (by omega), zero_mul]
            · rw [dif_neg hts]
          rw [h2nd, add_zero] at hzero
          have h1st : ∑ s : Fin (n + 1),
              (if hsk : s.1 ≤ k.1 + d ∧ k.1 + d - s.1 < L then
                coeff s * η ⟨k.1 + d - s.1, hsk.2⟩ c else 0) =
              coeff d_fin * η k c := by
            rw [Finset.sum_eq_single d_fin]
            · have hsk : d_fin.1 ≤ k.1 + d ∧ k.1 + d - d_fin.1 < L := ⟨by omega, by omega⟩
              rw [dif_pos hsk]
              have hk_eq : (⟨k.1 + d - d_fin.1, hsk.2⟩ : Fin L) = k := Fin.ext (by dsimp [d]; omega)
              rw [hk_eq]
            · intro s _ hsd
              by_cases hsk : s.1 ≤ k.1 + d ∧ k.1 + d - s.1 < L
              · rw [dif_pos hsk]
                by_cases hgt : d < s.1
                · rw [hcoeff_gt s hgt, zero_mul]
                · have hslt : s.1 < d := by
                    have : s.1 ≠ d := fun heq => hsd (Fin.ext heq)
                    omega
                  have hlt_q : L - 1 - (k.1 + d - s.1) < q := by omega
                  have hih := ih (L - 1 - (k.1 + d - s.1)) hlt_q ⟨k.1 + d - s.1, hsk.2⟩ rfl
                  simp [congrFun hih c]
              · rw [dif_neg hsk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1st] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left hd_ne
      have hη0 : η = 0 := funext fun k => hη_aux (L - 1 - k.1) k rfl
      -- Step 7b: (A^q * B)^T *ᵥ ξ = 0 for all q < d
      have hmarkov_lt : ∀ q : ℕ, q < d → (G.A ^ q * G.B)ᵀ *ᵥ ξ = 0 := by
        intro q
        induction q using Nat.strong_induction_on with
        | ind q ih =>
          intro hqd
          funext c
          let t_idx : Fin (L + n) := ⟨d - 1 - q, by omega⟩
          have hzero := congrFun hψ_eq (t_idx, c)
          simp only [ψ, Pi.zero_apply] at hzero
          have h1st : ∑ s : Fin (n + 1),
              (if hsk : s.1 ≤ t_idx.1 ∧ t_idx.1 - s.1 < L then
                coeff s * η ⟨t_idx.1 - s.1, hsk.2⟩ c else 0) = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            split_ifs
            · rw [hη0]; simp
            · rfl
          rw [h1st, zero_add] at hzero
          have h2nd : ∑ s : Fin (n + 1),
              (if hts : t_idx.1 < s.1 then
                coeff s * ((G.A ^ (s.1 - 1 - t_idx.1) * G.B)ᵀ *ᵥ ξ) c else 0) =
              coeff d_fin * ((G.A ^ q * G.B)ᵀ *ᵥ ξ) c := by
            rw [Finset.sum_eq_single d_fin]
            · have hts : t_idx.1 < d_fin.1 := by dsimp [t_idx, d]; omega
              rw [dif_pos hts]
              have hexp : d_fin.1 - 1 - t_idx.1 = q := by dsimp [t_idx, d]; omega
              rw [hexp]
            · intro s _ hsd
              by_cases hts : t_idx.1 < s.1
              · rw [dif_pos hts]
                by_cases hgt : d < s.1
                · rw [hcoeff_gt s hgt, zero_mul]
                · have hslt : s.1 < d := by
                    have : s.1 ≠ d_fin.1 := fun heq => hsd (Fin.ext heq)
                    dsimp only [d] at *; omega
                  have hlt_q : s.1 - 1 - t_idx.1 < q := by dsimp [t_idx, d] at hts ⊢; omega
                  have hih := ih (s.1 - 1 - t_idx.1) hlt_q (by omega)
                  rw [congrFun hih c]; simp
              · rw [dif_neg hts]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h2nd] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left hd_ne
      -- Step 7c: (A^q * B)^T *ᵥ ξ = 0 for ALL q : ℕ
      have hmarkov_all : ∀ q : ℕ, (G.A ^ q * G.B)ᵀ *ᵥ ξ = 0 := by
        intro q
        induction q using Nat.strong_induction_on with
        | ind q ih =>
          by_cases hqd : q < d
          · exact hmarkov_lt q hqd
          · have hge : d ≤ q := not_lt.mp hqd
            have hrel : coeff d_fin • ((G.A ^ d)ᵀ *ᵥ ξ) =
                -(∑ s ∈ Finset.univ.filter (fun s : Fin (n + 1) => s.1 < d),
                  coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ)) := by
              have hsplit : ∑ s : Fin (n + 1), coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ) =
                  coeff d_fin • ((G.A ^ d)ᵀ *ᵥ ξ) +
                  ∑ s ∈ Finset.univ.filter (fun s : Fin (n + 1) => s.1 < d),
                    coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ) := by
                have hpart : (Finset.univ : Finset (Fin (n + 1))) =
                    {d_fin} ∪ (Finset.univ.filter (fun s : Fin (n + 1) => s.1 < d) ∪
                      Finset.univ.filter (fun s : Fin (n + 1) => d < s.1)) := by
                  ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
                    Finset.mem_filter, true_and, true_iff]
                  rcases lt_trichotomy s.1 d with h | h | h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Or.inr h)
                conv_lhs => rw [hpart]
                rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
                · have hgt0 : ∑ s ∈ Finset.univ.filter (fun s : Fin (n + 1) => d < s.1),
                      coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ) = 0 := by
                    refine Finset.sum_eq_zero fun s hs => ?_
                    rw [hcoeff_gt s (Finset.mem_filter.mp hs).2, zero_smul]
                  rw [hgt0, add_zero]
                · rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  have := (Finset.mem_filter.mp hs1).2
                  have := (Finset.mem_filter.mp hs2).2
                  omega
                · simp only [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_filter,
                    Finset.mem_univ, true_and]
                  omega
              rw [hsplit] at hcoeff_sum
              exact eq_neg_of_add_eq_zero_left hcoeff_sum
            have hmul : coeff d_fin • ((G.A ^ q * G.B)ᵀ *ᵥ ξ) = 0 := by
              have hfac : (G.A ^ q * G.B)ᵀ *ᵥ ξ =
                  (G.A ^ (q - d) * G.B)ᵀ *ᵥ ((G.A ^ d)ᵀ *ᵥ ξ) := by
                rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
                  ← pow_add, Nat.add_sub_of_le hge]
              rw [hfac, ← Matrix.mulVec_smul, hrel, Matrix.mulVec_neg, Matrix.mulVec_sum]
              have hsum0 : ∑ s ∈ Finset.univ.filter (fun s : Fin (n + 1) => s.1 < d),
                  (G.A ^ (q - d) * G.B)ᵀ *ᵥ (coeff s • ((G.A ^ s.1)ᵀ *ᵥ ξ)) = 0 := by
                refine Finset.sum_eq_zero fun s hs => ?_
                have hslt : s.1 < d := (Finset.mem_filter.mp hs).2
                rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
                  ← Matrix.mul_assoc, ← pow_add, ih (s.1 + (q - d)) (by omega), smul_zero]
              rw [hsum0, neg_zero]
            exact (smul_eq_zero.mp hmul).resolve_left hd_ne
      -- Step 7d: Controllability gives ξ = 0
      have hξ0 : ξ = 0 := by
        have hctrb_inj := (rank_eq_card_rows_iff_transpose_inj (ctrbMat G)).mp
          (by simpa [IsControllable, Fintype.card_fin] using hctrb)
        apply hctrb_inj ξ
        ext ⟨k, c⟩
        have hk := congrFun (hmarkov_all k.1) c
        simpa [ctrbMat, Matrix.mulVec, dotProduct] using hk
      exact ⟨hη0, hξ0⟩
  ext r
  rcases r with ⟨k, c⟩ | i
  · exact congrFun (congrFun hηξ.1 k) c
  · exact congrFun hηξ.2 i

private lemma willems_hux_rightInv_apply {n m p N L : ℕ} {G : LTISystem n m p}
    (hctrb : IsControllable G)
    {ud : Fin N → Fin m → ℝ} {yd : Fin N → Fin p → ℝ} {xd : Fin (N + 1) → Fin n → ℝ}
    (hd : IsStateTrajectory G ud yd xd)
    (hpe : IsPersistentlyExciting (L + n) ud)
    (ubar : Fin L → Fin m → ℝ) (ybar : Fin L → Fin p → ℝ) (xbar : Fin (L + 1) → Fin n → ℝ)
    (hbar : IsStateTrajectory G ubar ybar xbar) :
    let α : Fin (N - L + 1) → ℝ :=
      rightPseudoInv (huxMat L ud xd) *ᵥ Sum.elim (Function.uncurry ubar) (xbar 0)
    hankelMat L ud *ᵥ α = Function.uncurry ubar ∧
    hankelMat L yd *ᵥ α = Function.uncurry ybar := by
  have hLN : L ≤ N := by have := hpe.1; omega
  have hrank := willems_hux_full_row_rank hctrb hd hpe
  have hright := mul_rightPseudoInv_eq_one hrank
  intro α
  have hmul : huxMat L ud xd *ᵥ α = Sum.elim (Function.uncurry ubar) (xbar 0) := by
    dsimp only [α]
    rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have hu : hankelMat L ud *ᵥ α = Function.uncurry ubar := by
    ext ⟨k, c⟩
    have h := congrFun hmul (Sum.inl (k, c))
    simpa [huxMat, Matrix.mulVec, dotProduct] using h
  have hx0 : (fun i : Fin n => ∑ j : Fin (N - L + 1), α j * xd ⟨j.1, by omega⟩ i) = xbar 0 := by
    ext i
    have h := congrFun hmul (Sum.inr i)
    simp only [huxMat, Matrix.mulVec, dotProduct, Sum.elim_inr] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos (by omega : j.1 < N + 1)]; ring
  have htraj_α := lti_hankel_isStateTrajectory hLN hd α
  have hu_fn : (fun k c => (hankelMat L ud *ᵥ α) (k, c)) = ubar := by
    ext k c; exact congrFun hu (k, c)
  rw [hu_fn] at htraj_α
  have hy_eq := (lti_unique_state_from_init htraj_α hbar (by simpa using hx0)).2
  refine ⟨hu, ?_⟩
  ext ⟨k, c⟩
  exact congrFun (congrFun hy_eq k) c

-- Symmetric positive definite Cauchy-Schwarz and inverse contraction lemmas
private lemma quadForm_cauchy_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) (a b : ι → ℝ) :
    (dotProduct a (P *ᵥ b)) ^ 2 ≤ quadForm P a * quadForm P b := by
  have hsym : dotProduct b (P *ᵥ a) = dotProduct a (P *ᵥ b) :=
    dotProduct_symm_mulVec (posDef_transpose_eq hP) a b
  have hnn : ∀ t : ℝ, 0 ≤ quadForm P (a + t • b) := fun t => quadForm_nonneg_of_posDef hP _
  have hexp : ∀ t : ℝ, quadForm P (a + t • b) =
      quadForm P a + 2 * t * dotProduct a (P *ᵥ b) + t ^ 2 * quadForm P b := by
    intro t
    simp only [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
    ring
  by_cases hb : quadForm P b = 0
  · have hb0 : b = 0 := by
      by_contra hne
      have hpos := posDef_pos_vec hP hne
      linarith [show quadForm P b = 0 from hb]
    subst hb0; simp [quadForm]
  · have hb_pos : 0 < quadForm P b := lt_of_le_of_ne (quadForm_nonneg_of_posDef hP b) (Ne.symm hb)
    have hval := hnn (-(dotProduct a (P *ᵥ b)) / quadForm P b)
    rw [hexp] at hval
    have hmul := mul_nonneg hval hb_pos.le
    have halg : (quadForm P a + 2 * (-dotProduct a (P *ᵥ b) / quadForm P b) * dotProduct a (P *ᵥ b) +
        (-dotProduct a (P *ᵥ b) / quadForm P b) ^ 2 * quadForm P b) * quadForm P b =
        quadForm P a * quadForm P b - (dotProduct a (P *ᵥ b)) ^ 2 := by
      field_simp [hb_pos.ne']
      ring
    linarith

private lemma quadForm_add_young {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) {η : ℝ} (hη : 0 < η) (a b : ι → ℝ) :
    quadForm P (a + b) ≤ (1 + η) * quadForm P a + (1 + η⁻¹) * quadForm P b := by
  have hsym : dotProduct b (P *ᵥ a) = dotProduct a (P *ᵥ b) :=
    dotProduct_symm_mulVec (posDef_transpose_eq hP) a b
  have hexp : quadForm P (a + b) = quadForm P a + 2 * dotProduct a (P *ᵥ b) + quadForm P b := by
    simp only [quadForm, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
  have hcs := quadForm_cauchy_schwarz hP a b
  have h2ab : 2 * dotProduct a (P *ᵥ b) ≤ η * quadForm P a + η⁻¹ * quadForm P b := by
    have hsq : 0 ≤ (Real.sqrt η * Real.sqrt (quadForm P a) -
        Real.sqrt η⁻¹ * Real.sqrt (quadForm P b)) ^ 2 := sq_nonneg _
    have hqa := quadForm_nonneg_of_posDef hP a
    have hqb := quadForm_nonneg_of_posDef hP b
    have hprod : Real.sqrt η * Real.sqrt (quadForm P a) *
        (Real.sqrt η⁻¹ * Real.sqrt (quadForm P b)) =
        Real.sqrt (quadForm P a * quadForm P b) := by
      calc _ = (Real.sqrt η * Real.sqrt η⁻¹) * (Real.sqrt (quadForm P a) * Real.sqrt (quadForm P b)) := by ring
        _ = Real.sqrt (η * η⁻¹) * Real.sqrt (quadForm P a * quadForm P b) := by
            rw [← Real.sqrt_mul hη.le, ← Real.sqrt_mul hqa]
        _ = Real.sqrt (quadForm P a * quadForm P b) := by
            rw [mul_inv_cancel₀ hη.ne', Real.sqrt_one, one_mul]
    have h1 : 2 * Real.sqrt (quadForm P a * quadForm P b) ≤ η * quadForm P a + η⁻¹ * quadForm P b := by
      have hexp2 : (Real.sqrt η * Real.sqrt (quadForm P a) -
          Real.sqrt η⁻¹ * Real.sqrt (quadForm P b)) ^ 2 =
          η * quadForm P a + η⁻¹ * quadForm P b - 2 * Real.sqrt (quadForm P a * quadForm P b) := by
        have hsq1 : (Real.sqrt η * Real.sqrt (quadForm P a)) ^ 2 = η * quadForm P a := by
          rw [mul_pow, Real.sq_sqrt hη.le, Real.sq_sqrt hqa]
        have hsq2 : (Real.sqrt η⁻¹ * Real.sqrt (quadForm P b)) ^ 2 = η⁻¹ * quadForm P b := by
          rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hη.le), Real.sq_sqrt hqb]
        nlinarith [hprod]
      linarith
    have h2 : dotProduct a (P *ᵥ b) ≤ Real.sqrt (quadForm P a * quadForm P b) := by
      calc dotProduct a (P *ᵥ b) ≤ |dotProduct a (P *ᵥ b)| := le_abs_self _
        _ = Real.sqrt ((dotProduct a (P *ᵥ b)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (quadForm P a * quadForm P b) := Real.sqrt_le_sqrt hcs
    linarith
  linarith

private lemma posDef_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) : P⁻¹.PosDef := by
  have hdet : IsUnit P.det := posDef_isUnit_det hP
  have hPT : Pᵀ = P := posDef_transpose_eq hP
  have hinvT : P⁻¹ᵀ = P⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hPT]
  refine posDef_of_symm_pos hinvT fun x hx => ?_
  have hPx_ne : P⁻¹ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    calc x = (P * P⁻¹) *ᵥ x := by rw [Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]
      _ = P *ᵥ (P⁻¹ *ᵥ x) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hpos := posDef_pos_vec hP hPx_ne
  have heq : quadForm P (P⁻¹ *ᵥ x) = quadForm P⁻¹ x := by
    unfold quadForm
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec, dotProduct_comm]
  rwa [heq] at hpos

private lemma inv_contraction_of_transpose_contraction {n : ℕ}
    {Q M : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {α : ℝ}
    (hcon : ∀ z : Fin n → ℝ, quadForm Q (Mᵀ *ᵥ z) ≤ α * quadForm Q z) :
    ∀ x : Fin n → ℝ, quadForm Q⁻¹ (M *ᵥ x) ≤ α * quadForm Q⁻¹ x := by
  have hdet : IsUnit Q.det := posDef_isUnit_det hQ
  have hQT : Qᵀ = Q := posDef_transpose_eq hQ
  intro x
  let y : Fin n → ℝ := Q⁻¹ *ᵥ (M *ᵥ x)
  have hLHS : quadForm Q⁻¹ (M *ᵥ x) = dotProduct (Q⁻¹ *ᵥ x) (Q *ᵥ (Mᵀ *ᵥ y)) := by
    rw [dotProduct_symm_mulVec hQT (Mᵀ *ᵥ y) (Q⁻¹ *ᵥ x), Matrix.mulVec_mulVec x Q Q⁻¹,
      Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec, dotProduct_comm,
      ← dotProduct_mulVec_left]
    rfl
  have hA : quadForm Q (Q⁻¹ *ᵥ x) = quadForm Q⁻¹ x := by
    unfold quadForm
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec, dotProduct_comm]
  have hB : quadForm Q (Mᵀ *ᵥ y) ≤ α * quadForm Q⁻¹ (M *ᵥ x) := by
    calc quadForm Q (Mᵀ *ᵥ y) ≤ α * quadForm Q y := hcon y
      _ = α * quadForm Q⁻¹ (M *ᵥ x) := by
        congr 1; unfold quadForm; dsimp only [y]
        rw [Matrix.mulVec_mulVec (M *ᵥ x) Q Q⁻¹, Matrix.mul_nonsing_inv Q hdet, Matrix.one_mulVec, dotProduct_comm]
  have hcs := quadForm_cauchy_schwarz hQ (Q⁻¹ *ᵥ x) (Mᵀ *ᵥ y)
  rw [← hLHS, hA] at hcs
  have hq_nn : 0 ≤ quadForm Q⁻¹ (M *ᵥ x) := quadForm_nonneg_of_posDef (posDef_inv hQ) _
  have hx_nn : 0 ≤ quadForm Q⁻¹ x := quadForm_nonneg_of_posDef (posDef_inv hQ) _
  by_cases h0 : quadForm Q⁻¹ (M *ᵥ x) = 0
  · rw [h0]
    by_cases hn0 : 0 < n
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
      obtain ⟨z, hz⟩ := unitSphere_nonempty (ι := Fin n)
      have hqz : 0 < quadForm Q z :=
        lt_of_lt_of_le (by rw [hz, mul_one]; exact matMinEig_pos hQ) (matMinEig_le_quadForm Q z)
      have hnn := quadForm_nonneg_of_posDef hQ (Mᵀ *ᵥ z)
      have hc := hcon z
      have hα_nn : 0 ≤ α := by nlinarith
      exact mul_nonneg hα_nn hx_nn
    · have hx0 : x = 0 := funext fun i => absurd i.2 (by omega)
      rw [hx0]; simp [quadForm]
  · have hpos : 0 < quadForm Q⁻¹ (M *ᵥ x) := lt_of_le_of_ne hq_nn (Ne.symm h0)
    have hsq_le : (quadForm Q⁻¹ (M *ᵥ x)) ^ 2 ≤ (α * quadForm Q⁻¹ x) * quadForm Q⁻¹ (M *ᵥ x) := by
      calc (quadForm Q⁻¹ (M *ᵥ x)) ^ 2 ≤ quadForm Q⁻¹ x * quadForm Q (Mᵀ *ᵥ y) := hcs
        _ ≤ quadForm Q⁻¹ x * (α * quadForm Q⁻¹ (M *ᵥ x)) := mul_le_mul_of_nonneg_left hB hx_nn
        _ = (α * quadForm Q⁻¹ x) * quadForm Q⁻¹ (M *ᵥ x) := by ring
    nlinarith

-- Closed-form optimal deadbeat LQR feedback matrix F for a controllable system Gd
private lemma dual_deadbeat_lqr_opt {n p m : ℕ} {Gd : LTISystem n p m}
    (hctrb_d : IsControllable Gd) :
    let Mz : Matrix (Fin n × Fin n) (Fin n) ℝ := fun ⟨k, r⟩ c => (Gd.A ^ k.1) r c
    let Mw : Matrix (Fin n × Fin n) (Fin n × Fin p) ℝ := fun ⟨k, r⟩ ⟨j, c⟩ =>
      if h : j.1 < k.1 then (Gd.A ^ (k.1 - 1 - j.1) * Gd.B) r c else 0
    ∃ F : Matrix (Fin n × Fin p) (Fin n) ℝ,
      ctrbRevMat Gd * F = -(Gd.A ^ n) ∧
      ∀ (z0 : Fin n → ℝ) (w : Fin n × Fin p → ℝ),
        ctrbRevMat Gd *ᵥ w = -(Gd.A ^ n *ᵥ z0) →
        vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ (F *ᵥ z0)) + vecL2Sq (F *ᵥ z0) ≤
          vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ w) + vecL2Sq w := by
  intro Mz Mw
  let H : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ := Mwᵀ * Mw + 1
  have hH_pd : H.PosDef := by
    have hHT : Hᵀ = H := by simp [H, Matrix.transpose_add, Matrix.transpose_mul]
    refine posDef_of_symm_pos hHT fun w hw => ?_
    have hexp : quadForm H w = vecL2Sq (Mw *ᵥ w) + vecL2Sq w := by
      simp only [quadForm, H, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
        ← vecL2Sq_eq_dot, dotProduct_mulVec_transpose_self]
    have hw_pos : 0 < vecL2Sq w := lt_of_le_of_ne (vecL2Sq_nonneg w) (fun h => hw (vecL2Sq_eq_zero.mp h.symm))
    have hm_nn := vecL2Sq_nonneg (Mw *ᵥ w)
    linarith
  have hH_inv_pd : H⁻¹.PosDef := posDef_inv hH_pd
  have hH_det : IsUnit H.det := posDef_isUnit_det hH_pd
  let Gmat : Matrix (Fin n) (Fin n × Fin p) ℝ := ctrbRevMat Gd
  have hGmat_rank : Gmat.rank = Fintype.card (Fin n) := ctrbRevMat_rank hctrb_d
  let S : Matrix (Fin n) (Fin n) ℝ := Gmat * H⁻¹ * Gmatᵀ
  have hS_pd : S.PosDef := by
    have hHinvT : H⁻¹ᵀ = H⁻¹ := posDef_transpose_eq hH_inv_pd
    have hST : Sᵀ = S := by
      simp [S, Matrix.transpose_mul, Matrix.mul_assoc, hHinvT]
    refine posDef_of_symm_pos hST fun v hv => ?_
    have hGv_ne : Gmatᵀ *ᵥ v ≠ 0 := fun h0 =>
      hv ((rank_eq_card_rows_iff_transpose_inj Gmat).mp hGmat_rank v h0)
    have hpos := posDef_pos_vec hH_inv_pd hGv_ne
    have heq : quadForm S v = quadForm H⁻¹ (Gmatᵀ *ᵥ v) := by
      unfold quadForm
      simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      rw [dotProduct_comm, dotProduct_mulVec_left, dotProduct_comm]
    rwa [heq]
  have hS_det : IsUnit S.det := posDef_isUnit_det hS_pd
  let F : Matrix (Fin n × Fin p) (Fin n) ℝ :=
    -(H⁻¹ * Mwᵀ * Mz) - H⁻¹ * Gmatᵀ * S⁻¹ * (Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz))
  have hGF : Gmat * F = -(Gd.A ^ n) := by
    dsimp only [F]
    rw [Matrix.mul_sub, Matrix.mul_neg]
    have h1 : Gmat * (H⁻¹ * Gmatᵀ * S⁻¹ * (Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz))) =
        Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz) := by
      calc Gmat * (H⁻¹ * Gmatᵀ * S⁻¹ * (Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz)))
          = (S * S⁻¹) * (Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz)) := by simp [S, Matrix.mul_assoc]
        _ = Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz) := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]
    rw [h1]
    abel
  refine ⟨F, hGF, fun z0 w hw => ?_⟩
  let w0 := F *ᵥ z0
  let δ := w - w0
  have hGδ : Gmat *ᵥ δ = 0 := by
    dsimp only [δ, w0]
    rw [Matrix.mulVec_sub, hw, Matrix.mulVec_mulVec, hGF, Matrix.neg_mulVec, sub_self]
  have hgrad : H *ᵥ w0 + Mwᵀ *ᵥ (Mz *ᵥ z0) =
      -(Gmatᵀ *ᵥ (S⁻¹ *ᵥ ((Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz)) *ᵥ z0))) := by
    dsimp only [w0, F]
    rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.mulVec_sub, Matrix.mulVec_neg]
    have h1 : H *ᵥ ((H⁻¹ * Mwᵀ * Mz) *ᵥ z0) = Mwᵀ *ᵥ (Mz *ᵥ z0) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv H hH_det, Matrix.one_mul, ← Matrix.mulVec_mulVec]
    have h2 : H *ᵥ ((H⁻¹ * Gmatᵀ * S⁻¹ * (Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz))) *ᵥ z0) =
        Gmatᵀ *ᵥ (S⁻¹ *ᵥ ((Gd.A ^ n - Gmat * (H⁻¹ * Mwᵀ * Mz)) *ᵥ z0)) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv H hH_det, Matrix.one_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, h2]; abel
  have horth : dotProduct δ (H *ᵥ w0 + Mwᵀ *ᵥ (Mz *ᵥ z0)) = 0 := by
    rw [hgrad, dotProduct_neg, ← dotProduct_mulVec_left, hGδ, zero_dotProduct, neg_zero]
  have hw_eq : w = w0 + δ := by dsimp only [δ]; abel
  have hexp : vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ (w0 + δ)) + vecL2Sq (w0 + δ) =
      (vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ w0) + vecL2Sq w0) +
      2 * dotProduct δ (H *ᵥ w0 + Mwᵀ *ᵥ (Mz *ᵥ z0)) + quadForm H δ := by
    have hH_exp : ∀ v1 v2 : Fin n × Fin p → ℝ,
        dotProduct v1 (H *ᵥ v2) = dotProduct (Mw *ᵥ v1) (Mw *ᵥ v2) + dotProduct v1 v2 := by
      intro v1 v2
      simp only [H, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_mulVec_transpose_self]
    simp only [vecL2Sq_eq_dot, quadForm, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
      hH_exp]
    have h1 : dotProduct (Mw *ᵥ δ) (Mz *ᵥ z0) = dotProduct δ (Mwᵀ *ᵥ (Mz *ᵥ z0)) :=
      dotProduct_mulVec_left Mw δ (Mz *ᵥ z0)
    have h2 : dotProduct (Mz *ᵥ z0) (Mw *ᵥ δ) = dotProduct δ (Mwᵀ *ᵥ (Mz *ᵥ z0)) := by
      rw [dotProduct_comm, h1]
    have h3 : dotProduct (Mw *ᵥ w0) (Mw *ᵥ δ) = dotProduct (Mw *ᵥ δ) (Mw *ᵥ w0) := dotProduct_comm _ _
    have h4 : dotProduct w0 δ = dotProduct δ w0 := dotProduct_comm _ _
    linarith
  rw [hw_eq, hexp, horth]
  have hnn := quadForm_nonneg_of_posDef hH_pd δ
  linarith

-- Dual deadbeat LQR Lyapunov matrix Qn and observer gain K for an observable LTI system
private lemma dual_deadbeat_lqr_qn {n m p : ℕ} {G : LTISystem n m p}
    (hn : 0 < n) (hobs : IsObservable G) :
    ∃ (Qn : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin p) (Fin n) ℝ),
      Qn.PosDef ∧
      (∀ z : Fin n → ℝ, vecL2Sq z ≤ quadForm Qn z) ∧
      (∀ z : Fin n → ℝ, quadForm Qn ((G.A + Kᵀ * G.C)ᵀ *ᵥ z) ≤ quadForm Qn z - vecL2Sq z) := by
  -- Dual controllable system Gd = (A^T, C^T, B^T, D^T)
  let Gd : LTISystem n p m := ⟨G.Aᵀ, G.Cᵀ, G.Bᵀ, G.Dᵀ⟩
  have hctrb_d : IsControllable Gd := by
    unfold IsControllable
    refine ((rank_eq_card_rows_iff_transpose_inj (ctrbMat Gd)).mpr fun v hv => ?_).trans (Fintype.card_fin n)
    have hobs_left := leftPseudoInv_mul_eq_one (hobs.trans (Fintype.card_fin n).symm)
    have hobs_v : obsMat G *ᵥ v = 0 := by
      ext ⟨k, r⟩
      have hk := congrFun hv (k, r)
      have heq : (obsMat G *ᵥ v) (k, r) = ((ctrbMat Gd)ᵀ *ᵥ v) (k, r) := by
        simp only [obsMat, ctrbMat, Gd, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : (G.C * G.A ^ k.1) r j = (G.Aᵀ ^ k.1 * G.Cᵀ) j r := by
          rw [← Matrix.transpose_pow, ← Matrix.transpose_mul]; rfl
        rw [hm]
      rw [heq]; exact hk
    calc v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by simp
      _ = (leftPseudoInv (obsMat G) * obsMat G) *ᵥ v := by rw [hobs_left]
      _ = leftPseudoInv (obsMat G) *ᵥ (obsMat G *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hobs_v, Matrix.mulVec_zero]
  let Mz : Matrix (Fin n × Fin n) (Fin n) ℝ := fun ⟨k, r⟩ c => (Gd.A ^ k.1) r c
  let Mw : Matrix (Fin n × Fin n) (Fin n × Fin p) ℝ := fun ⟨k, r⟩ ⟨j, c⟩ =>
    if h : j.1 < k.1 then (Gd.A ^ (k.1 - 1 - j.1) * Gd.B) r c else 0
  let Gmat : Matrix (Fin n) (Fin n × Fin p) ℝ := ctrbRevMat Gd
  obtain ⟨F, hGF, hF_opt⟩ := dual_deadbeat_lqr_opt hctrb_d
  -- Qn is the quadratic form of q(z0, F *ᵥ z0)
  let Qn : Matrix (Fin n) (Fin n) ℝ := (Mz + Mw * F)ᵀ * (Mz + Mw * F) + Fᵀ * F
  have hQn_eval : ∀ z0 : Fin n → ℝ,
      quadForm Qn z0 = vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ (F *ᵥ z0)) + vecL2Sq (F *ᵥ z0) := by
    intro z0
    unfold quadForm; dsimp only [Qn]
    rw [Matrix.add_mulVec, dotProduct_add, dotProduct_mulVec_transpose_self,
      dotProduct_mulVec_transpose_self, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← vecL2Sq_eq_dot, ← vecL2Sq_eq_dot]
  have hQn_ge_l2 : ∀ z0 : Fin n → ℝ, vecL2Sq z0 ≤ quadForm Qn z0 := by
    intro z0
    rw [hQn_eval]
    have h0_block : vecL2Sq z0 ≤ vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ (F *ᵥ z0)) := by
      have heq0 : ∀ c : Fin n, (Mz *ᵥ z0 + Mw *ᵥ (F *ᵥ z0)) (⟨0, hn⟩, c) = z0 c := by
        intro c
        have hMw0 : (Mw *ᵥ (F *ᵥ z0)) (⟨0, hn⟩, c) = 0 := by
          simp only [Mw, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => by simp
        have hMz0 : (Mz *ᵥ z0) (⟨0, hn⟩, c) = z0 c := by
          change ∑ x : Fin n, (Gd.A ^ 0) c x * z0 x = z0 c
          simp [pow_zero, Matrix.one_apply]
        rw [Pi.add_apply, hMz0, hMw0, add_zero]
      generalize hv : Mz *ᵥ z0 + Mw *ᵥ (F *ᵥ z0) = v at heq0 ⊢
      simp only [vecL2Sq, Fintype.sum_prod_type]
      have hle : ∑ c : Fin n, (v (⟨0, hn⟩, c)) ^ 2 ≤
          ∑ k : Fin n, ∑ c : Fin n, (v (k, c)) ^ 2 :=
        finset_le_sum_nonneg (fun k : Fin n => ∑ c : Fin n, (v (k, c)) ^ 2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ⟨0, hn⟩
      simpa [heq0] using hle
    linarith [vecL2Sq_nonneg (F *ᵥ z0)]
  have hQn_pd : Qn.PosDef := by
    have hQnT : Qnᵀ = Qn := by simp [Qn, Matrix.transpose_add, Matrix.transpose_mul]
    refine posDef_of_symm_pos hQnT fun z hz => ?_
    have hz_pos : 0 < vecL2Sq z := lt_of_le_of_ne (vecL2Sq_nonneg z) (fun h => hz (vecL2Sq_eq_zero.mp h.symm))
    exact lt_of_lt_of_le hz_pos (hQn_ge_l2 z)
  -- First-step dual feedback K and shifted-control contraction on Qn
  let K : Matrix (Fin p) (Fin n) ℝ := fun r c => F (⟨0, hn⟩, r) c
  let M : Matrix (Fin n) (Fin n) ℝ := G.A + Kᵀ * G.C
  have hMT : Mᵀ = Gd.A + Gd.B * K := by
    simp [M, Gd, Matrix.transpose_add, Matrix.transpose_mul]
  have hQn_decay : ∀ z0 : Fin n → ℝ,
      quadForm Qn (Mᵀ *ᵥ z0) ≤ quadForm Qn z0 - vecL2Sq z0 := by
    intro z0
    let w0 : Fin n × Fin p → ℝ := F *ᵥ z0
    let z1 : Fin n → ℝ := Mᵀ *ᵥ z0
    -- Define shifted control w' = (w0_1, ..., w0_{n-1}, 0)
    let w' : Fin n × Fin p → ℝ := fun ⟨j, r⟩ =>
      if hj : j.1 + 1 < n then w0 (⟨j.1 + 1, hj⟩, r) else 0
    -- Dual state sequence from z0 under w0
    let zseq : Fin (n + 1) → Fin n → ℝ := fun k =>
      Gd.A ^ k.1 *ᵥ z0 +
        ∑ r ∈ Finset.range k.1,
          if hr : r < n then (Gd.A ^ (k.1 - 1 - r) * Gd.B) *ᵥ (fun c => w0 (⟨r, hr⟩, c)) else 0
    have hz_eval : ∀ (k : Fin n), (fun c => (Mz *ᵥ z0 + Mw *ᵥ w0) (k, c)) = zseq k.castSucc := by
      intro k
      ext row
      simp only [Pi.add_apply, zseq, Fin.val_castSucc, Finset.sum_apply, Mz, Mw,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      congr 1
      have hfilt : ∑ j : Fin n, ∑ c : Fin p,
          (if h : j.1 < k.1 then (Gd.A ^ (k.1 - 1 - j.1) * Gd.B) row c else 0) * w0 (j, c) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1),
            ∑ c : Fin p, (Gd.A ^ (k.1 - 1 - j.1) * Gd.B) row c * w0 (j, c) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.1 < k.1 <;> simp [hj]
      rw [hfilt]
      refine (Finset.sum_nbij (fun r : ℕ => if hr : r < n then (⟨r, hr⟩ : Fin n) else ⟨0, hn⟩)
        (fun r hr => by
          have hr' : r < k.1 := Finset.mem_range.mp hr
          rw [dif_pos (by omega : r < n)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)
        (fun a ha b hb h => by
          have ha' : a < k.1 := Finset.mem_range.mp ha
          have hb' : b < k.1 := Finset.mem_range.mp hb
          dsimp only at h
          rw [dif_pos (by omega : a < n), dif_pos (by omega : b < n)] at h
          exact congrArg Fin.val h)
        (fun j hj => by
          refine ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, ?_⟩
          dsimp only; rw [dif_pos j.2])
        (fun r hr => by
          have hrn : r < n := by have := Finset.mem_range.mp hr; omega
          simp only [dif_pos hrn, Matrix.mulVec, dotProduct])).symm
    have hz1_eq : z1 = zseq ⟨1, by omega⟩ := by
      dsimp only [z1, zseq]
      rw [hMT, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, pow_one, Finset.sum_range_one, dif_pos hn]
      simp only [Nat.sub_self, pow_zero, Matrix.one_mul]
      congr 1
    have hzn0 : zseq ⟨n, by omega⟩ = 0 := by
      dsimp only [zseq]
      have hsum : (∑ r ∈ Finset.range n,
          if hr : r < n then (Gd.A ^ (n - 1 - r) * Gd.B) *ᵥ (fun c => w0 (⟨r, hr⟩, c)) else 0) =
          Gmat *ᵥ w0 := by
        ext row
        simp only [Finset.sum_apply, Gmat, ctrbRevMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [sum_fin_eq_sum_range_dite]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [dif_pos hjn, dif_pos hjn]
        simp [Matrix.mulVec, dotProduct]
      rw [hsum]
      dsimp only [w0]
      rw [Matrix.mulVec_mulVec, hGF, Matrix.neg_mulVec, add_neg_cancel]
    -- Shifted sequence zseq' k = zseq (k + 1) for k < n, and 0 for k = n
    have hstep_z : ∀ k : Fin n,
        zseq k.succ = Gd.A *ᵥ zseq k.castSucc + Gd.B *ᵥ (fun c => w0 (k, c)) := by
      intro k
      dsimp only [zseq]
      rw [Fin.val_succ, Fin.val_castSucc, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
        Finset.sum_range_succ, dif_pos k.2]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mulVec_sum]
      rw [add_assoc]; congr 1; congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r < k.1 := Finset.mem_range.mp hr
      rw [dif_pos (by omega : r < n), dif_pos (by omega : r < n),
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      have hexp : k.1 - 1 - r + 1 = k.1 - r := by omega
      rw [hexp]
    let zseq' : Fin (n + 1) → Fin n → ℝ := fun k =>
      if hk : k.1 < n then zseq ⟨k.1 + 1, by omega⟩ else 0
    have htraj' : IsStateTrajectory Gd (fun k c => w' (k, c))
        (fun k => Gd.C *ᵥ zseq' k.castSucc + Gd.D *ᵥ (fun c => w' (k, c))) zseq' := by
      refine ⟨fun k => ?_, fun _ => rfl⟩
      dsimp only [zseq', w']
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases hk : k.1 + 1 < n
      · rw [dif_pos hk, dif_pos k.2]
        have h1 := hstep_z ⟨k.1 + 1, hk⟩
        have hw : (fun c => if hj : k.1 + 1 < n then w0 (⟨k.1 + 1, hj⟩, c) else 0) =
            (fun c => w0 (⟨k.1 + 1, hk⟩, c)) := funext fun c => dif_pos hk
        rw [hw]; exact h1
      · have hkeq : k.1 + 1 = n := by omega
        rw [dif_neg hk, dif_pos k.2]
        have hz_end : zseq ⟨k.1 + 1, by omega⟩ = 0 := by
          have : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hkeq
          rw [this]; exact hzn0
        rw [hz_end, Matrix.mulVec_zero]
        have hw0' : (fun c => if hj : k.1 + 1 < n then w0 (⟨k.1 + 1, hj⟩, c) else 0) = 0 := by
          ext c; simp [hk]
        rw [hw0', Matrix.mulVec_zero, add_zero]
    have hz'0 : zseq' 0 = z1 := by
      dsimp only [zseq']; simp [hn, hz1_eq]
    have hGw' : Gmat *ᵥ w' = -(Gd.A ^ n *ᵥ z1) := by
      have hf := lti_state_formula htraj' n le_rfl
      have hzn' : zseq' ⟨n, by omega⟩ = 0 := by simp [zseq']
      rw [hzn', hz'0] at hf
      have hsum : (∑ r ∈ Finset.range n,
          if hr : r < n then (Gd.A ^ (n - 1 - r) * Gd.B) *ᵥ (fun c => w' (⟨r, hr⟩, c)) else 0) =
          Gmat *ᵥ w' := by
        ext row
        simp only [Finset.sum_apply, Gmat, ctrbRevMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        rw [sum_fin_eq_sum_range_dite]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [dif_pos hjn, dif_pos hjn]
        simp [Matrix.mulVec, dotProduct]
      rw [hsum] at hf
      exact eq_neg_of_add_eq_zero_right hf.symm
    have hz'_eval : ∀ k : Fin n, (fun c => (Mz *ᵥ z1 + Mw *ᵥ w') (k, c)) = zseq' k.castSucc := by
      intro k
      have hf := lti_state_formula htraj' k.1 (by omega)
      rw [hz'0] at hf
      ext row
      have hfr := congrFun hf row
      simp only [Pi.add_apply, Finset.sum_apply, Mz, Mw, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type] at hfr ⊢
      have hks : (⟨k.1, by omega⟩ : Fin (n + 1)) = k.castSucc := Fin.ext rfl
      rw [hks] at hfr
      rw [hfr]; congr 1
      have hfilt : ∑ j : Fin n, ∑ c : Fin p,
          (if h : j.1 < k.1 then (Gd.A ^ (k.1 - 1 - j.1) * Gd.B) row c else 0) * w' (j, c) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k.1),
            ∑ c : Fin p, (Gd.A ^ (k.1 - 1 - j.1) * Gd.B) row c * w' (j, c) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.1 < k.1 <;> simp [hj]
      rw [hfilt]
      refine (Finset.sum_nbij (fun r : ℕ => if hr : r < n then (⟨r, hr⟩ : Fin n) else ⟨0, hn⟩)
        (fun r hr => by
          have hr' : r < k.1 := Finset.mem_range.mp hr
          rw [dif_pos (by omega : r < n)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)
        (fun a ha b hb h => by
          have ha' : a < k.1 := Finset.mem_range.mp ha
          have hb' : b < k.1 := Finset.mem_range.mp hb
          dsimp only at h
          rw [dif_pos (by omega : a < n), dif_pos (by omega : b < n)] at h
          exact congrArg Fin.val h)
        (fun j hj => by
          refine ⟨j.1, Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, ?_⟩
          dsimp only; rw [dif_pos j.2])
        (fun r hr => by
          have hrn : r < n := by have := Finset.mem_range.mp hr; omega
          simp only [dif_pos hrn, Matrix.mulVec, dotProduct])).symm
    have hopt := hF_opt z1 w' hGw'
    rw [← hQn_eval z1] at hopt
    -- Compare q(z1, w') with q(z0, w0) - ‖z0‖^2
    have hsz : vecL2Sq (Mz *ᵥ z1 + Mw *ᵥ w') ≤ vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ w0) - vecL2Sq z0 := by
      have h1 : vecL2Sq (Mz *ᵥ z1 + Mw *ᵥ w') = ∑ k : Fin n, vecL2Sq (zseq' k.castSucc) := by
        simp only [vecL2Sq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun r _ => by rw [congrFun (hz'_eval k) r]
      have h2 : vecL2Sq (Mz *ᵥ z0 + Mw *ᵥ w0) = ∑ k : Fin n, vecL2Sq (zseq k.castSucc) := by
        simp only [vecL2Sq, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun r _ => by rw [congrFun (hz_eval k) r]
      rw [h1, h2]
      have hz0_eq : zseq 0 = z0 := by simp [zseq]
      have hsum_shift : ∑ k : Fin n, vecL2Sq (zseq' k.castSucc) =
          (∑ k : Fin n, vecL2Sq (zseq k.castSucc)) - vecL2Sq (zseq 0) := by
        rw [sum_fin_eq_sum_range_dite, sum_fin_eq_sum_range_dite]
        rw [show Finset.range n = Finset.range ((n - 1) + 1) from by congr 1; omega,
          Finset.sum_range_succ, Finset.sum_range_succ']
        have hlast : (if hk : n - 1 < n then vecL2Sq (zseq' (⟨n - 1, hk⟩ : Fin n).castSucc) else 0) = 0 := by
          rw [dif_pos (by omega)]
          have : zseq' (⟨n - 1, by omega⟩ : Fin n).castSucc = zseq ⟨n, by omega⟩ := by
            dsimp only [zseq']; simp only [Fin.val_castSucc]; rw [dif_pos (by omega)]
            congr 1; ext; dsimp; omega
          rw [this, hzn0, vecL2Sq_eq_zero.mpr rfl]
        rw [hlast, add_zero, dif_pos hn]
        have hbody : ∑ x ∈ Finset.range (n - 1),
            (if hk : x < n then vecL2Sq (zseq' (⟨x, hk⟩ : Fin n).castSucc) else 0) =
            ∑ x ∈ Finset.range (n - 1),
            (if hk : x + 1 < n then vecL2Sq (zseq (⟨x + 1, hk⟩ : Fin n).castSucc) else 0) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' : x < n - 1 := Finset.mem_range.mp hx
          rw [dif_pos (by omega), dif_pos (by omega)]
          dsimp only [zseq']; simp only [Fin.val_castSucc]; rw [dif_pos (by omega)]
          rfl
        have h0eq : (⟨0, hn⟩ : Fin n).castSucc = (0 : Fin (n + 1)) := Fin.ext rfl
        rw [hbody, h0eq]; ring
      rw [hsum_shift, hz0_eq]
    have hsw : vecL2Sq w' ≤ vecL2Sq w0 := by
      simp only [vecL2Sq, Fintype.sum_prod_type]
      rw [sum_fin_eq_sum_range_dite, sum_fin_eq_sum_range_dite]
      rw [show Finset.range n = Finset.range ((n - 1) + 1) from by congr 1; omega,
        Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : (if hj : n - 1 < n then ∑ r : Fin p, (w' (⟨n - 1, hj⟩, r)) ^ 2 else 0) = 0 := by
        rw [dif_pos (by omega)]
        refine Finset.sum_eq_zero fun r _ => by dsimp [w']; rw [dif_neg (by omega)]; norm_num
      rw [hlast, add_zero]
      have hbody : ∑ x ∈ Finset.range (n - 1),
          (if hj : x < n then ∑ r : Fin p, (w' (⟨x, hj⟩, r)) ^ 2 else 0) =
          ∑ x ∈ Finset.range (n - 1),
          (if hj : x + 1 < n then ∑ r : Fin p, (w0 (⟨x + 1, hj⟩, r)) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx' : x < n - 1 := Finset.mem_range.mp hx
        rw [dif_pos (by omega), dif_pos (by omega)]
        refine Finset.sum_congr rfl fun r _ => by dsimp [w']; rw [dif_pos (by omega)]
      rw [hbody]
      have h0_nn : 0 ≤ (if hj : 0 < n then ∑ r : Fin p, (w0 (⟨0, hj⟩, r)) ^ 2 else 0) := by
        rw [dif_pos hn]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [hQn_eval z0]
    linarith
  exact ⟨Qn, K, hQn_pd, hQn_ge_l2, hQn_decay⟩

-- Existence of an IOSS Lyapunov matrix P > 0 for every observable LTI system (A, B, C, D)
private lemma exists_ioss_lyapunov_of_observable {n m p : ℕ} {G : LTISystem n m p}
    (hn : 0 < n) (hobs : IsObservable G) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ) (c1 c2 : ℝ),
      P.PosDef ∧ 0 < c1 ∧ 0 < c2 ∧
      ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
        quadForm P (G.A *ᵥ x + G.B *ᵥ u) - quadForm P x ≤
          -(1 / 2 : ℝ) * vecL2Sq x + c1 * vecL2Sq u + c2 * vecL2Sq (G.C *ᵥ x + G.D *ᵥ u) := by
  obtain ⟨Qn, K, hQn_pd, hQn_ge_l2, hQn_decay⟩ := dual_deadbeat_lqr_qn hn hobs
  let M : Matrix (Fin n) (Fin n) ℝ := G.A + Kᵀ * G.C
  -- Convert Qn decay to Qn⁻¹ decay on M = A + K^T C
  have hQmax_pos : 0 < matMaxEig Qn := matMaxEig_pos hQn_pd
  have hQmax_ge1 : 1 ≤ matMaxEig Qn := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, hv⟩ := unitSphere_nonempty (ι := Fin n)
    have h1 := hQn_ge_l2 v
    have h2 := quadForm_le_matMaxEig Qn v
    rw [hv] at h1
    rw [hv, mul_one] at h2
    linarith
  let α_rate : ℝ := 1 - (matMaxEig Qn)⁻¹
  have hα_nn : 0 ≤ α_rate := by
    dsimp only [α_rate]
    have : (matMaxEig Qn)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQmax_ge1
    linarith
  have hα_lt1 : α_rate < 1 := by
    dsimp only [α_rate]; linarith [inv_pos.mpr hQmax_pos]
  have hcon_T : ∀ z : Fin n → ℝ, quadForm Qn (Mᵀ *ᵥ z) ≤ α_rate * quadForm Qn z := by
    intro z
    have hd := hQn_decay z
    have hle := quadForm_le_matMaxEig Qn z
    have hinv : (matMaxEig Qn)⁻¹ * quadForm Qn z ≤ vecL2Sq z := by
      have h := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hQmax_pos).le
      rw [← mul_assoc, inv_mul_cancel₀ hQmax_pos.ne', one_mul] at h
      exact h
    dsimp only [α_rate]
    linarith
  have hcon_inv := inv_contraction_of_transpose_contraction hQn_pd hcon_T
  -- Choose η > 0 and scale P = s • Qn⁻¹
  let η : ℝ := (1 - α_rate) / (2 * (α_rate + 1))
  have hη_pos : 0 < η := div_pos (by linarith) (by linarith)
  have h1ηα : (1 + η) * α_rate < 1 := by
    dsimp only [η]
    have hden : 0 < 2 * (α_rate + 1) := by linarith
    have hdiff : 1 - (1 + (1 - α_rate) / (2 * (α_rate + 1))) * α_rate =
        (1 - α_rate) * (α_rate + 2) / (2 * (α_rate + 1)) := by
      field_simp [hden.ne']; ring
    have hpos : 0 < (1 - α_rate) * (α_rate + 2) / (2 * (α_rate + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) hden
    linarith
  have hQinv_pd : Qn⁻¹.PosDef := posDef_inv hQn_pd
  have hmin_inv : 0 < matMinEig Qn⁻¹ := matMinEig_pos hQinv_pd
  let s : ℝ := 1 / ((1 - (1 + η) * α_rate) * matMinEig Qn⁻¹)
  have hs_pos : 0 < s := div_pos zero_lt_one (mul_pos (by linarith) hmin_inv)
  let P : Matrix (Fin n) (Fin n) ℝ := s • Qn⁻¹
  have hP_pd : P.PosDef := by
    have hPT : Pᵀ = P := by
      have hQT : Qn⁻¹ᵀ = Qn⁻¹ := posDef_transpose_eq hQinv_pd
      simp [P, Matrix.transpose_smul, hQT]
    refine posDef_of_symm_pos hPT fun x hx => ?_
    have hpos := posDef_pos_vec hQinv_pd hx
    have heq : quadForm P x = s * quadForm Qn⁻¹ x := by
      simp [quadForm, P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heq]; exact mul_pos hs_pos hpos
  let Btilde : Matrix (Fin n) (Fin m) ℝ := G.B + Kᵀ * G.D
  let c1 : ℝ := 2 * (1 + η⁻¹) * matMaxEig P * matOpNorm2Sq Btilde + 1
  let c2 : ℝ := 2 * (1 + η⁻¹) * matMaxEig P * matOpNorm2Sq Kᵀ + 1
  have hc1_pos : 0 < c1 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [inv_pos.mpr hη_pos]))
        (matMaxEig_pos hP_pd).le) (matOpNorm2Sq_nonneg Btilde)) zero_lt_one
  have hc2_pos : 0 < c2 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [inv_pos.mpr hη_pos]))
        (matMaxEig_pos hP_pd).le) (matOpNorm2Sq_nonneg Kᵀ)) zero_lt_one
  refine ⟨P, c1, c2, hP_pd, hc1_pos, hc2_pos, fun x u => ?_⟩
  let y : Fin p → ℝ := G.C *ᵥ x + G.D *ᵥ u
  have hdecomp : G.A *ᵥ x + G.B *ᵥ u = M *ᵥ x + (Btilde *ᵥ u + (-Kᵀ) *ᵥ y) := by
    dsimp only [M, Btilde, y]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, neg_add]
    abel
  rw [hdecomp]
  have hyoung := quadForm_add_young hP_pd hη_pos (M *ᵥ x) (Btilde *ᵥ u + (-Kᵀ) *ᵥ y)
  have hPM : quadForm P (M *ᵥ x) ≤ α_rate * quadForm P x := by
    have heq : ∀ v, quadForm P v = s * quadForm Qn⁻¹ v := fun v => by
      simp [quadForm, P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heq, heq]
    have hm := mul_le_mul_of_nonneg_left (hcon_inv x) hs_pos.le
    linarith
  have hPx_lb : s * matMinEig Qn⁻¹ * vecL2Sq x ≤ quadForm P x := by
    have heq : quadForm P x = s * quadForm Qn⁻¹ x := by
      simp [quadForm, P, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (matMinEig_le_quadForm Qn⁻¹ x) hs_pos.le
  have hdecay_x : (1 + η) * quadForm P (M *ᵥ x) - quadForm P x ≤ -(1 / 2 : ℝ) * vecL2Sq x := by
    have h1 : (1 + η) * quadForm P (M *ᵥ x) - quadForm P x ≤
        -(1 - (1 + η) * α_rate) * quadForm P x := by
      have hm := mul_le_mul_of_nonneg_left hPM (by linarith : 0 ≤ 1 + η)
      linarith
    have h2 : (1 - (1 + η) * α_rate) * (s * matMinEig Qn⁻¹) = 1 := by
      dsimp only [s]; field_simp [(show 1 - (1 + η) * α_rate ≠ 0 by linarith), hmin_inv.ne']
    have h3 : vecL2Sq x ≤ (1 - (1 + η) * α_rate) * quadForm P x := by
      have hm := mul_le_mul_of_nonneg_left hPx_lb (show 0 ≤ 1 - (1 + η) * α_rate by linarith)
      rw [← mul_assoc, h2, one_mul] at hm
      exact hm
    linarith [vecL2Sq_nonneg x]
  have hpert : (1 + η⁻¹) * quadForm P (Btilde *ᵥ u + (-Kᵀ) *ᵥ y) ≤
      c1 * vecL2Sq u + c2 * vecL2Sq y := by
    have hPmax := quadForm_le_matMaxEig P (Btilde *ᵥ u + (-Kᵀ) *ᵥ y)
    have hsum2 := vecL2Sq_add_le (Btilde *ᵥ u) ((-Kᵀ) *ᵥ y)
    have hneg : vecL2Sq ((-Kᵀ) *ᵥ y) = vecL2Sq (Kᵀ *ᵥ y) := by
      rw [Matrix.neg_mulVec, vecL2Sq_neg]
    rw [hneg] at hsum2
    have hb1 := vecL2Sq_mulVec_le Btilde u
    have hb2 := vecL2Sq_mulVec_le Kᵀ y
    have h1η_nn : 0 ≤ 1 + η⁻¹ := by linarith [inv_pos.mpr hη_pos]
    have hPmax_pos := matMaxEig_pos hP_pd
    have h3 : quadForm P (Btilde *ᵥ u + (-Kᵀ) *ᵥ y) ≤
        matMaxEig P * (2 * matOpNorm2Sq Btilde * vecL2Sq u + 2 * matOpNorm2Sq Kᵀ * vecL2Sq y) := by
      calc quadForm P (Btilde *ᵥ u + (-Kᵀ) *ᵥ y)
          ≤ matMaxEig P * vecL2Sq (Btilde *ᵥ u + (-Kᵀ) *ᵥ y) := hPmax
        _ ≤ matMaxEig P * (2 * vecL2Sq (Btilde *ᵥ u) + 2 * vecL2Sq (Kᵀ *ᵥ y)) :=
            mul_le_mul_of_nonneg_left hsum2 hPmax_pos.le
        _ ≤ matMaxEig P * (2 * (matOpNorm2Sq Btilde * vecL2Sq u) + 2 * (matOpNorm2Sq Kᵀ * vecL2Sq y)) :=
            mul_le_mul_of_nonneg_left (by linarith) hPmax_pos.le
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_left h3 h1η_nn
    dsimp only [c1, c2]
    nlinarith [vecL2Sq_nonneg u, vecL2Sq_nonneg y]
  linarith

private lemma nomOptVal_le_of_feas {N n m p L : ℕ}
    {ud : Fin N → Fin m → ℝ} {yd : Fin N → Fin p → ℝ}
    {U : Set (Fin m → ℝ)} {Y : Set (Fin p → ℝ)}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {u_past : Fin n → Fin m → ℝ} {y_past : Fin n → Fin p → ℝ}
    (hR : R.PosDef) (hQ : Q.PosDef)
    {α : Fin (N - (L + n) + 1) → ℝ} {ubar : Fin (L + n) → Fin m → ℝ} {ybar : Fin (L + n) → Fin p → ℝ}
    (hf : NomMPCFeas L ud yd U Y u_past y_past α ubar ybar) :
    nomOptVal L ud yd U Y R Q u_past y_past ≤ nomCost L R Q ubar ybar := by
  refine csInf_le ⟨0, ?_⟩ ⟨α, ubar, ybar, hf, rfl⟩
  rintro c ⟨_, u', y', _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => add_nonneg (quadForm_nonneg_of_posDef hR _)
    (quadForm_nonneg_of_posDef hQ _)

private lemma nomOptVal_eq_of_opt {N n m p L : ℕ}
    {ud : Fin N → Fin m → ℝ} {yd : Fin N → Fin p → ℝ}
    {U : Set (Fin m → ℝ)} {Y : Set (Fin p → ℝ)}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {u_past : Fin n → Fin m → ℝ} {y_past : Fin n → Fin p → ℝ}
    {α : Fin (N - (L + n) + 1) → ℝ} {ubar : Fin (L + n) → Fin m → ℝ} {ybar : Fin (L + n) → Fin p → ℝ}
    (hopt : IsNomMPCOpt L ud yd U Y R Q u_past y_past α ubar ybar) :
    nomOptVal L ud yd U Y R Q u_past y_past = nomCost L R Q ubar ybar := by
  have hleast : IsLeast {c : ℝ | ∃ α' u' y',
      NomMPCFeas L ud yd U Y u_past y_past α' u' y' ∧ c = nomCost L R Q u' y'}
      (nomCost L R Q ubar ybar) :=
    ⟨⟨α, ubar, ybar, hopt.1, rfl⟩, fun _ ⟨α', u', y', hf', hc⟩ => hc ▸ hopt.2 α' u' y' hf'⟩
  exact hleast.csInf_eq

private lemma nomOptVal_nonneg {N n m p L : ℕ}
    {ud : Fin N → Fin m → ℝ} {yd : Fin N → Fin p → ℝ}
    {U : Set (Fin m → ℝ)} {Y : Set (Fin p → ℝ)}
    {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {u_past : Fin n → Fin m → ℝ} {y_past : Fin n → Fin p → ℝ}
    (hR : R.PosDef) (hQ : Q.PosDef) :
    0 ≤ nomOptVal L ud yd U Y R Q u_past y_past := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨_, u', y', _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => add_nonneg (quadForm_nonneg_of_posDef hR _)
    (quadForm_nonneg_of_posDef hQ _)

private lemma robOptVal_nonneg {N n m p L : ℕ}
    {ud : Fin N → Fin m → ℝ} {ytilde_d : Fin N → Fin p → ℝ}
    {U : Set (Fin m → ℝ)} {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {lam_α lam_σ εbar : ℝ}
    {u_past : Fin n → Fin m → ℝ} {ytilde_past : Fin n → Fin p → ℝ}
    (hR : R.PosDef) (hQ : Q.PosDef) (hlam_α : 0 ≤ lam_α) (hlam_σ : 0 ≤ lam_σ) (hε : 0 ≤ εbar) :
    0 ≤ robOptVal L ud ytilde_d U R Q lam_α lam_σ εbar u_past ytilde_past := by
  refine Real.sInf_nonneg ?_
  rintro c ⟨α', σ', u', y', _, rfl⟩
  unfold robCost
  have h1 : 0 ≤ ∑ k : Fin L, stageCost R Q (u' ⟨n + k.1, by omega⟩) (y' ⟨n + k.1, by omega⟩) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (quadForm_nonneg_of_posDef hR _)
      (quadForm_nonneg_of_posDef hQ _)
  have h2 : 0 ≤ lam_α * εbar * vecL2Sq α' :=
    mul_nonneg (mul_nonneg hlam_α hε) (vecL2Sq_nonneg _)
  have h3 : 0 ≤ lam_σ * vecL2Sq (Function.uncurry σ') :=
    mul_nonneg hlam_σ (vecL2Sq_nonneg _)
  linarith

private lemma robOptVal_le_of_feas {N n m p L : ℕ}
    {ud : Fin N → Fin m → ℝ} {ytilde_d : Fin N → Fin p → ℝ}
    {U : Set (Fin m → ℝ)} {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {lam_α lam_σ εbar : ℝ}
    {u_past : Fin n → Fin m → ℝ} {ytilde_past : Fin n → Fin p → ℝ}
    (hR : R.PosDef) (hQ : Q.PosDef) (hlam_α : 0 ≤ lam_α) (hlam_σ : 0 ≤ lam_σ) (hε : 0 ≤ εbar)
    {α : Fin (N - (L + n) + 1) → ℝ} {σ : Fin (L + n) → Fin p → ℝ}
    {ubar : Fin (L + n) → Fin m → ℝ} {ybar : Fin (L + n) → Fin p → ℝ}
    (hf : RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α σ ubar ybar) :
    robOptVal L ud ytilde_d U R Q lam_α lam_σ εbar u_past ytilde_past ≤
      robCost L R Q lam_α lam_σ εbar α σ ubar ybar := by
  refine csInf_le ⟨0, ?_⟩ ⟨α, σ, ubar, ybar, hf, rfl⟩
  rintro c ⟨α', σ', u', y', _, rfl⟩
  unfold robCost
  have h1 : 0 ≤ ∑ k : Fin L, stageCost R Q (u' ⟨n + k.1, by omega⟩) (y' ⟨n + k.1, by omega⟩) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (quadForm_nonneg_of_posDef hR _)
      (quadForm_nonneg_of_posDef hQ _)
  have h2 : 0 ≤ lam_α * εbar * vecL2Sq α' := mul_nonneg (mul_nonneg hlam_α hε) (vecL2Sq_nonneg _)
  have h3 : 0 ≤ lam_σ * vecL2Sq (Function.uncurry σ') := mul_nonneg hlam_σ (vecL2Sq_nonneg _)
  linarith

private lemma robOptVal_eq_of_opt {N n m p L : ℕ}
    {ud : Fin N → Fin m → ℝ} {ytilde_d : Fin N → Fin p → ℝ}
    {U : Set (Fin m → ℝ)} {R : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin p) (Fin p) ℝ}
    {lam_α lam_σ εbar : ℝ}
    {u_past : Fin n → Fin m → ℝ} {ytilde_past : Fin n → Fin p → ℝ}
    {α : Fin (N - (L + n) + 1) → ℝ} {σ : Fin (L + n) → Fin p → ℝ}
    {ubar : Fin (L + n) → Fin m → ℝ} {ybar : Fin (L + n) → Fin p → ℝ}
    (hopt : IsRobMPCOpt L ud ytilde_d U R Q lam_α lam_σ εbar u_past ytilde_past α σ ubar ybar) :
    robOptVal L ud ytilde_d U R Q lam_α lam_σ εbar u_past ytilde_past =
      robCost L R Q lam_α lam_σ εbar α σ ubar ybar := by
  have hleast : IsLeast {c : ℝ | ∃ α' σ' u' y',
      RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α' σ' u' y' ∧
      c = robCost L R Q lam_α lam_σ εbar α' σ' u' y'}
      (robCost L R Q lam_α lam_σ εbar α σ ubar ybar) :=
    ⟨⟨α, σ, ubar, ybar, hopt.1, rfl⟩,
      fun _ ⟨α', σ', u', y', hf', hc⟩ => hc ▸ hopt.2 α' σ' u' y' hf'⟩
  exact hleast.csInf_eq

-- ============================================================================
-- Part 4: Complete Proofs of All 6 Claims (prove_claim_1 .. prove_claim_6)
-- ============================================================================

-- Proof of Claim 1: Theorem 1 (Willems' Fundamental Lemma)
theorem prove_claim_1 : claim_1 := by
  intro n m p N L G ud yd ubar ybar hmin htraj_d hpe
  obtain ⟨xd, hxd⟩ := htraj_d
  have hLN : L ≤ N := by have := hpe.1; omega
  constructor
  · rintro ⟨xbar, hxbar⟩
    have hres := willems_hux_rightInv_apply hmin.1 hxd hpe ubar ybar xbar hxbar
    exact ⟨_, hres.1, hres.2⟩
  · rintro ⟨α, hu, hy⟩
    obtain ⟨xα, htraj_α⟩ : ∃ x, IsStateTrajectory G
        (fun k c => (hankelMat L ud *ᵥ α) (k, c))
        (fun k c => (hankelMat L yd *ᵥ α) (k, c)) x :=
      ⟨_, lti_hankel_isStateTrajectory hLN hxd α⟩
    have hu_fn : (fun k c => (hankelMat L ud *ᵥ α) (k, c)) = ubar := by
      ext k c; exact congrFun hu (k, c)
    have hy_fn : (fun k c => (hankelMat L yd *ᵥ α) (k, c)) = ybar := by
      ext k c; exact congrFun hy (k, c)
    rw [hu_fn, hy_fn] at htraj_α
    exact ⟨xα, htraj_α⟩

-- Proof of Claim 2: Theorem 2 (Nominal Data-Driven MPC)
theorem prove_claim_2 : claim_2 := by
  intro n m p N L G ud yd U Y R Q cu hn hmin htraj_d hU_cl hY_cl hU0 hY0 hR hQ hcu
    hquad hpe hL
  have h0U : (0 : Fin m → ℝ) ∈ U := interior_subset hU0
  have h0Y : (0 : Fin p → ℝ) ∈ Y := interior_subset hY0
  obtain ⟨xd, hxd⟩ := htraj_d
  obtain ⟨P, c1, c2, hP, hc1, hc2, hioss⟩ := exists_ioss_lyapunov_of_observable hn hmin.2
  let lam_minQR : ℝ := min (matMinEig R) (matMinEig Q)
  have hlam_minQR_pos : 0 < lam_minQR := lt_min (matMinEig_pos hR) (matMinEig_pos hQ)
  let γ : ℝ := lam_minQR / max c1 c2
  have hγ_pos : 0 < γ := div_pos hlam_minQR_pos (lt_of_lt_of_le hc1 (le_max_left _ _))
  have hγc1 : γ * c1 ≤ matMinEig R := by
    dsimp only [γ, lam_minQR]
    have hm : 0 < max c1 c2 := lt_of_lt_of_le hc1 (le_max_left _ _)
    have h1 : c1 / max c1 c2 ≤ 1 := (div_le_one hm).mpr (le_max_left _ _)
    have h2 : min (matMinEig R) (matMinEig Q) ≤ matMinEig R := min_le_left _ _
    have h3 : min (matMinEig R) (matMinEig Q) / max c1 c2 * c1 =
        min (matMinEig R) (matMinEig Q) * (c1 / max c1 c2) := by ring
    rw [h3]
    nlinarith [matMinEig_pos hR, matMinEig_pos hQ]
  have hγc2 : γ * c2 ≤ matMinEig Q := by
    dsimp only [γ, lam_minQR]
    have hm : 0 < max c1 c2 := lt_of_lt_of_le hc1 (le_max_left _ _)
    have h1 : c2 / max c1 c2 ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
    have h2 : min (matMinEig R) (matMinEig Q) ≤ matMinEig Q := min_le_right _ _
    have h3 : min (matMinEig R) (matMinEig Q) / max c1 c2 * c2 =
        min (matMinEig R) (matMinEig Q) * (c2 / max c1 c2) := by ring
    rw [h3]
    nlinarith [matMinEig_pos hR, matMinEig_pos hQ]
  have hPmin_pos : 0 < matMinEig P := matMinEig_pos hP
  have hPmax_pos : 0 < matMaxEig P := matMaxEig_pos hP
  let a_lo : ℝ := γ * matMinEig P
  let a_hi : ℝ := cu + γ * matMaxEig P
  have halo_pos : 0 < a_lo := mul_pos hγ_pos hPmin_pos
  have hahi_pos : 0 < a_hi := by dsimp only [a_hi]; linarith [mul_pos hγ_pos hPmax_pos]
  let η : ℝ := min (γ / (2 * a_hi)) (1 / 2 : ℝ)
  have hη_pos : 0 < η := lt_min (div_pos hγ_pos (by linarith)) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have h1mη_pos : 0 < 1 - η := by linarith
  have h1mη_lt1 : 1 - η < 1 := by linarith
  let C : ℝ := Real.sqrt (a_hi / a_lo)
  let ρ : ℝ := Real.sqrt (1 - η)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (div_pos hahi_pos halo_pos)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1mη_pos
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    calc Real.sqrt (1 - η) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1mη_pos.le h1mη_lt1
      _ = 1 := Real.sqrt_one
  refine ⟨C, ρ, hC_pos, hρ_pos, hρ_lt1, fun u y x hcl hfeas0 => ?_⟩
  have hLN : L + n ≤ N := by have := hpe.1; omega
  have hpe_Ln : IsPersistentlyExciting ((L + n) + n) ud := by
    have heq : (L + n) + n = L + 2 * n := by omega
    rw [heq]; exact hpe
  -- Single-step feasibility, constraint satisfaction, and cost decrease
  have hstep : ∀ t : ℕ, IsNomMPCFeasible L ud yd U Y (pastWindow n u t) (pastWindow n y t) →
      IsNomMPCFeasible L ud yd U Y (pastWindow n u (t + 1)) (pastWindow n y (t + 1)) ∧
      (u (t + n) ∈ U ∧ y (t + n) ∈ Y) ∧
      nomOptVal L ud yd U Y R Q (pastWindow n u (t + 1)) (pastWindow n y (t + 1)) ≤
        nomOptVal L ud yd U Y R Q (pastWindow n u t) (pastWindow n y t) -
          stageCost R Q (u (t + n)) (y (t + n)) := by
    intro t hft
    obtain ⟨αs, us, ys, hopt, hu_app⟩ := hcl.2.2 t hft
    have hfs := hopt.1
    have htraj_s := lti_hankel_isStateTrajectory hLN hxd αs
    let xs : Fin (L + n + 1) → Fin n → ℝ :=
      fun k i => ∑ j : Fin (N - (L + n) + 1), αs j * xd ⟨k.1 + j.1, by omega⟩ i
    have htraj_us : IsStateTrajectory G us ys xs := by
      have hu_fn : (fun k c => (hankelMat (L + n) ud *ᵥ αs) (k, c)) = us := by
        ext k c; exact congrFun hfs.1 (k, c)
      have hy_fn : (fun k c => (hankelMat (L + n) yd *ᵥ αs) (k, c)) = ys := by
        ext k c; exact congrFun hfs.2.1 (k, c)
      simpa only [hu_fn, hy_fn] using htraj_s
    -- Match initial n-step trajectory to identify xs n = x (t + n)
    have hinit_s : IsStateTrajectory G (pastWindow n u t) (pastWindow n y t)
        (fun k : Fin (n + 1) => xs ⟨k.1, by omega⟩) := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have h1 := htraj_us.1 ⟨k.1, by omega⟩
        rw [(hfs.2.2.1 k).1] at h1
        exact h1
      · have h1 := htraj_us.2 ⟨k.1, by omega⟩
        rw [(hfs.2.2.1 k).1, (hfs.2.2.1 k).2] at h1
        exact h1
    have hinit_cl : IsStateTrajectory G (pastWindow n u t) (pastWindow n y t)
        (fun k : Fin (n + 1) => x (t + k.1)) := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · simpa [pastWindow, Nat.add_assoc] using hcl.1 (t + k.1)
      · exact hcl.2.1 (t + k.1)
    have hinit_eq := lti_obs_state_unique hmin.2 hinit_s hinit_cl
    have hxn_eq : xs ⟨n, by omega⟩ = x (t + n) := congrFun hinit_eq ⟨n, by omega⟩
    -- At step t + n: u and y match us n, ys n and satisfy constraints
    have hy_app : y (t + n) = ys ⟨n, by omega⟩ := by
      have h1 := hcl.2.1 (t + n)
      have h2 := htraj_us.2 ⟨n, by omega⟩
      rw [h1, ← hxn_eq, hu_app]; exact h2.symm
    have hcon_t : u (t + n) ∈ U ∧ y (t + n) ∈ Y := by
      rw [hu_app, hy_app]
      exact hfs.2.2.2.2 ⟨0, by omega⟩
    -- Terminal n-step zero trajectory forces xs (L + n) = 0
    have hterm_s : IsStateTrajectory G (fun _ : Fin n => (0 : Fin m → ℝ)) (fun _ : Fin n => (0 : Fin p → ℝ))
        (fun k : Fin (n + 1) => xs ⟨L + k.1, by omega⟩) := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · have h1 := htraj_us.1 ⟨L + k.1, by omega⟩
        rw [(hfs.2.2.2.1 k).1] at h1
        simpa [Nat.add_assoc] using h1
      · have h1 := htraj_us.2 ⟨L + k.1, by omega⟩
        rw [(hfs.2.2.2.1 k).1, (hfs.2.2.2.1 k).2] at h1
        exact h1
    have hterm_0 : IsStateTrajectory G (fun _ : Fin n => (0 : Fin m → ℝ)) (fun _ : Fin n => (0 : Fin p → ℝ))
        (fun _ : Fin (n + 1) => (0 : Fin n → ℝ)) := by
      refine ⟨fun _ => by simp, fun _ => by simp⟩
    have hterm_eq := lti_obs_state_unique hmin.2 hterm_s hterm_0
    have hx_end0 : xs ⟨L + n, by omega⟩ = 0 := congrFun hterm_eq ⟨n, by omega⟩
    -- Construct shifted candidate (u', y', x') of length L + n
    let u' : Fin (L + n) → Fin m → ℝ := fun k =>
      if hk : k.1 + 1 < L + n then us ⟨k.1 + 1, hk⟩ else 0
    let y' : Fin (L + n) → Fin p → ℝ := fun k =>
      if hk : k.1 + 1 < L + n then ys ⟨k.1 + 1, hk⟩ else 0
    let x' : Fin (L + n + 1) → Fin n → ℝ := fun k =>
      if hk : k.1 < L + n then xs ⟨k.1 + 1, by omega⟩ else 0
    have htraj' : IsStateTrajectory G u' y' x' := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · dsimp only [x', u']
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases hk : k.1 + 1 < L + n
        · rw [dif_pos hk, dif_pos k.2, dif_pos hk]
          exact htraj_us.1 ⟨k.1 + 1, hk⟩
        · have hkeq : k.1 + 1 = L + n := by omega
          rw [dif_neg hk, dif_pos k.2, dif_neg hk]
          have hxs_end : xs ⟨k.1 + 1, by omega⟩ = 0 := by
            have : (⟨k.1 + 1, by omega⟩ : Fin (L + n + 1)) = ⟨L + n, by omega⟩ := Fin.ext hkeq
            rw [this]; exact hx_end0
          rw [hxs_end]; simp
      · dsimp only [y', x', u']
        simp only [Fin.val_castSucc]
        by_cases hk : k.1 + 1 < L + n
        · rw [dif_pos hk, dif_pos k.2, dif_pos hk]
          exact htraj_us.2 ⟨k.1 + 1, hk⟩
        · have hkeq : k.1 + 1 = L + n := by omega
          rw [dif_neg hk, dif_pos k.2, dif_neg hk]
          have hxs_end : xs ⟨k.1 + 1, by omega⟩ = 0 := by
            have : (⟨k.1 + 1, by omega⟩ : Fin (L + n + 1)) = ⟨L + n, by omega⟩ := Fin.ext hkeq
            rw [this]; exact hx_end0
          rw [hxs_end]; simp
    have hwill := willems_hux_rightInv_apply hmin.1 hxd hpe_Ln u' y' x' htraj'
    let α' : Fin (N - (L + n) + 1) → ℝ :=
      rightPseudoInv (huxMat (L + n) ud xd) *ᵥ Sum.elim (Function.uncurry u') (x' 0)
    have hfeas' : NomMPCFeas L ud yd U Y (pastWindow n u (t + 1)) (pastWindow n y (t + 1)) α' u' y' := by
      refine ⟨hwill.1, hwill.2, fun k => ?_, fun k => ?_, fun k => ?_⟩
      · dsimp only [u', y', pastWindow]
        rw [dif_pos (by omega : k.1 + 1 < L + n), dif_pos (by omega : k.1 + 1 < L + n)]
        by_cases hk : k.1 + 1 < n
        · have hp := hfs.2.2.1 ⟨k.1 + 1, hk⟩
          have hidx : t + 1 + k.1 = t + (k.1 + 1) := by omega
          rw [hidx]; exact hp
        · have hkeq : k.1 + 1 = n := by omega
          have hidx1 : (⟨k.1 + 1, by omega⟩ : Fin (L + n)) = ⟨n, by omega⟩ := Fin.ext hkeq
          have hidx2 : t + 1 + k.1 = t + n := by omega
          rw [hidx1, hidx2, ← hu_app, ← hy_app]
          exact ⟨rfl, rfl⟩
      · dsimp only [u', y']
        by_cases hk : L + k.1 + 1 < L + n
        · rw [dif_pos hk, dif_pos hk]
          have hp := hfs.2.2.2.1 ⟨k.1 + 1, by omega⟩
          have hidx : (⟨L + k.1 + 1, hk⟩ : Fin (L + n)) = ⟨L + (k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hp
        · rw [dif_neg hk, dif_neg hk]; exact ⟨rfl, rfl⟩
      · dsimp only [u', y']
        by_cases hk : n + k.1 + 1 < L + n
        · rw [dif_pos hk, dif_pos hk]
          have hp := hfs.2.2.2.2 ⟨k.1 + 1, by omega⟩
          have hidx : (⟨n + k.1 + 1, hk⟩ : Fin (L + n)) = ⟨n + (k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]; exact hp
        · rw [dif_neg hk, dif_neg hk]; exact ⟨h0U, h0Y⟩
    -- Compute cost of shifted candidate
    have hcost_shift : nomCost L R Q u' y' = nomCost L R Q us ys - stageCost R Q (u (t + n)) (y (t + n)) := by
      unfold nomCost
      rw [sum_fin_eq_sum_range_dite, sum_fin_eq_sum_range_dite]
      rw [show Finset.range L = Finset.range ((L - 1) + 1) from by congr 1; omega,
        Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast : (if hk : L - 1 < L then
          stageCost R Q (u' ⟨n + (L - 1), by omega⟩) (y' ⟨n + (L - 1), by omega⟩) else 0) = 0 := by
        rw [dif_pos (by omega)]
        dsimp only [u', y']
        rw [dif_neg (by omega), dif_neg (by omega)]
        simp [stageCost, quadForm]
      have hfirst : (if hk : 0 < L then
          stageCost R Q (us ⟨n + 0, by omega⟩) (ys ⟨n + 0, by omega⟩) else 0) =
          stageCost R Q (u (t + n)) (y (t + n)) := by
        simp only [Nat.add_zero]
        rw [dif_pos (by omega), hu_app, hy_app]
      have hbody : ∑ k ∈ Finset.range (L - 1),
          (if hk : k < L then
            stageCost R Q (u' ⟨n + k, by omega⟩) (y' ⟨n + k, by omega⟩) else 0) =
          ∑ k ∈ Finset.range (L - 1),
          (if hk : k + 1 < L then
            stageCost R Q (us ⟨n + (k + 1), by omega⟩) (ys ⟨n + (k + 1), by omega⟩) else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k < L - 1 := Finset.mem_range.mp hk
        rw [dif_pos (by omega), dif_pos (by omega)]
        dsimp only [u', y']
        rw [dif_pos (by omega), dif_pos (by omega)]
        have hidx : (⟨n + k + 1, by omega⟩ : Fin (L + n)) = ⟨n + (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
      rw [hlast, add_zero, hfirst, hbody]; ring
    have hopt_le := nomOptVal_le_of_feas hR hQ hfeas'
    have hopt_eq := nomOptVal_eq_of_opt hopt
    refine ⟨⟨α', u', y', hfeas'⟩, hcon_t, ?_⟩
    linarith
  -- Induction for (i) and (ii)
  have hfeas_all : ∀ t : ℕ, IsNomMPCFeasible L ud yd U Y (pastWindow n u t) (pastWindow n y t) := by
    intro t
    induction t with
    | zero => exact hfeas0
    | succ t ih => exact (hstep t ih).1
  have hcon_all : ∀ t : ℕ, u (t + n) ∈ U ∧ y (t + n) ∈ Y := fun t => (hstep t (hfeas_all t)).2.1
  -- (iii) Lyapunov exponential decay
  let V : ℕ → ℝ := fun t =>
    nomOptVal L ud yd U Y R Q (pastWindow n u t) (pastWindow n y t) + γ * quadForm P (x (t + n))
  have hV_lb : ∀ t : ℕ, a_lo * vecL2Sq (x (t + n)) ≤ V t := fun t => by
    dsimp only [V, a_lo]
    have hJ := nomOptVal_nonneg (L := L) (ud := ud) (yd := yd) (U := U) (Y := Y)
      (u_past := pastWindow n u t) (y_past := pastWindow n y t) hR hQ
    have hP_le := matMinEig_le_quadForm P (x (t + n))
    nlinarith
  have hV_ub : ∀ t : ℕ, V t ≤ a_hi * vecL2Sq (x (t + n)) := fun t => by
    dsimp only [V, a_hi]
    have htraj_t : IsStateTrajectory G (pastWindow n u t) (pastWindow n y t)
        (fun k : Fin (n + 1) => x (t + k.1)) :=
      ⟨fun k => by simpa [pastWindow, Nat.add_assoc] using hcl.1 (t + k.1),
       fun k => hcl.2.1 (t + k.1)⟩
    have hJ_ub := hquad (pastWindow n u t) (pastWindow n y t) (fun k => x (t + k.1))
      htraj_t (hfeas_all t)
    have hP_le := quadForm_le_matMaxEig P (x (t + n))
    nlinarith
  have hV_step : ∀ t : ℕ, V (t + 1) ≤ (1 - η) * V t := fun t => by
    have hJ_dec := (hstep t (hfeas_all t)).2.2
    have hW_dec := hioss (x (t + n)) (u (t + n))
    have hx_next : x (t + 1 + n) = G.A *ᵥ x (t + n) + G.B *ᵥ u (t + n) := by
      have : t + 1 + n = t + n + 1 := by omega
      rw [this]; exact hcl.1 (t + n)
    have hy_eq : y (t + n) = G.C *ᵥ x (t + n) + G.D *ᵥ u (t + n) := hcl.2.1 (t + n)
    rw [← hx_next, ← hy_eq] at hW_dec
    have hstage_lb : γ * (c1 * vecL2Sq (u (t + n)) + c2 * vecL2Sq (y (t + n))) ≤
        stageCost R Q (u (t + n)) (y (t + n)) := by
      unfold stageCost
      have hRu := matMinEig_le_quadForm R (u (t + n))
      have hQy := matMinEig_le_quadForm Q (y (t + n))
      nlinarith [vecL2Sq_nonneg (u (t + n)), vecL2Sq_nonneg (y (t + n))]
    have hV_diff : V (t + 1) - V t ≤ -(γ / 2) * vecL2Sq (x (t + n)) := by
      dsimp only [V]
      have h1 := mul_le_mul_of_nonneg_left hW_dec hγ_pos.le
      linarith
    have hV_nn : 0 ≤ V t := le_trans (mul_nonneg halo_pos.le (vecL2Sq_nonneg _)) (hV_lb t)
    have hη_le_ratio : η ≤ γ / (2 * a_hi) := min_le_left _ _
    have hηV : η * V t ≤ (γ / 2) * vecL2Sq (x (t + n)) := by
      have h1 : η * V t ≤ (γ / (2 * a_hi)) * (a_hi * vecL2Sq (x (t + n))) :=
        mul_le_mul hη_le_ratio (hV_ub t) hV_nn (div_pos hγ_pos (by linarith)).le
      have h2 : (γ / (2 * a_hi)) * (a_hi * vecL2Sq (x (t + n))) = (γ / 2) * vecL2Sq (x (t + n)) := by
        field_simp [hahi_pos.ne']
      linarith
    linarith
  have hV_geom : ∀ t : ℕ, V t ≤ (1 - η) ^ t * V 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc V (t + 1) ≤ (1 - η) * V t := hV_step t
        _ ≤ (1 - η) * ((1 - η) ^ t * V 0) := mul_le_mul_of_nonneg_left ih h1mη_pos.le
        _ = (1 - η) ^ (t + 1) * V 0 := by rw [pow_succ']; ring
  refine ⟨hfeas_all, hcon_all, fun t => ?_⟩
  have hsq : vecL2Sq (x (t + n)) ≤ (a_hi / a_lo) * (1 - η) ^ t * vecL2Sq (x n) := by
    have h1 := hV_lb t
    have h2 := hV_geom t
    have h3 := hV_ub 0
    simp only [zero_add] at h3
    have h4 : a_lo * vecL2Sq (x (t + n)) ≤ (1 - η) ^ t * (a_hi * vecL2Sq (x n)) :=
      le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 (pow_nonneg h1mη_pos.le t)))
    have hdiv := (le_div_iff₀ halo_pos).mpr (by linarith : vecL2Sq (x (t + n)) * a_lo ≤ (1 - η) ^ t * (a_hi * vecL2Sq (x n)))
    have halg : (1 - η) ^ t * (a_hi * vecL2Sq (x n)) / a_lo = (a_hi / a_lo) * (1 - η) ^ t * vecL2Sq (x n) := by
      field_simp [halo_pos.ne']
    linarith
  unfold vecL2
  calc Real.sqrt (vecL2Sq (x (t + n)))
      ≤ Real.sqrt ((a_hi / a_lo) * (1 - η) ^ t * vecL2Sq (x n)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((a_hi / a_lo) * (1 - η) ^ t) * Real.sqrt (vecL2Sq (x n)) :=
        Real.sqrt_mul (mul_nonneg (div_nonneg hahi_pos.le halo_pos.le) (pow_nonneg h1mη_pos.le t)) _
    _ = Real.sqrt (a_hi / a_lo) * Real.sqrt ((1 - η) ^ t) * Real.sqrt (vecL2Sq (x n)) := by
        rw [Real.sqrt_mul (div_nonneg hahi_pos.le halo_pos.le)]
    _ = C * ρ ^ t * Real.sqrt (vecL2Sq (x n)) := by
        dsimp only [C, ρ]
        have hsp : Real.sqrt ((1 - η) ^ t) = (Real.sqrt (1 - η)) ^ t := by
          rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) t), ← pow_mul, mul_comm, pow_mul,
            Real.sq_sqrt h1mη_pos.le]
        rw [hsp]

-- Shared deadbeat output norm bound & neighborhood upper bound helper (used by Lemma 1, Prop 1, Theorem 3)
private noncomputable def deadbeatOutputMat {n m p : ℕ} (G : LTISystem n m p) :
    Matrix (Fin n × Fin p) (Fin n) ℝ :=
  obsMat G + obsInputToeplitz G * deadbeatMat G

private lemma lti_deadbeat_norm_bound {n m p : ℕ} {G : LTISystem n m p}
    (hctrb : IsControllable G) (x0 : Fin n → ℝ) :
    ∃ (u : Fin n → Fin m → ℝ) (y : Fin n → Fin p → ℝ) (x : Fin (n + 1) → Fin n → ℝ),
      IsStateTrajectory G u y x ∧
      x 0 = x0 ∧
      x ⟨n, by omega⟩ = 0 ∧
      Function.uncurry u = deadbeatMat G *ᵥ x0 ∧
      Function.uncurry y = deadbeatOutputMat G *ᵥ x0 ∧
      vecL2Sq (Function.uncurry u) + vecL2Sq (Function.uncurry y) ≤
        (matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)) * vecL2Sq x0 := by
  obtain ⟨u, y, x, htraj, hx0, hxn, hu_eq⟩ := lti_deadbeat_steers_zero hctrb x0
  have hy_eq : Function.uncurry y = deadbeatOutputMat G *ᵥ x0 := by
    have hy := lti_obs_output_eq htraj
    rw [hy, hx0, hu_eq, Matrix.mulVec_mulVec]
    unfold deadbeatOutputMat
    rw [Matrix.add_mulVec]
  have h1 := vecL2Sq_mulVec_le (deadbeatMat G) x0
  have h2 := vecL2Sq_mulVec_le (deadbeatOutputMat G) x0
  rw [← hu_eq] at h1
  rw [← hy_eq] at h2
  exact ⟨u, y, x, htraj, hx0, hxn, hu_eq, hy_eq, by linarith⟩

private lemma exists_ball_in_interior {m : ℕ} {U : Set (Fin m → ℝ)}
    (hU0 : (0 : Fin m → ℝ) ∈ interior U) :
    ∃ rU : ℝ, 0 < rU ∧ ∀ v : Fin m → ℝ, vecL2Sq v ≤ rU ^ 2 → v ∈ U := by
  have hnhds : U ∈ nhds (0 : Fin m → ℝ) := mem_interior_iff_mem_nhds.mp hU0
  obtain ⟨rU, hrU, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨rU / 2, by linarith, fun v hv => hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖v‖ ≤ vecL2 v := norm_le_vecL2 v
  have h2 : vecL2 v ≤ rU / 2 := by
    unfold vecL2
    calc Real.sqrt (vecL2Sq v) ≤ Real.sqrt ((rU / 2) ^ 2) := Real.sqrt_le_sqrt hv
      _ = rU / 2 := Real.sqrt_sq (by linarith)
  linarith

-- Quantitative Lemma 1 helper with explicit c3 formula (reused by Theorem 3)
private lemma rob_local_upper_bound_explicit {n m p N L : ℕ} (G : LTISystem n m p)
    (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (hn : 0 < n) (h2n : 2 * n ≤ L)
    (hmin : IsMinimal G) (hU0 : (0 : Fin m → ℝ) ∈ interior U)
    (hR : R.PosDef) (hQ : Q.PosDef) (hP : P.PosDef) :
    let Γx : ℝ := matOpNorm2Sq (endStateFromXiMat G)
    let Γuy : ℝ := matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)
    let Mnorm2 : ℝ := 1 + matOpNorm2Sq (initStateFromXiMat G)
    let c5 : ℝ := (p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
        (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ)
        (lam_α lam_σ εbar γ : ℝ),
        IsStateTrajectory G ud yd xd →
        IsPersistentlyExciting (L + 2 * n) ud →
        0 < lam_α → 0 < lam_σ → 0 < εbar → 0 < γ →
        (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
        let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
        let c3 : ℝ :=
          max (matMaxEig Q) (matMaxEig R) * Γuy * Γx + γ * matMaxEig P +
          (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) *
            (Γuy * Γx + Mnorm2)
        0 < c3 ∧
        ∀ (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) (ε_past : Fin n → Fin p → ℝ),
          IsTrajectory G u_past y_past →
          (∀ k : Fin n, ‖ε_past k‖ ≤ εbar) →
          vecL2 (xiVec u_past y_past) ≤ δ →
          let ytilde_past : Fin n → Fin p → ℝ := fun k => y_past k + ε_past k
          IsRobMPCFeasible L ud ytilde_d U εbar u_past ytilde_past ∧
          γ * matMinEig P * vecL2Sq (xiVec u_past y_past) ≤
            lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ u_past y_past ytilde_past ∧
          lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ u_past y_past ytilde_past ≤
            c3 * vecL2Sq (xiVec u_past y_past) + 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ := by
  intro Γx Γuy Mnorm2 c5
  obtain ⟨rU, hrU, hballU⟩ := exists_ball_in_interior hU0
  have h0U : (0 : Fin m → ℝ) ∈ U := interior_subset hU0
  have hΓx_nn : 0 ≤ Γx := matOpNorm2Sq_nonneg _
  have hΓuy_nn : 0 ≤ Γuy := add_nonneg (matOpNorm2Sq_nonneg _) (matOpNorm2Sq_nonneg _)
  have hMnorm_nn : 0 ≤ Mnorm2 := by dsimp only [Mnorm2]; linarith [matOpNorm2Sq_nonneg (initStateFromXiMat G)]
  let scale : ℝ := Real.sqrt (matOpNorm2Sq (deadbeatMat G) * Γx) + 1
  have hscale_pos : 0 < scale := by
    dsimp only [scale]; linarith [Real.sqrt_nonneg (matOpNorm2Sq (deadbeatMat G) * Γx)]
  let δ : ℝ := rU / scale
  have hδ_pos : 0 < δ := div_pos hrU hscale_pos
  refine ⟨δ, hδ_pos, fun ud yd xd εd lam_α lam_σ εbar γ hxd hpe hlam_α hlam_σ hε hγ hεd => ?_⟩
  intro ytilde_d c3
  have hLN : L + n ≤ N := by have := hpe.1; omega
  have hpe_Ln : IsPersistentlyExciting ((L + n) + n) ud := by
    have heq : (L + n) + n = L + 2 * n := by omega
    rw [heq]; exact hpe
  have hcPE_nn : 0 ≤ cPE L ud xd := matOpNorm2Sq_nonneg _
  have hc3_pos : 0 < c3 := by
    dsimp only [c3]
    have h1 : 0 ≤ max (matMaxEig Q) (matMaxEig R) * Γuy * Γx :=
      mul_nonneg (mul_nonneg (le_trans (matMaxEig_pos hQ).le (le_max_left _ _)) hΓuy_nn) hΓx_nn
    have h2 : 0 < γ * matMaxEig P := mul_pos hγ (matMaxEig_pos hP)
    have h3 : 0 ≤ (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) *
        (Γuy * Γx + Mnorm2) := by
      have hc5_nn : 0 ≤ c5 := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      exact mul_nonneg (mul_nonneg
        (add_nonneg hlam_α.le (mul_nonneg (mul_nonneg (mul_nonneg hc5_nn (Nat.cast_nonneg _)) hlam_σ.le) hε.le))
        (mul_nonneg hcPE_nn hε.le)) (by linarith [mul_nonneg hΓuy_nn hΓx_nn])
    linarith
  refine ⟨hc3_pos, fun u_past y_past ε_past htraj_past hε_past hxi_le => ?_⟩
  intro ytilde_past
  obtain ⟨x_past, hx_past⟩ := htraj_past
  have hx0_eq := lti_x0_eq_initStateFromXi hmin.2 hx_past
  have hxn_eq := lti_xn_eq_endStateFromXi hmin.2 hx_past
  have hxn_sq : vecL2Sq (x_past ⟨n, by omega⟩) ≤ Γx * vecL2Sq (xiVec u_past y_past) := by
    rw [hxn_eq]; exact vecL2Sq_mulVec_le (endStateFromXiMat G) _
  have hx0_sq : vecL2Sq (x_past 0) ≤ matOpNorm2Sq (initStateFromXiMat G) * vecL2Sq (xiVec u_past y_past) := by
    rw [hx0_eq]; exact vecL2Sq_mulVec_le (initStateFromXiMat G) _
  -- Deadbeat trajectory steering x_past n to 0 in n steps
  obtain ⟨u_db, y_db, x_db, htraj_db, hdb0, hdbn, hu_db_eq, hy_db_eq, hdb_norm⟩ :=
    lti_deadbeat_norm_bound hmin.1 (x_past ⟨n, by omega⟩)
  -- Check u_db k ∈ U for all k : Fin n
  have hu_db_inU : ∀ k : Fin n, u_db k ∈ U := fun k => by
    apply hballU
    have h1 : vecL2Sq (u_db k) ≤ vecL2Sq (Function.uncurry u_db) := by
      rw [vecL2Sq_uncurry]
      exact Finset.single_le_sum (fun j _ => vecL2Sq_nonneg (u_db j)) (Finset.mem_univ k)
    have h2 : vecL2Sq (Function.uncurry u_db) ≤ matOpNorm2Sq (deadbeatMat G) * vecL2Sq (x_past ⟨n, by omega⟩) := by
      rw [hu_db_eq]; exact vecL2Sq_mulVec_le (deadbeatMat G) _
    have h3 : vecL2Sq (Function.uncurry u_db) ≤ (matOpNorm2Sq (deadbeatMat G) * Γx) * vecL2Sq (xiVec u_past y_past) := by
      calc vecL2Sq (Function.uncurry u_db)
          ≤ matOpNorm2Sq (deadbeatMat G) * vecL2Sq (x_past ⟨n, by omega⟩) := h2
        _ ≤ matOpNorm2Sq (deadbeatMat G) * (Γx * vecL2Sq (xiVec u_past y_past)) :=
            mul_le_mul_of_nonneg_left hxn_sq (matOpNorm2Sq_nonneg _)
        _ = _ := by ring
    have hxi_sq : vecL2Sq (xiVec u_past y_past) ≤ δ ^ 2 := by
      rw [← vecL2_sq]
      exact pow_le_pow_left₀ (vecL2_nonneg _) hxi_le 2
    have hsqrt_le : Real.sqrt (matOpNorm2Sq (deadbeatMat G) * Γx) ≤ scale := by
      dsimp only [scale]; linarith
    have hsq_scale : matOpNorm2Sq (deadbeatMat G) * Γx ≤ scale ^ 2 := by
      rw [← Real.sq_sqrt (mul_nonneg (matOpNorm2Sq_nonneg _) hΓx_nn)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hδ_mul : scale ^ 2 * δ ^ 2 = rU ^ 2 := by
      dsimp only [δ]; field_simp [hscale_pos.ne']
    have h4 : (matOpNorm2Sq (deadbeatMat G) * Γx) * vecL2Sq (xiVec u_past y_past) ≤ rU ^ 2 := by
      calc (matOpNorm2Sq (deadbeatMat G) * Γx) * vecL2Sq (xiVec u_past y_past)
          ≤ scale ^ 2 * δ ^ 2 := mul_le_mul hsq_scale hxi_sq (vecL2Sq_nonneg _) (sq_nonneg scale)
        _ = rU ^ 2 := hδ_mul
    linarith
  -- Assemble full length (L + n) true trajectory (ucand, ytrue, xcand)
  let ucand : Fin (L + n) → Fin m → ℝ := fun k =>
    if h1 : k.1 < n then u_past ⟨k.1, h1⟩
    else if h2 : k.1 < 2 * n then u_db ⟨k.1 - n, by omega⟩
    else 0
  let ytrue : Fin (L + n) → Fin p → ℝ := fun k =>
    if h1 : k.1 < n then y_past ⟨k.1, h1⟩
    else if h2 : k.1 < 2 * n then y_db ⟨k.1 - n, by omega⟩
    else 0
  let xcand : Fin (L + n + 1) → Fin n → ℝ := fun k =>
    if h1 : k.1 < n then x_past ⟨k.1, by omega⟩
    else if h2 : k.1 < 2 * n then x_db ⟨k.1 - n, by omega⟩
    else 0
  have htraj_cand : IsStateTrajectory G ucand ytrue xcand := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · dsimp only [xcand, ucand]
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : k.1 < n
      · rw [dif_pos h1, dif_pos h1]
        by_cases h1s : k.1 + 1 < n
        · rw [dif_pos h1s]
          exact hx_past.1 ⟨k.1, h1⟩
        · have hkeq : k.1 + 1 = n := by omega
          rw [dif_neg h1s, dif_pos (by omega : k.1 + 1 < 2 * n)]
          have h0 : (⟨k.1 + 1 - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [h0, hdb0]
          have hstep := hx_past.1 ⟨k.1, h1⟩
          have hidx : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := Fin.ext hkeq
          simpa [hidx] using hstep
      · by_cases h2 : k.1 < 2 * n
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          by_cases h2s : k.1 + 1 < 2 * n
          · rw [dif_neg (by omega : ¬ k.1 + 1 < n), dif_pos h2s]
            have hstep := htraj_db.1 ⟨k.1 - n, by omega⟩
            have hidx : (⟨k.1 + 1 - n, by omega⟩ : Fin (n + 1)) = (⟨k.1 - n, by omega⟩ : Fin n).succ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]; exact hstep
          · have hkeq : k.1 + 1 = 2 * n := by omega
            rw [dif_neg (by omega : ¬ k.1 + 1 < n), dif_neg h2s]
            have hstep := htraj_db.1 ⟨k.1 - n, by omega⟩
            have hidx : (⟨k.1 - n, by omega⟩ : Fin n).succ = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hidx, hdbn] at hstep
            exact hstep
        · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2,
            dif_neg (by omega : ¬ k.1 + 1 < n), dif_neg (by omega : ¬ k.1 + 1 < 2 * n)]
          simp
    · dsimp only [ytrue, xcand, ucand]
      simp only [Fin.val_castSucc]
      by_cases h1 : k.1 < n
      · rw [dif_pos h1, dif_pos h1, dif_pos h1]
        exact hx_past.2 ⟨k.1, h1⟩
      · by_cases h2 : k.1 < 2 * n
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          exact htraj_db.2 ⟨k.1 - n, by omega⟩
        · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
          simp
  -- Candidate α, ybar, σ
  let α : Fin (N - (L + n) + 1) → ℝ :=
    rightPseudoInv (huxMat (L + n) ud xd) *ᵥ Sum.elim (Function.uncurry ucand) (xcand 0)
  have hwill := willems_hux_rightInv_apply hmin.1 hxd hpe_Ln ucand ytrue xcand htraj_cand
  let ybar : Fin (L + n) → Fin p → ℝ := fun k =>
    if h1 : k.1 < n then ytilde_past ⟨k.1, h1⟩ else ytrue k
  let σ : Fin (L + n) → Fin p → ℝ := fun k c =>
    (hankelMat (L + n) ytilde_d *ᵥ α) (k, c) - ybar k c
  have hytilde_split : ∀ k : Fin (L + n),
      (fun c => (hankelMat (L + n) ytilde_d *ᵥ α) (k, c)) =
      ytrue k + (fun c => (hankelMat (L + n) εd *ᵥ α) (k, c)) := by
    intro k
    ext c
    simp only [Pi.add_apply]
    rw [hankelMat_mulVec_apply hLN, hankelMat_mulVec_apply hLN]
    have hyk : ytrue k c = (hankelMat (L + n) yd *ᵥ α) (k, c) := (congrFun hwill.2 (k, c)).symm
    rw [hyk, hankelMat_mulVec_apply hLN]
    simp only [ytilde_d, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hσ_formula : ∀ k : Fin (L + n),
      σ k = (fun c => (hankelMat (L + n) εd *ᵥ α) (k, c)) -
        (if h1 : k.1 < n then ε_past ⟨k.1, h1⟩ else 0) := by
    intro k
    ext c
    have hsp := congrFun (hytilde_split k) c
    change (hankelMat (L + n) ytilde_d *ᵥ α) (k, c) - ybar k c = _
    rw [hsp]
    dsimp only [ybar, ytilde_past, ytrue]
    by_cases h1 : k.1 < n
    · simp only [dif_pos h1, Pi.add_apply, Pi.sub_apply]; ring
    · simp [h1]
  have hfeas : RobMPCFeas L ud ytilde_d U εbar u_past ytilde_past α σ ucand ybar := by
    refine ⟨hwill.1, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · ext ⟨k, c⟩; simp [σ, Function.uncurry]
    · dsimp only [ucand, ybar]; rw [dif_pos k.2, dif_pos k.2]; exact ⟨rfl, rfl⟩
    · dsimp only [ucand, ybar, ytrue]
      rw [dif_neg (by omega : ¬ L + k.1 < n), dif_neg (by omega : ¬ L + k.1 < 2 * n),
        dif_neg (by omega : ¬ L + k.1 < n), dif_neg (by omega : ¬ L + k.1 < n),
        dif_neg (by omega : ¬ L + k.1 < 2 * n)]
      exact ⟨rfl, rfl⟩
    · dsimp only [ucand]
      rw [dif_neg (by omega : ¬ n + k.1 < n)]
      by_cases h2 : n + k.1 < 2 * n
      · rw [dif_pos h2]; exact hu_db_inU ⟨n + k.1 - n, by omega⟩
      · rw [dif_neg h2]; exact h0U
    · rw [hσ_formula k]
      have h1 := hankelMat_noise_norm_le hLN hε.le hεd α k
      by_cases h1k : k.1 < n
      · rw [dif_pos h1k]
        calc ‖(fun c => (hankelMat (L + n) εd *ᵥ α) (k, c)) - ε_past ⟨k.1, h1k⟩‖
            ≤ ‖fun c => (hankelMat (L + n) εd *ᵥ α) (k, c)‖ + ‖ε_past ⟨k.1, h1k⟩‖ := norm_sub_le _ _
          _ ≤ εbar * vecL1 α + εbar := add_le_add h1 (hε_past ⟨k.1, h1k⟩)
          _ = εbar * (1 + vecL1 α) := by ring
      · rw [dif_neg h1k, sub_zero]
        nlinarith [vecL1_nonneg α]
  -- Lower bound on lyapV
  have hlb : γ * matMinEig P * vecL2Sq (xiVec u_past y_past) ≤
      lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ u_past y_past ytilde_past := by
    unfold lyapV
    have hJ0 := robOptVal_nonneg (L := L) (ud := ud) (ytilde_d := ytilde_d) (U := U)
      (u_past := u_past) (ytilde_past := ytilde_past) hR hQ hlam_α.le hlam_σ.le hε.le
    have hP0 := matMinEig_le_quadForm P (xiVec u_past y_past)
    nlinarith
  -- Upper bound on lyapV via candidate cost
  -- 1) Stage cost bound
  have hstage_ub : (∑ k : Fin L, stageCost R Q (ucand ⟨n + k.1, by omega⟩) (ybar ⟨n + k.1, by omega⟩)) ≤
      max (matMaxEig Q) (matMaxEig R) * Γuy * Γx * vecL2Sq (xiVec u_past y_past) := by
    have hsum_db : (∑ k : Fin L, stageCost R Q (ucand ⟨n + k.1, by omega⟩) (ybar ⟨n + k.1, by omega⟩)) =
        ∑ k : Fin n, stageCost R Q (u_db k) (y_db k) := by
      rw [sum_fin_eq_sum_range_dite]
      rw [show Finset.range L = Finset.range (n + (L - n)) from by congr 1; omega,
        Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range (L - n),
          (if hk : n + k < L then
            stageCost R Q (ucand ⟨n + (n + k), by omega⟩) (ybar ⟨n + (n + k), by omega⟩) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < L - n := Finset.mem_range.mp hk
        rw [dif_pos (by omega)]
        dsimp only [ucand, ybar, ytrue]
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        simp [stageCost, quadForm]
      rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dif_pos (by omega : k.1 < L)]
      dsimp only [ucand, ybar, ytrue]
      rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
      have hidx : (⟨n + k.1 - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hidx]
    rw [hsum_db]
    have h1 : ∑ k : Fin n, stageCost R Q (u_db k) (y_db k) ≤
        max (matMaxEig Q) (matMaxEig R) *
          (vecL2Sq (Function.uncurry u_db) + vecL2Sq (Function.uncurry y_db)) := by
      rw [vecL2Sq_uncurry, vecL2Sq_uncurry, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      unfold stageCost
      have hr := quadForm_le_matMaxEig R (u_db k)
      have hq := quadForm_le_matMaxEig Q (y_db k)
      have hmaxR : matMaxEig R ≤ max (matMaxEig Q) (matMaxEig R) := le_max_right _ _
      have hmaxQ : matMaxEig Q ≤ max (matMaxEig Q) (matMaxEig R) := le_max_left _ _
      nlinarith [vecL2Sq_nonneg (u_db k), vecL2Sq_nonneg (y_db k)]
    have hmax_pos : 0 ≤ max (matMaxEig Q) (matMaxEig R) := le_trans (matMaxEig_pos hQ).le (le_max_left _ _)
    calc ∑ k : Fin n, stageCost R Q (u_db k) (y_db k)
        ≤ max (matMaxEig Q) (matMaxEig R) * (Γuy * vecL2Sq (x_past ⟨n, by omega⟩)) :=
          le_trans h1 (mul_le_mul_of_nonneg_left hdb_norm hmax_pos)
      _ ≤ max (matMaxEig Q) (matMaxEig R) * (Γuy * (Γx * vecL2Sq (xiVec u_past y_past))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxn_sq hΓuy_nn) hmax_pos
      _ = _ := by ring
  -- 2) α norm bound
  have hα_ub : vecL2Sq α ≤ cPE L ud xd * (Γuy * Γx + Mnorm2) * vecL2Sq (xiVec u_past y_past) := by
    have h1 : vecL2Sq α ≤ cPE L ud xd * vecL2Sq (Sum.elim (Function.uncurry ucand) (xcand 0)) :=
      vecL2Sq_mulVec_le (rightPseudoInv (huxMat (L + n) ud xd)) _
    rw [vecL2Sq_sum_elim] at h1
    have hxc0 : xcand 0 = x_past 0 := by dsimp only [xcand]; simp [hn]
    have huc_sq : vecL2Sq (Function.uncurry ucand) =
        vecL2Sq (Function.uncurry u_past) + vecL2Sq (Function.uncurry u_db) := by
      rw [vecL2Sq_uncurry, vecL2Sq_uncurry, vecL2Sq_uncurry]
      rw [sum_fin_eq_sum_range_dite]
      rw [show Finset.range (L + n) = Finset.range ((n + n) + (L - n)) from by congr 1; omega,
        Finset.sum_range_add, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range (L - n),
          (if hk : n + n + k < L + n then vecL2Sq (ucand ⟨n + n + k, hk⟩) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < L - n := Finset.mem_range.mp hk
        rw [dif_pos (by omega)]
        dsimp only [ucand]; rw [dif_neg (by omega), dif_neg (by omega)]
        exact vecL2Sq_eq_zero.mpr rfl
      rw [htail, add_zero]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]
        dsimp only [ucand]; rw [dif_pos k.2]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]
        dsimp only [ucand]; rw [dif_neg (by omega), dif_pos (by omega)]
        have hidx : (⟨n + k.1 - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hidx]
    have hup_le : vecL2Sq (Function.uncurry u_past) ≤ vecL2Sq (xiVec u_past y_past) := by
      unfold xiVec; rw [vecL2Sq_sum_elim]; linarith [vecL2Sq_nonneg (Function.uncurry y_past)]
    have hudb_le : vecL2Sq (Function.uncurry u_db) ≤ Γuy * Γx * vecL2Sq (xiVec u_past y_past) := by
      have hle : vecL2Sq (Function.uncurry u_db) ≤ Γuy * vecL2Sq (x_past ⟨n, by omega⟩) := by
        linarith [vecL2Sq_nonneg (Function.uncurry y_db)]
      calc vecL2Sq (Function.uncurry u_db) ≤ Γuy * vecL2Sq (x_past ⟨n, by omega⟩) := hle
        _ ≤ Γuy * (Γx * vecL2Sq (xiVec u_past y_past)) := mul_le_mul_of_nonneg_left hxn_sq hΓuy_nn
        _ = _ := by ring
    have htot : vecL2Sq (Function.uncurry ucand) + vecL2Sq (xcand 0) ≤
        (Γuy * Γx + Mnorm2) * vecL2Sq (xiVec u_past y_past) := by
      rw [huc_sq, hxc0]
      dsimp only [Mnorm2]; linarith
    calc vecL2Sq α ≤ cPE L ud xd * (vecL2Sq (Function.uncurry ucand) + vecL2Sq (xcand 0)) := h1
      _ ≤ cPE L ud xd * ((Γuy * Γx + Mnorm2) * vecL2Sq (xiVec u_past y_past)) :=
          mul_le_mul_of_nonneg_left htot hcPE_nn
      _ = _ := by ring
  -- 3) σ norm bound: ‖σ‖_2^2 ≤ 2 n p ε̄^2 + c5 (L + 2n) ε̄^2 ‖α‖_2^2
  have hσ_ub : vecL2Sq (Function.uncurry σ) ≤
      2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 + c5 * ((L + 2 * n : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α := by
    rw [vecL2Sq_uncurry]
    rw [sum_fin_eq_sum_range_dite]
    rw [show Finset.range (L + n) = Finset.range (n + L) from by congr 1; omega,
      Finset.sum_range_add]
    have h1 : ∑ k ∈ Finset.range n,
        (if hk : k < L + n then vecL2Sq (σ ⟨k, hk⟩) else 0) ≤
        2 * (n : ℝ) * c5 * εbar ^ 2 * vecL2Sq α + 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 := by
      have hterm : ∀ k ∈ Finset.range n,
          (if hk : k < L + n then vecL2Sq (σ ⟨k, hk⟩) else 0) ≤
          2 * c5 * εbar ^ 2 * vecL2Sq α + 2 * (p : ℝ) * εbar ^ 2 := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        rw [dif_pos (by omega), hσ_formula ⟨k, by omega⟩, dif_pos hkn]
        have hsub := vecL2Sq_sub_le (fun c => (hankelMat (L + n) εd *ᵥ α) (⟨k, by omega⟩, c)) (ε_past ⟨k, hkn⟩)
        have hb1 := hankelMat_noise_l2Sq_block_le hLN hε.le hεd α ⟨k, by omega⟩
        have hc5_eq : (p : ℝ) * ((N - (L + n) + 1 : ℕ) : ℝ) = c5 := by
          dsimp only [c5]; congr 2; omega
        rw [hc5_eq] at hb1
        have hb2 : vecL2Sq (ε_past ⟨k, hkn⟩) ≤ (p : ℝ) * εbar ^ 2 := by
          have ha := vecL2Sq_le_card_mul_norm_sq (ε_past ⟨k, hkn⟩)
          rw [Fintype.card_fin] at ha
          have hb := pow_le_pow_left₀ (norm_nonneg _) (hε_past ⟨k, hkn⟩) 2
          nlinarith [Nat.cast_nonneg (α := ℝ) p]
        linarith
      calc ∑ k ∈ Finset.range n, (if hk : k < L + n then vecL2Sq (σ ⟨k, hk⟩) else 0)
          ≤ ∑ _k ∈ Finset.range n, (2 * c5 * εbar ^ 2 * vecL2Sq α + 2 * (p : ℝ) * εbar ^ 2) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) * (2 * c5 * εbar ^ 2 * vecL2Sq α + 2 * (p : ℝ) * εbar ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = _ := by ring
    have h2 : ∑ k ∈ Finset.range L,
        (if hk : n + k < L + n then vecL2Sq (σ ⟨n + k, hk⟩) else 0) ≤
        (L : ℝ) * c5 * εbar ^ 2 * vecL2Sq α := by
      have hterm : ∀ k ∈ Finset.range L,
          (if hk : n + k < L + n then vecL2Sq (σ ⟨n + k, hk⟩) else 0) ≤
          c5 * εbar ^ 2 * vecL2Sq α := by
        intro k hk
        have hkL : k < L := Finset.mem_range.mp hk
        rw [dif_pos (by omega), hσ_formula ⟨n + k, by omega⟩]
        have hnot : ¬ ((⟨n + k, by omega⟩ : Fin (L + n)).1 < n) := by dsimp; omega
        rw [dif_neg hnot, sub_zero]
        have hb1 := hankelMat_noise_l2Sq_block_le hLN hε.le hεd α ⟨n + k, by omega⟩
        have hc5_eq : (p : ℝ) * ((N - (L + n) + 1 : ℕ) : ℝ) = c5 := by
          dsimp only [c5]; congr 2; omega
        rw [hc5_eq] at hb1
        exact hb1
      calc ∑ k ∈ Finset.range L, (if hk : n + k < L + n then vecL2Sq (σ ⟨n + k, hk⟩) else 0)
          ≤ ∑ _k ∈ Finset.range L, (c5 * εbar ^ 2 * vecL2Sq α) := Finset.sum_le_sum hterm
        _ = (L : ℝ) * (c5 * εbar ^ 2 * vecL2Sq α) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = _ := by ring
    have hcast : ((L + 2 * n : ℕ) : ℝ) = (L : ℝ) + 2 * (n : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  -- Combine all bounds for lyapV
  have hub : lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ u_past y_past ytilde_past ≤
      c3 * vecL2Sq (xiVec u_past y_past) + 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ := by
    unfold lyapV
    have hJ_le := robOptVal_le_of_feas hR hQ hlam_α.le hlam_σ.le hε.le hfeas
    have hP_le := quadForm_le_matMaxEig P (xiVec u_past y_past)
    have hγP_le := mul_le_mul_of_nonneg_left hP_le hγ.le
    unfold robCost at hJ_le
    have hcomb : lam_α * εbar * vecL2Sq α + lam_σ * vecL2Sq (Function.uncurry σ) ≤
        (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) *
          (Γuy * Γx + Mnorm2) * vecL2Sq (xiVec u_past y_past) +
        2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ := by
      have hcoef_nn : 0 ≤ (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * εbar := by
        have hc5_nn : 0 ≤ c5 := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        exact mul_nonneg (add_nonneg hlam_α.le
          (mul_nonneg (mul_nonneg (mul_nonneg hc5_nn (Nat.cast_nonneg _)) hlam_σ.le) hε.le)) hε.le
      have hα_mul := mul_le_mul_of_nonneg_left hα_ub hcoef_nn
      have hσ_mul := mul_le_mul_of_nonneg_left hσ_ub hlam_σ.le
      linarith
    dsimp only [c3]
    linarith
  exact ⟨⟨α, σ, ucand, ybar, hfeas⟩, hlb, hub⟩

-- Proof of Claim 3: Lemma 1
theorem prove_claim_3 : claim_3 := by
  intro n m p N L G ud yd εd U R Q P lam_α lam_σ εbar γ hn hmin htraj_d hpe h2n hU0 hR hQ hP
    hlam_α hlam_σ hε hγ hεd
  obtain ⟨xd, hxd⟩ := htraj_d
  obtain ⟨δ, hδ, hmain⟩ := rob_local_upper_bound_explicit G U R Q P hn h2n hmin hU0 hR hQ hP
  obtain ⟨hc3_pos, hbound⟩ := hmain ud yd xd εd lam_α lam_σ εbar γ hxd hpe hlam_α hlam_σ hε hγ hεd
  exact ⟨_, δ, hc3_pos, hδ, hbound⟩

-- Proof of Claim 4: Lemma 2 (Prediction Error Bounds)
theorem prove_claim_4 : claim_4 := by
  intro n m p N L G ud yd εd U εbar u_past y_past ε_past α σ ubar ybar yhat Φdag ρ2 ρinf
    hn hLN hmin htraj_d hε0 hεd hε_past hΦleft hρ2 hρinf hfeas htraj_hat hhat_past
  obtain ⟨xd, hxd⟩ := htraj_d
  obtain ⟨xhat, hxhat⟩ := htraj_hat
  have htraj_α := lti_hankel_isStateTrajectory hLN hxd α
  let yα : Fin (L + n) → Fin p → ℝ := fun k c => (hankelMat (L + n) yd *ᵥ α) (k, c)
  let xα : Fin (L + n + 1) → Fin n → ℝ :=
    fun k i => ∑ j : Fin (N - (L + n) + 1), α j * xd ⟨k.1 + j.1, by omega⟩ i
  have htraj_yα : IsStateTrajectory G ubar yα xα := by
    have hu_fn : (fun k c => (hankelMat (L + n) ud *ᵥ α) (k, c)) = ubar := by
      ext k c; exact congrFun hfeas.1 (k, c)
    simpa only [hu_fn] using htraj_α
  -- Difference trajectory y^- = yhat - yα has zero input
  let ym : Fin (L + n) → Fin p → ℝ := fun k => yhat k - yα k
  let xm : Fin (L + n + 1) → Fin n → ℝ := fun k => xhat k - xα k
  have htraj_m : IsStateTrajectory G (fun _ : Fin (L + n) => (0 : Fin m → ℝ)) ym xm := by
    have hsub := lti_state_sub hxhat htraj_yα
    have hu0 : (fun k : Fin (L + n) => ubar k - ubar k) = fun _ => 0 := funext fun _ => sub_self _
    simpa only [hu0] using hsub
  have hym_init : ∀ j : Fin n, ym ⟨j.1, by omega⟩ =
      (fun c => (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c)) - ε_past j - σ ⟨j.1, by omega⟩ := by
    intro j
    ext c
    have h1 := congrFun hfeas.2.1 (⟨j.1, by omega⟩, c)
    rw [hankelMat_mulVec_apply hLN] at h1
    have hyα_j : yα ⟨j.1, by omega⟩ c =
        ∑ l : Fin (N - (L + n) + 1), yd ⟨j.1 + l.1, by omega⟩ c * α l :=
      hankelMat_mulVec_apply hLN yd α ⟨j.1, by omega⟩ c
    have hεd_j : (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c) =
        ∑ l : Fin (N - (L + n) + 1), εd ⟨j.1 + l.1, by omega⟩ c * α l :=
      hankelMat_mulVec_apply hLN εd α ⟨j.1, by omega⟩ c
    have hsum_split : ∑ l : Fin (N - (L + n) + 1), (yd ⟨j.1 + l.1, by omega⟩ c + εd ⟨j.1 + l.1, by omega⟩ c) * α l =
        yα ⟨j.1, by omega⟩ c + (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c) := by
      rw [hyα_j, hεd_j]; simp_rw [add_mul, Finset.sum_add_distrib]
    have hybar_j : ybar ⟨j.1, by omega⟩ c = y_past j c + ε_past j c := congrFun (hfeas.2.2.1 j).2 c
    have hhat_j : yhat ⟨j.1, by omega⟩ c = y_past j c := congrFun (hhat_past j) c
    simp only [Function.uncurry_apply_pair, Pi.add_apply] at h1
    change yhat ⟨j.1, by omega⟩ c - yα ⟨j.1, by omega⟩ c =
      (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c) - ε_past j c - σ ⟨j.1, by omega⟩ c
    linarith
  have hobs_xm : obsMat G *ᵥ xm 0 = Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩) := by
    have htraj_m_n : IsStateTrajectory G (fun _ : Fin n => (0 : Fin m → ℝ))
        (fun j : Fin n => ym ⟨j.1, by omega⟩) (fun j : Fin (n + 1) => xm ⟨j.1, by omega⟩) :=
      ⟨fun j => htraj_m.1 ⟨j.1, by omega⟩, fun j => htraj_m.2 ⟨j.1, by omega⟩⟩
    exact lti_obs_zero_input_eq htraj_m_n (fun _ => rfl)
  have hxm0 : xm 0 = Φdag *ᵥ Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩) := by
    rw [← hobs_xm, Matrix.mulVec_mulVec, hΦleft, Matrix.one_mulVec]
  intro c5 k
  have hym_k : ym ⟨n + k.1, by omega⟩ =
      (G.C * G.A ^ (n + k.1) * Φdag) *ᵥ Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩) := by
    have h1 := lti_zero_input_obs htraj_m (fun _ => rfl) ⟨n + k.1, by omega⟩
    rw [h1, hxm0, Matrix.mulVec_mulVec]
  -- Decomposition: yhat_{n+k} - ybar_{n+k} = ym_{n+k} - e_k + σ_{n+k}
  let ek : Fin p → ℝ := fun c => (hankelMat (L + n) εd *ᵥ α) (⟨n + k.1, by omega⟩, c)
  have hdiff_eq : yhat ⟨n + k.1, by omega⟩ - ybar ⟨n + k.1, by omega⟩ =
      ym ⟨n + k.1, by omega⟩ + (-ek) + σ ⟨n + k.1, by omega⟩ := by
    ext c
    have h1 := congrFun hfeas.2.1 (⟨n + k.1, by omega⟩, c)
    rw [hankelMat_mulVec_apply hLN] at h1
    have hyα_k : yα ⟨n + k.1, by omega⟩ c =
        ∑ l : Fin (N - (L + n) + 1), yd ⟨n + k.1 + l.1, by omega⟩ c * α l :=
      hankelMat_mulVec_apply hLN yd α ⟨n + k.1, by omega⟩ c
    have hek_c : ek c = ∑ l : Fin (N - (L + n) + 1), εd ⟨n + k.1 + l.1, by omega⟩ c * α l :=
      hankelMat_mulVec_apply hLN εd α ⟨n + k.1, by omega⟩ c
    have hsum_split : ∑ l : Fin (N - (L + n) + 1),
        (yd ⟨n + k.1 + l.1, by omega⟩ c + εd ⟨n + k.1 + l.1, by omega⟩ c) * α l =
        yα ⟨n + k.1, by omega⟩ c + ek c := by
      rw [hyα_k, hek_c]; simp_rw [add_mul, Finset.sum_add_distrib]
    simp only [Function.uncurry_apply_pair, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h1 ⊢
    change yhat ⟨n + k.1, by omega⟩ c - ybar ⟨n + k.1, by omega⟩ c =
      (yhat ⟨n + k.1, by omega⟩ c - yα ⟨n + k.1, by omega⟩ c) + -ek c + σ ⟨n + k.1, by omega⟩ c
    linarith
  have hc5_eq : (p : ℝ) * ((N - (L + n) + 1 : ℕ) : ℝ) = c5 := by
    dsimp only [c5]; congr 2; omega
  constructor
  · -- (10a) Exact l2^2 bound using (8/3, 8, 2) and (6, 6, 3/2) Cauchy-Schwarz
    rw [hdiff_eq]
    have h1 := vecL2Sq_three_8_3 (ym ⟨n + k.1, by omega⟩) (-ek) (σ ⟨n + k.1, by omega⟩)
    rw [vecL2Sq_neg] at h1
    have hek_ub : vecL2Sq ek ≤ c5 * εbar ^ 2 * vecL2Sq α := by
      have := hankelMat_noise_l2Sq_block_le hLN hε0 hεd α ⟨n + k.1, by omega⟩
      rwa [hc5_eq] at this
    have hym_k_ub : vecL2Sq (ym ⟨n + k.1, by omega⟩) ≤
        ρ2 (n + k.1) * vecL2Sq (Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)) := by
      rw [hym_k]
      calc vecL2Sq ((G.C * G.A ^ (n + k.1) * Φdag) *ᵥ Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩))
          ≤ matOpNorm2Sq (G.C * G.A ^ (n + k.1) * Φdag) *
              vecL2Sq (Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)) :=
            vecL2Sq_mulVec_le _ _
        _ ≤ ρ2 (n + k.1) * vecL2Sq (Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)) :=
            mul_le_mul_of_nonneg_right (hρ2 (n + k.1)) (vecL2Sq_nonneg _)
    have hym_past_ub : vecL2Sq (Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)) ≤
        6 * (n : ℝ) * c5 * εbar ^ 2 * vecL2Sq α + 6 * (n : ℝ) * (p : ℝ) * εbar ^ 2 +
        (3 / 2 : ℝ) * ∑ j : Fin n, vecL2Sq (σ ⟨j.1, by omega⟩) := by
      rw [vecL2Sq_uncurry]
      have hterm : ∀ j : Fin n, vecL2Sq (ym ⟨j.1, by omega⟩) ≤
          6 * c5 * εbar ^ 2 * vecL2Sq α + 6 * (p : ℝ) * εbar ^ 2 +
          (3 / 2 : ℝ) * vecL2Sq (σ ⟨j.1, by omega⟩) := by
        intro j
        have heq : ym ⟨j.1, by omega⟩ =
            (fun c => (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c)) + (-ε_past j) + (-σ ⟨j.1, by omega⟩) := by
          rw [hym_init j]; abel
        rw [heq]
        have h3 := vecL2Sq_three_6_6 (fun c => (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c))
          (-ε_past j) (-σ ⟨j.1, by omega⟩)
        rw [vecL2Sq_neg, vecL2Sq_neg] at h3
        have ha := hankelMat_noise_l2Sq_block_le hLN hε0 hεd α ⟨j.1, by omega⟩
        rw [hc5_eq] at ha
        have hb : vecL2Sq (ε_past j) ≤ (p : ℝ) * εbar ^ 2 := by
          have hb1 := vecL2Sq_le_card_mul_norm_sq (ε_past j)
          rw [Fintype.card_fin] at hb1
          have hb2 := pow_le_pow_left₀ (norm_nonneg _) (hε_past j) 2
          nlinarith [Nat.cast_nonneg (α := ℝ) p]
        linarith
      calc ∑ j : Fin n, vecL2Sq (ym ⟨j.1, by omega⟩)
          ≤ ∑ j : Fin n, (6 * c5 * εbar ^ 2 * vecL2Sq α + 6 * (p : ℝ) * εbar ^ 2 +
              (3 / 2 : ℝ) * vecL2Sq (σ ⟨j.1, by omega⟩)) := Finset.sum_le_sum fun j _ => hterm j
        _ = (n : ℝ) * (6 * c5 * εbar ^ 2 * vecL2Sq α + 6 * (p : ℝ) * εbar ^ 2) +
            (3 / 2 : ℝ) * ∑ j : Fin n, vecL2Sq (σ ⟨j.1, by omega⟩) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
        _ = _ := by ring
    have hρ2_nn : 0 ≤ ρ2 (n + k.1) := le_trans (matOpNorm2Sq_nonneg _) (hρ2 (n + k.1))
    have hmul := mul_le_mul_of_nonneg_left hym_past_ub hρ2_nn
    linarith
  · -- (10b) Exact l_inf bound
    rw [hdiff_eq]
    have h1 : ‖ym ⟨n + k.1, by omega⟩ + (-ek) + σ ⟨n + k.1, by omega⟩‖ ≤
        ‖ym ⟨n + k.1, by omega⟩‖ + ‖ek‖ + ‖σ ⟨n + k.1, by omega⟩‖ := by
      have ha := norm_add_le (ym ⟨n + k.1, by omega⟩ + (-ek)) (σ ⟨n + k.1, by omega⟩)
      have hb := norm_add_le (ym ⟨n + k.1, by omega⟩) (-ek)
      rw [norm_neg] at hb
      linarith
    have hek_inf : ‖ek‖ ≤ εbar * vecL1 α := hankelMat_noise_norm_le hLN hε0 hεd α ⟨n + k.1, by omega⟩
    have hym_k_inf : ‖ym ⟨n + k.1, by omega⟩‖ ≤
        ρinf (n + k.1) * ‖Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)‖ := by
      rw [hym_k]
      calc ‖(G.C * G.A ^ (n + k.1) * Φdag) *ᵥ Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)‖
          ≤ matOpNormInf (G.C * G.A ^ (n + k.1) * Φdag) *
              ‖Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)‖ :=
            norm_mulVec_le_matOpNormInf _ _
        _ ≤ ρinf (n + k.1) * ‖Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)‖ :=
            mul_le_mul_of_nonneg_right (hρinf (n + k.1)) (norm_nonneg _)
    have hym_past_inf : ‖Function.uncurry (fun j : Fin n => ym ⟨j.1, by omega⟩)‖ ≤
        εbar * (vecL1 α + 1) + ‖fun j : Fin n => σ ⟨j.1, by omega⟩‖ := by
      have hrhs_nn : 0 ≤ εbar * (vecL1 α + 1) + ‖fun j : Fin n => σ ⟨j.1, by omega⟩‖ :=
        add_nonneg (mul_nonneg hε0 (by linarith [vecL1_nonneg α])) (norm_nonneg _)
      rw [pi_norm_le_iff_of_nonneg hrhs_nn]
      rintro ⟨j, c⟩
      have hj : ‖ym ⟨j.1, by omega⟩‖ ≤ εbar * (vecL1 α + 1) + ‖fun l : Fin n => σ ⟨l.1, by omega⟩‖ := by
        rw [hym_init j]
        have ha := hankelMat_noise_norm_le hLN hε0 hεd α ⟨j.1, by omega⟩
        have hb := hε_past j
        have hc : ‖σ ⟨j.1, by omega⟩‖ ≤ ‖fun l : Fin n => σ ⟨l.1, by omega⟩‖ :=
          norm_le_pi_norm (fun l : Fin n => σ ⟨l.1, by omega⟩) j
        have hsub1 := norm_sub_le ((fun c => (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c)) - ε_past j) (σ ⟨j.1, by omega⟩)
        have hsub2 := norm_sub_le (fun c => (hankelMat (L + n) εd *ᵥ α) (⟨j.1, by omega⟩, c)) (ε_past j)
        linarith
      exact le_trans (norm_le_pi_norm (ym ⟨j.1, by omega⟩) c) hj
    have hρinf_nn : 0 ≤ ρinf (n + k.1) := le_trans (matOpNormInf_nonneg _) (hρinf (n + k.1))
    have hmul := mul_le_mul_of_nonneg_left hym_past_inf hρinf_nn
    linarith

-- Part A of n-step robust candidate: open-loop trajectory & deadbeat input feasibility
private lemma rob_nstep_open_loop {n m p N L : ℕ} (G : LTISystem n m p)
    (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (hn : 0 < n) (h2n : 2 * n ≤ L)
    (hmin : IsMinimal G) (hU0 : (0 : Fin m → ℝ) ∈ interior U)
    (hR : R.PosDef) (hQ : Q.PosDef) (hP : P.PosDef)
    (lam_α_min VROA : ℝ) (hlam_α_min : 0 < lam_α_min) (hVROA : 0 < VROA) :
    ∃ εbar0 : ℝ, 0 < εbar0 ∧
      ∀ (lam_α lam_σ εbar γ : ℝ)
        (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
        (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ)
        (ε : ℕ → Fin p → ℝ)
        (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ)
        (αs : Fin (N - (L + n) + 1) → ℝ) (σs : Fin (L + n) → Fin p → ℝ)
        (us : Fin (L + n) → Fin m → ℝ) (ys : Fin (L + n) → Fin p → ℝ),
        lam_α_min ≤ lam_α → 0 < lam_σ → 0 < εbar → εbar ≤ εbar0 → 0 < γ →
        IsStateTrajectory G ud yd xd →
        IsPersistentlyExciting (L + 2 * n) ud →
        (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
        (∀ j : ℕ, ‖ε j‖ ≤ εbar) →
        (∀ j : ℕ, x (j + 1) = G.A *ᵥ x j + G.B *ᵥ u j) →
        (∀ j : ℕ, y j = G.C *ᵥ x j + G.D *ᵥ u j) →
        let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
        let ytilde : ℕ → Fin p → ℝ := fun j => y j + ε j
        IsRobMPCOpt L ud ytilde_d U R Q lam_α lam_σ εbar (pastWindow n u t) (pastWindow n ytilde t) αs σs us ys →
        (∀ j : Fin n, u (t + n + j.1) = us ⟨n + j.1, by omega⟩) →
        lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n ytilde t) ≤ VROA →
        ∃ (yhat : Fin (L + n) → Fin p → ℝ) (xhat : Fin (L + n + 1) → Fin n → ℝ)
          (u_db : Fin n → Fin m → ℝ) (y_db : Fin n → Fin p → ℝ) (x_db : Fin (n + 1) → Fin n → ℝ),
          IsStateTrajectory G us yhat xhat ∧
          (∀ (k : ℕ) (hk : k ≤ 2 * n), xhat ⟨k, by omega⟩ = x (t + k)) ∧
          (∀ j : Fin n, yhat ⟨j.1, by omega⟩ = y (t + j.1)) ∧
          (∀ j : Fin n, yhat ⟨n + j.1, by omega⟩ = y (t + n + j.1)) ∧
          vecL2Sq (xhat ⟨L, by omega⟩) ≤
            matOpNorm2Sq (leftPseudoInv (obsMat G)) * ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩) ∧
          IsStateTrajectory G u_db y_db x_db ∧
          x_db 0 = xhat ⟨L, by omega⟩ ∧
          x_db ⟨n, by omega⟩ = 0 ∧
          (∀ j : Fin n, u_db j ∈ U) ∧
          vecL2Sq (Function.uncurry u_db) + vecL2Sq (Function.uncurry y_db) ≤
            (matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)) * vecL2Sq (xhat ⟨L, by omega⟩) := by
  let Φdag : Matrix (Fin n) (Fin n × Fin p) ℝ := leftPseudoInv (obsMat G)
  obtain ⟨rU, hrU, hballU⟩ := exists_ball_in_interior hU0
  have hΦleft : Φdag * obsMat G = 1 := leftPseudoInv_mul_eq_one (hmin.2.trans (Fintype.card_fin n).symm)
  -- Uniform upper bound M_rho on ‖C A^{n+k} Φdag‖_∞ over k < L
  let ρinf : ℕ → ℝ := fun j => matOpNormInf (G.C * G.A ^ j * Φdag)
  obtain ⟨Mρ, hMρ_eq⟩ : ∃ v : ℝ, v = ∑ k : Fin L, ρinf (n + k.1) := ⟨_, rfl⟩
  have hMρ_nn : 0 ≤ Mρ := by rw [hMρ_eq]; exact Finset.sum_nonneg fun k _ => matOpNormInf_nonneg _
  have hρinf_le_M : ∀ k : Fin L, ρinf (n + k.1) ≤ Mρ := fun k => by
    rw [hMρ_eq]; exact finset_le_sum_nonneg (fun j : Fin L => ρinf (n + j.1)) (fun _ => matOpNormInf_nonneg _) k
  obtain ⟨Kα, hKα_eq⟩ : ∃ v : ℝ, v = Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ) * Real.sqrt (VROA / lam_α_min) := ⟨_, rfl⟩
  have hKα_nn : 0 ≤ Kα := by rw [hKα_eq]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨C_inf, hCinf_eq⟩ : ∃ v : ℝ, v = 2 * (1 + Mρ) * (Kα + 1) := ⟨_, rfl⟩
  have hCinf_pos : 0 < C_inf := by
    rw [hCinf_eq]; exact mul_pos (mul_pos (by norm_num) (by linarith only [hMρ_nn])) (by linarith only [hKα_nn])
  obtain ⟨C_x, hCx_eq⟩ : ∃ v : ℝ, v = Real.sqrt (matOpNorm2Sq (deadbeatMat G) * matOpNorm2Sq Φdag * ((n * p : ℕ) : ℝ)) + 1 := ⟨_, rfl⟩
  have hCx_pos : 0 < C_x := by
    rw [hCx_eq]
    linarith only [Real.sqrt_nonneg (matOpNorm2Sq (deadbeatMat G) * matOpNorm2Sq Φdag * ((n * p : ℕ) : ℝ))]
  obtain ⟨s_req, hs_eq⟩ : ∃ v : ℝ, v = rU / (C_x * C_inf) := ⟨_, rfl⟩
  have hs_pos : 0 < s_req := by rw [hs_eq]; exact div_pos hrU (mul_pos hCx_pos hCinf_pos)
  obtain ⟨εbar0, hεbar0_eq⟩ : ∃ v : ℝ, v = min 1 (s_req ^ 2) := ⟨_, rfl⟩
  have hεbar0_pos : 0 < εbar0 := by rw [hεbar0_eq]; exact lt_min zero_lt_one (sq_pos_of_pos hs_pos)
  refine ⟨εbar0, hεbar0_pos, fun lam_α lam_σ εbar γ ud yd xd εd ε u y x t αs σs us ys
    hlam_α_ge hlam_σ hε hε_le hγ hxd hpe hεd hε_all hx_dyn hy_dyn => ?_⟩
  intro ytilde_d ytilde hopt hu_app hV_le
  have hlam_α : 0 < lam_α := lt_of_lt_of_le hlam_α_min hlam_α_ge
  have hLN : L + n ≤ N := by have := hpe.1; omega
  have hpe_Ln : IsPersistentlyExciting ((L + n) + n) ud := by
    have heq : (L + n) + n = L + 2 * n := by omega
    rw [heq]; exact hpe
  have hfs := hopt.1
  -- Open-loop trajectory (us, yhat, xhat) starting from x t
  let xhat : Fin (L + n + 1) → Fin n → ℝ := fun k =>
    G.A ^ k.1 *ᵥ x t +
      ∑ r ∈ Finset.range k.1,
        if hr : r < L + n then (G.A ^ (k.1 - 1 - r) * G.B) *ᵥ us ⟨r, hr⟩ else 0
  let yhat : Fin (L + n) → Fin p → ℝ := fun k => G.C *ᵥ xhat k.castSucc + G.D *ᵥ us k
  have htraj_hat : IsStateTrajectory G us yhat xhat := by
    refine ⟨fun k => ?_, fun _ => rfl⟩
    dsimp only [xhat]
    rw [Fin.val_succ, Fin.val_castSucc, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, dif_pos k.2]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, Matrix.mulVec_sum]
    rw [add_assoc]; congr 1; congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r < k.1 := Finset.mem_range.mp hr
    rw [dif_pos (by omega : r < L + n), dif_pos (by omega : r < L + n),
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    have hexp : k.1 - 1 - r + 1 = k.1 - r := by omega
    rw [hexp]
  have hxhat_cl : ∀ (k : ℕ) (hk : k ≤ 2 * n), xhat ⟨k, by omega⟩ = x (t + k) := by
    intro k hk
    induction k with
    | zero => simp [xhat]
    | succ k ih =>
      have h1 := htraj_hat.1 ⟨k, by omega⟩
      have h2 := hx_dyn (t + k)
      have hus_k : us ⟨k, by omega⟩ = u (t + k) := by
        by_cases hkn : k < n
        · exact (hfs.2.2.1 ⟨k, hkn⟩).1
        · have hidx : (⟨k, by omega⟩ : Fin (L + n)) = ⟨n + (k - n), by omega⟩ := Fin.ext (by dsimp; omega)
          have htidx : t + k = t + n + (k - n) := by omega
          rw [hidx, htidx]
          exact (hu_app ⟨k - n, by omega⟩).symm
      have hstep : xhat ⟨k + 1, by omega⟩ = G.A *ᵥ xhat ⟨k, by omega⟩ + G.B *ᵥ us ⟨k, by omega⟩ := h1
      have hstep2 : x (t + (k + 1)) = G.A *ᵥ x (t + k) + G.B *ᵥ u (t + k) := by
        have : t + (k + 1) = t + k + 1 := by omega
        rw [this]; exact h2
      rw [hstep, hstep2, ih (by omega), hus_k]
  have hyhat_past : ∀ j : Fin n, yhat ⟨j.1, by omega⟩ = y (t + j.1) := fun j => by
    have h1 := htraj_hat.2 ⟨j.1, by omega⟩
    have h2 := hy_dyn (t + j.1)
    rw [h1, h2, show xhat (⟨j.1, by omega⟩ : Fin (L + n)).castSucc = x (t + j.1) from
      hxhat_cl j.1 (by omega), (hfs.2.2.1 j).1]; rfl
  have hyhat_next : ∀ j : Fin n, yhat ⟨n + j.1, by omega⟩ = y (t + n + j.1) := fun j => by
    have h1 := htraj_hat.2 ⟨n + j.1, by omega⟩
    have h2 := hy_dyn (t + n + j.1)
    have hidx : t + (n + j.1) = t + n + j.1 := by omega
    rw [h1, h2, show xhat (⟨n + j.1, by omega⟩ : Fin (L + n)).castSucc = x (t + (n + j.1)) from
      hxhat_cl (n + j.1) (by omega), hidx, hu_app j]
  -- Bound xhat L via observability on [L, L + n - 1] where us = 0 and ys = 0
  have hobs_xhatL : obsMat G *ᵥ xhat ⟨L, by omega⟩ =
      Function.uncurry (fun j : Fin n => yhat ⟨L + j.1, by omega⟩) := by
    have htraj_tail : IsStateTrajectory G (fun _ : Fin n => (0 : Fin m → ℝ))
        (fun j : Fin n => yhat ⟨L + j.1, by omega⟩)
        (fun j : Fin (n + 1) => xhat ⟨L + j.1, by omega⟩) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have h1 := htraj_hat.1 ⟨L + j.1, by omega⟩
        rw [(hfs.2.2.2.1 j).1] at h1
        simpa [Nat.add_assoc] using h1
      · have h1 := htraj_hat.2 ⟨L + j.1, by omega⟩
        rw [(hfs.2.2.2.1 j).1] at h1
        exact h1
    exact lti_obs_zero_input_eq htraj_tail (fun _ => rfl)
  have hxhatL_eq : xhat ⟨L, by omega⟩ =
      Φdag *ᵥ Function.uncurry (fun j : Fin n => yhat ⟨L + j.1, by omega⟩) := by
    rw [← hobs_xhatL, Matrix.mulVec_mulVec, hΦleft, Matrix.one_mulVec]
  have hxhatL_l2 : vecL2Sq (xhat ⟨L, by omega⟩) ≤
      matOpNorm2Sq Φdag * ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩) := by
    have heq : Function.uncurry (fun j : Fin n => yhat ⟨L + j.1, by omega⟩) =
        Function.uncurry (fun j : Fin n => yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩) := by
      ext ⟨j, c⟩
      simp [(hfs.2.2.2.1 j).2]
    rw [hxhatL_eq, heq, ← vecL2Sq_uncurry]
    exact vecL2Sq_mulVec_le Φdag _
  -- Bound ‖αs‖_1 and ‖σs‖_∞ from V_t ≤ VROA
  have hαs_l2 : lam_α * εbar * vecL2Sq αs ≤ VROA := by
    have hopt_eq := robOptVal_eq_of_opt hopt
    unfold lyapV at hV_le
    rw [hopt_eq] at hV_le
    unfold robCost at hV_le
    have hst : 0 ≤ ∑ k : Fin L, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (quadForm_nonneg_of_posDef hR _)
        (quadForm_nonneg_of_posDef hQ _)
    have hσ_nn : 0 ≤ lam_σ * vecL2Sq (Function.uncurry σs) := mul_nonneg hlam_σ.le (vecL2Sq_nonneg _)
    have hP_nn : 0 ≤ γ * quadForm P (xiVec (pastWindow n u t) (pastWindow n y t)) :=
      mul_nonneg hγ.le (quadForm_nonneg_of_posDef hP _)
    linarith only [hV_le, hst, hσ_nn, hP_nn]
  have hεα_l1 : εbar * vecL1 αs ≤ Kα * Real.sqrt εbar := by
    have h1 := vecL1_le_sqrt_card_mul_vecL2 αs
    rw [Fintype.card_fin] at h1
    have hα_sq : vecL2Sq αs ≤ VROA / (lam_α_min * εbar) := by
      rw [le_div_iff₀ (mul_pos hlam_α_min hε)]
      have h2 : lam_α_min * εbar * vecL2Sq αs ≤ lam_α * εbar * vecL2Sq αs :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_α_ge hε.le) (vecL2Sq_nonneg αs)
      linarith only [h2, hαs_l2]
    have hα_l2 : vecL2 αs ≤ Real.sqrt (VROA / lam_α_min) / Real.sqrt εbar := by
      unfold vecL2
      calc Real.sqrt (vecL2Sq αs) ≤ Real.sqrt (VROA / (lam_α_min * εbar)) := Real.sqrt_le_sqrt hα_sq
        _ = Real.sqrt ((VROA / lam_α_min) / εbar) := by rw [div_div]
        _ = Real.sqrt (VROA / lam_α_min) / Real.sqrt εbar := Real.sqrt_div (div_nonneg hVROA.le hlam_α_min.le) _
    have h2 : εbar * vecL2 αs ≤ Real.sqrt (VROA / lam_α_min) * Real.sqrt εbar := by
      have hmul := mul_le_mul_of_nonneg_left hα_l2 hε.le
      have halg : εbar * (Real.sqrt (VROA / lam_α_min) / Real.sqrt εbar) =
          Real.sqrt (VROA / lam_α_min) * Real.sqrt εbar := by
        have hsq : Real.sqrt εbar * Real.sqrt εbar = εbar := Real.mul_self_sqrt hε.le
        have hne : Real.sqrt εbar ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        field_simp [hne]; linarith only [hsq]
      linarith only [hmul, halg]
    calc εbar * vecL1 αs ≤ εbar * (Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ) * vecL2 αs) :=
          mul_le_mul_of_nonneg_left h1 hε.le
      _ = Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ) * (εbar * vecL2 αs) := by ring
      _ ≤ Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ) * (Real.sqrt (VROA / lam_α_min) * Real.sqrt εbar) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Kα * Real.sqrt εbar := by rw [hKα_eq]; ring
  -- Apply Lemma 2 (prove_claim_4) to bound ‖yhat_{L+j}‖_∞ for j : Fin n
  have hε_le' : εbar ≤ min 1 (s_req ^ 2) := by rwa [← hεbar0_eq]
  have hε_le1 : εbar ≤ 1 := le_trans hε_le' (min_le_left _ _)
  have hε_le_sqrt : εbar ≤ Real.sqrt εbar := by
    have h1 : εbar ^ 2 ≤ εbar := by
      have hm := mul_le_mul_of_nonneg_left hε_le1 hε.le
      rw [sq]; linarith only [hm]
    calc εbar = Real.sqrt (εbar ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt εbar := Real.sqrt_le_sqrt h1
  have hyhat_tail_inf : ∀ j : Fin n, ‖yhat ⟨L + j.1, by omega⟩‖ ≤ C_inf * Real.sqrt εbar := by
    intro j
    let k : Fin L := ⟨L - n + j.1, by omega⟩
    have hk_idx : (⟨n + k.1, by omega⟩ : Fin (L + n)) = ⟨L + j.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    have hlem2 := (prove_claim_4 G ud yd εd U εbar (pastWindow n u t) (pastWindow n y t) (pastWindow n ε t)
      αs σs us ys yhat Φdag (fun j => matOpNorm2Sq (G.C * G.A ^ j * Φdag)) ρinf
      hn hLN hmin ⟨xd, hxd⟩ hε.le hεd (fun l => hε_all (t + l.1)) hΦleft
      (fun _ => le_rfl) (fun _ => le_rfl) hfs ⟨xhat, htraj_hat⟩ hyhat_past k).2
    rw [hk_idx, (hfs.2.2.2.1 j).2, sub_zero] at hlem2
    have hσk := hfs.2.2.2.2.2 ⟨L + j.1, by omega⟩
    have hσp : ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖ ≤ εbar * (1 + vecL1 αs) := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (by linarith only [vecL1_nonneg αs]))]
      intro l; exact hfs.2.2.2.2.2 ⟨l.1, by omega⟩
    have hρle := hρinf_le_M k
    have hterm_nn : 0 ≤ εbar * (vecL1 αs + 1) + ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖ :=
      add_nonneg (mul_nonneg hε.le (by linarith only [vecL1_nonneg αs])) (norm_nonneg _)
    have h1 : ‖yhat ⟨L + j.1, by omega⟩‖ ≤
        εbar * vecL1 αs + εbar * (1 + vecL1 αs) + Mρ * (2 * εbar * (1 + vecL1 αs)) := by
      have hm := mul_le_mul hρle (show εbar * (vecL1 αs + 1) + ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖ ≤
          2 * εbar * (1 + vecL1 αs) by linarith only [hσp]) hterm_nn hMρ_nn
      linarith only [hlem2, hσk, hm]
    have h2 : εbar * (1 + vecL1 αs) ≤ (Kα + 1) * Real.sqrt εbar := by
      have heq : εbar * (1 + vecL1 αs) = εbar + εbar * vecL1 αs := by ring
      linarith only [heq, hε_le_sqrt, hεα_l1]
    have h3 : εbar * vecL1 αs + εbar * (1 + vecL1 αs) + Mρ * (2 * εbar * (1 + vecL1 αs)) ≤
        C_inf * Real.sqrt εbar := by
      have hm1 : Mρ * (2 * εbar * (1 + vecL1 αs)) ≤ Mρ * (2 * (Kα + 1) * Real.sqrt εbar) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2]) hMρ_nn
      have hsq_nn : 0 ≤ Real.sqrt εbar := Real.sqrt_nonneg εbar
      rw [hCinf_eq]
      linarith only [hεα_l1, h2, hm1, hsq_nn]
    linarith only [h1, h3]
  -- Deadbeat trajectory from xhat L to 0 in n steps
  obtain ⟨u_db, y_db, x_db, htraj_db, hdb0, hdbn, hu_db_eq, hy_db_eq, hdb_norm⟩ :=
    lti_deadbeat_norm_bound hmin.1 (xhat ⟨L, by omega⟩)
  have hu_db_inU : ∀ j : Fin n, u_db j ∈ U := fun j => by
    apply hballU
    have h1 : vecL2Sq (u_db j) ≤ vecL2Sq (Function.uncurry u_db) := by
      rw [vecL2Sq_uncurry]
      exact finset_le_sum_nonneg (fun l : Fin n => vecL2Sq (u_db l)) (fun l => vecL2Sq_nonneg _) j
    have h2 : vecL2Sq (Function.uncurry u_db) ≤ matOpNorm2Sq (deadbeatMat G) * vecL2Sq (xhat ⟨L, by omega⟩) := by
      rw [hu_db_eq]; exact vecL2Sq_mulVec_le (deadbeatMat G) _
    have h3 : ∑ l : Fin n, vecL2Sq (yhat ⟨L + l.1, by omega⟩ - ys ⟨L + l.1, by omega⟩) ≤
        ((n * p : ℕ) : ℝ) * (C_inf * Real.sqrt εbar) ^ 2 := by
      calc ∑ l : Fin n, vecL2Sq (yhat ⟨L + l.1, by omega⟩ - ys ⟨L + l.1, by omega⟩)
          = ∑ l : Fin n, vecL2Sq (yhat ⟨L + l.1, by omega⟩) := by
            refine Finset.sum_congr rfl fun l _ => by rw [(hfs.2.2.2.1 l).2, sub_zero]
        _ ≤ ∑ _l : Fin n, (p : ℝ) * (C_inf * Real.sqrt εbar) ^ 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            have ha := vecL2Sq_le_card_mul_norm_sq (yhat ⟨L + l.1, by omega⟩)
            rw [Fintype.card_fin] at ha
            have hb := pow_le_pow_left₀ (norm_nonneg _) (hyhat_tail_inf l) 2
            have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p)
            linarith only [ha, hc]
        _ = ((n * p : ℕ) : ℝ) * (C_inf * Real.sqrt εbar) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have h4 : vecL2Sq (u_db j) ≤
        (matOpNorm2Sq (deadbeatMat G) * matOpNorm2Sq Φdag * ((n * p : ℕ) : ℝ)) *
          (C_inf * Real.sqrt εbar) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_left h3 (matOpNorm2Sq_nonneg Φdag)
      have hb := mul_le_mul_of_nonneg_left (le_trans hxhatL_l2 ha) (matOpNorm2Sq_nonneg (deadbeatMat G))
      linarith only [h1, h2, hb]
    have h5 : matOpNorm2Sq (deadbeatMat G) * matOpNorm2Sq Φdag * ((n * p : ℕ) : ℝ) ≤ C_x ^ 2 := by
      have hnn : 0 ≤ matOpNorm2Sq (deadbeatMat G) * matOpNorm2Sq Φdag * ((n * p : ℕ) : ℝ) :=
        mul_nonneg (mul_nonneg (matOpNorm2Sq_nonneg _) (matOpNorm2Sq_nonneg _)) (Nat.cast_nonneg _)
      rw [← Real.sq_sqrt hnn]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [hCx_eq]; linarith only) 2
    have h6 : (Real.sqrt εbar) ^ 2 ≤ s_req ^ 2 := by
      rw [Real.sq_sqrt hε.le]; exact le_trans hε_le' (min_le_right _ _)
    have h7 : C_x ^ 2 * (C_inf * Real.sqrt εbar) ^ 2 ≤ rU ^ 2 := by
      have halg : C_x ^ 2 * (C_inf ^ 2 * s_req ^ 2) = rU ^ 2 := by
        rw [hs_eq]; field_simp [hCx_pos.ne', hCinf_pos.ne']
      calc C_x ^ 2 * (C_inf * Real.sqrt εbar) ^ 2
          = C_x ^ 2 * (C_inf ^ 2 * (Real.sqrt εbar) ^ 2) := by ring
        _ ≤ C_x ^ 2 * (C_inf ^ 2 * s_req ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 (sq_nonneg _)) (sq_nonneg _)
        _ = rU ^ 2 := halg
    have h8 : (matOpNorm2Sq (deadbeatMat G) * matOpNorm2Sq Φdag * ((n * p : ℕ) : ℝ)) *
        (C_inf * Real.sqrt εbar) ^ 2 ≤ C_x ^ 2 * (C_inf * Real.sqrt εbar) ^ 2 :=
      mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
    linarith only [h4, h7, h8]
  exact ⟨yhat, xhat, u_db, y_db, x_db, htraj_hat, hxhat_cl, hyhat_past, hyhat_next,
    hxhatL_l2, htraj_db, hdb0, hdbn, hu_db_inU, hdb_norm⟩

-- Shared n-step robust candidate construction (drives both Proposition 1 and Theorem 3)
private lemma rob_nstep_candidate {n m p N L : ℕ} (G : LTISystem n m p)
    (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (hn : 0 < n) (h2n : 2 * n ≤ L)
    (hmin : IsMinimal G) (hU0 : (0 : Fin m → ℝ) ∈ interior U)
    (hR : R.PosDef) (hQ : Q.PosDef) (hP : P.PosDef) :
    let Φdag : Matrix (Fin n) (Fin n × Fin p) ℝ := leftPseudoInv (obsMat G)
    let Γuy : ℝ := matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)
    let c5 : ℝ := (p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)
    ∀ (lam_α_min VROA : ℝ), 0 < lam_α_min → 0 < VROA →
      ∃ εbar0 : ℝ, 0 < εbar0 ∧
        ∀ (lam_α lam_σ εbar γ : ℝ)
          (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
          (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ)
          (ε : ℕ → Fin p → ℝ)
          (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ)
          (αs : Fin (N - (L + n) + 1) → ℝ) (σs : Fin (L + n) → Fin p → ℝ)
          (us : Fin (L + n) → Fin m → ℝ) (ys : Fin (L + n) → Fin p → ℝ),
          lam_α_min ≤ lam_α → 0 < lam_σ → 0 < εbar → εbar ≤ εbar0 → 0 < γ →
          IsStateTrajectory G ud yd xd →
          IsPersistentlyExciting (L + 2 * n) ud →
          (∀ k : Fin N, ‖εd k‖ ≤ εbar) →
          (∀ j : ℕ, ‖ε j‖ ≤ εbar) →
          (∀ j : ℕ, x (j + 1) = G.A *ᵥ x j + G.B *ᵥ u j) →
          (∀ j : ℕ, y j = G.C *ᵥ x j + G.D *ᵥ u j) →
          let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
          let ytilde : ℕ → Fin p → ℝ := fun j => y j + ε j
          IsRobMPCOpt L ud ytilde_d U R Q lam_α lam_σ εbar (pastWindow n u t) (pastWindow n ytilde t) αs σs us ys →
          (∀ j : Fin n, u (t + n + j.1) = us ⟨n + j.1, by omega⟩) →
          lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n ytilde t) ≤ VROA →
          ∃ (α' : Fin (N - (L + n) + 1) → ℝ) (σ' : Fin (L + n) → Fin p → ℝ)
            (u' : Fin (L + n) → Fin m → ℝ) (y' : Fin (L + n) → Fin p → ℝ)
            (yhat : Fin (L + n) → Fin p → ℝ) (xhat : Fin (L + n + 1) → Fin n → ℝ),
            RobMPCFeas L ud ytilde_d U εbar (pastWindow n u (t + n)) (pastWindow n ytilde (t + n)) α' σ' u' y' ∧
            IsStateTrajectory G us yhat xhat ∧
            (∀ j : Fin n, yhat ⟨j.1, by omega⟩ = y (t + j.1)) ∧
            (∀ j : Fin n, yhat ⟨n + j.1, by omega⟩ = y (t + n + j.1)) ∧
            vecL2Sq (xhat ⟨L, by omega⟩) ≤
              matOpNorm2Sq Φdag * ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩) ∧
            vecL2Sq α' ≤ cPE L ud xd *
              (vecL2Sq (x (t + n)) + (∑ k : Fin (L - n), vecL2Sq (us ⟨n + k.1, by omega⟩)) +
                Γuy * vecL2Sq (xhat ⟨L, by omega⟩)) ∧
            vecL2Sq (Function.uncurry σ') ≤
              2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 +
              c5 * ((L + 2 * n : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α' ∧
            (∑ k : Fin L, stageCost R Q (u' ⟨n + k.1, by omega⟩) (y' ⟨n + k.1, by omega⟩)) -
              (∑ k : Fin L, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) ≤
              max (matMaxEig Q) (matMaxEig R) * Γuy * vecL2Sq (xhat ⟨L, by omega⟩) -
              (∑ k : Fin n, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) +
              ∑ k : Fin (L - 2 * n),
                (quadForm Q (yhat ⟨2 * n + k.1, by omega⟩) - quadForm Q (ys ⟨2 * n + k.1, by omega⟩)) := by
  intro Φdag Γuy c5 lam_α_min VROA hlam_α_min hVROA
  have h0U : (0 : Fin m → ℝ) ∈ U := interior_subset hU0
  obtain ⟨εbar0, hεbar0_pos, hol⟩ :=
    rob_nstep_open_loop G U R Q P hn h2n hmin hU0 hR hQ hP lam_α_min VROA hlam_α_min hVROA
  refine ⟨εbar0, hεbar0_pos, fun lam_α lam_σ εbar γ ud yd xd εd ε u y x t αs σs us ys
    hlam_α_ge hlam_σ hε hε_le hγ hxd hpe hεd hε_all hx_dyn hy_dyn => ?_⟩
  intro ytilde_d ytilde hopt hu_app hV_le
  have hLN : L + n ≤ N := by have := hpe.1; omega
  have hpe_Ln : IsPersistentlyExciting ((L + n) + n) ud := by
    have heq : (L + n) + n = L + 2 * n := by omega
    rw [heq]; exact hpe
  have hfs := hopt.1
  obtain ⟨yhat, xhat, u_db, y_db, x_db, htraj_hat, hxhat_cl, hyhat_past, hyhat_next,
    hxhatL_l2, htraj_db, hdb0, hdbn, hu_db_inU, hdb_norm⟩ :=
    hol lam_α lam_σ εbar γ ud yd xd εd ε u y x t αs σs us ys
      hlam_α_ge hlam_σ hε hε_le hγ hxd hpe hεd hε_all hx_dyn hy_dyn hopt hu_app hV_le
  -- Construct shifted + deadbeat candidate (u', ytrue', x') of length L + n at time t + n
  let u' : Fin (L + n) → Fin m → ℝ := fun k =>
    if h1 : k.1 < L - n then us ⟨n + k.1, by omega⟩
    else if h2 : k.1 < L then u_db ⟨k.1 - (L - n), by omega⟩
    else 0
  let ytrue' : Fin (L + n) → Fin p → ℝ := fun k =>
    if h1 : k.1 < L - n then yhat ⟨n + k.1, by omega⟩
    else if h2 : k.1 < L then y_db ⟨k.1 - (L - n), by omega⟩
    else 0
  let x' : Fin (L + n + 1) → Fin n → ℝ := fun k =>
    if h1 : k.1 < L - n then xhat ⟨n + k.1, by omega⟩
    else if h2 : k.1 < L then x_db ⟨k.1 - (L - n), by omega⟩
    else 0
  have htraj' : IsStateTrajectory G u' ytrue' x' := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · dsimp only [x', u']
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h1 : k.1 < L - n
      · rw [dif_pos h1, dif_pos h1]
        by_cases h1s : k.1 + 1 < L - n
        · rw [dif_pos h1s]
          have hstep := htraj_hat.1 ⟨n + k.1, by omega⟩
          have hidx : (⟨n + k.1, by omega⟩ : Fin (L + n)).succ = ⟨n + (k.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at hstep; exact hstep
        · have hkeq : k.1 + 1 = L - n := by omega
          rw [dif_neg h1s, dif_pos (by omega : k.1 + 1 < L)]
          have h0 : (⟨k.1 + 1 - (L - n), by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by dsimp; omega)
          rw [h0, hdb0]
          have hstep := htraj_hat.1 ⟨n + k.1, by omega⟩
          have hidx : (⟨n + k.1, by omega⟩ : Fin (L + n)).succ = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hstep; exact hstep
      · by_cases h2 : k.1 < L
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          by_cases h2s : k.1 + 1 < L
          · rw [dif_neg (by omega : ¬ k.1 + 1 < L - n), dif_pos h2s]
            have hstep := htraj_db.1 ⟨k.1 - (L - n), by omega⟩
            have hidx : (⟨k.1 - (L - n), by omega⟩ : Fin n).succ = ⟨k.1 + 1 - (L - n), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx] at hstep; exact hstep
          · have hkeq : k.1 + 1 = L := by omega
            rw [dif_neg (by omega : ¬ k.1 + 1 < L - n), dif_neg h2s]
            have hstep := htraj_db.1 ⟨k.1 - (L - n), by omega⟩
            have hidx : (⟨k.1 - (L - n), by omega⟩ : Fin n).succ = ⟨n, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx, hdbn] at hstep; exact hstep
        · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2,
            dif_neg (by omega : ¬ k.1 + 1 < L - n), dif_neg (by omega : ¬ k.1 + 1 < L)]
          simp
    · dsimp only [ytrue', x', u']
      simp only [Fin.val_castSucc]
      by_cases h1 : k.1 < L - n
      · rw [dif_pos h1, dif_pos h1, dif_pos h1]; exact htraj_hat.2 ⟨n + k.1, by omega⟩
      · by_cases h2 : k.1 < L
        · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
          exact htraj_db.2 ⟨k.1 - (L - n), by omega⟩
        · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]; simp
  let α' : Fin (N - (L + n) + 1) → ℝ :=
    rightPseudoInv (huxMat (L + n) ud xd) *ᵥ Sum.elim (Function.uncurry u') (x' 0)
  have hwill := willems_hux_rightInv_apply hmin.1 hxd hpe_Ln u' ytrue' x' htraj'
  let y' : Fin (L + n) → Fin p → ℝ := fun k =>
    if h1 : k.1 < n then ytilde (t + n + k.1) else ytrue' k
  let σ' : Fin (L + n) → Fin p → ℝ := fun k c =>
    (hankelMat (L + n) ytilde_d *ᵥ α') (k, c) - y' k c
  have hytilde_split : ∀ k : Fin (L + n),
      (fun c => (hankelMat (L + n) ytilde_d *ᵥ α') (k, c)) =
      ytrue' k + (fun c => (hankelMat (L + n) εd *ᵥ α') (k, c)) := by
    intro k; ext c
    simp only [Pi.add_apply]
    rw [hankelMat_mulVec_apply hLN, hankelMat_mulVec_apply hLN]
    have hyk : ytrue' k c = (hankelMat (L + n) yd *ᵥ α') (k, c) := (congrFun hwill.2 (k, c)).symm
    rw [hyk, hankelMat_mulVec_apply hLN]
    simp only [ytilde_d, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hσ'_formula : ∀ k : Fin (L + n),
      σ' k = (fun c => (hankelMat (L + n) εd *ᵥ α') (k, c)) -
        (if h1 : k.1 < n then ε (t + n + k.1) else 0) := by
    intro k; ext c
    have hsp := congrFun (hytilde_split k) c
    change (hankelMat (L + n) ytilde_d *ᵥ α') (k, c) - y' k c = _
    rw [hsp]
    dsimp only [y', ytilde]
    by_cases h1 : k.1 < n
    · rw [dif_pos h1, dif_pos h1]
      have hytr : ytrue' k = y (t + n + k.1) := by
        dsimp only [ytrue']; rw [dif_pos (by omega : k.1 < L - n)]
        exact hyhat_next ⟨k.1, h1⟩
      rw [hytr]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · simp [h1]
  have hfeas' : RobMPCFeas L ud ytilde_d U εbar (pastWindow n u (t + n)) (pastWindow n ytilde (t + n)) α' σ' u' y' := by
    refine ⟨hwill.1, ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · ext ⟨k, c⟩; simp [σ', Function.uncurry]
    · dsimp only [u', y', pastWindow]
      rw [dif_pos (by omega : k.1 < L - n), dif_pos k.2]
      exact ⟨(hu_app k).symm, rfl⟩
    · dsimp only [u', y', ytrue']
      rw [dif_neg (by omega : ¬ L + k.1 < L - n), dif_neg (by omega : ¬ L + k.1 < L),
        dif_neg (by omega : ¬ L + k.1 < n), dif_neg (by omega : ¬ L + k.1 < L - n),
        dif_neg (by omega : ¬ L + k.1 < L)]
      exact ⟨rfl, rfl⟩
    · dsimp only [u']
      by_cases h1 : n + k.1 < L - n
      · rw [dif_pos h1]
        have hidx : (⟨n + (n + k.1), by omega⟩ : Fin (L + n)) = ⟨n + (n + k.1), by omega⟩ := rfl
        exact hfs.2.2.2.2.1 ⟨n + k.1, by omega⟩
      · by_cases h2 : n + k.1 < L
        · rw [dif_neg h1, dif_pos h2]
          exact hu_db_inU ⟨n + k.1 - (L - n), by omega⟩
        · rw [dif_neg h1, dif_neg h2]; exact h0U
    · rw [hσ'_formula k]
      have h1 := hankelMat_noise_norm_le hLN hε.le hεd α' k
      by_cases h1k : k.1 < n
      · rw [dif_pos h1k]
        calc ‖(fun c => (hankelMat (L + n) εd *ᵥ α') (k, c)) - ε (t + n + k.1)‖
            ≤ ‖fun c => (hankelMat (L + n) εd *ᵥ α') (k, c)‖ + ‖ε (t + n + k.1)‖ := norm_sub_le _ _
          _ ≤ εbar * vecL1 α' + εbar := add_le_add h1 (hε_all _)
          _ = εbar * (1 + vecL1 α') := by ring
      · rw [dif_neg h1k, sub_zero]
        have h1' : εbar * vecL1 α' ≤ εbar * (1 + vecL1 α') :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
        linarith
  -- Bound ‖α'‖_2^2
  have hα'_ub : vecL2Sq α' ≤ cPE L ud xd *
      (vecL2Sq (x (t + n)) + (∑ k : Fin (L - n), vecL2Sq (us ⟨n + k.1, by omega⟩)) +
        Γuy * vecL2Sq (xhat ⟨L, by omega⟩)) := by
    have h1 : vecL2Sq α' ≤ cPE L ud xd * (vecL2Sq (Function.uncurry u') + vecL2Sq (x' 0)) := by
      unfold cPE
      simpa only [vecL2Sq_sum_elim] using
        vecL2Sq_mulVec_le (rightPseudoInv (huxMat (L + n) ud xd))
          (Sum.elim (Function.uncurry u') (x' 0))
    have hx'0 : x' 0 = x (t + n) := by
      dsimp only [x']; simp [show 0 < L - n by omega]
      exact hxhat_cl n (by omega)
    have hu'_sq : vecL2Sq (Function.uncurry u') =
        (∑ k : Fin (L - n), vecL2Sq (us ⟨n + k.1, by omega⟩)) + vecL2Sq (Function.uncurry u_db) := by
      rw [vecL2Sq_uncurry, vecL2Sq_uncurry]
      rw [sum_fin_eq_sum_range_dite]
      rw [show Finset.range (L + n) = Finset.range (((L - n) + n) + n) from by congr 1; omega,
        Finset.sum_range_add, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range n,
          (if hk : (L - n) + n + k < L + n then vecL2Sq (u' ⟨(L - n) + n + k, hk⟩) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < n := Finset.mem_range.mp hk
        rw [dif_pos (by omega)]; dsimp only [u']; rw [dif_neg (by omega), dif_neg (by omega)]
        exact vecL2Sq_eq_zero.mpr rfl
      rw [htail, add_zero]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]; dsimp only [u']; rw [dif_pos k.2]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]; dsimp only [u']
        rw [dif_neg (by omega), dif_pos (by omega)]
        have hidx : (⟨(L - n) + k.1 - (L - n), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hidx]
    have hudb_le : vecL2Sq (Function.uncurry u_db) ≤ Γuy * vecL2Sq (xhat ⟨L, by omega⟩) := by
      linarith [vecL2Sq_nonneg (Function.uncurry y_db)]
    rw [hx'0, hu'_sq] at h1
    have hle : (∑ k : Fin (L - n), vecL2Sq (us ⟨n + k.1, by omega⟩)) + vecL2Sq (Function.uncurry u_db) +
        vecL2Sq (x (t + n)) ≤
        vecL2Sq (x (t + n)) + (∑ k : Fin (L - n), vecL2Sq (us ⟨n + k.1, by omega⟩)) +
        Γuy * vecL2Sq (xhat ⟨L, by omega⟩) := by linarith only [hudb_le]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hle (matOpNorm2Sq_nonneg _))
  -- Bound ‖σ'‖_2^2
  have hσ'_ub : vecL2Sq (Function.uncurry σ') ≤
      2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 +
      c5 * ((L + 2 * n : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α' := by
    rw [vecL2Sq_uncurry]
    rw [sum_fin_eq_sum_range_dite]
    rw [show Finset.range (L + n) = Finset.range (n + L) from by congr 1; omega,
      Finset.sum_range_add]
    have hc5_eq : (p : ℝ) * ((N - (L + n) + 1 : ℕ) : ℝ) = c5 := by
      dsimp only [c5]; congr 2; omega
    have h1 : ∑ k ∈ Finset.range n,
        (if hk : k < L + n then vecL2Sq (σ' ⟨k, hk⟩) else 0) ≤
        2 * (n : ℝ) * c5 * εbar ^ 2 * vecL2Sq α' + 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 := by
      have hterm : ∀ k ∈ Finset.range n,
          (if hk : k < L + n then vecL2Sq (σ' ⟨k, hk⟩) else 0) ≤
          2 * c5 * εbar ^ 2 * vecL2Sq α' + 2 * (p : ℝ) * εbar ^ 2 := by
        intro k hk
        have hkn : k < n := Finset.mem_range.mp hk
        rw [dif_pos (by omega), hσ'_formula ⟨k, by omega⟩, dif_pos hkn]
        have hsub := vecL2Sq_sub_le (fun c => (hankelMat (L + n) εd *ᵥ α') (⟨k, by omega⟩, c)) (ε (t + n + k))
        have hb1 := hankelMat_noise_l2Sq_block_le hLN hε.le hεd α' ⟨k, by omega⟩
        rw [hc5_eq] at hb1
        have hb2 : vecL2Sq (ε (t + n + k)) ≤ (p : ℝ) * εbar ^ 2 := by
          have ha := vecL2Sq_le_card_mul_norm_sq (ε (t + n + k))
          rw [Fintype.card_fin] at ha
          have hb := pow_le_pow_left₀ (norm_nonneg _) (hε_all (t + n + k)) 2
          have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) p)
          linarith
        linarith
      calc ∑ k ∈ Finset.range n, (if hk : k < L + n then vecL2Sq (σ' ⟨k, hk⟩) else 0)
          ≤ ∑ _k ∈ Finset.range n, (2 * c5 * εbar ^ 2 * vecL2Sq α' + 2 * (p : ℝ) * εbar ^ 2) :=
            Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h2 : ∑ k ∈ Finset.range L,
        (if hk : n + k < L + n then vecL2Sq (σ' ⟨n + k, hk⟩) else 0) ≤
        (L : ℝ) * c5 * εbar ^ 2 * vecL2Sq α' := by
      have hterm : ∀ k ∈ Finset.range L,
          (if hk : n + k < L + n then vecL2Sq (σ' ⟨n + k, hk⟩) else 0) ≤
          c5 * εbar ^ 2 * vecL2Sq α' := by
        intro k hk
        have hkL : k < L := Finset.mem_range.mp hk
        rw [dif_pos (by omega), hσ'_formula ⟨n + k, by omega⟩]
        have hnot : ¬ ((⟨n + k, by omega⟩ : Fin (L + n)).1 < n) := by dsimp; omega
        rw [dif_neg hnot, sub_zero]
        have hb1 := hankelMat_noise_l2Sq_block_le hLN hε.le hεd α' ⟨n + k, by omega⟩
        rwa [hc5_eq] at hb1
      calc ∑ k ∈ Finset.range L, (if hk : n + k < L + n then vecL2Sq (σ' ⟨n + k, hk⟩) else 0)
          ≤ ∑ _k ∈ Finset.range L, (c5 * εbar ^ 2 * vecL2Sq α') := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hcast : ((L + 2 * n : ℕ) : ℝ) = (L : ℝ) + 2 * (n : ℝ) := by push_cast; ring
    rw [hcast]; linarith
  -- Stage cost difference decomposition (15)
  have hstage_diff :
      (∑ k : Fin L, stageCost R Q (u' ⟨n + k.1, by omega⟩) (y' ⟨n + k.1, by omega⟩)) -
      (∑ k : Fin L, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) ≤
      max (matMaxEig Q) (matMaxEig R) * Γuy * vecL2Sq (xhat ⟨L, by omega⟩) -
      (∑ k : Fin n, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) +
      ∑ k : Fin (L - 2 * n),
        (quadForm Q (yhat ⟨2 * n + k.1, by omega⟩) - quadForm Q (ys ⟨2 * n + k.1, by omega⟩)) := by
    have hs1 : ∑ k : Fin L, stageCost R Q (u' ⟨n + k.1, by omega⟩) (y' ⟨n + k.1, by omega⟩) =
        (∑ k : Fin (L - 2 * n), stageCost R Q (us ⟨2 * n + k.1, by omega⟩) (yhat ⟨2 * n + k.1, by omega⟩)) +
        (∑ k : Fin n, stageCost R Q (u_db k) (y_db k)) := by
      rw [sum_fin_eq_sum_range_dite]
      rw [show Finset.range L = Finset.range (((L - 2 * n) + n) + n) from by congr 1; omega,
        Finset.sum_range_add, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range n,
          (if hk : (L - 2 * n) + n + k < L then
            stageCost R Q (u' ⟨n + ((L - 2 * n) + n + k), by omega⟩)
              (y' ⟨n + ((L - 2 * n) + n + k), by omega⟩) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < n := Finset.mem_range.mp hk
        rw [dif_pos (by omega)]
        dsimp only [u', y', ytrue']
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        simp [stageCost, quadForm]
      rw [htail, add_zero]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]
        dsimp only [u', y', ytrue']
        rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hidx : (⟨n + (n + k.1), by omega⟩ : Fin (L + n)) = ⟨2 * n + k.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]
        dsimp only [u', y', ytrue']
        rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        have hidx : (⟨n + ((L - 2 * n) + k.1) - (L - n), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hidx]
    have hs2 : ∑ k : Fin L, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩) =
        (∑ k : Fin n, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) +
        (∑ k : Fin (L - 2 * n), stageCost R Q (us ⟨2 * n + k.1, by omega⟩) (ys ⟨2 * n + k.1, by omega⟩)) := by
      rw [sum_fin_eq_sum_range_dite]
      rw [show Finset.range L = Finset.range ((n + (L - 2 * n)) + n) from by congr 1; omega,
        Finset.sum_range_add, Finset.sum_range_add]
      have htail : ∑ k ∈ Finset.range n,
          (if hk : n + (L - 2 * n) + k < L then
            stageCost R Q (us ⟨n + (n + (L - 2 * n) + k), by omega⟩)
              (ys ⟨n + (n + (L - 2 * n) + k), by omega⟩) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' : k < n := Finset.mem_range.mp hk
        rw [dif_pos (by omega)]
        have hidx : (⟨n + (n + (L - 2 * n) + k), by omega⟩ : Fin (L + n)) = ⟨L + k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, (hfs.2.2.2.1 ⟨k, hk'⟩).1, (hfs.2.2.2.1 ⟨k, hk'⟩).2]
        simp [stageCost, quadForm]
      rw [htail, add_zero]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => by rw [dif_pos (by omega)]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dif_pos (by omega)]
        have hidx : (⟨n + (n + k.1), by omega⟩ : Fin (L + n)) = ⟨2 * n + k.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
    have hdb_stage : ∑ k : Fin n, stageCost R Q (u_db k) (y_db k) ≤
        max (matMaxEig Q) (matMaxEig R) * Γuy * vecL2Sq (xhat ⟨L, by omega⟩) := by
      have h1 : ∑ k : Fin n, stageCost R Q (u_db k) (y_db k) ≤
          max (matMaxEig Q) (matMaxEig R) *
            (vecL2Sq (Function.uncurry u_db) + vecL2Sq (Function.uncurry y_db)) := by
        rw [vecL2Sq_uncurry, vecL2Sq_uncurry, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        unfold stageCost
        have hr := quadForm_le_matMaxEig R (u_db k)
        have hq := quadForm_le_matMaxEig Q (y_db k)
        have hmaxR : matMaxEig R ≤ max (matMaxEig Q) (matMaxEig R) := le_max_right _ _
        have hmaxQ : matMaxEig Q ≤ max (matMaxEig Q) (matMaxEig R) := le_max_left _ _
        have hr' := mul_le_mul_of_nonneg_right hmaxR (vecL2Sq_nonneg (u_db k))
        have hq' := mul_le_mul_of_nonneg_right hmaxQ (vecL2Sq_nonneg (y_db k))
        linarith
      have hmax_pos : 0 ≤ max (matMaxEig Q) (matMaxEig R) := le_trans (matMaxEig_pos hQ).le (le_max_left _ _)
      calc ∑ k : Fin n, stageCost R Q (u_db k) (y_db k)
          ≤ max (matMaxEig Q) (matMaxEig R) * (Γuy * vecL2Sq (xhat ⟨L, by omega⟩)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hdb_norm hmax_pos)
        _ = _ := by ring
    have hmid_diff :
        (∑ k : Fin (L - 2 * n), stageCost R Q (us ⟨2 * n + k.1, by omega⟩) (yhat ⟨2 * n + k.1, by omega⟩)) -
        (∑ k : Fin (L - 2 * n), stageCost R Q (us ⟨2 * n + k.1, by omega⟩) (ys ⟨2 * n + k.1, by omega⟩)) =
        ∑ k : Fin (L - 2 * n),
          (quadForm Q (yhat ⟨2 * n + k.1, by omega⟩) - quadForm Q (ys ⟨2 * n + k.1, by omega⟩)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by unfold stageCost; ring
    rw [hs1, hs2]
    linarith
  exact ⟨α', σ', u', y', yhat, xhat, hfeas', htraj_hat, hyhat_past, hyhat_next,
    hxhatL_l2, hα'_ub, hσ'_ub, hstage_diff⟩

-- Proof of Claim 5: Proposition 1 (Robust n-Step Recursive Feasibility)
theorem prove_claim_5 : claim_5 := by
  intro n m p N L G ud yd U R Q P lam_α lam_σ γ VROA hn hmin htraj_d hpe h2n _hU_cl hU0 hR hQ hP
    hlam_α hlam_σ hγ hVROA
  obtain ⟨xd, hxd⟩ := htraj_d
  obtain ⟨εbar0, hεbar0, hcand⟩ :=
    rob_nstep_candidate G U R Q P hn h2n hmin hU0 hR hQ hP lam_α VROA hlam_α hVROA
  refine ⟨εbar0, hεbar0, fun εbar εd ε u y x t hε hε_le hεd hε_all hx_dyn hy_dyn hopt_ex hV_le => ?_⟩
  obtain ⟨αs, σs, us, ys, hopt, hu_app⟩ := hopt_ex
  obtain ⟨α', σ', u', y', _, _, hfeas', _⟩ :=
    hcand lam_α lam_σ εbar γ ud yd xd εd ε u y x t αs σs us ys
      le_rfl hlam_σ hε hε_le hγ hxd hpe hεd hε_all hx_dyn hy_dyn hopt hu_app hV_le
  exact ⟨α', σ', u', y', hfeas'⟩

-- Helper: telescope IsIOSSMatrix over n consecutive steps
private lemma ioss_telescope_n {n m p : ℕ}
    {P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ}
    {c1 c2 : ℝ} (hn : 0 < n) (hioss : IsIOSSMatrix P c1 c2)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (t : ℕ) :
    quadForm P (xiVec (pastWindow n u (t + n)) (pastWindow n y (t + n))) -
      quadForm P (xiVec (pastWindow n u t) (pastWindow n y t)) ≤
      -(1 / 2 : ℝ) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) +
        c1 * (∑ j : Fin n, vecL2Sq (u (t + n + j.1))) +
        c2 * (∑ j : Fin n, vecL2Sq (y (t + n + j.1))) := by
  let W : ℕ → ℝ := fun k => quadForm P (xiVec (pastWindow n u (t + k)) (pastWindow n y (t + k)))
  have htel_aux : ∀ k : ℕ, W k - W 0 = ∑ j ∈ Finset.range k, (W (j + 1) - W j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
  have htel : W n - W 0 = ∑ j ∈ Finset.range n, (W (j + 1) - W j) := htel_aux n
  have hsum_le : ∑ j ∈ Finset.range n, (W (j + 1) - W j) ≤
      ∑ j ∈ Finset.range n,
        (-(1 / 2 : ℝ) * vecL2Sq (xiVec (pastWindow n u (t + j)) (pastWindow n y (t + j))) +
          c1 * vecL2Sq (u (t + j + n)) + c2 * vecL2Sq (y (t + j + n))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := hioss.2.2.2 u y (t + j)
    simpa [W, Nat.add_assoc] using h1
  have hdrop : ∑ j ∈ Finset.range n,
      (-(1 / 2 : ℝ) * vecL2Sq (xiVec (pastWindow n u (t + j)) (pastWindow n y (t + j)))) ≤
      -(1 / 2 : ℝ) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by
    rw [show Finset.range n = Finset.range ((n - 1) + 1) from by congr 1; omega,
      Finset.sum_range_succ']
    simp only [add_zero]
    have hrest : ∑ j ∈ Finset.range (n - 1),
        (-(1 / 2 : ℝ) * vecL2Sq (xiVec (pastWindow n u (t + (j + 1))) (pastWindow n y (t + (j + 1))))) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      nlinarith [vecL2Sq_nonneg (xiVec (pastWindow n u (t + (j + 1))) (pastWindow n y (t + (j + 1))))]
    linarith
  have hsum_u : ∑ j ∈ Finset.range n, c1 * vecL2Sq (u (t + j + n)) =
      c1 * ∑ j : Fin n, vecL2Sq (u (t + n + j.1)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => vecL2Sq (u (t + n + j))) n]
    refine Finset.sum_congr rfl fun j _ => by congr 2; omega
  have hsum_y : ∑ j ∈ Finset.range n, c2 * vecL2Sq (y (t + j + n)) =
      c2 * ∑ j : Fin n, vecL2Sq (y (t + n + j.1)) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j => vecL2Sq (y (t + n + j))) n]
    refine Finset.sum_congr rfl fun j _ => by congr 2; omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_u, hsum_y] at hsum_le
  change W n - W 0 ≤ _
  rw [htel]
  linarith

-- Helper: quadratic form difference bound ‖a‖_Q^2 - ‖b‖_Q^2 ≤ ‖a - b‖_Q^2 + √(‖a - b‖_Q^2) * (1 + ‖b‖_Q^2)
private lemma quadForm_sub_le_linear {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef)
    (a b : Fin p → ℝ) :
    quadForm Q a - quadForm Q b ≤
      quadForm Q (a - b) + Real.sqrt (quadForm Q (a - b)) * (1 + quadForm Q b) := by
  have hsym : dotProduct b (Q *ᵥ (a - b)) = dotProduct (a - b) (Q *ᵥ b) :=
    dotProduct_symm_mulVec (posDef_transpose_eq hQ) (a - b) b
  have hexp : quadForm Q a - quadForm Q b = quadForm Q (a - b) + 2 * dotProduct (a - b) (Q *ᵥ b) := by
    have ha : a = (a - b) + b := by abel
    conv_lhs => rw [ha]
    simp only [quadForm, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
  have hcs := quadForm_cauchy_schwarz hQ (a - b) b
  have hdot_le : dotProduct (a - b) (Q *ᵥ b) ≤ Real.sqrt (quadForm Q (a - b)) * Real.sqrt (quadForm Q b) := by
    calc dotProduct (a - b) (Q *ᵥ b) ≤ |dotProduct (a - b) (Q *ᵥ b)| := le_abs_self _
      _ = Real.sqrt ((dotProduct (a - b) (Q *ᵥ b)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (quadForm Q (a - b) * quadForm Q b) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (quadForm Q (a - b)) * Real.sqrt (quadForm Q b) :=
          Real.sqrt_mul (quadForm_nonneg_of_posDef hQ _) _
  have h2sqrt : 2 * Real.sqrt (quadForm Q b) ≤ 1 + quadForm Q b := by
    have hqb := quadForm_nonneg_of_posDef hQ b
    have hsq := sq_nonneg (Real.sqrt (quadForm Q b) - 1)
    have hr := Real.sq_sqrt hqb
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left h2sqrt (Real.sqrt_nonneg (quadForm Q (a - b)))
  linarith

-- Helper: aggregate L2 prediction error bound from Lemma 2 (prove_claim_4)
private lemma rob_pred_err_l2 {n m p N L : ℕ}
    (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (εbar S2 : ℝ)
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) (ε_past : Fin n → Fin p → ℝ)
    (αs : Fin (N - (L + n) + 1) → ℝ) (σs : Fin (L + n) → Fin p → ℝ)
    (us : Fin (L + n) → Fin m → ℝ) (ys : Fin (L + n) → Fin p → ℝ)
    (yhat : Fin (L + n) → Fin p → ℝ) (xhat : Fin (L + n + 1) → Fin n → ℝ)
    (hn : 0 < n) (hLN : L + n ≤ N) (hmin : IsMinimal G)
    (hxd : IsStateTrajectory G ud yd xd) (hε : 0 < εbar) (hS2_nn : 0 ≤ S2)
    (hρ2_le : ∀ k : Fin L, matOpNorm2Sq (G.C * G.A ^ (n + k.1) * leftPseudoInv (obsMat G)) ≤ S2)
    (hεd : ∀ k : Fin N, ‖εd k‖ ≤ εbar)
    (hε_past : ∀ l : Fin n, ‖ε_past l‖ ≤ εbar)
    (hfs : RobMPCFeas L ud (fun k => yd k + εd k) U εbar u_past (fun k => y_past k + ε_past k) αs σs us ys)
    (htraj_hat : IsStateTrajectory G us yhat xhat)
    (hyhat_past : ∀ l : Fin n, yhat ⟨l.1, by omega⟩ = y_past l) :
    ∀ j : Fin L,
      vecL2Sq (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩) ≤
      (8 * ((p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)) + 16 * (n : ℝ) * ((p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)) * S2) *
        εbar ^ 2 * vecL2Sq αs +
      (2 + 4 * S2) * vecL2Sq (Function.uncurry σs) +
      (16 * (n : ℝ) * (p : ℝ) * S2) * εbar ^ 2 := by
  let Φdag : Matrix (Fin n) (Fin n × Fin p) ℝ := leftPseudoInv (obsMat G)
  have hΦleft : Φdag * obsMat G = 1 := leftPseudoInv_mul_eq_one (hmin.2.trans (Fintype.card_fin n).symm)
  let c5 : ℝ := (p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)
  have hc5_nn : 0 ≤ c5 := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let ρ2 : ℕ → ℝ := fun j => matOpNorm2Sq (G.C * G.A ^ j * Φdag)
  let ρinf : ℕ → ℝ := fun j => matOpNormInf (G.C * G.A ^ j * Φdag)
  intro j
  have hl2 := (prove_claim_4 G ud yd εd U εbar u_past y_past ε_past
    αs σs us ys yhat Φdag ρ2 ρinf hn hLN hmin ⟨xd, hxd⟩ hε.le hεd
    hε_past hΦleft (fun _ => le_rfl) (fun _ => le_rfl)
    hfs ⟨xhat, htraj_hat⟩ hyhat_past j).1
  have hσ_j : vecL2Sq (σs ⟨n + j.1, by omega⟩) ≤ vecL2Sq (Function.uncurry σs) := by
    rw [vecL2Sq_uncurry]
    exact Finset.single_le_sum (fun _ _ => vecL2Sq_nonneg _) (Finset.mem_univ _)
  have hσ_past : ∑ l : Fin n, vecL2Sq (σs ⟨l.1, by omega⟩) ≤ vecL2Sq (Function.uncurry σs) := by
    rw [vecL2Sq_uncurry]
    have htot : ∑ i : Fin (L + n), vecL2Sq (σs i) =
        ∑ l ∈ Finset.range (L + n), if hl : l < L + n then vecL2Sq (σs ⟨l, hl⟩) else 0 :=
      sum_fin_eq_sum_range_dite (fun i => vecL2Sq (σs i))
    rw [htot, show Finset.range (L + n) = Finset.range (n + L) from by congr 1; omega,
      Finset.sum_range_add]
    have htail_nn : 0 ≤ ∑ l ∈ Finset.range L,
        (if hl : n + l < L + n then vecL2Sq (σs ⟨n + l, hl⟩) else 0) :=
      Finset.sum_nonneg fun l _ => by split_ifs; exact vecL2Sq_nonneg _; exact le_rfl
    have hhead : ∑ l ∈ Finset.range n,
        (if hl : l < L + n then vecL2Sq (σs ⟨l, hl⟩) else 0) =
        ∑ l : Fin n, vecL2Sq (σs ⟨l.1, by omega⟩) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun l _ => by rw [dif_pos (by omega)]
    linarith only [htail_nn, hhead]
  have hρle : ρ2 (n + j.1) ≤ S2 := hρ2_le j
  have hbra_nn : 0 ≤ 16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq αs + (p : ℝ)) +
      4 * ∑ l : Fin n, vecL2Sq (σs ⟨l.1, by omega⟩) := by
    have h1 : 0 ≤ 16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq αs + (p : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (sq_nonneg _))
        (add_nonneg (mul_nonneg hc5_nn (vecL2Sq_nonneg _)) (Nat.cast_nonneg _))
    have h2 : 0 ≤ 4 * ∑ l : Fin n, vecL2Sq (σs ⟨l.1, by omega⟩) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => vecL2Sq_nonneg _)
    linarith only [h1, h2]
  have h1 : ρ2 (n + j.1) * (16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq αs + (p : ℝ)) +
      4 * ∑ l : Fin n, vecL2Sq (σs ⟨l.1, by omega⟩)) ≤
      S2 * (16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq αs + (p : ℝ)) +
        4 * vecL2Sq (Function.uncurry σs)) := by
    calc _ ≤ S2 * (16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq αs + (p : ℝ)) +
          4 * ∑ l : Fin n, vecL2Sq (σs ⟨l.1, by omega⟩)) :=
        mul_le_mul_of_nonneg_right hρle hbra_nn
      _ ≤ S2 * (16 * (n : ℝ) * εbar ^ 2 * (c5 * vecL2Sq αs + (p : ℝ)) +
          4 * vecL2Sq (Function.uncurry σs)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hσ_past]) hS2_nn
  dsimp only [c5] at h1
  linarith only [hl2, hσ_j, h1]

-- Helper: aggregate linear-Q prediction error bound from Lemma 2 (prove_claim_4)
private lemma rob_pred_err_lin {n m p N L : ℕ}
    (G : LTISystem n m p)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ)
    (U : Set (Fin m → ℝ)) (Q : Matrix (Fin p) (Fin p) ℝ)
    (εbar VROA Sinf : ℝ)
    (u_past : Fin n → Fin m → ℝ) (y_past : Fin n → Fin p → ℝ) (ε_past : Fin n → Fin p → ℝ)
    (αs : Fin (N - (L + n) + 1) → ℝ) (σs : Fin (L + n) → Fin p → ℝ)
    (us : Fin (L + n) → Fin m → ℝ) (ys : Fin (L + n) → Fin p → ℝ)
    (yhat : Fin (L + n) → Fin p → ℝ) (xhat : Fin (L + n + 1) → Fin n → ℝ)
    (hn : 0 < n) (hLN : L + n ≤ N) (hmin : IsMinimal G)
    (hxd : IsStateTrajectory G ud yd xd) (hQ : Q.PosDef)
    (hε : 0 < εbar) (hVROA : 0 < VROA) (hSinf_nn : 0 ≤ Sinf)
    (hρinf_le : ∀ k : Fin L, matOpNormInf (G.C * G.A ^ (n + k.1) * leftPseudoInv (obsMat G)) ≤ Sinf)
    (hεd : ∀ k : Fin N, ‖εd k‖ ≤ εbar)
    (hε_past : ∀ l : Fin n, ‖ε_past l‖ ≤ εbar)
    (hfs : RobMPCFeas L ud (fun k => yd k + εd k) U εbar u_past (fun k => y_past k + ε_past k) αs σs us ys)
    (htraj_hat : IsStateTrajectory G us yhat xhat)
    (hyhat_past : ∀ l : Fin n, yhat ⟨l.1, by omega⟩ = y_past l) :
    ∀ j : Fin L,
      Real.sqrt (quadForm Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)) * (1 + VROA) ≤
      (Real.sqrt (matMaxEig Q * (p : ℝ)) * (1 + VROA) * (2 * (1 + Sinf) * Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ))) *
        εbar * vecL2Sq αs +
      (Real.sqrt (matMaxEig Q * (p : ℝ)) * (1 + VROA) * (2 * (1 + Sinf) * (1 + Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ)))) *
        εbar := by
  let Φdag : Matrix (Fin n) (Fin n × Fin p) ℝ := leftPseudoInv (obsMat G)
  have hΦleft : Φdag * obsMat G = 1 := leftPseudoInv_mul_eq_one (hmin.2.trans (Fintype.card_fin n).symm)
  let ρ2 : ℕ → ℝ := fun j => matOpNorm2Sq (G.C * G.A ^ j * Φdag)
  let ρinf : ℕ → ℝ := fun j => matOpNormInf (G.C * G.A ^ j * Φdag)
  let sN : ℝ := Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ)
  have hsN_nn : 0 ≤ sN := Real.sqrt_nonneg _
  intro j
  have hinf := (prove_claim_4 G ud yd εd U εbar u_past y_past ε_past
    αs σs us ys yhat Φdag ρ2 ρinf hn hLN hmin ⟨xd, hxd⟩ hε.le hεd
    hε_past hΦleft (fun _ => le_rfl) (fun _ => le_rfl)
    hfs ⟨xhat, htraj_hat⟩ hyhat_past j).2
  have hσj := hfs.2.2.2.2.2 ⟨n + j.1, by omega⟩
  have hσp : ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖ ≤ εbar * (1 + vecL1 αs) := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (by linarith only [vecL1_nonneg αs]))]
    intro l; exact hfs.2.2.2.2.2 ⟨l.1, by omega⟩
  have hα1 : vecL1 αs ≤ sN * (1 + vecL2Sq αs) := by
    have h1 := vecL1_le_sqrt_card_mul_vecL2 αs
    rw [Fintype.card_fin] at h1
    have h2 : vecL2 αs ≤ 1 + vecL2Sq αs := by
      unfold vecL2
      have hnn := vecL2Sq_nonneg αs
      have hsq := sq_nonneg (Real.sqrt (vecL2Sq αs) - 1)
      have hr := Real.sq_sqrt hnn
      have hexp : (Real.sqrt (vecL2Sq αs) - 1) ^ 2 = (Real.sqrt (vecL2Sq αs)) ^ 2 - 2 * Real.sqrt (vecL2Sq αs) + 1 := by ring
      linarith only [hsq, hr, hexp, Real.sqrt_nonneg (vecL2Sq αs)]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hsN_nn)
  have hinf_ub : ‖yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩‖ ≤
      2 * (1 + Sinf) * sN * εbar * vecL2Sq αs + 2 * (1 + Sinf) * (1 + sN) * εbar := by
    have h1 : εbar * vecL1 αs + ‖σs ⟨n + j.1, by omega⟩‖ +
        ρinf (n + j.1) * (εbar * (vecL1 αs + 1) + ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖) ≤
        2 * (1 + Sinf) * εbar * (1 + vecL1 αs) := by
      have ha : εbar * (vecL1 αs + 1) + ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖ ≤
          2 * εbar * (1 + vecL1 αs) := by linarith only [hσp]
      have hb : 0 ≤ εbar * (vecL1 αs + 1) + ‖fun l : Fin n => σs ⟨l.1, by omega⟩‖ :=
        add_nonneg (mul_nonneg hε.le (by linarith only [vecL1_nonneg αs])) (norm_nonneg _)
      have hc := mul_le_mul (hρinf_le j) ha hb hSinf_nn
      have hd : εbar * vecL1 αs ≤ εbar * (1 + vecL1 αs) := mul_le_mul_of_nonneg_left (by linarith only) hε.le
      linarith only [hσj, hc, hd]
    have h2 : 2 * (1 + Sinf) * εbar * (1 + vecL1 αs) ≤
        2 * (1 + Sinf) * εbar * (1 + sN * (1 + vecL2Sq αs)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hα1]) (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hSinf_nn])) hε.le)
    linarith only [hinf, h1, h2]
  have hq_le : Real.sqrt (quadForm Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)) ≤
      Real.sqrt (matMaxEig Q * (p : ℝ)) * ‖yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩‖ := by
    have h1 := quadForm_le_matMaxEig Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)
    have h2 := vecL2Sq_le_card_mul_norm_sq (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)
    rw [Fintype.card_fin] at h2
    have h3 : quadForm Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩) ≤
        (matMaxEig Q * (p : ℝ)) * ‖yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h2 (matMaxEig_pos hQ).le
      linarith only [h1, hm]
    calc Real.sqrt (quadForm Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩))
        ≤ Real.sqrt ((matMaxEig Q * (p : ℝ)) * ‖yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩‖ ^ 2) :=
          Real.sqrt_le_sqrt h3
      _ = Real.sqrt (matMaxEig Q * (p : ℝ)) * Real.sqrt (‖yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩‖ ^ 2) :=
          Real.sqrt_mul (mul_nonneg (matMaxEig_pos hQ).le (Nat.cast_nonneg _)) _
      _ = Real.sqrt (matMaxEig Q * (p : ℝ)) * ‖yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_right hq_le (show 0 ≤ 1 + VROA by linarith only [hVROA])
  have hmul2 := mul_le_mul_of_nonneg_left hinf_ub
    (mul_nonneg (Real.sqrt_nonneg (matMaxEig Q * (p : ℝ))) (show 0 ≤ 1 + VROA by linarith only [hVROA]))
  dsimp only [sN] at hmul2
  linarith only [hmul, hmul2]

-- Helper: single n-step Lyapunov contraction and invariance for Theorem 3
private lemma rob_nstep_lyap_contraction {n m p N L : ℕ}
    (G : LTISystem n m p) (U : Set (Fin m → ℝ))
    (R : Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (P : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ((Fin n × Fin m) ⊕ (Fin n × Fin p)) ℝ)
    (c1 c2 γ VROA lam_α lam_σ lam_σ_hi Λ c3V η' ρ A_β B_β K2_α K2_σ K2_0 Kl_α Kl_0 W_tot εbar : ℝ)
    (ud : Fin N → Fin m → ℝ) (yd : Fin N → Fin p → ℝ)
    (xd : Fin (N + 1) → Fin n → ℝ) (εd : Fin N → Fin p → ℝ) (ε : ℕ → Fin p → ℝ)
    (u : ℕ → Fin m → ℝ) (y : ℕ → Fin p → ℝ) (x : ℕ → Fin n → ℝ) (t : ℕ)
    (αs : Fin (N - (L + n) + 1) → ℝ) (σs : Fin (L + n) → Fin p → ℝ)
    (us : Fin (L + n) → Fin m → ℝ) (ys : Fin (L + n) → Fin p → ℝ)
    (α' : Fin (N - (L + n) + 1) → ℝ) (σ' : Fin (L + n) → Fin p → ℝ)
    (u' : Fin (L + n) → Fin m → ℝ) (y' : Fin (L + n) → Fin p → ℝ)
    (yhat : Fin (L + n) → Fin p → ℝ) (xhat : Fin (L + n + 1) → Fin n → ℝ)
    (hn : 0 < n) (h2n : 2 * n ≤ L) (hmin : IsMinimal G)
    (hR : R.PosDef) (hQ : Q.PosDef) (hioss : IsIOSSMatrix P c1 c2)
    (hγ_pos : 0 < γ) (hγc1 : γ * c1 ≤ matMinEig R) (hγ2c2 : γ * (2 * c2) ≤ matMinEig Q)
    (hVROA : 0 < VROA) (hlam_α_pos : 0 < lam_α) (hlam_σ_pos : 0 < lam_σ)
    (hlam_σ2 : lam_σ ≤ lam_σ_hi) (hΛ_pos : 0 < Λ) (hc3V_pos : 0 < c3V)
    (hη'_pos : 0 < η') (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hρ_eq : ρ = 1 - η') (hη'_le_g : η' ≤ γ / (4 * c3V))
    (hK2α_nn : 0 ≤ K2_α) (hK2σ_nn : 0 ≤ K2_σ) (hK20_nn : 0 ≤ K2_0)
    (hKlα_nn : 0 ≤ Kl_α) (hKl0_nn : 0 ≤ Kl_0) (hW_nn : 0 ≤ W_tot)
    (hW_eq : W_tot = (max (matMaxEig Q) (matMaxEig R) * (matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)) +
        (matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G))) *
        matOpNorm2Sq (leftPseudoInv (obsMat G)) * (n : ℝ) +
        (L : ℝ) * matMaxEig Q + 2 * γ * c2 * (n : ℝ))
    (hlam_α_ge : W_tot * K2_α + (L : ℝ) * Kl_α ≤ lam_α)
    (hlam_σ_ge : W_tot * K2_σ ≤ lam_σ)
    (hΛ_ge : lam_α + lam_σ_hi * ((p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)) * ((L + 2 * n : ℕ) : ℝ) ≤ Λ)
    (hAβ_ge : (L : ℝ) * Kl_0 ≤ A_β)
    (hBβ_ge : W_tot * K2_0 + 2 * (n : ℝ) * (p : ℝ) * lam_σ_hi +
        (γ / (2 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * lam_σ_hi) ≤ B_β)
    (hε : 0 < εbar) (hε_le1 : εbar ≤ 1)
    (hcpe1 : cPE L ud xd * εbar ≤ 1 / Λ)
    (hcpe2 : cPE L ud xd * εbar ≤ γ / (8 * Λ * (matOpNorm2Sq (endStateFromXiMat G) + 1)))
    (hcpe3 : cPE L ud xd * εbar ≤ γ * matMinEig R / (8 * c3V * Λ))
    (hx_dyn : ∀ j : ℕ, x (j + 1) = G.A *ᵥ x j + G.B *ᵥ u j)
    (hy_dyn : ∀ j : ℕ, y j = G.C *ᵥ x j + G.D *ᵥ u j)
    (hopt : IsRobMPCOpt L ud (fun k => yd k + εd k) U R Q lam_α lam_σ εbar (pastWindow n u t) (pastWindow n (fun j => y j + ε j) t) αs σs us ys)
    (hu_app : ∀ j : Fin n, u (t + n + j.1) = us ⟨n + j.1, by omega⟩)
    (hfeas' : RobMPCFeas L ud (fun k => yd k + εd k) U εbar (pastWindow n u (t + n)) (pastWindow n (fun j => y j + ε j) (t + n)) α' σ' u' y')
    (hyhat_next : ∀ j : Fin n, yhat ⟨n + j.1, by omega⟩ = y (t + n + j.1))
    (hxhatL_l2 : vecL2Sq (xhat ⟨L, by omega⟩) ≤
      matOpNorm2Sq (leftPseudoInv (obsMat G)) * ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩))
    (hα'_ub : vecL2Sq α' ≤ cPE L ud xd *
      (vecL2Sq (x (t + n)) + (∑ k : Fin (L - n), vecL2Sq (us ⟨n + k.1, by omega⟩)) +
        (matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)) * vecL2Sq (xhat ⟨L, by omega⟩)))
    (hσ'_ub : vecL2Sq (Function.uncurry σ') ≤
      2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 +
      ((p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)) * ((L + 2 * n : ℕ) : ℝ) * εbar ^ 2 * vecL2Sq α')
    (hstage_diff : (∑ k : Fin L, stageCost R Q (u' ⟨n + k.1, by omega⟩) (y' ⟨n + k.1, by omega⟩)) -
      (∑ k : Fin L, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) ≤
      max (matMaxEig Q) (matMaxEig R) * (matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)) *
        vecL2Sq (xhat ⟨L, by omega⟩) -
      (∑ k : Fin n, stageCost R Q (us ⟨n + k.1, by omega⟩) (ys ⟨n + k.1, by omega⟩)) +
      ∑ k : Fin (L - 2 * n),
        (quadForm Q (yhat ⟨2 * n + k.1, by omega⟩) - quadForm Q (ys ⟨2 * n + k.1, by omega⟩)))
    (herr_l2 : ∀ j : Fin L,
      vecL2Sq (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩) ≤
      K2_α * εbar ^ 2 * vecL2Sq αs + K2_σ * vecL2Sq (Function.uncurry σs) + K2_0 * εbar ^ 2)
    (herr_lin : ∀ j : Fin L,
      Real.sqrt (quadForm Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)) * (1 + VROA) ≤
      Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar)
    (hVt_le : lyapV L ud (fun k => yd k + εd k) U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n (fun j => y j + ε j) t) ≤ VROA)
    (hquad_t : lyapV L ud (fun k => yd k + εd k) U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n (fun j => y j + ε j) t) ≤
      c3V * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) + 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ)
    (hβ_le_VROA : (A_β * εbar + B_β * εbar ^ 2) / η' ≤ VROA) :
    let ytilde_d : Fin N → Fin p → ℝ := fun k => yd k + εd k
    let ytilde : ℕ → Fin p → ℝ := fun j => y j + ε j
    let Vt : ℕ → ℝ := fun s => lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u s) (pastWindow n y s) (pastWindow n ytilde s)
    let βv : ℝ := (A_β * εbar + B_β * εbar ^ 2) / η'
    IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u (t + n)) (pastWindow n ytilde (t + n)) ∧
    Vt (t + n) ≤ VROA ∧
    max (Vt (t + n) - βv) 0 ≤ ρ * max (Vt t - βv) 0 := by
  intro ytilde_d ytilde Vt βv
  have hP : P.PosDef := hioss.1
  have hc2 : 0 < c2 := hioss.2.2.1
  have hRmin_pos : 0 < matMinEig R := matMinEig_pos hR
  let Φdag : Matrix (Fin n) (Fin n × Fin p) ℝ := leftPseudoInv (obsMat G)
  let Γx : ℝ := matOpNorm2Sq (endStateFromXiMat G)
  let Γuy : ℝ := matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G)
  let c5 : ℝ := (p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ)
  let MQR : ℝ := max (matMaxEig Q) (matMaxEig R)
  have hΓx_nn : 0 ≤ Γx := matOpNorm2Sq_nonneg _
  have hΓuy_nn : 0 ≤ Γuy := add_nonneg (matOpNorm2Sq_nonneg _) (matOpNorm2Sq_nonneg _)
  have hc5_nn : 0 ≤ c5 := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hMQR_pos : 0 < MQR := lt_of_lt_of_le (matMaxEig_pos hQ) (le_max_left _ _)
  have hΦ_nn : 0 ≤ matOpNorm2Sq Φdag := matOpNorm2Sq_nonneg _
  have hopt_eq := robOptVal_eq_of_opt hopt
  let E2 : ℝ := K2_α * εbar ^ 2 * vecL2Sq αs + K2_σ * vecL2Sq (Function.uncurry σs) + K2_0 * εbar ^ 2
  have hxhatL_E2 : vecL2Sq (xhat ⟨L, by omega⟩) ≤ matOpNorm2Sq Φdag * (n : ℝ) * E2 := by
    have hsum : ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩) ≤ (n : ℝ) * E2 := by
      calc ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩)
          ≤ ∑ _j : Fin n, E2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hidx : (⟨L + j.1, by omega⟩ : Fin (L + n)) = ⟨n + (L - n + j.1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact herr_l2 ⟨L - n + j.1, by omega⟩
        _ = (n : ℝ) * E2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc vecL2Sq (xhat ⟨L, by omega⟩)
        ≤ matOpNorm2Sq Φdag * ∑ j : Fin n, vecL2Sq (yhat ⟨L + j.1, by omega⟩ - ys ⟨L + j.1, by omega⟩) := hxhatL_l2
      _ ≤ matOpNorm2Sq Φdag * ((n : ℝ) * E2) := mul_le_mul_of_nonneg_left hsum hΦ_nn
      _ = _ := by ring
  have hmid_ub : ∑ j : Fin (L - 2 * n),
      (quadForm Q (yhat ⟨2 * n + j.1, by omega⟩) - quadForm Q (ys ⟨2 * n + j.1, by omega⟩)) ≤
      (L : ℝ) * matMaxEig Q * E2 + (L : ℝ) * (Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar) := by
    have hterm : ∀ j : Fin (L - 2 * n),
        quadForm Q (yhat ⟨2 * n + j.1, by omega⟩) - quadForm Q (ys ⟨2 * n + j.1, by omega⟩) ≤
        matMaxEig Q * E2 + (Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar) := by
      intro j
      let l : Fin L := ⟨n + j.1, by omega⟩
      have hl_idx : (⟨2 * n + j.1, by omega⟩ : Fin (L + n)) = ⟨n + l.1, by omega⟩ := Fin.ext (by dsimp [l]; omega)
      rw [hl_idx]
      have hqsub := quadForm_sub_le_linear hQ (yhat ⟨n + l.1, by omega⟩) (ys ⟨n + l.1, by omega⟩)
      have hqys_le : quadForm Q (ys ⟨n + l.1, by omega⟩) ≤ VROA := by
        unfold lyapV at hVt_le
        rw [hopt_eq] at hVt_le
        unfold robCost at hVt_le
        have h1 : quadForm Q (ys ⟨n + l.1, by omega⟩) ≤
            stageCost R Q (us ⟨n + l.1, by omega⟩) (ys ⟨n + l.1, by omega⟩) := by
          unfold stageCost; linarith only [quadForm_nonneg_of_posDef hR (us ⟨n + l.1, by omega⟩)]
        have h2 : stageCost R Q (us ⟨n + l.1, by omega⟩) (ys ⟨n + l.1, by omega⟩) ≤
            ∑ i : Fin L, stageCost R Q (us ⟨n + i.1, by omega⟩) (ys ⟨n + i.1, by omega⟩) :=
          Finset.single_le_sum (fun _ _ => add_nonneg (quadForm_nonneg_of_posDef hR _)
            (quadForm_nonneg_of_posDef hQ _)) (Finset.mem_univ l)
        have h3 : 0 ≤ lam_α * εbar * vecL2Sq αs := mul_nonneg (mul_nonneg hlam_α_pos.le hε.le) (vecL2Sq_nonneg _)
        have h4 : 0 ≤ lam_σ * vecL2Sq (Function.uncurry σs) := mul_nonneg hlam_σ_pos.le (vecL2Sq_nonneg _)
        have h5 : 0 ≤ γ * quadForm P (xiVec (pastWindow n u t) (pastWindow n y t)) :=
          mul_nonneg hγ_pos.le (quadForm_nonneg_of_posDef hP _)
        linarith only [hVt_le, h1, h2, h3, h4, h5]
      have hq1 : quadForm Q (yhat ⟨n + l.1, by omega⟩ - ys ⟨n + l.1, by omega⟩) ≤ matMaxEig Q * E2 :=
        le_trans (quadForm_le_matMaxEig Q _) (mul_le_mul_of_nonneg_left (herr_l2 l) (matMaxEig_pos hQ).le)
      have hq2 : Real.sqrt (quadForm Q (yhat ⟨n + l.1, by omega⟩ - ys ⟨n + l.1, by omega⟩)) *
          (1 + quadForm Q (ys ⟨n + l.1, by omega⟩)) ≤
          Real.sqrt (quadForm Q (yhat ⟨n + l.1, by omega⟩ - ys ⟨n + l.1, by omega⟩)) * (1 + VROA) :=
        mul_le_mul_of_nonneg_left (by linarith only [hqys_le]) (Real.sqrt_nonneg _)
      have hq3 := herr_lin l
      linarith only [hqsub, hq1, hq2, hq3]
    have hsum_le : ∑ j : Fin (L - 2 * n),
        (quadForm Q (yhat ⟨2 * n + j.1, by omega⟩) - quadForm Q (ys ⟨2 * n + j.1, by omega⟩)) ≤
        ((L - 2 * n : ℕ) : ℝ) * (matMaxEig Q * E2 + (Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar)) := by
      calc _ ≤ ∑ _j : Fin (L - 2 * n), (matMaxEig Q * E2 + (Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar)) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hE2_nn : 0 ≤ E2 := by
      dsimp only [E2]
      have h1 : 0 ≤ K2_α * εbar ^ 2 * vecL2Sq αs := mul_nonneg (mul_nonneg hK2α_nn (sq_nonneg _)) (vecL2Sq_nonneg _)
      have h2 : 0 ≤ K2_σ * vecL2Sq (Function.uncurry σs) := mul_nonneg hK2σ_nn (vecL2Sq_nonneg _)
      have h3 : 0 ≤ K2_0 * εbar ^ 2 := mul_nonneg hK20_nn (sq_nonneg _)
      linarith only [h1, h2, h3]
    have hterm_nn : 0 ≤ matMaxEig Q * E2 + (Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar) := by
      have h1 : 0 ≤ matMaxEig Q * E2 := mul_nonneg (matMaxEig_pos hQ).le hE2_nn
      have h2 : 0 ≤ Kl_α * εbar * vecL2Sq αs := mul_nonneg (mul_nonneg hKlα_nn hε.le) (vecL2Sq_nonneg _)
      have h3 : 0 ≤ Kl_0 * εbar := mul_nonneg hKl0_nn hε.le
      linarith only [h1, h2, h3]
    have hcard_le : ((L - 2 * n : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L (2 * n)
    have hmul := mul_le_mul_of_nonneg_right hcard_le hterm_nn
    linarith only [hsum_le, hmul]
  have hIOSS_ub : γ * (quadForm P (xiVec (pastWindow n u (t + n)) (pastWindow n y (t + n))) -
      quadForm P (xiVec (pastWindow n u t) (pastWindow n y t))) ≤
      -(γ / 2) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) +
      (∑ j : Fin n, stageCost R Q (us ⟨n + j.1, by omega⟩) (ys ⟨n + j.1, by omega⟩)) +
      2 * γ * c2 * (n : ℝ) * E2 := by
    have htel := ioss_telescope_n hn hioss u y t
    have hu_eq : ∑ j : Fin n, vecL2Sq (u (t + n + j.1)) =
        ∑ j : Fin n, vecL2Sq (us ⟨n + j.1, by omega⟩) :=
      Finset.sum_congr rfl fun j _ => by rw [hu_app j]
    have hy_ub : ∑ j : Fin n, vecL2Sq (y (t + n + j.1)) ≤
        2 * (∑ j : Fin n, vecL2Sq (ys ⟨n + j.1, by omega⟩)) + 2 * (n : ℝ) * E2 := by
      have hterm : ∀ j : Fin n, vecL2Sq (y (t + n + j.1)) ≤
          2 * vecL2Sq (ys ⟨n + j.1, by omega⟩) + 2 * E2 := by
        intro j
        have heq : y (t + n + j.1) = ys ⟨n + j.1, by omega⟩ + (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩) := by
          rw [hyhat_next j]; abel
        rw [heq]
        have h1 := vecL2Sq_add_le (ys ⟨n + j.1, by omega⟩) (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)
        have h2 := herr_l2 ⟨j.1, by omega⟩
        linarith only [h1, h2]
      calc ∑ j : Fin n, vecL2Sq (y (t + n + j.1))
          ≤ ∑ j : Fin n, (2 * vecL2Sq (ys ⟨n + j.1, by omega⟩) + 2 * E2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 2 * (∑ j : Fin n, vecL2Sq (ys ⟨n + j.1, by omega⟩)) + 2 * (n : ℝ) * E2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
    have hstage_lb : γ * c1 * (∑ j : Fin n, vecL2Sq (us ⟨n + j.1, by omega⟩)) +
        γ * (2 * c2) * (∑ j : Fin n, vecL2Sq (ys ⟨n + j.1, by omega⟩)) ≤
        ∑ j : Fin n, stageCost R Q (us ⟨n + j.1, by omega⟩) (ys ⟨n + j.1, by omega⟩) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold stageCost
      have hr := matMinEig_le_quadForm R (us ⟨n + j.1, by omega⟩)
      have hq := matMinEig_le_quadForm Q (ys ⟨n + j.1, by omega⟩)
      have hr' := mul_le_mul_of_nonneg_right hγc1 (vecL2Sq_nonneg (us ⟨n + j.1, by omega⟩))
      have hq' := mul_le_mul_of_nonneg_right hγ2c2 (vecL2Sq_nonneg (ys ⟨n + j.1, by omega⟩))
      linarith only [hr, hq, hr', hq']
    have h1 := mul_le_mul_of_nonneg_left htel hγ_pos.le
    rw [hu_eq] at h1
    have h2 := mul_le_mul_of_nonneg_left hy_ub (mul_nonneg hγ_pos.le hc2.le)
    linarith only [h1, h2, hstage_lb]
  have hΛ_bound : lam_α + lam_σ * c5 * ((L + 2 * n : ℕ) : ℝ) * εbar ≤ Λ := by
    have hnn : 0 ≤ c5 * ((L + 2 * n : ℕ) : ℝ) := mul_nonneg hc5_nn (Nat.cast_nonneg _)
    have hle1 : lam_σ * εbar ≤ lam_σ_hi := by
      have ha := mul_le_mul_of_nonneg_left hε_le1 hlam_σ_pos.le
      linarith only [ha, hlam_σ2]
    have hb := mul_le_mul_of_nonneg_left hle1 hnn
    dsimp only [c5] at hb ⊢
    linarith only [hb, hΛ_ge]
  have hΛ_cpe_le1 : Λ * (cPE L ud xd * εbar) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left hcpe1 hΛ_pos.le
    have h3 : Λ * (1 / Λ) = 1 := by field_simp [hΛ_pos.ne']
    linarith only [h2, h3]
  have hVt_nn : 0 ≤ Vt t := by
    unfold Vt lyapV
    have h1' := robOptVal_nonneg (L := L) (ud := ud) (ytilde_d := ytilde_d) (U := U)
      (u_past := pastWindow n u t) (ytilde_past := pastWindow n ytilde t) hR hQ hlam_α_pos.le hlam_σ_pos.le hε.le
    have h2' := mul_nonneg hγ_pos.le (quadForm_nonneg_of_posDef hP (xiVec (pastWindow n u t) (pastWindow n y t)))
    linarith only [h1', h2']
  have hreg_ub : lam_α * εbar * vecL2Sq α' + lam_σ * vecL2Sq (Function.uncurry σ') ≤
      (γ / 8) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) +
      (γ / (8 * c3V)) * Vt t +
      Γuy * matOpNorm2Sq Φdag * (n : ℝ) * E2 +
      2 * (n : ℝ) * (p : ℝ) * lam_σ_hi * εbar ^ 2 := by
    have h1 : lam_α * εbar * vecL2Sq α' + lam_σ * vecL2Sq (Function.uncurry σ') ≤
        (lam_α + lam_σ * c5 * ((L + 2 * n : ℕ) : ℝ) * εbar) * εbar * vecL2Sq α' +
        2 * (n : ℝ) * (p : ℝ) * lam_σ * εbar ^ 2 := by
      have hσm := mul_le_mul_of_nonneg_left hσ'_ub hlam_σ_pos.le
      dsimp only [c5]; linarith only [hσm]
    have h2 : (lam_α + lam_σ * c5 * ((L + 2 * n : ℕ) : ℝ) * εbar) * εbar * vecL2Sq α' ≤
        Λ * (cPE L ud xd * εbar) *
          (vecL2Sq (x (t + n)) + (∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩)) +
            Γuy * vecL2Sq (xhat ⟨L, by omega⟩)) := by
      have hcoef_nn : 0 ≤ (lam_α + lam_σ * c5 * ((L + 2 * n : ℕ) : ℝ) * εbar) * εbar :=
        mul_nonneg (add_nonneg hlam_α_pos.le
          (mul_nonneg (mul_nonneg (mul_nonneg hlam_σ_pos.le hc5_nn) (Nat.cast_nonneg _)) hε.le)) hε.le
      have ha := mul_le_mul_of_nonneg_left hα'_ub hcoef_nn
      have hb : (lam_α + lam_σ * c5 * ((L + 2 * n : ℕ) : ℝ) * εbar) * εbar * cPE L ud xd ≤
          Λ * (cPE L ud xd * εbar) := by
        have hcpe_nn : 0 ≤ cPE L ud xd * εbar := mul_nonneg (matOpNorm2Sq_nonneg _) hε.le
        have hm := mul_le_mul_of_nonneg_right hΛ_bound hcpe_nn
        linarith only [hm]
      have hbr_nn : 0 ≤ vecL2Sq (x (t + n)) + (∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩)) +
          Γuy * vecL2Sq (xhat ⟨L, by omega⟩) :=
        add_nonneg (add_nonneg (vecL2Sq_nonneg _) (Finset.sum_nonneg fun _ _ => vecL2Sq_nonneg _))
          (mul_nonneg hΓuy_nn (vecL2Sq_nonneg _))
      have hc := mul_le_mul_of_nonneg_right hb hbr_nn
      dsimp only [Γuy] at ha hc ⊢; linarith only [ha, hc]
    have htraj_t : IsStateTrajectory G (pastWindow n u t) (pastWindow n y t)
        (fun j : Fin (n + 1) => x (t + j.1)) :=
      ⟨fun j => by simpa [pastWindow, Nat.add_assoc] using hx_dyn (t + j.1),
       fun j => hy_dyn (t + j.1)⟩
    have hxt_sq : vecL2Sq (x (t + n)) ≤ Γx * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by
      have heq := lti_xn_eq_endStateFromXi hmin.2 htraj_t
      rw [heq]; exact vecL2Sq_mulVec_le (endStateFromXiMat G) _
    have hterm1 : Λ * (cPE L ud xd * εbar) * vecL2Sq (x (t + n)) ≤
        (γ / 8) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by
      have hfac : Λ * (cPE L ud xd * εbar) * Γx ≤ γ / 8 := by
        have ha : Λ * (cPE L ud xd * εbar) * Γx ≤ Λ * (γ / (8 * Λ * (Γx + 1))) * (Γx + 1) := by
          have h1' : Λ * (cPE L ud xd * εbar) ≤ Λ * (γ / (8 * Λ * (Γx + 1))) :=
            mul_le_mul_of_nonneg_left hcpe2 hΛ_pos.le
          have h3' := mul_le_mul h1' (show Γx ≤ Γx + 1 by linarith only) hΓx_nn
            (mul_nonneg hΛ_pos.le (div_nonneg hγ_pos.le (mul_nonneg (mul_nonneg (by norm_num) hΛ_pos.le) (by linarith only [hΓx_nn]))))
          linarith only [h3']
        have hb : Λ * (γ / (8 * Λ * (Γx + 1))) * (Γx + 1) = γ / 8 := by
          field_simp [hΛ_pos.ne', (show Γx + 1 ≠ 0 by linarith only [hΓx_nn])]
        linarith only [ha, hb]
      calc Λ * (cPE L ud xd * εbar) * vecL2Sq (x (t + n))
          ≤ Λ * (cPE L ud xd * εbar) * (Γx * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t))) :=
            mul_le_mul_of_nonneg_left hxt_sq (mul_nonneg hΛ_pos.le (mul_nonneg (matOpNorm2Sq_nonneg _) hε.le))
        _ = (Λ * (cPE L ud xd * εbar) * Γx) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by ring
        _ ≤ (γ / 8) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) :=
            mul_le_mul_of_nonneg_right hfac (vecL2Sq_nonneg _)
    have hus_le_V : matMinEig R * (∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩)) ≤ Vt t := by
      unfold Vt lyapV
      rw [hopt_eq]
      unfold robCost
      have hsum_part : matMinEig R * (∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩)) ≤
          ∑ j : Fin L, stageCost R Q (us ⟨n + j.1, by omega⟩) (ys ⟨n + j.1, by omega⟩) := by
        rw [Finset.mul_sum]
        conv_rhs => rw [sum_fin_eq_sum_range_dite]
        rw [show Finset.range L = Finset.range ((L - n) + n) from by congr 1; omega,
          Finset.sum_range_add]
        have htail_nn : 0 ≤ ∑ j ∈ Finset.range n,
            (if hj : (L - n) + j < L then
              stageCost R Q (us ⟨n + ((L - n) + j), by omega⟩) (ys ⟨n + ((L - n) + j), by omega⟩) else 0) :=
          Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact add_nonneg (quadForm_nonneg_of_posDef hR _) (quadForm_nonneg_of_posDef hQ _)
            · exact le_rfl
        have hhead : ∑ j : Fin (L - n), matMinEig R * vecL2Sq (us ⟨n + j.1, by omega⟩) ≤
            ∑ j ∈ Finset.range (L - n),
              (if hj : j < L then
                stageCost R Q (us ⟨n + j, by omega⟩) (ys ⟨n + j, by omega⟩) else 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [dif_pos (by omega)]
          unfold stageCost
          linarith only [matMinEig_le_quadForm R (us ⟨n + j.1, by omega⟩),
            quadForm_nonneg_of_posDef hQ (ys ⟨n + j.1, by omega⟩)]
        linarith only [htail_nn, hhead]
      have h3 : 0 ≤ lam_α * εbar * vecL2Sq αs := mul_nonneg (mul_nonneg hlam_α_pos.le hε.le) (vecL2Sq_nonneg _)
      have h4 : 0 ≤ lam_σ * vecL2Sq (Function.uncurry σs) := mul_nonneg hlam_σ_pos.le (vecL2Sq_nonneg _)
      have h5 : 0 ≤ γ * quadForm P (xiVec (pastWindow n u t) (pastWindow n y t)) :=
        mul_nonneg hγ_pos.le (quadForm_nonneg_of_posDef hP _)
      linarith only [hsum_part, h3, h4, h5]
    have hterm2 : Λ * (cPE L ud xd * εbar) * (∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩)) ≤
        (γ / (8 * c3V)) * Vt t := by
      have hfac : Λ * (cPE L ud xd * εbar) / matMinEig R ≤ γ / (8 * c3V) := by
        rw [div_le_iff₀ hRmin_pos]
        have h1' := mul_le_mul_of_nonneg_left hcpe3 hΛ_pos.le
        have h2' : Λ * (γ * matMinEig R / (8 * c3V * Λ)) = γ / (8 * c3V) * matMinEig R := by
          field_simp [hΛ_pos.ne', hc3V_pos.ne']
        linarith only [h1', h2']
      have hsum_div : ∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩) ≤ Vt t / matMinEig R := by
        rw [le_div_iff₀ hRmin_pos]; linarith only [hus_le_V]
      calc Λ * (cPE L ud xd * εbar) * (∑ j : Fin (L - n), vecL2Sq (us ⟨n + j.1, by omega⟩))
          ≤ Λ * (cPE L ud xd * εbar) * (Vt t / matMinEig R) :=
            mul_le_mul_of_nonneg_left hsum_div (mul_nonneg hΛ_pos.le (mul_nonneg (matOpNorm2Sq_nonneg _) hε.le))
        _ = (Λ * (cPE L ud xd * εbar) / matMinEig R) * Vt t := by ring
        _ ≤ (γ / (8 * c3V)) * Vt t := mul_le_mul_of_nonneg_right hfac hVt_nn
    have hterm3 : Λ * (cPE L ud xd * εbar) * (Γuy * vecL2Sq (xhat ⟨L, by omega⟩)) ≤
        Γuy * matOpNorm2Sq Φdag * (n : ℝ) * E2 := by
      have ha : Γuy * vecL2Sq (xhat ⟨L, by omega⟩) ≤ Γuy * matOpNorm2Sq Φdag * (n : ℝ) * E2 := by
        have hm := mul_le_mul_of_nonneg_left hxhatL_E2 hΓuy_nn
        linarith only [hm]
      have hb : 0 ≤ Γuy * vecL2Sq (xhat ⟨L, by omega⟩) := mul_nonneg hΓuy_nn (vecL2Sq_nonneg _)
      have hc := mul_le_mul_of_nonneg_right hΛ_cpe_le1 hb
      linarith only [ha, hc]
    have hσ_hi_le : 2 * (n : ℝ) * (p : ℝ) * lam_σ * εbar ^ 2 ≤ 2 * (n : ℝ) * (p : ℝ) * lam_σ_hi * εbar ^ 2 := by
      have hnn : 0 ≤ 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
      have hm := mul_le_mul_of_nonneg_left hlam_σ2 hnn
      linarith only [hm]
    linarith only [h1, h2, hterm1, hterm2, hterm3, hσ_hi_le]
  have hV_diff : Vt (t + n) - Vt t ≤
      -(3 * γ / 8) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) +
      (γ / (8 * c3V)) * Vt t +
      (W_tot * K2_0 + 2 * (n : ℝ) * (p : ℝ) * lam_σ_hi) * εbar ^ 2 +
      (L : ℝ) * Kl_0 * εbar := by
    have hJ_le := robOptVal_le_of_feas hR hQ hlam_α_pos.le hlam_σ_pos.le hε.le hfeas'
    have hJ_diff : robOptVal L ud ytilde_d U R Q lam_α lam_σ εbar (pastWindow n u (t + n)) (pastWindow n ytilde (t + n)) -
        robOptVal L ud ytilde_d U R Q lam_α lam_σ εbar (pastWindow n u t) (pastWindow n ytilde t) ≤
        robCost L R Q lam_α lam_σ εbar α' σ' u' y' - robCost L R Q lam_α lam_σ εbar αs σs us ys := by
      rw [hopt_eq]; linarith only [hJ_le]
    unfold robCost at hJ_diff
    have hα_cancel : (W_tot * K2_α * εbar ^ 2 + (L : ℝ) * Kl_α * εbar) * vecL2Sq αs -
        lam_α * εbar * vecL2Sq αs ≤ 0 := by
      have h1 : W_tot * K2_α * εbar ^ 2 ≤ W_tot * K2_α * εbar := by
        have hsq : εbar ^ 2 ≤ εbar := by
          have hm := mul_le_mul_of_nonneg_left hε_le1 hε.le
          rw [sq]; linarith only [hm]
        have hnn : 0 ≤ W_tot * K2_α := mul_nonneg hW_nn hK2α_nn
        exact mul_le_mul_of_nonneg_left hsq hnn
      have h2 : W_tot * K2_α * εbar + (L : ℝ) * Kl_α * εbar ≤ lam_α * εbar := by
        have hm := mul_le_mul_of_nonneg_right hlam_α_ge hε.le
        linarith only [hm]
      have h3 := mul_le_mul_of_nonneg_right (show W_tot * K2_α * εbar ^ 2 + (L : ℝ) * Kl_α * εbar ≤ lam_α * εbar by linarith only [h1, h2]) (vecL2Sq_nonneg αs)
      linarith only [h3]
    have hσ_cancel : W_tot * K2_σ * vecL2Sq (Function.uncurry σs) -
        lam_σ * vecL2Sq (Function.uncurry σs) ≤ 0 := by
      have hm := mul_le_mul_of_nonneg_right hlam_σ_ge (vecL2Sq_nonneg (Function.uncurry σs))
      linarith only [hm]
    have hW_expand : W_tot * E2 =
        (MQR * Γuy * matOpNorm2Sq Φdag * (n : ℝ) * E2) +
        (Γuy * matOpNorm2Sq Φdag * (n : ℝ) * E2) +
        ((L : ℝ) * matMaxEig Q * E2) +
        (2 * γ * c2 * (n : ℝ) * E2) := by
      rw [hW_eq]; dsimp only [MQR, Γuy, Φdag]; ring
    have hW_E2_expand : W_tot * E2 =
        W_tot * K2_α * εbar ^ 2 * vecL2Sq αs +
        W_tot * K2_σ * vecL2Sq (Function.uncurry σs) +
        W_tot * K2_0 * εbar ^ 2 := by
      dsimp only [E2]; ring
    have hdb_E2 : MQR * Γuy * vecL2Sq (xhat ⟨L, by omega⟩) ≤
        MQR * Γuy * matOpNorm2Sq Φdag * (n : ℝ) * E2 := by
      have hm := mul_le_mul_of_nonneg_left hxhatL_E2 (mul_nonneg hMQR_pos.le hΓuy_nn)
      linarith only [hm]
    unfold Vt lyapV at hreg_ub ⊢
    dsimp only [MQR, Γuy, Φdag] at hstage_diff hdb_E2 hW_expand hreg_ub
    linarith only [hJ_diff, hstage_diff, hmid_ub, hIOSS_ub, hreg_ub, hα_cancel, hσ_cancel,
      hW_expand, hW_E2_expand, hdb_E2]
  have hV_con : Vt (t + n) - βv ≤ ρ * (Vt t - βv) := by
    have hxi_lb : (Vt t - 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ) / c3V ≤
        vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by
      rw [div_le_iff₀ hc3V_pos]; linarith only [hquad_t]
    have hneg_xi : -(3 * γ / 8) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) ≤
        -(3 * γ / (8 * c3V)) * Vt t + (γ / (2 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ_hi) := by
      have h1 := mul_le_mul_of_nonneg_left hxi_lb (show 0 ≤ 3 * γ / 8 by linarith only [hγ_pos])
      have h2 : (3 * γ / 8) * ((Vt t - 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ) / c3V) =
          (3 * γ / (8 * c3V)) * Vt t - (3 * γ / (8 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ) := by
        field_simp [hc3V_pos.ne']
      have h3 : (3 * γ / (8 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ) ≤
          (γ / (2 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ_hi) := by
        have hnn : 0 ≤ 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
        have hfac : 3 * γ / (8 * c3V) ≤ γ / (2 * c3V) := by
          have heq : γ / (2 * c3V) - 3 * γ / (8 * c3V) = γ / (8 * c3V) := by
            field_simp [hc3V_pos.ne']; ring
          have hpos : 0 < γ / (8 * c3V) := div_pos hγ_pos (show 0 < 8 * c3V by linarith only [hc3V_pos])
          linarith only [heq, hpos]
        have hlam : 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ ≤ 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ_hi :=
          mul_le_mul_of_nonneg_left hlam_σ2 hnn
        exact mul_le_mul hfac hlam (mul_nonneg hnn hlam_σ_pos.le) (div_nonneg hγ_pos.le (by linarith only [hc3V_pos]))
      linarith only [h1, h2, h3]
    have hrate : (1 - γ / (4 * c3V)) * Vt t ≤ ρ * Vt t := by
      rw [hρ_eq]
      exact mul_le_mul_of_nonneg_right (by linarith only [hη'_le_g]) hVt_nn
    have hD_le : (W_tot * K2_0 + 2 * (n : ℝ) * (p : ℝ) * lam_σ_hi) * εbar ^ 2 +
        (L : ℝ) * Kl_0 * εbar +
        (γ / (2 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ_hi) ≤ η' * βv := by
      have hβ_mul : η' * βv = A_β * εbar + B_β * εbar ^ 2 := by
        dsimp only [βv]; field_simp [hη'_pos.ne']
      rw [hβ_mul]
      have hA := mul_le_mul_of_nonneg_right hAβ_ge hε.le
      have hB := mul_le_mul_of_nonneg_right hBβ_ge (sq_nonneg εbar)
      linarith only [hA, hB]
    have hcoeff : 1 + γ / (8 * c3V) - 3 * γ / (8 * c3V) = 1 - γ / (4 * c3V) := by
      field_simp [hc3V_pos.ne']; ring
    have hstep1 : Vt (t + n) ≤ (1 - γ / (4 * c3V)) * Vt t + η' * βv := by
      have htmp : Vt (t + n) ≤ (1 + γ / (8 * c3V) - 3 * γ / (8 * c3V)) * Vt t + η' * βv := by
        linarith only [hV_diff, hneg_xi, hD_le]
      rwa [hcoeff] at htmp
    have hstep2 : Vt (t + n) ≤ ρ * Vt t + η' * βv := by linarith only [hstep1, hrate]
    rw [hρ_eq] at hstep2 ⊢
    linarith only [hstep2]
  have hVnext_le : Vt (t + n) ≤ VROA := by
    have h1 : Vt t - βv ≤ VROA - βv := by linarith only [hVt_le]
    have h2 : ρ * (Vt t - βv) ≤ ρ * (VROA - βv) := mul_le_mul_of_nonneg_left h1 hρ_pos.le
    have h3 : ρ * (VROA - βv) ≤ VROA - βv := by
      have hm := mul_le_mul_of_nonneg_right hρ_lt1.le (show 0 ≤ VROA - βv by linarith only [hβ_le_VROA])
      linarith only [hm]
    linarith only [hV_con, h2, h3]
  have hmax_con : max (Vt (t + n) - βv) 0 ≤ ρ * max (Vt t - βv) 0 := by
    apply max_le
    · exact le_trans hV_con (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ_pos.le)
    · exact mul_nonneg hρ_pos.le (le_max_right _ _)
  exact ⟨⟨α', σ', u', y', hfeas'⟩, hVnext_le, hmax_con⟩

-- Proof of Claim 6: Theorem 3 (Practical Exponential Stability of n-Step Robust Data-Driven MPC)
theorem prove_claim_6 : claim_6 := by
  intro n m p N L G U R Q P c1 c2 hn h2n hLN2 hmin _hU_cl hU0 hR hQ hioss
  have hP : P.PosDef := hioss.1
  have hc1 : 0 < c1 := hioss.2.1
  have hc2 : 0 < c2 := hioss.2.2.1
  have hLN : L + n ≤ N := by omega
  let lam_minQR : ℝ := min (matMinEig Q) (matMinEig R)
  have hlam_minQR_pos : 0 < lam_minQR := lt_min (matMinEig_pos hQ) (matMinEig_pos hR)
  let γ : ℝ := lam_minQR / max c1 (2 * c2)
  have hγ_pos : 0 < γ := div_pos hlam_minQR_pos (lt_of_lt_of_le hc1 (le_max_left _ _))
  have hγc1 : γ * c1 ≤ matMinEig R := by
    dsimp only [γ, lam_minQR]
    have hm : 0 < max c1 (2 * c2) := lt_of_lt_of_le hc1 (le_max_left _ _)
    have h1 : c1 / max c1 (2 * c2) ≤ 1 := (div_le_one hm).mpr (le_max_left _ _)
    have h2 : min (matMinEig Q) (matMinEig R) ≤ matMinEig R := min_le_right _ _
    have h3 : min (matMinEig Q) (matMinEig R) / max c1 (2 * c2) * c1 =
        min (matMinEig Q) (matMinEig R) * (c1 / max c1 (2 * c2)) := by ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h1 hlam_minQR_pos.le
    linarith only [h2, h4]
  have hγ2c2 : γ * (2 * c2) ≤ matMinEig Q := by
    dsimp only [γ, lam_minQR]
    have hm : 0 < max c1 (2 * c2) := lt_of_lt_of_le hc1 (le_max_left _ _)
    have h1 : 2 * c2 / max c1 (2 * c2) ≤ 1 := (div_le_one hm).mpr (le_max_right _ _)
    have h2 : min (matMinEig Q) (matMinEig R) ≤ matMinEig Q := min_le_left _ _
    have h3 : min (matMinEig Q) (matMinEig R) / max c1 (2 * c2) * (2 * c2) =
        min (matMinEig Q) (matMinEig R) * (2 * c2 / max c1 (2 * c2)) := by ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h1 hlam_minQR_pos.le
    linarith only [h2, h4]
  -- Fixed system constants independent of VROA, lam_α, lam_σ, εbar, ud (existential ℝ variables to avoid whnf blowup)
  obtain ⟨Γx, hΓx_eq⟩ : ∃ v : ℝ, v = matOpNorm2Sq (endStateFromXiMat G) := ⟨_, rfl⟩
  obtain ⟨Γuy, hΓuy_eq⟩ : ∃ v : ℝ, v = matOpNorm2Sq (deadbeatMat G) + matOpNorm2Sq (deadbeatOutputMat G) := ⟨_, rfl⟩
  obtain ⟨Mnorm2, hMnorm2_eq⟩ : ∃ v : ℝ, v = 1 + matOpNorm2Sq (initStateFromXiMat G) := ⟨_, rfl⟩
  obtain ⟨c5, hc5_eq⟩ : ∃ v : ℝ, v = (p : ℝ) * ((N - L - n + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨S2, hS2_eq⟩ : ∃ v : ℝ, v = ∑ k : Fin L, matOpNorm2Sq (G.C * G.A ^ (n + k.1) * leftPseudoInv (obsMat G)) := ⟨_, rfl⟩
  obtain ⟨Sinf, hSinf_eq⟩ : ∃ v : ℝ, v = ∑ k : Fin L, matOpNormInf (G.C * G.A ^ (n + k.1) * leftPseudoInv (obsMat G)) := ⟨_, rfl⟩
  obtain ⟨MQR, hMQR_eq⟩ : ∃ v : ℝ, v = max (matMaxEig Q) (matMaxEig R) := ⟨_, rfl⟩
  have hΓx_nn : 0 ≤ Γx := by rw [hΓx_eq]; exact matOpNorm2Sq_nonneg _
  have hΓuy_nn : 0 ≤ Γuy := by rw [hΓuy_eq]; exact add_nonneg (matOpNorm2Sq_nonneg _) (matOpNorm2Sq_nonneg _)
  have hc5_nn : 0 ≤ c5 := by rw [hc5_eq]; exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hS2_nn : 0 ≤ S2 := by rw [hS2_eq]; exact Finset.sum_nonneg fun _ _ => matOpNorm2Sq_nonneg _
  have hSinf_nn : 0 ≤ Sinf := by rw [hSinf_eq]; exact Finset.sum_nonneg fun _ _ => matOpNormInf_nonneg _
  have hMQR_pos : 0 < MQR := by rw [hMQR_eq]; exact lt_of_lt_of_le (matMaxEig_pos hQ) (le_max_left _ _)
  have hΦ_nn : 0 ≤ matOpNorm2Sq (leftPseudoInv (obsMat G)) := matOpNorm2Sq_nonneg _
  have hρ2_le : ∀ k : Fin L, matOpNorm2Sq (G.C * G.A ^ (n + k.1) * leftPseudoInv (obsMat G)) ≤ S2 := fun k => by
    rw [hS2_eq]
    exact finset_le_sum_nonneg
      (fun j : Fin L => matOpNorm2Sq (G.C * G.A ^ (n + j.1) * leftPseudoInv (obsMat G)))
      (fun _ => matOpNorm2Sq_nonneg _) k
  have hρinf_le : ∀ k : Fin L, matOpNormInf (G.C * G.A ^ (n + k.1) * leftPseudoInv (obsMat G)) ≤ Sinf := fun k => by
    rw [hSinf_eq]
    exact finset_le_sum_nonneg
      (fun j : Fin L => matOpNormInf (G.C * G.A ^ (n + j.1) * leftPseudoInv (obsMat G)))
      (fun _ => matOpNormInf_nonneg _) k
  obtain ⟨δ, hδ_pos, hloc_bound⟩ :=
    rob_local_upper_bound_explicit G U R Q P hn h2n hmin hU0 hR hQ hP
  refine ⟨γ, hγ_pos, fun VROA hVROA => ?_⟩
  -- Prediction error aggregate constants (existential ℝ variables)
  obtain ⟨K2_α, hK2α_eq⟩ : ∃ v : ℝ, v = 8 * c5 + 16 * (n : ℝ) * c5 * S2 := ⟨_, rfl⟩
  obtain ⟨K2_σ, hK2σ_eq⟩ : ∃ v : ℝ, v = 2 + 4 * S2 := ⟨_, rfl⟩
  obtain ⟨K2_0, hK20_eq⟩ : ∃ v : ℝ, v = 16 * (n : ℝ) * (p : ℝ) * S2 := ⟨_, rfl⟩
  obtain ⟨sN, hsN_eq⟩ : ∃ v : ℝ, v = Real.sqrt ((N - (L + n) + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Kl_α, hKlα_eq⟩ : ∃ v : ℝ, v = Real.sqrt (matMaxEig Q * (p : ℝ)) * (1 + VROA) * (2 * (1 + Sinf) * sN) := ⟨_, rfl⟩
  obtain ⟨Kl_0, hKl0_eq⟩ : ∃ v : ℝ, v = Real.sqrt (matMaxEig Q * (p : ℝ)) * (1 + VROA) * (2 * (1 + Sinf) * (1 + sN)) := ⟨_, rfl⟩
  obtain ⟨W_tot, hW_eq⟩ : ∃ v : ℝ, v = (MQR * Γuy + Γuy) * matOpNorm2Sq (leftPseudoInv (obsMat G)) * (n : ℝ) +
    (L : ℝ) * matMaxEig Q + 2 * γ * c2 * (n : ℝ) := ⟨_, rfl⟩
  have hK2α_nn : 0 ≤ K2_α := by
    rw [hK2α_eq]
    exact add_nonneg (mul_nonneg (by norm_num) hc5_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hc5_nn) hS2_nn)
  have hK2σ_nn : 0 ≤ K2_σ := by rw [hK2σ_eq]; linarith only [hS2_nn]
  have hK20_nn : 0 ≤ K2_0 := by
    rw [hK20_eq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hS2_nn
  have hsN_nn : 0 ≤ sN := by rw [hsN_eq]; exact Real.sqrt_nonneg _
  have hKlα_nn : 0 ≤ Kl_α := by
    rw [hKlα_eq]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hVROA]))
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hSinf_nn])) hsN_nn)
  have hKl0_nn : 0 ≤ Kl_0 := by
    rw [hKl0_eq]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith only [hVROA]))
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hSinf_nn])) (by linarith only [hsN_nn]))
  have hW_nn : 0 ≤ W_tot := by
    rw [hW_eq]
    have h1 : 0 ≤ (MQR * Γuy + Γuy) * matOpNorm2Sq (leftPseudoInv (obsMat G)) * (n : ℝ) :=
      mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg hMQR_pos.le hΓuy_nn) hΓuy_nn) hΦ_nn) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (L : ℝ) * matMaxEig Q := mul_nonneg (Nat.cast_nonneg _) (matMaxEig_pos hQ).le
    have h3 : 0 ≤ 2 * γ * c2 * (n : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ_pos.le) hc2.le) (Nat.cast_nonneg _)
    linarith only [h1, h2, h3]
  -- Choose regularization parameter intervals [lam_α_lo, lam_α_hi], [lam_σ_lo, lam_σ_hi]
  obtain ⟨lam_α_lo, hlam_α_lo_eq⟩ : ∃ v : ℝ, v = W_tot * K2_α + (L : ℝ) * Kl_α + 1 := ⟨_, rfl⟩
  obtain ⟨lam_α_hi, hlam_α_hi_eq⟩ : ∃ v : ℝ, v = lam_α_lo + 1 := ⟨_, rfl⟩
  obtain ⟨lam_σ_lo, hlam_σ_lo_eq⟩ : ∃ v : ℝ, v = W_tot * K2_σ + 1 := ⟨_, rfl⟩
  obtain ⟨lam_σ_hi, hlam_σ_hi_eq⟩ : ∃ v : ℝ, v = lam_σ_lo + 1 := ⟨_, rfl⟩
  have hlam_α_lo_pos : 0 < lam_α_lo := by
    rw [hlam_α_lo_eq]; linarith only [mul_nonneg hW_nn hK2α_nn, mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hKlα_nn]
  have hlam_σ_lo_pos : 0 < lam_σ_lo := by rw [hlam_σ_lo_eq]; linarith only [mul_nonneg hW_nn hK2σ_nn]
  refine ⟨lam_α_lo, lam_α_hi, lam_σ_lo, lam_σ_hi, hlam_α_lo_pos, by rw [hlam_α_hi_eq]; linarith only,
    hlam_σ_lo_pos, by rw [hlam_σ_hi_eq]; linarith only, fun lam_α lam_σ hlam_α1 hlam_α2 hlam_σ1 hlam_σ2 => ?_⟩
  have hlam_α_pos : 0 < lam_α := lt_of_lt_of_le hlam_α_lo_pos hlam_α1
  have hlam_σ_pos : 0 < lam_σ := lt_of_lt_of_le hlam_σ_lo_pos hlam_σ1
  -- Get εbar0_cand from rob_nstep_candidate
  obtain ⟨εbar0_cand, hεcand_pos, hcand⟩ :=
    rob_nstep_candidate G U R Q P hn h2n hmin hU0 hR hQ hP lam_α_lo VROA hlam_α_lo_pos hVROA
  -- Uniform upper bound Λ on (lam_α + lam_σ * c5 * (L + 2n) * εbar) for εbar ≤ 1
  obtain ⟨Λ, hΛ_eq⟩ : ∃ v : ℝ, v = lam_α_hi + lam_σ_hi * c5 * ((L + 2 * n : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have hΛ_pos : 0 < Λ := by
    rw [hΛ_eq]
    have h1 : 0 ≤ lam_σ_hi * c5 * ((L + 2 * n : ℕ) : ℝ) :=
      mul_nonneg (mul_nonneg (by rw [hlam_σ_hi_eq]; linarith only [hlam_σ_lo_pos]) hc5_nn) (Nat.cast_nonneg _)
    have h2 : 0 < lam_α_hi := by rw [hlam_α_hi_eq]; linarith only [hlam_α_lo_pos]
    linarith only [h1, h2]
  -- Uniform upper bound c3V on c_{3, VROA} for εbar ≤ 1 and cPE * εbar ≤ 1 / Λ
  obtain ⟨c3_bar, hc3_bar_eq⟩ : ∃ v : ℝ, v = MQR * Γuy * Γx + γ * matMaxEig P + (Γuy * Γx + Mnorm2) := ⟨_, rfl⟩
  have hc3_bar_pos : 0 < c3_bar := by
    rw [hc3_bar_eq]
    have h1 : 0 ≤ MQR * Γuy * Γx := mul_nonneg (mul_nonneg hMQR_pos.le hΓuy_nn) hΓx_nn
    have h2 : 0 < γ * matMaxEig P := mul_pos hγ_pos (matMaxEig_pos hP)
    have h3 : 0 ≤ Γuy * Γx + Mnorm2 := by
      rw [hMnorm2_eq]; linarith only [mul_nonneg hΓuy_nn hΓx_nn, matOpNorm2Sq_nonneg (initStateFromXiMat G)]
    linarith only [h1, h2, h3]
  obtain ⟨c3V, hc3V_eq⟩ : ∃ v : ℝ, v = max c3_bar (VROA / δ ^ 2) := ⟨_, rfl⟩
  have hc3V_pos : 0 < c3V := by rw [hc3V_eq]; exact lt_of_lt_of_le hc3_bar_pos (le_max_left _ _)
  -- Choose cpe_bar > 0
  have hRmin_pos : 0 < matMinEig R := matMinEig_pos hR
  obtain ⟨cpe_bar, hcpe_eq⟩ : ∃ v : ℝ, v = min (1 / Λ)
    (min (γ / (8 * Λ * (Γx + 1))) (γ * matMinEig R / (8 * c3V * Λ))) := ⟨_, rfl⟩
  have hcpe_pos : 0 < cpe_bar := by
    rw [hcpe_eq]
    refine lt_min (div_pos zero_lt_one hΛ_pos) (lt_min ?_ ?_)
    · exact div_pos hγ_pos (mul_pos (mul_pos (by norm_num) hΛ_pos) (by linarith only [hΓx_nn]))
    · exact div_pos (mul_pos hγ_pos hRmin_pos) (mul_pos (mul_pos (by norm_num) hc3V_pos) hΛ_pos)
  -- Contraction rate η' ∈ (0, 1/2] and ρ = 1 - η' ∈ [1/2, 1)
  obtain ⟨η', hη'_eq⟩ : ∃ v : ℝ, v = min (γ / (4 * c3V)) (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hη'_pos : 0 < η' := by rw [hη'_eq]; exact lt_min (div_pos hγ_pos (by linarith only [hc3V_pos])) (by norm_num)
  have hη'_le : η' ≤ 1 / 2 := by rw [hη'_eq]; exact min_le_right _ _
  have hη'_le_g : η' ≤ γ / (4 * c3V) := by rw [hη'_eq]; exact min_le_left _ _
  obtain ⟨ρ, hρ_eq⟩ : ∃ v : ℝ, v = 1 - η' := ⟨_, rfl⟩
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; linarith only [hη'_le]
  have hρ_lt1 : ρ < 1 := by rw [hρ_eq]; linarith only [hη'_pos]
  -- Noise error coefficients A_β, B_β independent of εbar and cPE
  obtain ⟨A_β, hAβ_eq⟩ : ∃ v : ℝ, v = (L : ℝ) * Kl_0 + 1 := ⟨_, rfl⟩
  obtain ⟨B_β, hBβ_eq⟩ : ∃ v : ℝ, v = W_tot * K2_0 + 2 * (n : ℝ) * (p : ℝ) * lam_σ_hi +
    (γ / (2 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * lam_σ_hi) := ⟨_, rfl⟩
  have hAβ_pos : 0 < A_β := by rw [hAβ_eq]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) hKl0_nn]
  have hBβ_nn : 0 ≤ B_β := by
    rw [hBβ_eq]
    have h1 : 0 ≤ W_tot * K2_0 := mul_nonneg hW_nn hK20_nn
    have h2 : 0 ≤ 2 * (n : ℝ) * (p : ℝ) * lam_σ_hi :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (by rw [hlam_σ_hi_eq]; linarith only [hlam_σ_lo_pos])
    have h3 : 0 ≤ (γ / (2 * c3V)) * (2 * (n : ℝ) * (p : ℝ) * lam_σ_hi) :=
      mul_nonneg (div_nonneg hγ_pos.le (by linarith only [hc3V_pos])) h2
    linarith only [h1, h2, h3]
  -- Define strictly increasing continuous β(e) = (A_β * e + B_β * e^2) / η'
  let β : ℝ → ℝ := fun e => (A_β * e + B_β * e ^ 2) / η'
  obtain ⟨εbar0, hεbar0_eq⟩ : ∃ v : ℝ, v = min 1 (min εbar0_cand (VROA * η' / (2 * (A_β + B_β)))) := ⟨_, rfl⟩
  have hεbar0_pos : 0 < εbar0 := by
    rw [hεbar0_eq]
    exact lt_min zero_lt_one (lt_min hεcand_pos (div_pos (mul_pos hVROA hη'_pos) (by linarith only [hAβ_pos, hBβ_nn])))
  have hβ_cont : ContinuousOn β (Set.Icc 0 εbar0) := by
    refine (((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow 2))).div_const η').continuousOn
  have hβ_mono : StrictMonoOn β (Set.Icc 0 εbar0) := by
    intro a ha b hb hab
    dsimp only [β]
    rw [div_lt_div_iff_of_pos_right hη'_pos]
    have ha0 : 0 ≤ a := ha.1
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha0 hab.le 2
    have h1 : A_β * a < A_β * b := mul_lt_mul_of_pos_left hab hAβ_pos
    have h2 : B_β * a ^ 2 ≤ B_β * b ^ 2 := mul_le_mul_of_nonneg_left hsq hBβ_nn
    linarith only [h1, h2]
  have hβ_zero : β 0 = 0 := by simp [β]
  have hβ_range : ∀ e ∈ Set.Icc 0 εbar0, β e ∈ Set.Icc 0 VROA := by
    intro e he
    dsimp only [β]
    have he0 : 0 ≤ e := he.1
    have he2 : e ≤ min 1 (min εbar0_cand (VROA * η' / (2 * (A_β + B_β)))) := by rw [← hεbar0_eq]; exact he.2
    have he1 : e ≤ 1 := le_trans he2 (min_le_left _ _)
    have he_ub : e ≤ VROA * η' / (2 * (A_β + B_β)) :=
      le_trans he2 (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨div_nonneg (add_nonneg (mul_nonneg hAβ_pos.le he0) (mul_nonneg hBβ_nn (sq_nonneg e))) hη'_pos.le, ?_⟩
    rw [div_le_iff₀ hη'_pos]
    have hsq : e ^ 2 ≤ e := by
      have hm := mul_le_mul_of_nonneg_left he1 he0
      rw [sq]; linarith only [hm]
    have h1 : A_β * e + B_β * e ^ 2 ≤ (A_β + B_β) * e := by
      have hm := mul_le_mul_of_nonneg_left hsq hBβ_nn
      linarith only [hm]
    have h2 : (A_β + B_β) * e ≤ (A_β + B_β) * (VROA * η' / (2 * (A_β + B_β))) :=
      mul_le_mul_of_nonneg_left he_ub (by linarith only [hAβ_pos, hBβ_nn])
    have h3 : (A_β + B_β) * (VROA * η' / (2 * (A_β + B_β))) = VROA * η' / 2 := by
      field_simp [(show A_β + B_β ≠ 0 by linarith only [hAβ_pos, hBβ_nn])]
    have h4 : 0 < VROA * η' := mul_pos hVROA hη'_pos
    linarith only [h1, h2, h3, h4]
  refine ⟨εbar0, cpe_bar, ρ, β, hεbar0_pos, hcpe_pos, hρ_pos, hρ_lt1,
    hβ_cont, hβ_mono, hβ_zero, hβ_range,
    fun εbar ud yd xd εd ε u y x hε hε_le hxd hpe hcpe_le hεd hε_all => ?_⟩
  intro ytilde_d ytilde hcl hfeas0 hV0_le
  have hε_le' : εbar ≤ min 1 (min εbar0_cand (VROA * η' / (2 * (A_β + B_β)))) := by rwa [← hεbar0_eq]
  have hε_le1 : εbar ≤ 1 := le_trans hε_le' (min_le_left _ _)
  have hε_le_cand : εbar ≤ εbar0_cand := le_trans hε_le' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcpe_le' : cPE L ud xd * εbar ≤ min (1 / Λ)
      (min (γ / (8 * Λ * (Γx + 1))) (γ * matMinEig R / (8 * c3V * Λ))) := by rwa [← hcpe_eq]
  -- Helper shorthand for V_t at time t
  let Vt : ℕ → ℝ := fun t =>
    lyapV L ud ytilde_d U R Q P lam_α lam_σ εbar γ (pastWindow n u t) (pastWindow n y t) (pastWindow n ytilde t)
  -- Local upper bound at any time t with Vt t ≤ VROA
  have hV_quad_ub : ∀ t : ℕ, Vt t ≤ VROA →
      Vt t ≤ c3V * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) +
        2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ := by
    intro t hVt
    by_cases hxi : vecL2 (xiVec (pastWindow n u t) (pastWindow n y t)) ≤ δ
    · have htraj_t : IsTrajectory G (pastWindow n u t) (pastWindow n y t) :=
        ⟨fun j => x (t + j.1),
          fun j => by simpa [pastWindow, Nat.add_assoc] using hcl.1 (t + j.1),
          fun j => hcl.2.1 (t + j.1)⟩
      obtain ⟨_, hloc⟩ := hloc_bound ud yd xd εd lam_α lam_σ εbar γ hxd hpe hlam_α_pos hlam_σ_pos hε hγ_pos hεd
      have h3 := (hloc (pastWindow n u t) (pastWindow n y t) (pastWindow n ε t)
        htraj_t (fun j => hε_all (t + j.1)) hxi).2.2
      have hlam_le : (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) ≤ 1 := by
        have h1 : lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar ≤ Λ := by
          rw [hΛ_eq]
          have h0 : c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar ≤ lam_σ_hi * c5 * ((L + 2 * n : ℕ) : ℝ) := by
            have hnn : 0 ≤ c5 * ((L + 2 * n : ℕ) : ℝ) := mul_nonneg hc5_nn (Nat.cast_nonneg _)
            have hle1 : lam_σ * εbar ≤ lam_σ_hi := by
              have ha := mul_le_mul_of_nonneg_left hε_le1 hlam_σ_pos.le
              linarith only [ha, hlam_σ2]
            have hb := mul_le_mul_of_nonneg_left hle1 hnn
            linarith only [hb]
          linarith only [h0, hlam_α2]
        have h2 : cPE L ud xd * εbar ≤ 1 / Λ := le_trans hcpe_le' (min_le_left _ _)
        have h3' := mul_le_mul h1 h2 (mul_nonneg (matOpNorm2Sq_nonneg _) hε.le) hΛ_pos.le
        have h4 : Λ * (1 / Λ) = 1 := by field_simp [hΛ_pos.ne']
        linarith only [h3', h4]
      have hc3_le : MQR * Γuy * Γx + γ * matMaxEig P +
          (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) *
            (Γuy * Γx + Mnorm2) ≤ c3V := by
        have hnn : 0 ≤ Γuy * Γx + Mnorm2 := by
          rw [hMnorm2_eq]; linarith only [mul_nonneg hΓuy_nn hΓx_nn, matOpNorm2Sq_nonneg (initStateFromXiMat G)]
        have h1 : MQR * Γuy * Γx + γ * matMaxEig P +
            (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) *
              (Γuy * Γx + Mnorm2) ≤ c3_bar := by
          have hm := mul_le_mul_of_nonneg_right hlam_le hnn
          rw [hc3_bar_eq]; linarith only [hm]
        rw [hc3V_eq]; exact le_trans h1 (le_max_left _ _)
      have hfin : (MQR * Γuy * Γx + γ * matMaxEig P +
          (lam_α + c5 * ((L + 2 * n : ℕ) : ℝ) * lam_σ * εbar) * (cPE L ud xd * εbar) *
            (Γuy * Γx + Mnorm2)) * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) ≤
          c3V * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) :=
        mul_le_mul_of_nonneg_right hc3_le (vecL2Sq_nonneg _)
      rw [hMQR_eq, hΓuy_eq, hΓx_eq, hc5_eq, hMnorm2_eq] at hfin
      exact le_trans h3 (by linarith only [hfin])
    · have hgt : δ < vecL2 (xiVec (pastWindow n u t) (pastWindow n y t)) := lt_of_not_ge hxi
      have hsq : δ ^ 2 ≤ vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by
        rw [← vecL2_sq]
        exact pow_le_pow_left₀ hδ_pos.le hgt.le 2
      have hc3_ge : VROA / δ ^ 2 ≤ c3V := by rw [hc3V_eq]; exact le_max_right _ _
      have hmul : VROA ≤ c3V * vecL2Sq (xiVec (pastWindow n u t) (pastWindow n y t)) := by
        have h1 : VROA = (VROA / δ ^ 2) * δ ^ 2 := by field_simp [(sq_pos_of_pos hδ_pos).ne']
        have h2 := mul_le_mul hc3_ge hsq (sq_nonneg δ) hc3V_pos.le
        linarith only [h1, h2]
      have hc4_nn : 0 ≤ 2 * (n : ℝ) * (p : ℝ) * εbar ^ 2 * lam_σ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (Nat.cast_nonneg _)) (sq_nonneg _)) hlam_σ_pos.le
      linarith only [hVt, hmul, hc4_nn]
  -- Single n-step contraction lemma at step k (t = k * n)
  have hstep : ∀ k : ℕ,
      let t := k * n
      IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u t) (pastWindow n ytilde t) →
      Vt t ≤ VROA →
      IsRobMPCFeasible L ud ytilde_d U εbar (pastWindow n u (t + n)) (pastWindow n ytilde (t + n)) ∧
      Vt (t + n) ≤ VROA ∧
      max (Vt (t + n) - β εbar) 0 ≤ ρ * max (Vt t - β εbar) 0 := by
    intro k t hft hVt_le
    obtain ⟨αs, σs, us, ys, hopt, hu_app⟩ := hcl.2.2 k hft
    obtain ⟨α', σ', u', y', yhat, xhat, hfeas', htraj_hat, hyhat_past, hyhat_next,
      hxhatL_l2, hα'_ub, hσ'_ub, hstage_diff⟩ :=
      hcand lam_α lam_σ εbar γ ud yd xd εd ε u y x t αs σs us ys
        hlam_α1 hlam_σ_pos hε hε_le_cand hγ_pos hxd hpe hεd hε_all hcl.1 hcl.2.1 hopt hu_app hVt_le
    have herr_l2 : ∀ j : Fin L,
        vecL2Sq (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩) ≤
        K2_α * εbar ^ 2 * vecL2Sq αs + K2_σ * vecL2Sq (Function.uncurry σs) + K2_0 * εbar ^ 2 := by
      rw [hK2α_eq, hK2σ_eq, hK20_eq, hc5_eq]
      exact rob_pred_err_l2 G ud yd xd εd U εbar S2 (pastWindow n u t) (pastWindow n y t)
        (pastWindow n ε t) αs σs us ys yhat xhat hn hLN hmin hxd hε hS2_nn hρ2_le hεd
        (fun l => hε_all (t + l.1)) hopt.1 htraj_hat hyhat_past
    have herr_lin : ∀ j : Fin L,
        Real.sqrt (quadForm Q (yhat ⟨n + j.1, by omega⟩ - ys ⟨n + j.1, by omega⟩)) * (1 + VROA) ≤
        Kl_α * εbar * vecL2Sq αs + Kl_0 * εbar := by
      rw [hKlα_eq, hKl0_eq, hsN_eq]
      exact rob_pred_err_lin G ud yd xd εd U Q εbar VROA Sinf (pastWindow n u t) (pastWindow n y t)
        (pastWindow n ε t) αs σs us ys yhat xhat hn hLN hmin hxd hQ hε hVROA hSinf_nn hρinf_le hεd
        (fun l => hε_all (t + l.1)) hopt.1 htraj_hat hyhat_past
    exact rob_nstep_lyap_contraction G U R Q P c1 c2 γ VROA lam_α lam_σ lam_σ_hi Λ c3V η' ρ A_β B_β
      K2_α K2_σ K2_0 Kl_α Kl_0 W_tot εbar ud yd xd εd ε u y x t αs σs us ys α' σ' u' y' yhat xhat
      hn h2n hmin hR hQ hioss hγ_pos hγc1 hγ2c2 hVROA hlam_α_pos hlam_σ_pos hlam_σ2 hΛ_pos hc3V_pos
      hη'_pos hρ_pos hρ_lt1 hρ_eq hη'_le_g hK2α_nn hK2σ_nn hK20_nn hKlα_nn hKl0_nn hW_nn
      (by rw [hW_eq, hMQR_eq, hΓuy_eq])
      (by rw [hlam_α_lo_eq] at hlam_α1; linarith only [hlam_α1])
      (by rw [hlam_σ_lo_eq] at hlam_σ1; linarith only [hlam_σ1])
      (by rw [hΛ_eq, hc5_eq]; linarith only [hlam_α2])
      (by rw [hAβ_eq]; linarith only)
      (by rw [hBβ_eq])
      hε hε_le1
      (le_trans hcpe_le' (min_le_left _ _))
      (by rw [← hΓx_eq]; exact le_trans hcpe_le' (le_trans (min_le_right _ _) (min_le_left _ _)))
      (le_trans hcpe_le' (le_trans (min_le_right _ _) (min_le_right _ _)))
      hcl.1 hcl.2.1 hopt hu_app hfeas' hyhat_next hxhatL_l2 hα'_ub hσ'_ub hstage_diff
      herr_l2 herr_lin hVt_le (hV_quad_ub t hVt_le) (hβ_range εbar ⟨hε.le, hε_le⟩).2
  -- Induction on k : ℕ
  intro k
  induction k with
  | zero =>
    simp only [Nat.zero_mul, pow_zero, one_mul]
    exact ⟨hfeas0, hV0_le, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hfk, hVk, hmk⟩
    have hidx : (k + 1) * n = k * n + n := by ring
    rw [hidx]
    obtain ⟨hf_next, hV_next, hm_next⟩ := hstep k hfk hVk
    refine ⟨hf_next, hV_next, ?_⟩
    calc max (Vt (k * n + n) - β εbar) 0
        ≤ ρ * max (Vt (k * n) - β εbar) 0 := hm_next
      _ ≤ ρ * (ρ ^ k * max (Vt 0 - β εbar) 0) := mul_le_mul_of_nonneg_left hmk hρ_pos.le
      _ = ρ ^ (k + 1) * max (Vt 0 - β εbar) 0 := by rw [pow_succ']; ring

end Audit.A6871
