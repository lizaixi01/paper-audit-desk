import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s21

structure MDP (S A : Type) [Fintype S] [Fintype A] where
  R : S → A → S → ℝ
  P : S → A → S → ℝ
  mu : S → ℝ
  gamma : ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum_one : ∀ s a, ∑ s' : S, P s a s' = 1
  mu_nonneg : ∀ s, 0 ≤ mu s
  mu_sum_one : ∑ s : S, mu s = 1
  gamma_nonneg : 0 ≤ gamma
  gamma_lt_one : gamma < 1

structure StationaryPolicy (S A : Type) [Fintype A] where
  prob : S → A → ℝ
  nonneg : ∀ s a, 0 ≤ prob s a
  sum_one : ∀ s, ∑ a : A, prob s a = 1

noncomputable def stateProb {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (mu : S → ℝ) (pi : StationaryPolicy S A) : ℕ → S → ℝ
  | 0, s => mu s
  | t + 1, s' => ∑ s : S, ∑ a : A, stateProb P mu pi t s * pi.prob s a * P s a s'

noncomputable def discountedStateDist {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (pi : StationaryPolicy S A) (s : S) : ℝ :=
  (1 - mdp.gamma) * ∑' t : ℕ, mdp.gamma ^ t * stateProb mdp.P mdp.mu pi t s

noncomputable def expectedReturn {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (mu : S → ℝ) (gamma : ℝ)
    (cost : S → A → S → ℝ) (pi : StationaryPolicy S A) : ℝ :=
  ∑' t : ℕ, gamma ^ t * ∑ s : S, ∑ a : A, ∑ s' : S,
    stateProb P mu pi t s * pi.prob s a * P s a s' * cost s a s'

noncomputable def valueFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (gamma : ℝ) (cost : S → A → S → ℝ)
    (pi : StationaryPolicy S A) (s : S) : ℝ :=
  expectedReturn P (fun x => if x = s then 1 else 0) gamma cost pi

noncomputable def actionValueFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (gamma : ℝ) (cost : S → A → S → ℝ)
    (pi : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  ∑ s' : S, P s a s' * (cost s a s' + gamma * valueFn P gamma cost pi s')

noncomputable def advantageFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (gamma : ℝ) (cost : S → A → S → ℝ)
    (pi : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  actionValueFn P gamma cost pi s a - valueFn P gamma cost pi s

noncomputable def dKLPolicy {S A : Type} [Fintype A]
    (pi' pi : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a : A, pi'.prob s a * Real.log (pi'.prob s a / pi.prob s a)

noncomputable def dKLBar {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (pi' pi : StationaryPolicy S A) : ℝ :=
  ∑ s : S, discountedStateDist mdp pi s * dKLPolicy pi' pi s

noncomputable def cpoDualObj {p m : ℕ} (g : Fin p → ℝ) (r c : Fin m → ℝ)
    (H : Matrix (Fin p) (Fin p) ℝ) (Smat : Matrix (Fin m) (Fin m) ℝ)
    (delta : ℝ) (lam : ℝ) (nu : Fin m → ℝ) : EReal :=
  let quad := dotProduct g (H⁻¹.mulVec g) - 2 * dotProduct r nu + dotProduct nu (Smat.mulVec nu)
  if lam = 0 then
    if quad > 0 then ⊥
    else if quad < 0 then ⊤
    else ((dotProduct nu c : ℝ) : EReal)
  else
    (((-1 / (2 * lam)) * quad + dotProduct nu c - lam * delta / 2 : ℝ) : EReal)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (mdp : MDP S A) (m p : ℕ) (C : Fin m → S → A → S → ℝ) (d : Fin m → ℝ)
    (delta : ℝ) (piParam : (Fin p → ℝ) → StationaryPolicy S A) (theta_k : Fin p → ℝ),
    0 < delta →
    (∀ s : S, ∀ a : A, ContDiffAt ℝ 2 (fun t => (piParam t).prob s a) theta_k) →
    let pi_k := piParam theta_k
    let obj := fun t => ∑ s : S, discountedStateDist mdp pi_k s *
      ∑ a : A, (piParam t).prob s a * advantageFn mdp.P mdp.gamma mdp.R pi_k s a
    let constr := fun i t => expectedReturn mdp.P mdp.mu mdp.gamma (C i) pi_k +
      (1 / (1 - mdp.gamma)) * ∑ s : S, discountedStateDist mdp pi_k s *
        ∑ a : A, (piParam t).prob s a * advantageFn mdp.P mdp.gamma (C i) pi_k s a - d i
    let kl := fun t => dKLBar mdp (piParam t) pi_k
    let g : Fin p → ℝ := fun j => fderiv ℝ obj theta_k (Pi.single j 1)
    let b : Fin m → Fin p → ℝ := fun i j => fderiv ℝ (constr i) theta_k (Pi.single j 1)
    let c : Fin m → ℝ := fun i => expectedReturn mdp.P mdp.mu mdp.gamma (C i) pi_k - d i
    let B : Matrix (Fin p) (Fin m) ℝ := Matrix.of (fun j i => b i j)
    let H : Matrix (Fin p) (Fin p) ℝ :=
      Matrix.of (fun j1 j2 => iteratedFDeriv ℝ 2 kl theta_k ![Pi.single j1 1, Pi.single j2 1])
    H.PosDef →
    let primalFeas : Set (Fin p → ℝ) :=
      {theta | (∀ i : Fin m, c i + dotProduct (b i) (theta - theta_k) ≤ 0) ∧
        (1 / 2 : ℝ) * dotProduct (theta - theta_k) (H.mulVec (theta - theta_k)) ≤ delta}
    primalFeas.Nonempty →
    let r : Fin m → ℝ := B.transpose.mulVec (H⁻¹.mulVec g)
    let Smat : Matrix (Fin m) (Fin m) ℝ := B.transpose * H⁻¹ * B
    ∀ (lamStar : ℝ) (nuStar : Fin m → ℝ),
      0 ≤ lamStar →
      (∀ i : Fin m, 0 ≤ nuStar i) →
      IsMaxOn (fun q => cpoDualObj g r c H Smat delta q.1 q.2)
        {q : ℝ × (Fin m → ℝ) | 0 ≤ q.1 ∧ ∀ i : Fin m, 0 ≤ q.2 i} (lamStar, nuStar) →
      let thetaStar := theta_k + (1 / lamStar) • (H⁻¹.mulVec (g - B.mulVec nuStar))
      thetaStar ∈ primalFeas ∧
      ∀ theta ∈ primalFeas, dotProduct g (theta - theta_k) ≤ dotProduct g (thetaStar - theta_k)

end Audit.A10246s21
