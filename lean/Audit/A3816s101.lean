import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s101

noncomputable def Tensor3 (n : ℕ) : Type := Fin n → Fin n → Fin n → ℝ

noncomputable def trilin {n : ℕ} (S : Tensor3 n) (x y z : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, S i j k * x i * y j * z k

noncomputable def l2norm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

noncomputable def unitv {n : ℕ} (x : Fin n → ℝ) : Prop := l2norm x = 1

noncomputable def frob {n : ℕ} (T : Tensor3 n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, T i j k ^ 2)

noncomputable def rank1 {n : ℕ} (sigma : ℝ) (u v w : Fin n → ℝ) : Tensor3 n :=
  fun i j k => sigma * u i * v j * w k

noncomputable def diffT {n : ℕ} (S T : Tensor3 n) : Tensor3 n :=
  fun i j k => S i j k - T i j k

noncomputable def symmetric3 {n : ℕ} (S : Tensor3 n) : Prop :=
  ∀ i j k, S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i
    ∧ S i j k = S k i j ∧ S i j k = S k j i

noncomputable def rationalEntries {n : ℕ} (S : Tensor3 n) : Prop :=
  ∀ i j k, ∃ q : ℚ, S i j k = (q : ℝ)

noncomputable def bestRank1 {n : ℕ} (S : Tensor3 n) : ℝ :=
  sInf {r : ℝ | ∃ sigma u v w, 0 ≤ sigma ∧ unitv u ∧ unitv v ∧ unitv w
    ∧ r = frob (diffT S (rank1 sigma u v w))}

noncomputable def bestSymRank1 {n : ℕ} (S : Tensor3 n) : ℝ :=
  sInf {r : ℝ | ∃ lam v, 0 ≤ lam ∧ unitv v ∧ r = frob (diffT S (rank1 lam v v v))}

noncomputable def optSigma {n : ℕ} (S : Tensor3 n) : ℝ :=
  sInf {sigma : ℝ | 0 ≤ sigma ∧ ∃ u v w, unitv u ∧ unitv v ∧ unitv w
    ∧ frob (diffT S (rank1 sigma u v w)) = bestRank1 S}

noncomputable def optLambda {n : ℕ} (S : Tensor3 n) : ℝ :=
  sInf {lam : ℝ | 0 ≤ lam ∧ ∃ v, unitv v
    ∧ frob (diffT S (rank1 lam v v v)) = bestSymRank1 S}

noncomputable def eigvals {n : ℕ} (S : Tensor3 n) : Set ℝ :=
  {lam : ℝ | ∃ x : Fin n → ℝ, x ≠ 0 ∧
    ∀ k, ∑ i, ∑ j, S i j k * x i * x j = lam * x k}

noncomputable def singvals {n : ℕ} (S : Tensor3 n) : Set ℝ :=
  {sigma : ℝ | ∃ u v w : Fin n → ℝ, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0
    ∧ (∀ i, ∑ j, ∑ k, S i j k * v j * w k = sigma * u i)
    ∧ (∀ j, ∑ i, ∑ k, S i j k * u i * w k = sigma * v j)
    ∧ (∀ k, ∑ i, ∑ j, S i j k * u i * v j = sigma * w k)}

noncomputable def specNorm {n : ℕ} (S : Tensor3 n) : ℝ :=
  sSup {r : ℝ | ∃ x y z : Fin n → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0
    ∧ r = |trilin S x y z| / (l2norm x * l2norm y * l2norm z)}

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (S : Tensor3 n), 0 < n → symmetric3 S → rationalEntries S →
    optSigma S = optLambda S
    ∧ optSigma S = sSup (eigvals S)
    ∧ optSigma S = sSup (singvals S)
    ∧ optSigma S = specNorm S

end Audit.A3816s101
