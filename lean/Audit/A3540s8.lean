import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s8

noncomputable def vecDot {d : Nat} (v w : Fin d → ℝ) : ℝ :=
  ∑ i, v i * w i

noncomputable def supportFun {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sSup {y : ℝ | ∃ w ∈ S, y = vecDot c w}

noncomputable def zStar {d : Nat} (S : Set (Fin d → ℝ)) (c : Fin d → ℝ) : ℝ :=
  sInf {y : ℝ | ∃ w ∈ S, y = vecDot c w}

def matVec {d p : Nat} (B : Matrix (Fin d) (Fin p) ℝ) (x : Fin p → ℝ) : Fin d → ℝ :=
  fun i => ∑ j, B i j * x j

def outerMat {d p : Nat} (w : Fin d → ℝ) (x : Fin p → ℝ) : Matrix (Fin d) (Fin p) ℝ :=
  fun i j => w i * x j

def bulletProd {d p : Nat} (M N : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * N i j

noncomputable def spoPlusLoss {d : Nat} (S : Set (Fin d → ℝ)) (oracle : (Fin d → ℝ) → (Fin d → ℝ)) (hatC c : Fin d → ℝ) : ℝ :=
  supportFun S (fun i => c i - 2 * hatC i) + 2 * vecDot hatC (oracle c) - zStar S c

noncomputable def originalObjective {d p n : Nat} (S : Set (Fin d → ℝ)) (oracle : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ)) (omega : Matrix (Fin d) (Fin p) ℝ → ℝ) (lambda : ℝ) (B : Matrix (Fin d) (Fin p) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, spoPlusLoss S oracle (matVec B (x i)) (c i) + lambda * omega B

noncomputable def reformulatedObjective {d p m n : Nat} (S : Set (Fin d → ℝ)) (b : Fin m → ℝ) (oracle : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ)) (omega : Matrix (Fin d) (Fin p) ℝ → ℝ) (lambda : ℝ) (B : Matrix (Fin d) (Fin p) ℝ) (q : Fin n → (Fin m → ℝ)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, (- vecDot b (q i) + 2 * bulletProd (outerMat (oracle (c i)) (x i)) B - zStar S (c i)) + lambda * omega B

def claim_1 : Prop :=
  ∀ (d p m n : Nat), 0 < d → 0 < p → 0 < m → 0 < n →
    ∀ (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (S : Set (Fin d → ℝ))
      (x : Fin n → (Fin p → ℝ)) (c : Fin n → (Fin d → ℝ))
      (oracle : (Fin d → ℝ) → (Fin d → ℝ))
      (omega : Matrix (Fin d) (Fin p) ℝ → ℝ) (lambda : ℝ),
      S = {w : Fin d → ℝ | ∀ k, b k ≤ ∑ j, A k j * w j} →
      S.Nonempty →
      IsCompact S →
      Convex ℝ S →
      (∀ v : Fin d → ℝ, oracle v ∈ S ∧ ∀ w ∈ S, vecDot v (oracle v) ≤ vecDot v w) →
      0 ≤ lambda →
      sInf (Set.range (fun B : Matrix (Fin d) (Fin p) ℝ => originalObjective S oracle x c omega lambda B)) =
        sInf {y : ℝ | ∃ (B : Matrix (Fin d) (Fin p) ℝ) (q : Fin n → (Fin m → ℝ)),
          (∀ i, matVec (Matrix.transpose A) (q i) = fun k => 2 * matVec B (x i) k - c i k) ∧
          (∀ i k, 0 ≤ q i k) ∧
          y = reformulatedObjective S b oracle x c omega lambda B q}

end Audit.A3540s8
