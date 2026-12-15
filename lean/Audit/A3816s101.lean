import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s101

def t3 (n : ℕ) : Type := Fin n → Fin n → Fin n → ℝ

def symm3 {n : ℕ} (S : t3 n) : Prop :=
  ∀ i j k : Fin n,
    S i j k = S i k j ∧ S i j k = S j i k ∧ S i j k = S j k i ∧
      S i j k = S k i j ∧ S i j k = S k j i

def l2sq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i ^ 2

noncomputable def l2 {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (l2sq x)

def triForm {n : ℕ} (S : t3 n) (x y z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S i j k * x i * y j * z k

def outer3 {n : ℕ} (x y z : Fin n → ℝ) : t3 n :=
  fun i j k => x i * y j * z k

def subT {n : ℕ} (A B : t3 n) : t3 n := fun i j k => A i j k - B i j k

def frobSq {n : ℕ} (A : t3 n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |A i j k| ^ 2

noncomputable def frob {n : ℕ} (A : t3 n) : ℝ := Real.sqrt (frobSq A)

noncomputable def specNorm {n : ℕ} (S : t3 n) : ℝ :=
  sSup {r : ℝ | ∃ x y z : Fin n → ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    r = |triForm S x y z| / (l2 x * l2 y * l2 z)}

noncomputable def largestL2Eigval {n : ℕ} (S : t3 n) : ℝ :=
  sSup {r : ℝ | ∃ z : Fin n → ℝ, l2sq z = 1 ∧ r = triForm S z z z}

noncomputable def largestL2Singval {n : ℕ} (S : t3 n) : ℝ :=
  sSup {r : ℝ | ∃ u v w : Fin n → ℝ, l2sq u = 1 ∧ l2sq v = 1 ∧ l2sq w = 1 ∧
    r = triForm S u v w}

noncomputable def bestRank1Dist {n : ℕ} (S : t3 n) : ℝ :=
  sInf {d : ℝ | ∃ (sig : ℝ) (u v w : Fin n → ℝ), 0 ≤ sig ∧
    l2sq u = 1 ∧ l2sq v = 1 ∧ l2sq w = 1 ∧
    d = frob (subT S (outer3 (fun i => sig * u i) v w))}

noncomputable def bestSymRank1Dist {n : ℕ} (S : t3 n) : ℝ :=
  sInf {d : ℝ | ∃ (lam : ℝ) (v : Fin n → ℝ), 0 ≤ lam ∧ l2sq v = 1 ∧
    d = frob (subT S (outer3 (fun i => lam * v i) v v))}

def claim_1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ S : t3 n, symm3 S →
    ∃ sig : ℝ, 0 ≤ sig ∧
      (∃ u v w : Fin n → ℝ, l2sq u = 1 ∧ l2sq v = 1 ∧ l2sq w = 1 ∧
        frob (subT S (outer3 (fun i => sig * u i) v w)) = bestRank1Dist S) ∧
      (∃ v : Fin n → ℝ, l2sq v = 1 ∧
        frob (subT S (outer3 (fun i => sig * v i) v v)) = bestSymRank1Dist S) ∧
      bestRank1Dist S = bestSymRank1Dist S ∧
      sig = largestL2Singval S ∧
      sig = largestL2Eigval S ∧
      sig = specNorm S

end Audit.A3816s101
