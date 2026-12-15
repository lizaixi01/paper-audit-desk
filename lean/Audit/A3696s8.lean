import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3696s8

noncomputable def sq2 {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

noncomputable def nrm2 {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  Real.sqrt (sq2 x)

noncomputable def nrm1 {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  ∑ i, |x i|

noncomputable def mv {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ)
    (x : Fin m → ℝ) : Fin K → ℝ :=
  fun i => ∑ j, F i j * x j

noncomputable def colApply {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ)
    (T : Finset (Fin m)) (c : Fin m → ℝ) : Fin K → ℝ :=
  fun i => ∑ j ∈ T, F i j * c j

noncomputable def deltaC {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (S : ℕ) : ℝ :=
  sInf {d : ℝ | ∀ T : Finset (Fin m), T.card ≤ S →
    ∀ c : Fin m → ℝ, (∀ j, c j ≠ 0 → j ∈ T) →
      (1 - d) * sq2 c ≤ sq2 (colApply F T c) ∧
        sq2 (colApply F T c) ≤ (1 + d) * sq2 c}

noncomputable def thetaC {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ) (S S' : ℕ) : ℝ :=
  sInf {t : ℝ | ∀ T T' : Finset (Fin m), Disjoint T T' → T.card ≤ S → T'.card ≤ S' →
    ∀ c c' : Fin m → ℝ, (∀ j, c j ≠ 0 → j ∈ T) → (∀ j, c' j ≠ 0 → j ∈ T') →
      |∑ i, colApply F T c i * colApply F T' c' i| ≤ t * nrm2 c * nrm2 c'}

noncomputable def classF (m : ℕ) (s B : ℝ) : Set (Fin m → ℝ) :=
  {α | ∃ σ : Equiv.Perm (Fin m),
      (∀ a b : Fin m, a ≤ b → |α (σ b)| ≤ |α (σ a)|) ∧
      ∀ k : Fin m, |α (σ k)| ≤ B * (((k : ℕ) : ℝ) + 1) ^ (-(s))}

noncomputable def isMin1 {K m : ℕ} (F : Matrix (Fin K) (Fin m) ℝ)
    (α αs : Fin m → ℝ) : Prop :=
  mv F αs = mv F α ∧
    ∀ z : Fin m → ℝ, mv F z = mv F α → nrm1 αs ≤ nrm1 z

def claim_1 : Prop :=
  ∀ (K m S : ℕ) (F : Matrix (Fin K) (Fin m) ℝ) (s B : ℝ),
    1 ≤ s → 1 ≤ S → S ≤ K →
    deltaC F S + 2 * thetaC F S S + thetaC F S (2 * S) < 1 →
    let lam := (K : ℝ) / (S : ℝ)
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ classF m s B, ∀ αs : Fin m → ℝ, isMin1 F α αs →
        nrm2 (fun i => α i - αs i) ≤ C * ((K : ℝ) / lam) ^ (-(s - (1 : ℝ) / 2))

end Audit.A3696s8
