import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2887s1

abbrev ModeIndex (d : ℕ) : Type := { p : Fin d × Fin d // p.1 < p.2 }

abbrev ModeVec (d : ℕ) : Type := ModeIndex d → ℕ

def modeNorm (d : ℕ) (m : ModeVec d) : ℕ :=
  ∑ p : ModeIndex d, m p

abbrev Fock (d : ℕ) : Type := lp (fun _ : ModeVec d => ℂ) 2

noncomputable def ket_Fock (d : ℕ) (m : ModeVec d) : Fock d :=
  lp.single 2 m (1 : ℂ)

abbrev TensorSpace (d n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Fin d)

noncomputable def permLM (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n where
  toFun x := (EuclideanSpace.equiv (Fin n → Fin d) ℂ).symm (fun a => x (a ∘ σ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rowOffset (d : ℕ) (lam : Fin d → ℕ) (i : Fin d) : ℕ :=
  ∑ r : Fin d, if r < i then lam r else 0

def rowOf (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) (k : Fin n) : Fin d :=
  (List.finRange d).foldl
    (fun acc i => if rowOffset d lam i ≤ k.val ∧ 0 < lam i then i else acc)
    ⟨0, hd⟩

def colOf (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) (k : Fin n) : ℕ :=
  k.val - rowOffset d lam (rowOf d n hd lam k)

noncomputable def p_lam (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
    ∀ k : Fin n, rowOf d n hd lam (σ k) = rowOf d n hd lam k), permLM d n σ

noncomputable def q_lam (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
    ∀ k : Fin n, colOf d n hd lam (τ k) = colOf d n hd lam k),
    ((Equiv.Perm.sign τ : ℤ) : ℂ) • permLM d n τ

noncomputable def y_lam (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) :
    TensorSpace d n →ₗ[ℂ] TensorSpace d n :=
  (q_lam d n hd lam).comp (p_lam d n hd lam)

noncomputable abbrev H_lam (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) : Type :=
  ↥(LinearMap.range (y_lam d n hd lam))

def rowEntry (d : ℕ) (lam : Fin d → ℕ) (m : ModeVec d) (i : Fin d) (j : ℕ) : Fin d :=
  let off := ∑ p : ModeIndex d, if p.1.1 = i then m p else 0
  if j < lam i - off then i
  else
    let j' := j - (lam i - off)
    (List.finRange d).foldl
      (fun acc k =>
        if h : i < k then
          let prev := ∑ r : Fin d, if hri : i < r ∧ r < k then m ⟨(i, r), hri.1⟩ else 0
          let curr := prev + m ⟨(i, k), h⟩
          if prev ≤ j' ∧ j' < curr then k else acc
        else acc)
      i

noncomputable def f_m (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) (m : ModeVec d) :
    TensorSpace d n :=
  EuclideanSpace.single
    (fun x => rowEntry d lam m (rowOf d n hd lam x) (colOf d n hd lam x)) (1 : ℂ)

noncomputable def ket_H (d n : ℕ) (hd : 1 ≤ d) (lam : Fin d → ℕ) (m : ModeVec d) :
    H_lam d n hd lam :=
  let v := y_lam d n hd lam (f_m d n hd lam m)
  ((1 / ‖v‖ : ℝ) : ℂ) • (⟨v, LinearMap.mem_range.mpr ⟨f_m d n hd lam m, rfl⟩⟩ : H_lam d n hd lam)

def claim_1 : Prop :=
  ∀ (d : ℕ) (hd : 1 ≤ d),
    ∃ C : ℝ, 0 < C ∧
      ∀ (η : ℝ), η < 2 / 9 →
        ∃ Ctilde : ℝ, 0 < Ctilde ∧
          ∀ (δ : ℝ), 0 < δ →
            ∀ (n : ℕ), (C / δ ^ 2) ^ (1 / (1 - 3 * η)) < (n : ℝ) →
              ∀ (lam : Fin d → ℕ),
                (∑ i : Fin d, lam i) = n →
                (∀ i : Fin d, δ * (n : ℝ) ≤ (lam i : ℝ) -
                  (if h : i.val + 1 < d then (lam ⟨i.val + 1, h⟩ : ℝ) else 0)) →
                ∃ V : (H_lam d n hd lam) →ₗᵢ[ℂ] (Fock d),
                  V (ket_H d n hd lam (fun _ => 0)) = ket_Fock d (fun _ => 0) ∧
                  ∀ (m : ModeVec d), (modeNorm d m : ℝ) ≤ (n : ℝ) ^ η →
                    ∀ (x : H_lam d n hd lam),
                      inner ℂ (ket_Fock d m) (V x) =
                        ((1 / Real.sqrt (1 + (Ctilde * (n : ℝ)) ^ ((9 * η - 2) / 12) /
                          δ ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) *
                        inner ℂ (ket_H d n hd lam m) x

end Audit.A2887s1
