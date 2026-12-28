import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s6

noncomputable def cavg {α : Type} [Fintype α] (φ : α → ℝ) : ℝ :=
  if Fintype.card α = 0 then 0 else (∑ a : α, φ a) / (Fintype.card α : ℝ)

noncomputable def cslice {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (x : X) : Finset (Fin k → X) :=
  letI : DecidableEq X := Classical.decEq X;
  S.filter (fun s => s j = x)

noncomputable def chom {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) : Prop :=
  ∀ (j : Fin k) (x y : X), (cslice S j x).card = (cslice S j y).card

noncomputable def cavgSlice {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k) (x : X)
    (φ : (Fin k → X) → ℝ) : ℝ :=
  let A := cslice S j x;
  if A.card = 0 then 0 else (∑ s ∈ A, φ s) / (A.card : ℝ)

noncomputable def cstar {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k)
    (h : Fin k → X → ℝ) (x : X) : ℝ :=
  cavgSlice S j x (fun s => ∏ q ∈ Finset.univ.erase j, h q (s q))

noncomputable def ccap {X : Type} {k : ℕ}
    (S : Finset (Fin k → X)) (j : Fin k)
    (h : Fin k → X → ℝ) (x : X) : ℝ :=
  min (cstar S j h x) (2 : ℝ)

noncomputable def cl1 {X : Type} [Fintype X] (φ : X → ℝ) : ℝ :=
  cavg (fun x => |φ x|)

noncomputable def cip {X : Type} [Fintype X] (φ ψ : X → ℝ) : ℝ :=
  cavg (fun x => φ x * ψ x)

def claim_1 : Prop :=
  ∀ (X : Type) [Fintype X] (k : ℕ) (hk : 0 < k)
    (S : Finset (Fin k → X)), chom S →
  ∀ (η : ℝ), 0 < η →
  ∀ (m : ℕ), (2 * (k : ℝ) ^ 3 / η) ≤ (m : ℝ) →
  ∀ (μ : Fin m → X → ℝ),
    (∀ (i : Fin m) (x : X), 0 ≤ μ i x) →
    (∀ (i : Fin m), cl1 (μ i) ≤ 2) →
    (∀ (v : {q : Fin k // q ≠ ⟨0, hk⟩} → Fin m),
      Function.Injective v →
      let h : Fin k → X → ℝ :=
        fun q y => if hq : q = ⟨0, hk⟩ then (0 : ℝ) else μ (v ⟨q, hq⟩) y;
      cl1 (fun x => cstar S ⟨0, hk⟩ h x - ccap S ⟨0, hk⟩ h x) ≤ η) →
    (∀ (j : Fin k), j ≠ ⟨0, hk⟩ →
      ∀ (v : {q : Fin k // j < q} → Fin m),
        Function.Injective v →
        let h : Fin k → X → ℝ :=
          fun q y =>
            if q < j then (1 : ℝ)
            else if hgt : j < q then μ (v ⟨q, hgt⟩) y
            else (0 : ℝ);
        ∀ x : X, cstar S j h x ≤ 2) →
    ∀ (F : Fin m → X → ℝ),
      (∀ (i : Fin m) (x : X), 0 ≤ F i x ∧ F i x ≤ μ i x) →
    ∀ (g : X → ℝ), (∀ x : X, 0 ≤ g x ∧ g x ≤ 1) →
      let fbar : X → ℝ := fun x => cavg (fun i : Fin m => F i x);
      let term1 : ℝ := cavg (fun (i : Fin k → Fin m) =>
        cip (F (i ⟨0, hk⟩)) (ccap S ⟨0, hk⟩ (fun q y => F (i q) y)));
      let term2 : ℝ := cip g (cstar S ⟨0, hk⟩ (fun q y => g y));
      let term3 : ℝ := ∑ j : Fin k,
        cip (fun x => fbar x - g x)
          (fun x => cavg (fun (v : {q : Fin k // j < q} → Fin m) =>
            ccap S j (fun q y =>
              if q < j then g y
              else if hgt : j < q then F (v ⟨q, hgt⟩) y
              else (0 : ℝ)) x));
      |term1 - term2 - term3| ≤ 2 * η

end Audit.A3450s6
