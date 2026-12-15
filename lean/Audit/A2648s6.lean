import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s6

open Classical Polynomial

noncomputable def multCount {F : Type*} [Field F] (n : ℕ) (d : ℕ → Polynomial F) : ℕ :=
  (Finset.image d (Finset.Icc 1 n)).sup (fun t => ((Finset.Icc 1 n).filter (fun i => d i = t)).card)

noncomputable def Qpart {F : Type*} [Field F] (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (j : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.Icc 1 j, p i ^ ν i

def partialPlusPred {F : Type*} [Field F] (dpoly : Polynomial F) (k : ℕ) : Prop :=
  dpoly ≠ 0 ∧ (∃ p : Polynomial F, Irreducible p ∧ p ∣ dpoly ∧ p.natDegree = k) ∧
    (∀ p : Polynomial F, Irreducible p → p ∣ dpoly → p.natDegree ≤ k)

def Bpred {F : Type*} [Field F] (n : ℕ) (a d : ℕ → Polynomial F) (Qpoly : Polynomial F)
    (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (j : ℕ)
    (y : Polynomial F ⧸ Ideal.span {Qpoly}) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ d i ∣ Qpart p ν j ∧ ¬ d i ∣ Qpart p ν (j - 1) ∧
    ∃ f : Polynomial F, Ideal.Quotient.mk (Ideal.span {Qpoly}) f = y ∧ d i ∣ f - a i

def FibrePred {F : Type*} [Field F] (Qpoly : Polynomial F) (Qj : Polynomial F)
    (t f : Polynomial F ⧸ Ideal.span {Qpoly}) : Prop :=
  ∃ x y : Polynomial F, Ideal.Quotient.mk (Ideal.span {Qpoly}) x = t ∧
    Ideal.Quotient.mk (Ideal.span {Qpoly}) y = f ∧ Qj ∣ x - y

noncomputable def alphaFun {F : Type*} [Field F] (n : ℕ) (a d : ℕ → Polynomial F) (Qpoly : Polynomial F)
    (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (j : ℕ)
    (f : Polynomial F ⧸ Ideal.span {Qpoly}) : ℝ :=
  (Nat.card {t : Polynomial F ⧸ Ideal.span {Qpoly} //
      FibrePred Qpoly (Qpart p ν (j - 1)) t f ∧ Bpred n a d Qpoly p ν j t} : ℝ) /
    (Nat.card {t : Polynomial F ⧸ Ideal.span {Qpoly} //
      FibrePred Qpoly (Qpart p ν (j - 1)) t f} : ℝ)

noncomputable def probSeq {F : Type*} [Field F] (n : ℕ) (a d : ℕ → Polynomial F) (Qpoly : Polynomial F)
    (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (δ : ℕ → ℝ) : ℕ →
    (Polynomial F ⧸ Ideal.span {Qpoly}) → ℝ
  | 0 => fun _ => (Nat.card (Polynomial F ⧸ Ideal.span {Qpoly}) : ℝ)⁻¹
  | k + 1 => fun f => probSeq n a d Qpoly p ν δ k f *
      (if alphaFun n a d Qpoly p ν (k + 1) f < δ (k + 1) then
        (1 - (if Bpred n a d Qpoly p ν (k + 1) f then (1 : ℝ) else 0)) /
          (1 - alphaFun n a d Qpoly p ν (k + 1) f)
      else
        (alphaFun n a d Qpoly p ν (k + 1) f -
          (if Bpred n a d Qpoly p ν (k + 1) f then (1 : ℝ) else 0) * δ (k + 1)) /
          (alphaFun n a d Qpoly p ν (k + 1) f * (1 - δ (k + 1))))

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (n : ℕ) (a d : ℕ → Polynomial F)
    (J : ℕ) (p : ℕ → Polynomial F) (ν : ℕ → ℕ) (δ : ℕ → ℝ) (s j : ℕ),
    let Qpoly : Polynomial F := (Finset.Icc 1 n).lcm d;
    0 < n →
    (∀ i : ℕ, 1 ≤ i → i ≤ n → (d i).Monic) →
    (∀ i k : ℕ, 1 ≤ i → i ≤ k → k ≤ n → (d i).natDegree ≤ (d k).natDegree) →
    (1 : ℝ) < (Fintype.card F : ℝ) ^ (d 1).natDegree →
    Qpoly = ∏ i ∈ Finset.Icc 1 J, p i ^ ν i →
    (∀ i : ℕ, 1 ≤ i → i ≤ J → (p i).Monic ∧ Irreducible (p i) ∧ 0 < ν i) →
    (∀ i k : ℕ, 1 ≤ i → i ≤ k → k ≤ J → (p i).natDegree ≤ (p k).natDegree) →
    s = multCount n d →
    (∀ i : ℕ, 1 ≤ i → i ≤ J → 0 ≤ δ i ∧ δ i ≤ 1 / 2) →
    1 ≤ j →
    j ≤ J →
    (∀ i : ℕ, 1 ≤ i → i ≤ j - 1 → δ i = 0) →
    (∑' f : Polynomial F ⧸ Ideal.span {Qpoly},
        alphaFun n a d Qpoly p ν j f * probSeq n a d Qpoly p ν δ (j - 1) f) ≤
      (s : ℝ) * ∑' f : {f : Polynomial F // f ≠ 0 ∧ (d 1).natDegree ≤ f.natDegree ∧
          partialPlusPred f (p j).natDegree},
        ((Fintype.card F : ℝ) ^ f.1.natDegree)⁻¹

end Audit.A2648s6
