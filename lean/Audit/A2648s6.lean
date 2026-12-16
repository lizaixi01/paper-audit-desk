import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2648s6

open scoped BigOperators
open Polynomial Classical

noncomputable def polyMaxPrimeDeg {F : Type} [Field F] (d : F[X]) : ℕ :=
  sSup {k : ℕ | ∃ p : F[X], Irreducible p ∧ p ∣ d ∧ p.natDegree = k}

noncomputable def polyMult {F : Type} [Field F] {n : ℕ} (d : Fin n → F[X]) : ℕ :=
  Finset.univ.sup (fun k : Fin n => (Finset.univ.filter (fun i : Fin n => d i = d k)).card)

noncomputable def polyAllResidues (F : Type) [Field F] [Fintype F] (Q : F[X]) :
    Finset (F[X] ⧸ Ideal.span {Q}) :=
  Finset.univ.image (fun v : Fin Q.natDegree → F =>
    Ideal.Quotient.mk (Ideal.span {Q})
      (∑ k : Fin Q.natDegree, C (v k) * X ^ (k : ℕ)))

noncomputable def polyPrefixProd {F : Type} [Field F] {J : ℕ}
    (p : Fin J → F[X]) (ν : Fin J → ℕ) (k : ℕ) : F[X] :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin J => (i : ℕ) < k), p i ^ ν i

noncomputable def polyFibre (F : Type) [Field F] [Fintype F] (Q Qj : F[X])
    (f : F[X] ⧸ Ideal.span {Q}) : Finset (F[X] ⧸ Ideal.span {Q}) :=
  (polyAllResidues F Q).filter (fun g =>
    ∃ f0 g0 : F[X],
      Ideal.Quotient.mk (Ideal.span {Q}) f0 = f ∧
      Ideal.Quotient.mk (Ideal.span {Q}) g0 = g ∧
      Qj ∣ (g0 - f0))

noncomputable def polyBadSet (F : Type) [Field F] [Fintype F] {n : ℕ}
    (Q : F[X]) (a d : Fin n → F[X]) (Qj Qprev : F[X]) :
    Finset (F[X] ⧸ Ideal.span {Q}) :=
  (polyAllResidues F Q).filter (fun r =>
    ∃ i : Fin n, d i ∣ Qj ∧ ¬ (d i ∣ Qprev) ∧
      ∃ f : F[X], Ideal.Quotient.mk (Ideal.span {Q}) f = r ∧ d i ∣ (f - a i))

noncomputable def polyAlpha (F : Type) [Field F] [Fintype F] {n J : ℕ}
    (Q : F[X]) (a d : Fin n → F[X]) (p : Fin J → F[X]) (ν : Fin J → ℕ)
    (j : Fin J) (f : F[X] ⧸ Ideal.span {Q}) : ℝ :=
  let Fprev := polyFibre F Q (polyPrefixProd p ν j.1) f
  let Bj := polyBadSet F Q a d (polyPrefixProd p ν (j.1 + 1)) (polyPrefixProd p ν j.1)
  ((Fprev ∩ Bj).card : ℝ) / (Fprev.card : ℝ)

noncomputable def polyProb (F : Type) [Field F] [Fintype F] {n J : ℕ}
    (Q : F[X]) (a d : Fin n → F[X]) (p : Fin J → F[X]) (ν : Fin J → ℕ)
    (δ : Fin J → ℝ) : ℕ → (F[X] ⧸ Ideal.span {Q}) → ℝ
  | 0, _ => ((Fintype.card F : ℝ) ^ Q.natDegree)⁻¹
  | k + 1, f =>
    if hk : k < J then
      let j : Fin J := ⟨k, hk⟩
      let pPrev := polyProb F Q a d p ν δ k f
      let α := polyAlpha F Q a d p ν j f
      let Bj := polyBadSet F Q a d (polyPrefixProd p ν (k + 1)) (polyPrefixProd p ν k)
      if α < δ j then
        if f ∈ Bj then 0 else pPrev / (1 - α)
      else
        pPrev * (α - (if f ∈ Bj then (1 : ℝ) else 0) * δ j) / (α * (1 - δ j))
    else 0

noncomputable def polyMoment1 (F : Type) [Field F] [Fintype F] {n J : ℕ}
    (Q : F[X]) (a d : Fin n → F[X]) (p : Fin J → F[X]) (ν : Fin J → ℕ)
    (δ : Fin J → ℝ) (j : Fin J) : ℝ :=
  ∑ f ∈ polyAllResidues F Q,
    polyAlpha F Q a d p ν j f * polyProb F Q a d p ν δ j.1 f

noncomputable def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F]
    (n : ℕ) (hn : 0 < n) (a d : Fin n → F[X]),
    (∀ i, (d i).Monic) →
    1 < (Fintype.card F : ℝ) ^ (d ⟨0, hn⟩).natDegree →
    (∀ i k : Fin n, i ≤ k → (Fintype.card F : ℝ) ^ (d i).natDegree ≤ (Fintype.card F : ℝ) ^ (d k).natDegree) →
    ∀ (s : ℕ), s = polyMult d →
    ∀ (Q : F[X]), Q = Finset.univ.lcm d →
    ∀ (J : ℕ), 0 < J →
    ∀ (p : Fin J → F[X]) (ν : Fin J → ℕ),
    (∀ i, Irreducible (p i)) →
    (∀ i, (p i).Monic) →
    Function.Injective p →
    (∀ i k : Fin J, i ≤ k → (Fintype.card F : ℝ) ^ (p i).natDegree ≤ (Fintype.card F : ℝ) ^ (p k).natDegree) →
    (∀ i, 0 < ν i) →
    Q = ∏ i : Fin J, p i ^ ν i →
    ∀ (δ : Fin J → ℝ), (∀ i, 0 ≤ δ i ∧ δ i ≤ 1 / 2) →
    ∀ (j : Fin J), (∀ i : Fin J, i < j → δ i = 0) →
    polyMoment1 F Q a d p ν δ j ≤
      (s : ℝ) * ∑' (d' : {f : F[X] // f.Monic ∧ (d ⟨0, hn⟩).natDegree ≤ f.natDegree ∧ polyMaxPrimeDeg f = (p j).natDegree}),
        (Fintype.card F : ℝ) ^ (-(d'.1.natDegree : ℤ))

end Audit.A2648s6
