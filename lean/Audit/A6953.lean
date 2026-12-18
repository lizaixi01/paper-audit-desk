import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6953

open BigOperators Finset Classical

/-- Radical of the polar bilinear form of a quadratic form. -/
noncomputable def p06QuadRadical {p : Nat} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) : Submodule (ZMod p) V :=
  LinearMap.ker (QuadraticMap.polarBilin Q)

/-- Rank of a quadratic form, as the codimension of its radical. -/
noncomputable def p06QuadRank {p : Nat} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] (Q : QuadraticForm (ZMod p) V) : Nat :=
  Module.finrank (ZMod p) V - Module.finrank (ZMod p) (p06QuadRadical Q)

lemma p06QuadRank_le {p : Nat} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (Q : QuadraticForm (ZMod p) V) : p06QuadRank Q ≤ Module.finrank (ZMod p) V :=
  Nat.sub_le _ _

/-- The function nu of the paper: nu(0) = p - 1 and nu(zeta) = -1 for nonzero zeta. -/
def p06Nu (p : Nat) (zeta : ZMod p) : Int :=
  if zeta = 0 then (p : Int) - 1 else -1

/-- The form B_j(x) = x_1 x_2 + ... + x_{2j-1} x_{2j}. -/
noncomputable def p06B (p m : Nat) [Fact p.Prime] (j : Nat) (hj : 2 * j ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => ∑ i : Fin j, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩)
    (fun a x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun x x' y => by
      simp only [QuadraticMap.polar, Pi.add_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun a x y => by
      simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)

/-- The one-variable square form mu * x_k^2. -/
noncomputable def p06SingleSq (p m : Nat) [Fact p.Prime] (k : Fin m) (mu : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => mu * (x k) ^ 2)
    (fun a x => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x x' y => by simp only [QuadraticMap.polar, Pi.add_apply]; ring)
    (fun a x y => by simp only [QuadraticMap.polar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

noncomputable def p06TypeI (p m r : Nat) [Fact p.Prime] (hr : Even r) (hrm : r ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  p06B p m (r / 2) (by obtain ⟨k, rfl⟩ := hr; omega)

noncomputable def p06TypeII (p m r : Nat) [Fact p.Prime] (hr : Odd r) (hrm : r ≤ m) (mu : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  p06B p m ((r - 1) / 2) (by obtain ⟨k, rfl⟩ := hr; omega) +
    p06SingleSq p m ⟨m - 1, by obtain ⟨k, rfl⟩ := hr; omega⟩ mu

noncomputable def p06TypeIII (p m r : Nat) [Fact p.Prime] (hr : Even r) (hr2 : 2 ≤ r)
    (hrm : r ≤ m) (varsigma : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  p06B p m ((r - 2) / 2) (by obtain ⟨k, rfl⟩ := hr; omega) +
    p06SingleSq p m ⟨r - 2, by omega⟩ 1 +
    p06SingleSq p m ⟨r - 1, by omega⟩ (-varsigma)

/-- A primitive p-th root of unity in the complex numbers. -/
noncomputable def p06Omega (p : Nat) : Complex :=
  Complex.exp (2 * Real.pi * Complex.I / (p : Complex))

/-- The Walsh transform of f at lambda. -/
noncomputable def p06Walsh {p : Nat} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (f : F → ZMod p) (lam : F) : Complex :=
  ∑ x : F, p06Omega p ^ (f x - Algebra.trace (ZMod p) F (lam * x)).val

/-- f is a Bent function in the sense that all Walsh coefficients have norm p^(m/2). -/
def p06IsBent (p m : Nat) [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (f : F → ZMod p) : Prop :=
  ∀ lam : F, ‖p06Walsh f lam‖ = (p : Real) ^ ((m : Real) / 2)

/-- Parameter conditions for the Helleseth-Gong function. -/
def p06IsHGParams (p m l s : Nat) [Fact p.Prime] (b : ZMod m → ZMod p) : Prop :=
  m = 2 * l + 1 ∧ 1 ≤ s ∧ s ≤ 2 * l ∧ Nat.gcd s (2 * l + 1) = 1 ∧
  b 0 = 1 ∧
  (∀ i : Nat, 1 ≤ i → i ≤ l → b (((i * s : Nat) : ZMod m)) = (-1 : ZMod p) ^ i) ∧
  (∀ i : Nat, 1 ≤ i → i ≤ l → b (i : ZMod m) = b (((2 * l + 1 - i : Nat) : ZMod m)))

/-- The Helleseth-Gong function. -/
noncomputable def p06HG {p m l : Nat} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (b : ZMod m → ZMod p) (x : F) : ZMod p :=
  Algebra.trace (ZMod p) F
    (algebraMap (ZMod p) F (((p + 1) / 2 : Nat) : ZMod p) * x +
      ∑ i ∈ Finset.Icc 1 l,
        algebraMap (ZMod p) F (b (((2 * i : Nat) : ZMod m))) * x ^ ((p ^ (2 * i) + 1) / 2))

/-- Lemma 1 of the paper. -/
def claim_1 : Prop :=
  ∀ (p m : Nat) [Fact p.Prime], Odd p → 0 < m →
  ∀ (varsigma : ZMod p), ¬ IsSquare varsigma →
  ∀ (Q : QuadraticForm (ZMod p) (Fin m → ZMod p)),
  let r := p06QuadRank Q
  have hrm : r ≤ m := by
    simpa [r, Module.finrank_fin_fun] using p06QuadRank_le Q
  (∃ (hr : Even r), Q.Equivalent (p06TypeI p m r hr hrm) ∧
    ∀ zeta : ZMod p, ((Finset.univ.filter (fun x => Q x = zeta)).card : Int) =
      (p : Int) ^ (m - 1) + p06Nu p zeta * (p : Int) ^ (m - r / 2 - 1)) ∨
  (∃ (hr : Odd r) (mu : ZMod p), (mu = 1 ∨ mu = varsigma) ∧
    Q.Equivalent (p06TypeII p m r hr hrm mu) ∧
    ∀ zeta : ZMod p, ((Finset.univ.filter (fun x => Q x = zeta)).card : Int) =
      (p : Int) ^ (m - 1) + quadraticChar (ZMod p) (mu * zeta) * (p : Int) ^ (m - (r + 1) / 2)) ∨
  (∃ (hr : Even r) (hr2 : 2 ≤ r),
    Q.Equivalent (p06TypeIII p m r hr hr2 hrm varsigma) ∧
    ∀ zeta : ZMod p, ((Finset.univ.filter (fun x => Q x = zeta)).card : Int) =
      (p : Int) ^ (m - 1) - p06Nu p zeta * (p : Int) ^ (m - r / 2 - 1))

/-- Lemma 2 of the paper. -/
def claim_2 : Prop :=
  ∀ (p m : Nat) [Fact p.Prime], Odd p → 0 < m →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∀ (Q : QuadraticForm (ZMod p) F),
  p06QuadRank Q = m →
  ∀ lam : F, ‖p06Walsh Q lam‖ = (p : Real) ^ ((m : Real) / 2)

/-- Lemma 5 of the paper. -/
def claim_5 : Prop :=
  ∀ (p m l s : Nat) [Fact p.Prime], Odd p → 0 < m →
  ∀ (b : ZMod m → ZMod p), p06IsHGParams p m l s b →
  ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],
  Fintype.card F = p ^ m →
  ∃ Q : QuadraticForm (ZMod p) F, (∀ x : F, Q x = p06HG (l := l) b (x ^ 2)) ∧ p06IsBent p m Q

end Audit.A6953
