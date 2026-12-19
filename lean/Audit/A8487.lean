import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8487

open Filter Topology MeasureTheory
open scoped Interval

-- Kernel of the generalized polylogarithm.
noncomputable def Hf (a y : ℝ) : ℝ :=
  if a = 0 then 1 / y else if 0 < a then 1 / (a - y) else 1 / (-a + y)

-- Generalized polylogarithm by iterated integral.
noncomputable def H : List ℝ → ℝ → ℝ
  | [], _ => 1
  | a :: rest, x =>
      if (a :: rest).all (fun m => m == 0) then
        Real.log x ^ (rest.length + 1) / (Nat.factorial (rest.length + 1) : ℝ)
      else
        ∫ y in (0 : ℝ)..x, Hf a y * H rest y

-- Smallest positive entry, as an extended nonnegative real.
noncomputable def q (m : List ℝ) : ENNReal :=
  m.foldr (fun (a : ℝ) (acc : ENNReal) => if 0 < a then min (ENNReal.ofReal a) acc else acc) ⊤

-- Tightened domain: clause 3 needs a 1 followed by at least one zero.
def HDefinedT (m : List ℝ) (x : ℝ) : Prop :=
  0 < x ∧ (ENNReal.ofReal x < q m ∨
    (ENNReal.ofReal x = q m ∧ (∀ a ms, m = a :: ms → ENNReal.ofReal a ≠ q m)) ∨
    (∃ p zs, m = p ++ 1 :: zs ∧ zs ≠ [] ∧ (∀ z ∈ zs, z = 0) ∧ ENNReal.ofReal x < q p))

-- Exceptional word (1,0,...,0) with at least one zero.
def is10s' (l : List ℝ) : Prop :=
  2 ≤ l.length ∧ l = 1 :: List.replicate (l.length - 1) 0

-- Lemma 3.6, fixed: scaling, nonempty word, tightened domain.
def claim_1 : Prop :=
  ∀ (m : List ℝ) (x k : ℝ), 1 ≤ m.length → m.getLast? ≠ some 0 → 0 < x → 0 < k →
    HDefinedT m (k * x) →
    H m (k * x) = H (m.map (fun a => a / k)) x

-- Lemma 3.7, fixed: reflection, nonempty word, tightened domain.
def claim_2 : Prop :=
  ∀ (m : List ℝ) (x : ℝ), 1 ≤ m.length → m.getLast? ≠ some 0 → x < 0 →
    HDefinedT m (-x) →
    H m (-x) = (-1 : ℝ) ^ (m.length - (m.filter (fun a => a = 0)).length) *
      H (m.map (fun a => -a)) x

-- Lemma 3.1, fixed: translation by 1, tightened domain, exceptional word needs a trailing zero.
def claim_3 : Prop :=
  ∀ (m : List ℝ) (x : ℝ), 1 ≤ m.length → (∀ a ∈ m, a ∉ Set.Ioo 0 1) → 0 < x →
    HDefinedT m (x + 1) →
    (¬ is10s' m →
      H m (x + 1) = (Finset.range m.length).sum (fun j => H ((m.take j).map (fun a => a - 1)) x * H (m.drop j) 1)
        + H (m.map (fun a => a - 1)) x) ∧
    (is10s' m →
      H m (x + 1) = H m 1 - H (0 :: List.replicate (m.length - 1) (-1)) x)

end Audit.A8487
