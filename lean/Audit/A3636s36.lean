import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3636s36

noncomputable def spec (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Multiset ℝ :=
  M.charpoly.roots

noncomputable def energyOf (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Multiset.sum (Multiset.map (fun x => |x|) (spec n M))

noncomputable def lapEnergyOf (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) : ℝ :=
  Multiset.sum (Multiset.map (fun x => |x - d|) (spec n M))

noncomputable def signedAdj (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else s i j * A i j

noncomputable def degreeMat (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, A i j)

noncomputable def lapOf (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  degreeMat n (fun i j => |M i j|) - M

def claim_1 : Prop :=
  ∀ (n m k cG cbG : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (eig : Fin n → ℝ)
    (H : Matrix (Fin n) (Fin m) ℝ),
    0 < k →
    (∀ i j, A i j = A j i) →
    (∀ i j, A i j = 0 ∨ A i j = 1) →
    (∀ i, A i i = 0) →
    (∀ i, ∑ j, A i j = (k : ℝ)) →
    (2 : ℝ) * (m : ℝ) = ∑ i, ∑ j, A i j →
    (cG : ℝ) = (n : ℝ) - ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - A).rank →
    (cbG : ℝ) = (n : ℝ) - ((k : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) + A).rank →
    (∀ e : Fin m, ∃ i j : Fin n, i ≠ j ∧ A i j = 1 ∧
      ((H i e = 1 ∧ H j e = 1) ∨ (H i e = -1 ∧ H j e = -1)) ∧
      ∀ l : Fin n, l ≠ i → l ≠ j → H l e = 0) →
    (∀ e e' : Fin m, (∀ i : Fin n, H i e = 0 ↔ H i e' = 0) → e = e') →
    spec n A = (List.ofFn eig : Multiset ℝ) →
    (∀ i : Fin n, i.val < cbG → eig i = -(k : ℝ)) →
    (∀ i : Fin n, cbG ≤ i.val ∧ i.val < n - cG → -(k : ℝ) < eig i ∧ eig i < (k : ℝ)) →
    (∀ i : Fin n, n - cG ≤ i.val → eig i = (k : ℝ)) →
    let AN : Matrix (Fin m) (Fin m) ℝ :=
      2 • (1 : Matrix (Fin m) (Fin m) ℝ) - H.transpose * H
    let AP : Matrix (Fin m) (Fin m) ℝ := -AN
    let LN : Matrix (Fin m) (Fin m) ℝ := lapOf m AN
    let LP : Matrix (Fin m) (Fin m) ℝ := lapOf m AP
    let S : ℝ :=
      (∑ i : Fin n, if i.val < n - cbG then |eig i + (k : ℝ) - 2| else 0)
        + 2 * ((m : ℝ) - (n : ℝ) + (cbG : ℝ))
    (spec m AN).count (-(2 * (k : ℝ) - 2)) = cG ∧
    (∀ i : Fin n, cbG ≤ i.val ∧ i.val < n - cG →
      -(2 * (k : ℝ) - 2) < 2 - (k : ℝ) - eig i ∧ 2 - (k : ℝ) - eig i < 2) ∧
    (spec m AN).count 2 = m - n + cbG ∧
    (spec m LN).count (4 * (k : ℝ) - 4) = cG ∧
    (∀ i : Fin n, cG ≤ i.val ∧ i.val < n - cbG →
      (3 * (k : ℝ) - 4 + eig i < 4 * (k : ℝ) - 4) ∧
      (2 * (k : ℝ) - 4 < 3 * (k : ℝ) - 4 + eig i)) ∧
    (spec m LN).count (2 * (k : ℝ) - 4) = m - n + cbG ∧
    energyOf m AN = S ∧
    lapEnergyOf m LN (2 * (k : ℝ) - 2) = S ∧
    (spec m AP).count (2 * (k : ℝ) - 2) = cG ∧
    (∀ i : Fin n, cbG ≤ i.val ∧ i.val < n - cG →
      k - 2 + eig i < 2 * (k : ℝ) - 2 ∧ -2 < k - 2 + eig i) ∧
    (spec m AP).count (-2) = m - n + cbG ∧
    (spec m LP).count 0 = cG ∧
    (∀ i : Fin n, cG ≤ i.val ∧ i.val < n - cbG →
      0 < (k : ℝ) - eig i ∧ (k : ℝ) - eig i < 2 * (k : ℝ)) ∧
    (spec m LP).count (2 * (k : ℝ)) = m - n + cbG ∧
    energyOf m AP = S ∧
    lapEnergyOf m LP (2 * (k : ℝ) - 2) = S ∧
    lapEnergyOf m LN (2 * (k : ℝ) - 2) = S

end Audit.A3636s36
