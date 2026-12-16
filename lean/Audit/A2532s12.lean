import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2532s12

noncomputable def stirling1 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, n + 1 => 0
  | n + 1, l => n * stirling1 n l + if l = 0 then 0 else stirling1 n (l - 1)

noncomputable def Ddeg (lam : ℝ) (n : Nat) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ m ∈ Finset.Icc 1 (n + 1),
    lam ^ (m - 1) * (stirling1 (n + 1) m : ℝ)

noncomputable def vectors (r m : Nat) : Finset (Fin r → Nat) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range (m + 1)).filter
    (fun l => ∑ i, l i = m)

noncomputable def multinomReal (r n : Nat) (l : Fin r → Nat) : ℝ :=
  (Nat.factorial n : ℝ) / ∏ i, (Nat.factorial (l i) : ℝ)

noncomputable def DdegOrd (r : Nat) (lam : ℝ) (n : Nat) : ℝ :=
  ∑ l ∈ vectors r n,
    multinomReal r n l * ∏ i, Ddeg lam (l i)

noncomputable def denomMis (r : Nat) (l : Fin r → Nat) : ℝ :=
  ∏ i, if i.val + 1 = r then (2 : ℝ) else (l i : ℝ) + 1

def claim_1 : Prop :=
  ∀ (n r m : Nat) (lam : ℝ),
    DdegOrd r lam n =
      (∑ l ∈ vectors r m,
        multinomReal r n l * ∏ i, Ddeg lam (l i)) ∧
      (∑ l ∈ vectors r m,
        multinomReal r n l * ∏ i, Ddeg lam (l i)) =
        ∑ q ∈ Finset.range (n + 1), lam ^ q *
          ∑ l ∈ vectors r q,
            multinomReal r q l * (stirling1 (n + r) (q + r) : ℝ) /
              denomMis r l *
                ((Nat.choose (q + r) r : ℝ) /
                  (Nat.choose (n + r) r : ℝ))

end Audit.A2532s12
