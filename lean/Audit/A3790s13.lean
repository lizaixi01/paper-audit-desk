import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3790s13

noncomputable def claimB (n m : ℕ) (hd : Fin m → Fin n × Fin n) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun e v => if v = (hd e).2 then 1 else if v = (hd e).1 then (-1 : ℝ) else 0

noncomputable def claimW (m : ℕ) (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal w

noncomputable def claimPinv {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  letI : Decidable (∃ M : Matrix (Fin n) (Fin n) ℝ,
      L * M * L = L ∧ M * L * M = M ∧ (L * M).IsSymm ∧ (M * L).IsSymm) :=
    Classical.propDecidable _
  if h : ∃ M : Matrix (Fin n) (Fin n) ℝ,
      L * M * L = L ∧ M * L * M = M ∧ (L * M).IsSymm ∧ (M * L).IsSymm then
    Classical.choose h
  else 0

noncomputable def claimL (n m : ℕ) (hd : Fin m → Fin n × Fin n) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (claimB n m hd).transpose * claimW m w * claimB n m hd

noncomputable def claimChi (n : ℕ) (u : Fin n) : Fin n → ℝ :=
  fun v => if v = u then 1 else 0

noncomputable def claimQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j

noncomputable def claimR (n m : ℕ) (hd : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (u v : Fin n) : ℝ :=
  claimQuad (claimPinv (claimL n m hd w)) (claimChi n u - claimChi n v)

noncomputable def claimRe (n m : ℕ) (hd : Fin m → Fin n × Fin n) (w : Fin m → ℝ) (e : Fin m) : ℝ :=
  claimR n m hd w (hd e).1 (hd e).2

def claimDeg (n m : ℕ) (hd : Fin m → Fin n × Fin n) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun e : Fin m => (hd e).1 = v ∨ (hd e).2 = v)).card

noncomputable def claimZnorm (n m k : ℕ) (hd : Fin m → Fin n × Fin n)
    (Z : Matrix (Fin k) (Fin n) ℝ) (e : Fin m) : ℝ :=
  ∑ i : Fin k, (Z i (hd e).2 - Z i (hd e).1) ^ 2

noncomputable def claimPprime (n m k : ℕ) (hd : Fin m → Fin n × Fin n)
    (w : Fin m → ℝ) (Z : Matrix (Fin k) (Fin n) ℝ) (e : Fin m) : ℝ :=
  (1 / 2 : ℝ) *
    (claimZnorm n m k hd Z e * w e /
        (∑ f : Fin m, claimZnorm n m k hd Z f * w f)
      + 1 / ((n : ℝ) *
        min ((claimDeg n m hd (hd e).1 : ℕ) : ℝ) ((claimDeg n m hd (hd e).2 : ℕ) : ℝ)))

noncomputable def claimTildeW (n m k q : ℕ) (hd : Fin m → Fin n × Fin n)
    (w : Fin m → ℝ) (Z : Matrix (Fin k) (Fin n) ℝ) (s : Fin q → Fin m) :
    Fin m → ℝ :=
  fun e => w e *
    (((Finset.univ.filter (fun i : Fin q => s i = e)).card : ℝ) /
      ((q : ℝ) * claimPprime n m k hd w Z e))

noncomputable def claimTildeL (n m k q : ℕ) (hd : Fin m → Fin n × Fin n)
    (w : Fin m → ℝ) (Z : Matrix (Fin k) (Fin n) ℝ) (s : Fin q → Fin m) :
    Matrix (Fin n) (Fin n) ℝ :=
  (claimB n m hd).transpose * claimW m (claimTildeW n m k q hd w Z s) * claimB n m hd

noncomputable def claimProb (m q : ℕ) (p : Fin m → ℝ)
    (P : (Fin q → Fin m) → Prop) : ℝ :=
  ∑ s : Fin q → Fin m,
    @ite ℝ (P s) (Classical.propDecidable (P s)) (∏ i : Fin q, p (s i)) 0

def claimConnected (n m : ℕ) (hd : Fin m → Fin n × Fin n) : Prop :=
  ∀ a b : Fin n, ∃ (l : ℕ) (f : ℕ → Fin n), f 0 = a ∧ f l = b ∧
    ∀ i : ℕ, i < l → ∃ e : Fin m,
      ((hd e).1 = f i ∧ (hd e).2 = f (i + 1)) ∨
      ((hd e).2 = f i ∧ (hd e).1 = f (i + 1))

def claim_1 : Prop :=
  ∀ (n m k q : ℕ) (hd : Fin m → Fin n × Fin n) (w : Fin m → ℝ)
    (Z : Matrix (Fin k) (Fin n) ℝ) (ε : ℝ),
    0 < n → 0 < m →
    (∀ e : Fin m, 0 < w e) →
    (∀ e : Fin m, (hd e).1 ≠ (hd e).2) →
    Function.Injective (fun e : Fin m =>
      (min (hd e).1 (hd e).2, max (hd e).1 (hd e).2)) →
    claimConnected n m hd →
    0 < ε → ε ≤ 1 →
    (∀ u v : Fin n,
      (1 - ε) * claimR n m hd w u v ≤ ∑ i : Fin k, (Z i u - Z i v) ^ 2 ∧
      ∑ i : Fin k, (Z i u - Z i v) ^ 2 ≤ (1 + ε) * claimR n m hd w u v) →
    (8 : ℝ) * (n : ℝ) * Real.log (n : ℝ) / ε ^ 2 < (q : ℝ) →
    ((2 : ℝ) ≥ 1 ∧
      (∀ e : Fin m, claimZnorm n m k hd Z e ≥ claimRe n m hd w e / 2) ∧
      (∑ e : Fin m, w e * claimZnorm n m k hd Z e) ≤
        2 * (∑ e : Fin m, w e * claimRe n m hd w e)) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (∀ e : Fin m, claimPprime n m k hd w Z e ≥
        (1 / 2 : ℝ) / ((n : ℝ) *
          min ((claimDeg n m hd (hd e).1 : ℕ) : ℝ)
            ((claimDeg n m hd (hd e).2 : ℕ) : ℝ)))) ∧
    claimProb m q (claimPprime n m k hd w Z)
      (fun s : Fin q → Fin m =>
        (∀ x : Fin n → ℝ,
          (1 - ε * 2) * claimQuad (claimTildeL n m k q hd w Z s) x ≤
            claimQuad (claimL n m hd w) x ∧
          claimQuad (claimL n m hd w) x ≤
            (1 + ε * 2) * claimQuad (claimTildeL n m k q hd w Z s) x) ∧
        (∀ v : Fin n,
          (∑ e : Fin m, if (hd e).1 = v ∨ (hd e).2 = v then
              claimTildeW n m k q hd w Z s e / w e else 0) ≤
            2 * (claimDeg n m hd v : ℝ))) ≥ 1 / 2

end Audit.A3790s13
