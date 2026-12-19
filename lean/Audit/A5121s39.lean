import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s39

def vecSupp {F : Type} [Zero F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : Finset (Fin k) :=
  Finset.univ.filter (fun j => v j ≠ 0)

def hammingWeight {F : Type} [Zero F] [DecidableEq F] {k : ℕ} (v : Fin k → F) : ℕ :=
  (vecSupp v).card

def encode {F : Type} [Field F] {n k : ℕ} (c : Fin n → Fin k → F) (x : Fin k → F) : Fin n → F :=
  fun i => ∑ j : Fin k, c i j * x j

def codeWeight {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → Fin k → F) (x : Fin k → F) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => encode c x i ≠ 0)).card

def HasLocalityAtMost {F : Type} [Field F] {n k : ℕ}
    (c : Fin n → Fin k → F) (i : Fin n) (r : ℕ) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    ∃ lam : Fin n → F, c i = ∑ j ∈ R, lam j • c j

def HasExactLocality {F : Type} [Field F] {n k : ℕ}
    (c : Fin n → Fin k → F) (i : Fin n) (ℓ : ℕ) : Prop :=
  HasLocalityAtMost c i ℓ ∧ ∀ m < ℓ, ¬ HasLocalityAtMost c i m

def IsCanonicalPartition {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → Fin k → F) (r d : ℕ) (hk : k ≤ n)
    (C' C'' : Finset (Fin n)) : Prop :=
  let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'' ∧ I ∪ C' ∪ C'' = Finset.univ ∧
  (∀ j : Fin k, c (Fin.castLE hk j) = Pi.single j 1) ∧
  C'.card = k / r ∧
  (∀ i ∈ C', hammingWeight (c i) = r) ∧
  (∀ i₁ ∈ C', ∀ i₂ ∈ C', i₁ ≠ i₂ → Disjoint (vecSupp (c i₁)) (vecSupp (c i₂))) ∧
  C'.biUnion (fun i => vecSupp (c i)) = Finset.univ ∧
  C''.card = d - 2 ∧
  (∀ i ∈ C'', hammingWeight (c i) = k)

/-- Equation (10) (p. 9) of arXiv:1106.3625v1 as printed, in the proof of Theorem 11:
for an arbitrary symbol c'' in C'' of a canonical optimal systematic [n, k, d]_q
(r, d)-code with d < r + 3, r < k, r | k, n = k + k/r + d - 2, letting l = Loc(c''),
there exists a subset L of size l (not containing c'') such that c'' = ∑_{i ∈ L} c_i
(with unit coefficients, omitting scalar coefficients λ_i). -/
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n k r d : ℕ),
    0 < r → 2 < d → d < r + 3 → r < k → r ∣ k →
    n + 2 = k + k / r + d →
    ∀ (hk : k ≤ n) (c : Fin n → Fin k → F),
      (∀ j : Fin k, c (Fin.castLE hk j) = Pi.single j 1) →
      (∀ x : Fin k → F, x ≠ 0 → d ≤ codeWeight c x) →
      (∃ x : Fin k → F, x ≠ 0 ∧ codeWeight c x = d) →
      (∀ j : Fin k, HasLocalityAtMost c (Fin.castLE hk j) r) →
      ∀ (C' C'' : Finset (Fin n)),
        IsCanonicalPartition c r d hk C' C'' →
        ∀ i0 ∈ C'', ∀ ℓ : ℕ, HasExactLocality c i0 ℓ →
          ∃ L : Finset (Fin n), i0 ∉ L ∧ L.card = ℓ ∧ c i0 = ∑ i ∈ L, c i

end Audit.A5121s39
