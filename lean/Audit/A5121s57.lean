import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s57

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

def IsCanonical {F : Type} [Field F] [DecidableEq F] {n k : ℕ}
    (c : Fin n → Fin k → F) (r d : ℕ) (hk : k ≤ n) : Prop :=
  ∃ (C' C'' : Finset (Fin n)),
    let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
    Disjoint I C' ∧ Disjoint I C'' ∧ Disjoint C' C'' ∧ I ∪ C' ∪ C'' = Finset.univ ∧
    (∀ j : Fin k, c (Fin.castLE hk j) = Pi.single j 1) ∧
    C'.card = k / r ∧
    (∀ i ∈ C', hammingWeight (c i) = r) ∧
    (∀ i₁ ∈ C', ∀ i₂ ∈ C', i₁ ≠ i₂ → Disjoint (vecSupp (c i₁)) (vecSupp (c i₂))) ∧
    C'.biUnion (fun i => vecSupp (c i)) = Finset.univ ∧
    C''.card = d - 2 ∧
    (∀ i ∈ C'', hammingWeight (c i) = k)

/-- Introduction, printed necessity r < d + 3 immediately after d < r + 3 (p. 2) of
arXiv:1106.3625v1: for optimal parameters r | k, r < k, 2 < d,
n = k + k/r + d - 2, if every systematic [n, k, d]_q code with information locality r
is canonical, then r < d + 3. -/
def claim_1 : Prop :=
  ∀ (n k r d : ℕ) (hk : k ≤ n),
    0 < r → r < k → r ∣ k → 2 < d →
    n + 2 = k + k / r + d →
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (c : Fin n → Fin k → F),
      (∀ j : Fin k, c (Fin.castLE hk j) = Pi.single j 1) →
      (∀ x : Fin k → F, x ≠ 0 → d ≤ codeWeight c x) →
      (∃ x : Fin k → F, x ≠ 0 ∧ codeWeight c x = d) →
      (∀ j : Fin k, HasLocalityAtMost c (Fin.castLE hk j) r) →
      IsCanonical c r d hk) →
    r < d + 3

end Audit.A5121s57
