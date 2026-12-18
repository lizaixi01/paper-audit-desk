import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7309

-- integer-valued binomial coefficient with the paper's convention
def schubertChoose (n k : ℤ) : ℤ :=
  if k < 0 ∨ n < k then 0 else (Nat.choose n.toNat k.toNat : ℤ)

-- the polynomial F(a,b,c,t) of equation (1.1)
def F (a b : ℕ) (c : ℤ) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (a + b + 1), (-1 : ℤ) ^ j * schubertChoose (a + b) j *
    schubertChoose (((t : ℤ) + 1) * ((b : ℤ) - j) + a + c - 1) ((a + b : ℤ) - 1)

-- Ehrhart polynomial of the uniform matroid U(k,n)
def iU (k n t : ℕ) : ℤ := F (n - k) k 0 t

-- Ehrhart polynomial of the Schubert matroid with r(S) = (a,b,c,d)
def iS (a b c d t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (t * min a d + 1), F a b j t * F c d (-(j : ℤ)) t

-- nonnegative lattice path: every initial sum is nonnegative
def listCumulNonneg (l : List ℤ) : Prop :=
  ∀ j : ℕ, 0 ≤ (l.take j).sum

-- the set F_n^{a,b} of equation (5.2)
def IsSchubertPathF (n a b t : ℕ) (l : List ℤ) : Prop :=
  l.length = n ∧ l.sum = 0 ∧
    ∀ x ∈ l, -((b : ℤ) * (t : ℤ)) ≤ x ∧ x ≤ (a : ℤ) * (t : ℤ)

-- the set C_n^{a,b} of equation (5.1)
def IsSchubertPathC (n a b t : ℕ) (l : List ℤ) : Prop :=
  l.length = n ∧ l.sum = 0 ∧ listCumulNonneg l ∧
    ∀ (i : ℕ) (x : ℤ), l[i]? = some x →
      -((t : ℤ) * ((min b (i * a) : ℕ) : ℤ)) ≤ x ∧
        x ≤ (t : ℤ) * ((min a ((n - (i + 1)) * b) : ℕ) : ℤ)

-- ground set is Fin n, representing the set of labels 1..n
-- a basis of the Schubert matroid SM_n(S): same size and dominated by S
def IsSchubertBase {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  T.card = S.card ∧ ∀ j : Fin n, (S.filter (· ≤ j)).card ≤ (T.filter (· ≤ j)).card

noncomputable def SchubertBases {n : ℕ} (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  by classical exact Finset.univ.filter (fun T => IsSchubertBase S T)

def IsSchubertIndep {n : ℕ} (S I : Finset (Fin n)) : Prop :=
  ∃ B ∈ SchubertBases S, I ⊆ B

noncomputable def schubertRank {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  by classical exact (SchubertBases S).sup (fun B => (B ∩ T).card)

def IsSchubertCircuit {n : ℕ} (S C : Finset (Fin n)) : Prop :=
  ¬ IsSchubertIndep S C ∧ ∀ e ∈ C, IsSchubertIndep S (C.erase e)

def IsSchubertFlat {n : ℕ} (S X : Finset (Fin n)) : Prop :=
  ∀ e : Fin n, e ∉ X → schubertRank S X < schubertRank S (insert e X)

def IsSchubertHyperplane {n : ℕ} (S H : Finset (Fin n)) : Prop :=
  IsSchubertFlat S H ∧ schubertRank S H + 1 = schubertRank S Finset.univ

-- sparse paving, through the circuit-hyperplane criterion quoted in Section 2
def IsSparsePaving {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T.card = schubertRank S Finset.univ →
    T ∈ SchubertBases S ∨ (IsSchubertCircuit S T ∧ IsSchubertHyperplane S T)

def IsUniformSchubert {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T.card = S.card → T ∈ SchubertBases S

-- m! times the coefficient of t^m of the polynomial p
def ehrhartDiff (p : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - i) * (Nat.choose m i : ℤ) * p i

-- Theorem 4.2
def claim_1 : Prop :=
  ∀ a b c d t : ℕ,
    iS a b c d t + iS b a d c t =
      iU (b + d) (a + b + c + d) t + iU b (a + b) t * iU d (c + d) t

-- Corollary 4.3
def claim_2 : Prop :=
  ∀ a b t : ℕ, 1 ≤ b →
    iS 1 1 a b t + iS 1 1 (b - 1) (a + 1) t = ((t : ℤ) + 2) * iU b (a + b + 1) t

-- Lemma 5.1
def claim_3 : Prop :=
  ∀ (n a b t : ℕ) (l : List ℤ), IsSchubertPathF n a b t l →
    ∃ j : ℕ, listCumulNonneg (l.rotate j)

-- Lemma 5.2
def claim_4 : Prop :=
  ∀ (n a b t : ℕ) (l : List ℤ),
    IsSchubertPathF n a b t l ↔
      ∃ c : List ℤ, IsSchubertPathC n a b t c ∧ ∃ j : ℕ, l = c.rotate j

-- Proposition 6.1
def claim_5 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k < n → ∀ S : Finset (Fin n), S.card = n - k →
    (IsSparsePaving S ↔
      (IsUniformSchubert S ∨
        S = Finset.univ.filter (fun i : Fin n => k - 1 ≤ i.val ∧ i.val ≠ k))) ∧
    (IsUniformSchubert S ↔ S = Finset.univ.filter (fun i : Fin n => k ≤ i.val))

-- Lemma 6.2
def claim_6 : Prop :=
  ∀ k n t : ℕ, 2 ≤ k → k < n → 1 ≤ t →
    iS (k - 1) 1 1 (n - k - 1) t = iS (n - k - 1) 1 1 (k - 1) t ∧
      iS (n - k - 1) 1 1 (k - 1) t = iU k n t - iS 1 (k - 1) (n - k - 1) 1 (t - 1)

-- Lemma 6.3, coefficient-wise comparison written as m! times the coefficients
def claim_7 : Prop :=
  ∀ n k m : ℕ, 3 ≤ k → 2 * k ≤ n →
    ehrhartDiff (fun t => iU 2 n t) m ≤ ehrhartDiff (fun t => iU k n t) m

-- Lemma 6.4
def claim_8 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    Nat.stirlingFirst (n + 1) (m + 1) =
      ∑ j ∈ Finset.range (n + 1), Nat.stirlingFirst j m * (n.factorial / j.factorial)
-- least period of a composition, the cardinality d(sigma) of its cyclic class
def leastPeriod (σ : List ℕ) : ℕ :=
  ((List.range (σ.length + 1)).filter (fun p => 1 ≤ p ∧ σ.rotate p = σ)).headD 0

-- sum of the entries of one period, the number T(sigma) = n d(sigma) / l(sigma)
def periodSum (σ : List ℕ) : ℕ := (σ.take (leastPeriod σ)).sum

-- a transversal of the cyclic classes of compositions of n with at least two parts, all parts at least two
def IsGammaSet (n : ℕ) (Γ : Finset (List ℕ)) : Prop :=
  (∀ σ ∈ Γ, σ.sum = n ∧ 2 ≤ σ.length ∧ ∀ x ∈ σ, 2 ≤ x) ∧
  (∀ σ ∈ Γ, ∀ τ ∈ Γ, (∃ p, σ.rotate p = τ) → σ = τ) ∧
  (∀ τ : List ℕ, τ.sum = n → 2 ≤ τ.length → (∀ x ∈ τ, 2 ≤ x) →
    ∃ σ ∈ Γ, ∃ p, σ.rotate p = τ)

-- the paths of the set Cbar_m^{a,b}: c in C_m^{a,b} with c_m nonzero
noncomputable def CbarList (a b t m : ℕ) : Finset (List ℤ) := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin m =>
      Finset.Icc (-((t : ℤ) * (b : ℤ))) ((t : ℤ) * (a : ℤ)))).image
      (fun f => List.ofFn f)).filter
    (fun c => IsSchubertPathC m a b t c ∧ c.getLast? ≠ some 0)

-- tuples of paths from Cbar_{sigma_j}^{a,b}, one for each part of sigma
noncomputable def CbarTuple (a b t : ℕ) (σ : List ℕ) : Finset (Fin σ.length → List ℤ) := by
  classical
  exact Fintype.piFinset (fun j : Fin σ.length => CbarList a b t (σ.get j))

def tuplePath {l : ℕ} (cc : Fin l → List ℤ) : List ℤ := (List.ofFn cc).flatten

-- number of appearances of c among the m cyclic shifts of the paths of X
def appearancesIn {l : ℕ} (m : ℕ) (X : Finset (Fin l → List ℤ)) (c : List ℤ) : ℤ :=
  ∑ x ∈ X, ∑ j ∈ Finset.range m, if (tuplePath x).rotate j = c then (1 : ℤ) else 0

-- signed number of appearances of c in the list (5.3)
noncomputable def jiheCount (a b t n : ℕ) (Γ : Finset (List ℕ)) (c : List ℤ) : ℤ :=
  appearancesIn n (CbarTuple a b t [n]) c +
    ∑ σ ∈ Γ, (-1 : ℤ) ^ (σ.length - 1) * appearancesIn (periodSum σ) (CbarTuple a b t σ) c

-- Proposition 5.3
def claim_9 : Prop :=
  ∀ (n a b t : ℕ) (Γ : Finset (List ℕ)) (c : List ℤ), 1 ≤ n → IsGammaSet n Γ →
    IsSchubertPathF n a b t c → listCumulNonneg c → c.getLast? ≠ some 0 →
      jiheCount a b t n Γ c = 1

-- Proposition 5.5
def claim_10 : Prop :=
  ∀ (n a b t : ℕ) (Γ : Finset (List ℕ)) (c : List ℤ), 1 ≤ n → IsGammaSet n Γ →
    IsSchubertPathF n a b t c → ¬ listCumulNonneg c →
      jiheCount a b t n Γ c = 1

end Audit.A7309
