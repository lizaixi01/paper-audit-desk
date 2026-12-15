import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3104s29

open Classical in
noncomputable def conjF (F : Type) [Field F] [Fintype F] (a : F) : F :=
  a ^ (Fintype.card F / 2)

open Classical in
noncomputable def hermInner (F : Type) [Field F] [Fintype F] (n : ℕ)
    (v w : Fin n → F) : F :=
  ∑ i, v i * conjF F (w i)

open Classical in
noncomputable def wtV (F : Type) [Field F] (n : ℕ) (v : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => v i ≠ 0)).card

open Classical in
noncomputable def minDist (F : Type) [Field F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {d : ℕ | ∃ v ∈ C, v ≠ 0 ∧ wtV F n v = d}

def euclidInner (F : Type) [Field F] (n : ℕ) (v w : Fin n → F) : F :=
  ∑ i, v i * w i

def euclidDualSet (F : Type) [Field F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {v | ∀ w ∈ C, euclidInner F n v w = 0}

def hermDualSet (F : Type) [Field F] [Fintype F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {v | ∀ w ∈ C, hermInner F n v w = 0}

def hullHSet (F : Type) [Field F] [Fintype F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {v | v ∈ C ∧ v ∈ hermDualSet F n C}

open Classical in
noncomputable def hullH (F : Type) [Field F] [Fintype F] (n : ℕ)
    (C : Submodule F (Fin n → F)) : Submodule F (Fin n → F) :=
  Submodule.span F (hullHSet F n C)

def IsGRSCode (F : Type) [Field F] (n k : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  ∃ (γ w : Fin n → F), (∀ i, γ i ≠ 0) ∧ Function.Injective w ∧
    C = Submodule.span F
      (Set.range (fun (j : Fin k) (i : Fin n) => γ i * w i ^ (j : ℕ)))

def IsLinearCodeParams (F : Type) [Field F] [Fintype F] (n k d : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  Module.finrank F C = k ∧ minDist F n C = d

def IsMDSCode (F : Type) [Field F] [Fintype F] (n k d : ℕ)
    (C : Submodule F (Fin n → F)) : Prop :=
  IsLinearCodeParams F n k d C ∧ d = n - k + 1

def HasHermitianHullDim (F : Type) [Field F] [Fintype F] (n k d hdim : ℕ) : Prop :=
  ∃ C : Submodule F (Fin n → F), IsLinearCodeParams F n k d C ∧
    Module.finrank F (hullH F n C) = hdim

def EAQECC (q n k d c : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ∧
    ∃ (k1 k2 d1 d2 : ℕ)
      (C1 C2 : Submodule F (Fin n → F))
      (H1 : Matrix (Fin (n - k1)) (Fin n) F)
      (H2 : Matrix (Fin (n - k2)) (Fin n) F),
      IsLinearCodeParams F n k1 d1 C1 ∧ IsLinearCodeParams F n k2 d2 C2 ∧
      Submodule.span F (Set.range (fun i => H1 i)) = Submodule.span F (euclidDualSet F n C1) ∧
      Submodule.span F (Set.range (fun i => H2 i)) = Submodule.span F (euclidDualSet F n C2) ∧
      c = (H1 * H2.transpose).rank ∧
      k + n = k1 + k2 + c ∧
      d = min d1 d2

def IsMDSEAQECC (q n k d c : ℕ) : Prop :=
  EAQECC q n k d c ∧ c ≤ n - 1 ∧ n + c - k = 2 * (d - 1)

def claim_1 : Prop :=
  ∀ (q a m r n k : ℕ),
    (∃ p t : ℕ, p.Prime ∧ 1 ≤ t ∧ q = p ^ t) → 2 < q →
    (
      (m ∣ (q ^ 2 - 1) ∧ r * m ≤ n ∧ n ≤ r * m + 1 ∧
        r ≤ (q ^ 2 - 1) / m ∧ 1 ≤ k ∧ k ≤ (m - 1) / (q + 1))
      ∨
      (q = 2 * a * m + 1 ∧ n = (q ^ 2 - 1) / a ∧
        n - (a + 1) * m ≤ k ∧ k ≤ n - 1)
      ∨
      (q = 2 * a * m - 1 ∧ n = (q ^ 2 - 1) / (2 * a) - q + 1 ∧
        n - (a + 1) * m + 3 ≤ k ∧ k ≤ n - 1)
    ) →
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q ^ 2 ∧
      (∃ C : Submodule F (Fin n → F),
        IsGRSCode F n k C ∧ IsMDSCode F n k (n - k + 1) C ∧
        hermDualSet F n C ⊆ (C : Set (Fin n → F))) ∧
      HasHermitianHullDim F (n + 1) k (n - k + 2) (n - k) ∧
      IsMDSEAQECC q (n + 1) (2 * k - n) (n - k + 2) 1 ∧
      IsMDSEAQECC q (n + 1) 1 (k + 1) (2 * k - n - 1)

end Audit.A3104s29
