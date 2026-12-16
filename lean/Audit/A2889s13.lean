import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2889s13

noncomputable def conjQ (p r : ℕ) [Fact p.Prime] (a : GaloisField p (2 * r)) : GaloisField p (2 * r) :=
  a ^ (p ^ r)

noncomputable def hermInner (p r n : ℕ) [Fact p.Prime] (v w : Fin n → GaloisField p (2 * r)) : GaloisField p (2 * r) :=
  ∑ i, v i * conjQ p r (w i)

noncomputable def hermSelf (p r n : ℕ) [Fact p.Prime] (x : Fin n → GaloisField p (2 * r)) : GaloisField p (2 * r) :=
  ∑ i, x i * conjQ p r (x i)

noncomputable def hermTranspose (p r : ℕ) [Fact p.Prime] {m n : ℕ} (M : Matrix (Fin m) (Fin n) (GaloisField p (2 * r))) : Matrix (Fin n) (Fin m) (GaloisField p (2 * r)) :=
  fun i j => conjQ p r (M j i)

noncomputable def weight {K : Type*} [Zero K] {n : ℕ} (v : Fin n → K) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => v i ≠ 0)).card

noncomputable def HasMinDist {K : Type*} [Field K] {n : ℕ} (C : Submodule K (Fin n → K)) (d : ℕ) : Prop :=
  (∀ v ∈ C, v ≠ 0 → d ≤ weight v) ∧ ∃ v ∈ C, v ≠ 0 ∧ weight v = d

noncomputable def GRSCode (p r n k : ℕ) [Fact p.Prime] (γ w : Fin n → GaloisField p (2 * r)) : Submodule (GaloisField p (2 * r)) (Fin n → GaloisField p (2 * r)) :=
  Submodule.span (GaloisField p (2 * r)) (Set.range (fun i : Fin k => fun j => γ j * w j ^ i.val))

noncomputable def IsGRS (p r n k : ℕ) [Fact p.Prime] (C : Submodule (GaloisField p (2 * r)) (Fin n → GaloisField p (2 * r))) : Prop :=
  ∃ γ w : Fin n → GaloisField p (2 * r), (∀ i, γ i ≠ 0) ∧ Function.Injective w ∧ C = GRSCode p r n k γ w

noncomputable def IsParityCheck {K : Type*} [Field K] {m n : ℕ} (H : Matrix (Fin m) (Fin n) K) (C : Submodule K (Fin n → K)) : Prop :=
  ∀ v, v ∈ C ↔ H.mulVec v = 0

noncomputable def EAQECCExists (p r N Kdim D Cval : ℕ) [Fact p.Prime] : Prop :=
  ∃ k1 k2 d1 d2 : ℕ,
    ∃ C1 C2 : Submodule (GaloisField p r) (Fin N → GaloisField p r),
    ∃ H1 : Matrix (Fin (N - k1)) (Fin N) (GaloisField p r),
    ∃ H2 : Matrix (Fin (N - k2)) (Fin N) (GaloisField p r),
      Module.finrank (GaloisField p r) C1 = k1 ∧
      Module.finrank (GaloisField p r) C2 = k2 ∧
      HasMinDist C1 d1 ∧ HasMinDist C2 d2 ∧
      IsParityCheck H1 C1 ∧ IsParityCheck H2 C2 ∧
      (Kdim : ℤ) = (k1 : ℤ) + (k2 : ℤ) - (N : ℤ) + (Cval : ℤ) ∧
      D = min d1 d2 ∧
      Cval = Matrix.rank (H1 * H2.transpose)

noncomputable def MDS_EAQECC (p r N Kdim D Cval : ℕ) [Fact p.Prime] : Prop :=
  EAQECCExists p r N Kdim D Cval ∧
  (N : ℤ) + (Cval : ℤ) - (Kdim : ℤ) = 2 * ((D : ℤ) - 1) ∧
  Cval ≤ N - 1

noncomputable def claim_1 : Prop :=
  ∀ (p r : ℕ) [Fact p.Prime], 2 < p ^ r →
  ∀ (n k : ℕ), 1 ≤ n → n ≤ (p ^ r) ^ 2 → k ≤ n →
  ∀ C : Submodule (GaloisField p (2 * r)) (Fin n → GaloisField p (2 * r)),
    Module.finrank (GaloisField p (2 * r)) C = k →
    HasMinDist C (n - k + 1) →
    IsGRS p r n k C →
    (∀ z, (∀ w ∈ C, hermInner p r n z w = 0) → z ∈ C) →
    ∃ β v : Fin n → GaloisField p (2 * r),
      (∀ i, β i ≠ 0) ∧
      Function.Injective v ∧
      (∀ z, (∀ w ∈ C, hermInner p r n z w = 0) ↔
        z ∈ Submodule.span (GaloisField p (2 * r))
          (Set.range (fun i : Fin (n - k) => fun j => β j * v j ^ i.val))) ∧
      ∀ α : GaloisField p (2 * r), α ≠ 0 →
        α ^ (p ^ r + 1) ≠ - hermSelf p r n (fun j => β j * v j ^ (n - k)) →
        (∃ C' : Submodule (GaloisField p (2 * r)) (Fin (n + 1) → GaloisField p (2 * r)),
          ∃ H' : Matrix (Fin (n - k + 1)) (Fin (n + 1)) (GaloisField p (2 * r)),
            (∀ i : Fin (n - k), H' (Fin.castSucc i) 0 = 0) ∧
            (∀ (i : Fin (n - k)) (j : Fin n), H' (Fin.castSucc i) (Fin.succ j) = β j * v j ^ i.val) ∧
            H' (Fin.last (n - k)) 0 = α ∧
            (∀ j : Fin n, H' (Fin.last (n - k)) (Fin.succ j) = β j * v j ^ (n - k)) ∧
            IsParityCheck H' C' ∧
            Module.finrank (GaloisField p (2 * r)) C' = k ∧
            HasMinDist C' (n - k + 2) ∧
            n - k + 2 = (n + 1) - k + 1 ∧
            Matrix.rank (H' * hermTranspose p r H') = 1) ∧
        MDS_EAQECC p r (n + 1) (2 * k - n) (n - k + 2) 1 ∧
        MDS_EAQECC p r (n + 1) 1 (k + 1) (2 * k - n - 1)

end Audit.A2889s13
