import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s6

def zValue (q : ℕ) : ℕ := 2 ^ (50 * q ^ 3)

def IsGenericMatrix (p q r : ℕ) (M : Fin q → Fin r → ZMod p) : Prop :=
  ∀ (s : ℕ) (ρ : Fin s ↪ Fin q) (κ : Fin s ↪ Fin r),
    Matrix.det (Matrix.of (fun i : Fin s => fun j : Fin s => M (ρ i) (κ j))) ≠ 0

def matrixVector {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]
    {q r : ℕ} (M : Fin q → Fin r → R) (y : Fin r → K) : Fin q → K :=
  fun i => ∑ l : Fin r, algebraMap R K (M i l) * y l

def EdgeNondegenerate {p : ℕ} {n r : ℕ} {K : Type*}
    [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    (g : Fin n → K) (e : Finset (Fin n)) : Prop :=
  e.card = r ∧ LinearIndependent (ZMod p) (fun x : {x : Fin n // x ∈ e} => g x.1)

def KqG {n : ℕ} (q r : ℕ) (G : Finset (Fin n) → ℕ) (Qset : Finset (Fin n)) : Prop :=
  Qset.card = q ∧ ∀ e : Finset (Fin n), e ⊆ Qset → e.card = r → 0 < G e

def EdgePiImage {n q : ℕ}
    (π : (e : Finset (Fin n)) → {x : Fin n // x ∈ e} → Fin q)
    (e : Finset (Fin n)) : Finset (Fin q) :=
  e.attach.image (π e)

noncomputable def EdgeVector {n q : ℕ} {K : Type*} [Zero K]
    (g : Fin n → K) (e : Finset (Fin n))
    (πe : {x : Fin n // x ∈ e} → Fin q) (I : Finset (Fin q)) :
    {i : Fin q // i ∈ I} → K :=
  fun i =>
    letI : Decidable (∃ x : {x : Fin n // x ∈ e}, πe x = i.1) := Classical.propDecidable _
    if h : ∃ x : {x : Fin n // x ∈ e}, πe x = i.1 then
      g (Classical.choose h).1
    else 0

def IsILine {q : ℕ} {K : Type*} [Field K]
    (I : Finset (Fin q)) (L : Set ({i : Fin q // i ∈ I} → K)) : Prop :=
  ∃ (u v : {i : Fin q // i ∈ I} → K),
    u ≠ 0 ∧ v ≠ 0 ∧
      ∀ x : {i : Fin q // i ∈ I} → K,
        x ∈ L ↔ ∃ c : K, x = u + c • v

def IsTemplateClique {p : ℕ} {n q r z : ℕ} {K : Type*}
    [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (Act : Finset (Fin n) → Prop)
    (π : (e : Finset (Fin n)) → {x : Fin n // x ∈ e} → Fin q)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (j : Fin z) (Qset : Finset (Fin n)) : Prop :=
  KqG q r G Qset ∧ Act Qset ∧
    ∃ (φ : Fin q → Fin n), Function.Injective φ ∧
      ∃ (y : Fin r → K),
        Qset = Finset.univ.image φ ∧
        (∀ i : Fin q, f j (φ i) = matrixVector M y i) ∧
        (∀ (F : Finset (Fin q)), F.card = r →
          T (F.image φ) = j ∧
          EdgeNondegenerate (p := p) (n := n) (r := r) (K := K) (g := f j) (e := F.image φ) ∧
          ∀ (i : Fin q) (hi : i ∈ F),
            π (F.image φ) ⟨φ i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩ = i)

def TemplateEdge {p : ℕ} {n q r z : ℕ} {K : Type*}
    [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (Act : Finset (Fin n) → Prop)
    (π : (e : Finset (Fin n)) → {x : Fin n // x ∈ e} → Fin q)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (j : Fin z) (e : Finset (Fin n)) : Prop :=
  e.card = r ∧
    ∃ Qset : Finset (Fin n),
      IsTemplateClique M G Act π f T j Qset ∧ e ⊆ Qset

def TemplateUnderlying {p : ℕ} {n q r z : ℕ} {K : Type*}
    [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (Act : Finset (Fin n) → Prop)
    (π : (e : Finset (Fin n)) → {x : Fin n // x ∈ e} → Fin q)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (e : Finset (Fin n)) : Prop :=
  ∃ j : Fin z, TemplateEdge M G Act π f T j e

def LinearlyBounded {p a : ℕ} {n q r z : ℕ} {K : Type*}
    [Fact p.Prime] [Field K] [Algebra (ZMod p) K]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (Act : Finset (Fin n) → Prop)
    (π : (e : Finset (Fin n)) → {x : Fin n // x ∈ e} → Fin q)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (θ : ℝ) (J : Set (Finset (Fin n))) : Prop :=
  ∀ (j : Fin z) (I : Finset (Fin q)), I.card = r →
    ∀ L : Set ({i : Fin q // i ∈ I} → K),
      IsILine I L →
      (Nat.card {e : Finset (Fin n) //
        e ∈ J ∧
        TemplateEdge M G Act π f T j e ∧
        EdgePiImage π e = I ∧
        EdgeVector (f j) e (π e) I ∈ L} : ℝ) ≤ θ * (p ^ a : ℝ)

def claim_1 : Prop :=
  ∀ (q r : ℕ), 1 ≤ r → r < q →
  ∀ (p : ℕ) (hp : Nat.Prime p),
    2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
  ∀ (a n : ℕ) (ha : 0 < a) (hn : 0 < n),
    p ^ (a - 2) < n → n ≤ p ^ (a - 1) →
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  ∀ (M : Fin q → Fin r → ZMod p),
    IsGenericMatrix p q r M →
  ∀ (G : Finset (Fin n) → ℕ),
  ∀ (Act : Finset (Fin n) → Prop),
    (∀ Qset : Finset (Fin n), Act Qset → KqG q r G Qset) →
  ∀ (π : (e : Finset (Fin n)) → {x : Fin n // x ∈ e} → Fin q),
    (∀ e : Finset (Fin n), e.card = r → Function.Injective (π e)) →
  ∀ (f : Fin (zValue q) → Fin n → GaloisField p a),
    (∀ j : Fin (zValue q), Function.Injective (f j)) →
  ∀ (T : Finset (Fin n) → Fin (zValue q)),
  ∀ (θ : ℝ),
  ∀ (J : Set (Finset (Fin n))),
    (∀ e : Finset (Fin n), e ∈ J → TemplateUnderlying M G Act π f T e) →
    LinearlyBounded (a := a) M G Act π f T θ J →
    ∀ (j : Fin (zValue q)) (I : Finset (Fin q)),
      I.card = r →
      ∀ (A : AffineSubspace (GaloisField p a) ({i : Fin q // i ∈ I} → GaloisField p a)),
        1 ≤ Module.finrank (GaloisField p a) A.direction →
        (Nat.card {e : Finset (Fin n) //
          e ∈ J ∧
          TemplateEdge M G Act π f T j e ∧
          EdgePiImage π e = I ∧
          EdgeVector (f j) e (π e) I ∈ A} : ℝ) ≤ θ * (Nat.card ↥A : ℝ)

end Audit.A3551s6
