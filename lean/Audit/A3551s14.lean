import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s14

def IsGeneric (p q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (u : Fin k → Fin q) (v : Fin k → Fin r),
    Function.Injective u → Function.Injective v →
      Matrix.det (fun i j => M (u i) (v j)) ≠ 0

def InKer (p q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin q → ZMod p) : Prop :=
  ∀ j : Fin r, ∑ i : Fin q, a i * M i j = 0

abbrev KerVec (p q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p)) :=
  {a : Fin q → ZMod p // InKer p q r M a}

noncomputable def toKer (p q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (v : Fin q → ZMod p) : KerVec p q r M :=
  letI : Decidable (InKer p q r M v) :=
    Classical.propDecidable (InKer p q r M v)
  if h : InKer p q r M v then
    ⟨v, h⟩
  else
    ⟨fun _ => 0, by
      intro j
      simp [InKer]⟩

def topRows (p q r : ℕ) (h : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    Matrix (Fin r) (Fin r) (ZMod p) :=
  fun i j => M ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ j

def firstRows (p q r : ℕ) :
    Matrix (Fin r) (Fin q) (ZMod p) :=
  fun i j => if j.val = i.val then 1 else 0

def kerMatrix (p q r : ℕ)
    (a : Fin r → Fin q → ZMod p) :
    Matrix (Fin r) (Fin q) (ZMod p) :=
  fun i j => a i j

def kerMat (p q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin r → KerVec p q r M) :
    Matrix (Fin r) (Fin q) (ZMod p) :=
  kerMatrix p q r (fun i => (a i).1)

def matVec (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod p))
    (v : Fin n → K) : Fin m → K :=
  fun i => ∑ j : Fin n, (algebraMap (ZMod p) K (A i j)) * v j

def dotKer (p : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    {q : ℕ} (a : Fin q → ZMod p) (w : Fin q → K) : K :=
  ∑ i : Fin q, (algebraMap (ZMod p) K (a i)) * w i

noncomputable def phiAMat (p q r : ℕ) [Fact (Nat.Prime p)]
    (hqr : r < q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin r → KerVec p q r M) :
    Matrix (Fin q) (Fin q) (ZMod p) :=
  M * (topRows p q r (Nat.le_of_lt hqr) M)⁻¹ *
      (firstRows p q r + kerMat p q r M a) - 1

def phiPrimeMat (p q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin r → KerVec p q r M) :
    Matrix (Fin q) (Fin q) (ZMod p) :=
  M * kerMat p q r M a

noncomputable def vMat (p q r : ℕ) [Fact (Nat.Prime p)]
    (hqr : r < q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (a : Fin r → KerVec p q r M) :
    Matrix (Fin q) (Fin q) (ZMod p) :=
  M * (topRows p q r (Nat.le_of_lt hqr) M)⁻¹ *
    (firstRows p q r + kerMat p q r M a)

noncomputable def vFun (p q r : ℕ) [Fact (Nat.Prime p)]
    (hqr : r < q)
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (w : Fin q → K)
    (a : Fin r → KerVec p q r M) : Fin q → K :=
  matVec p K (vMat p q r hqr M a) w

noncomputable def cliqueOfMat (p q r n : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (phiw : Fin q → KerVec p q r M → Fin n)
    (B : Matrix (Fin q) (Fin q) (ZMod p)) :
    Finset (Fin n) :=
  Finset.univ.image
    (fun i : Fin q => phiw i (toKer p q r M (fun j : Fin q => B i j)))

noncomputable def PsiSet (p q r n : ℕ) [Fact (Nat.Prime p)]
    (hqr : r < q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (phiw : Fin q → KerVec p q r M → Fin n) :
    Set (Finset (Fin n)) :=
  {C | ∃ a : Fin r → KerVec p q r M,
    C = cliqueOfMat p q r n M phiw (phiAMat p q r hqr M a)}

noncomputable def PsiPrimeSet (p q r n : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (phiw : Fin q → KerVec p q r M → Fin n) :
    Set (Finset (Fin n)) :=
  {C | ∃ a : Fin r → KerVec p q r M,
    C = cliqueOfMat p q r n M phiw (phiPrimeMat p q r M a)}

def absorberGraph (p q r n : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (phiw : Fin q → KerVec p q r M → Fin n) :
    Set (Finset (Fin n)) :=
  {e | ∃ (I : Finset (Fin q)) (c : Fin q → KerVec p q r M),
    I.card = r ∧ e = I.image (fun i : Fin q => phiw i (c i))}

def IsKqDecomposition (n q r : ℕ)
    (A fam : Set (Finset (Fin n))) : Prop :=
  (∀ C, C ∈ fam → C.card = q) ∧
  (∀ C, C ∈ fam → ∀ D, D ∈ fam → C ≠ D → (C ∩ D).card < r) ∧
  (∀ e : Finset (Fin n), e ∈ A ↔ ∃ C, C ∈ fam ∧ e ⊆ C ∧ e.card = r)

def IsNondegenerate (p n : ℕ) (K : Type) [Field K] [Algebra (ZMod p) K]
    (g : Fin n → K) (e : Finset (Fin n)) : Prop :=
  LinearIndependent (ZMod p) (fun x : {x : Fin n // x ∈ e} => g x.1)

def TemplateClique (p q r n z : ℕ)
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : Finset (Fin n) → ℕ)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (piMap : Finset (Fin n) → Fin n → Fin q)
    (Act : Finset (Fin n) → Prop)
    (j : Fin z) (C : Finset (Fin n)) : Prop :=
  C.card = q ∧
  (∀ e : Finset (Fin n), e ⊆ C → e.card = r → 0 < G e) ∧
  Act C ∧
  ∃ phi : Fin q → Fin n,
    Function.Injective phi ∧
    Finset.univ.image phi = C ∧
    (∃ y : Fin r → K, ∀ i : Fin q, f j (phi i) = matVec p K M y i) ∧
    (∀ I : Finset (Fin q), I.card = r →
      T (I.image phi) = j ∧
      IsNondegenerate p n K (f j) (I.image phi) ∧
      (∀ i : Fin q, i ∈ I → piMap (I.image phi) (phi i) = i))

def InGstar (p q r n z : ℕ)
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : Finset (Fin n) → ℕ)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (piMap : Finset (Fin n) → Fin n → Fin q)
    (Act : Finset (Fin n) → Prop)
    (j : Fin z) (e : Finset (Fin n)) : Prop :=
  e.card = r ∧ ∃ C : Finset (Fin n),
    TemplateClique p q r n z K M G f T piMap Act j C ∧ e ⊆ C

noncomputable def IsAbsorberFor (p q r n z : ℕ) [Fact (Nat.Prime p)]
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (hqr : r < q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : Finset (Fin n) → ℕ)
    (f : Fin z → Fin n → K)
    (T : Finset (Fin n) → Fin z)
    (piMap : Finset (Fin n) → Fin n → Fin q)
    (Act : Finset (Fin n) → Prop)
    (j : Fin z)
    (phi : Fin q → Fin n)
    (phiw : Fin q → KerVec p q r M → Fin n) : Prop :=
  Function.Injective phi ∧
  (∀ I : Finset (Fin q), I.card = r →
    InGstar p q r n z K M G f T piMap Act j (I.image phi)) ∧
  LinearIndependent (ZMod p) (fun i : Fin q => f j (phi i)) ∧
  (∀ (i : Fin q) (a : KerVec p q r M),
    f j (phiw i a) =
      f j (phi i) + dotKer p K a.1 (fun k : Fin q => f j (phi k))) ∧
  (∀ (phip : Fin q → KerVec p q r M)
     (a : Fin r → KerVec p q r M),
    (fun i : Fin q => f j (phiw i (phip i))) =
      vFun p q r hqr K M (fun k : Fin q => f j (phi k)) a →
    TemplateClique p q r n z K M G f T piMap Act j
      (Finset.univ.image (fun i : Fin q => phiw i (phip i))))

noncomputable def claim_1 : Prop :=
  ∀ (q r p a n z : ℕ) (K : Type)
    [Fact (Nat.Prime p)] [Field K] [Algebra (ZMod p) K]
    [FiniteDimensional (ZMod p) K],
    (hr : 1 ≤ r) →
    (hqr : r < q) →
    (ha : 2 ≤ a) →
    p ^ (a - 2) < n →
    n ≤ p ^ (a - 1) →
    z = 2 ^ (50 * (q ^ 3)) →
    2 ^ (8 * q) < p →
    p < 2 ^ (9 * q) →
    Module.finrank (ZMod p) K = a →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)),
      IsGeneric p q r M →
      ∀ (G : Finset (Fin n) → ℕ)
        (f : Fin z → Fin n → K)
        (T : Finset (Fin n) → Fin z)
        (piMap : Finset (Fin n) → Fin n → Fin q)
        (Act : Finset (Fin n) → Prop)
        (j : Fin z),
        (∀ j' : Fin z, Function.Injective (f j')) →
        (∀ e : Finset (Fin n), e.card = r →
          ∀ x : Fin n, x ∈ e → ∀ y : Fin n, y ∈ e →
            piMap e x = piMap e y → x = y) →
        ∀ (phi : Fin q → Fin n)
          (phiw : Fin q → KerVec p q r M → Fin n),
          IsAbsorberFor p q r n z K hqr M G f T piMap Act j phi phiw →
          IsKqDecomposition n q r
            (absorberGraph p q r n M phiw)
            (PsiSet p q r n hqr M phiw) ∧
          IsKqDecomposition n q r
            (absorberGraph p q r n M phiw)
            (PsiPrimeSet p q r n M phiw)

end Audit.A3551s14
