import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s13

def zOf (q : ℕ) : ℕ := 2 ^ (50 * q ^ 3)

noncomputable def dimVec {p a : ℕ} [Fact p.Prime] [NeZero a] {ι : Type}
    (v : ι → GaloisField p a) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range v))

def IsGeneric {p : ℕ} [Fact p.Prime] (q r : ℕ)
    (M : Matrix (Fin q) (Fin r) (ZMod p)) : Prop :=
  ∀ (k : ℕ) (rho : Fin k → Fin q) (kappa : Fin k → Fin r),
    Function.Injective rho → Function.Injective kappa →
      Matrix.det (Matrix.of (fun i j : Fin k => M (rho i) (kappa j))) ≠ 0

def kerVec {p : ℕ} [Fact p.Prime] {q r : ℕ}
    (M : Matrix (Fin q) (Fin r) (ZMod p)) : Type :=
  {u : Fin q → ZMod p // ∀ s : Fin r, ∑ i : Fin q, u i * M i s = 0}

noncomputable def smulFp {p a : ℕ} [Fact p.Prime] [NeZero a]
    (c : ZMod p) (x : GaloisField p a) : GaloisField p a :=
  algebraMap (ZMod p) (GaloisField p a) c * x

noncomputable def matVec {p a : ℕ} [Fact p.Prime] [NeZero a] {d e : ℕ}
    (A : Matrix (Fin d) (Fin e) (ZMod p))
    (v : Fin e → GaloisField p a) : Fin d → GaloisField p a :=
  fun i => ∑ j : Fin e, smulFp (A i j) (v j)

noncomputable def dotKer {p a : ℕ} [Fact p.Prime] [NeZero a] {q r : ℕ}
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (u : kerVec M) (w : Fin q → GaloisField p a) : GaloisField p a :=
  ∑ t : Fin q, smulFp (u.val t) (w t)

def Msub {p : ℕ} [Fact p.Prime] {q r : ℕ} (h : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p) :=
  fun i j => M (Fin.castLE h i) j

def ePlusA {p : ℕ} [Fact p.Prime] {q r : ℕ} (h : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (av : Fin r → kerVec M) : Matrix (Fin r) (Fin q) (ZMod p) :=
  fun i j => (if j = Fin.castLE h i then (1 : ZMod p) else 0) + (av i).val j

noncomputable def vAbs {p a : ℕ} [Fact p.Prime] [NeZero a] {q r : ℕ} (h : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (w : Fin q → GaloisField p a) (av : Fin r → kerVec M) :
    Fin q → GaloisField p a :=
  matVec (M * (Msub h M)⁻¹) (matVec (ePlusA h M av) w)

abbrev REdge (n r : ℕ) := {e : Finset (Fin n) // e.card = r}

noncomputable def edgeCoord {p a n r : ℕ} [Fact p.Prime] [NeZero a]
    (f : Fin n → GaloisField p a) (e : REdge n r) :
    {x : Fin n // x ∈ e.val} → GaloisField p a :=
  fun x => f x.val

def IsPiInj {n r q : ℕ} (pi : REdge n r → Fin n → Fin q) : Prop :=
  ∀ (e : REdge n r) (x y : Fin n),
    x ∈ e.val → y ∈ e.val → pi e x = pi e y → x = y

noncomputable def IsTemplateClique {p a n q r : ℕ} [Fact p.Prime] [NeZero a]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (f : Fin n → GaloisField p a)
    (pi : REdge n r → Fin n → Fin q)
    (T : REdge n r → Fin (zOf q))
    (j : Fin (zOf q)) (Q : Finset (Fin n)) : Prop :=
  ∃ phi : Fin q → Fin n,
    Function.Injective phi ∧
    Finset.univ.image phi = Q ∧
    (∀ e : REdge n r, e.val ⊆ Q →
      T e = j ∧ dimVec (edgeCoord f e) = r) ∧
    (∀ e : REdge n r, e.val ⊆ Q →
      ∀ i : Fin q, phi i ∈ e.val → pi e (phi i) = i) ∧
    ∃ y : Fin r → GaloisField p a,
      ∀ i : Fin q, f (phi i) = matVec M y i

noncomputable def InMstar {p a n q r : ℕ} [Fact p.Prime] [NeZero a]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : REdge n r → ℕ)
    (Activated : Finset (Fin n) → Prop)
    (pi : REdge n r → Fin n → Fin q)
    (T : REdge n r → Fin (zOf q))
    (j : Fin (zOf q)) (f : Fin n → GaloisField p a)
    (Q : Finset (Fin n)) : Prop :=
  Q.card = q ∧ Activated Q ∧
    (∀ e : REdge n r, e.val ⊆ Q → 0 < G e) ∧
    IsTemplateClique M f pi T j Q

noncomputable def InGstar {p a n q r : ℕ} [Fact p.Prime] [NeZero a]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : REdge n r → ℕ)
    (Activated : Finset (Fin n) → Prop)
    (pi : REdge n r → Fin n → Fin q)
    (T : REdge n r → Fin (zOf q))
    (j : Fin (zOf q)) (f : Fin n → GaloisField p a)
    (e : REdge n r) : Prop :=
  ∃ Q : Finset (Fin n), InMstar M G Activated pi T j f Q ∧ e.val ⊆ Q

noncomputable def InKqGstar {p a n q r : ℕ} [Fact p.Prime] [NeZero a]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : REdge n r → ℕ)
    (Activated : Finset (Fin n) → Prop)
    (pi : REdge n r → Fin n → Fin q)
    (T : REdge n r → Fin (zOf q))
    (j : Fin (zOf q)) (f : Fin n → GaloisField p a)
    (Q : Finset (Fin n)) : Prop :=
  Q.card = q ∧ ∀ e : REdge n r, e.val ⊆ Q → InGstar M G Activated pi T j f e

noncomputable def IsAbsorber {p a n q r : ℕ} [Fact p.Prime] [NeZero a]
    (h : r ≤ q)
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (G : REdge n r → ℕ)
    (Activated : Finset (Fin n) → Prop)
    (pi : REdge n r → Fin n → Fin q)
    (T : REdge n r → Fin (zOf q))
    (j : Fin (zOf q))
    (f : Fin n → GaloisField p a)
    (Q : Finset (Fin n))
    (phi : Fin q → Fin n)
    (phiw : Fin q × kerVec M → Fin n)
    (w : Fin q → GaloisField p a) : Prop :=
  InKqGstar M G Activated pi T j f Q ∧
  Function.Injective phi ∧
  Finset.univ.image phi = Q ∧
  w = (fun i : Fin q => f (phi i)) ∧
  dimVec w = q ∧
  (∀ (i : Fin q) (u : kerVec M),
    f (phiw (i, u)) = w i + dotKer M u w) ∧
  (∀ (phip : Fin q → kerVec M) (av : Fin r → kerVec M),
    (fun i : Fin q => f (phiw (i, phip i))) = vAbs h M w av →
      InMstar M G Activated pi T j f
        (Finset.univ.image (fun i : Fin q => phiw (i, phip i))))

noncomputable def AbsorberDimConclusion {p a n q r : ℕ} [Fact p.Prime] [NeZero a]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (f : Fin n → GaloisField p a)
    (phiw : Fin q × kerVec M → Fin n) : Prop :=
  ∀ (I : Finset (Fin q)), I.card = r →
    ∀ av : {i : Fin q // i ∈ I} → kerVec M,
      dimVec (fun i : {i : Fin q // i ∈ I} => f (phiw (i.val, av i))) = r

def claim_1 : Prop :=
  ∀ (q r : ℕ) (hr : 1 ≤ r) (hrq : r < q)
    (p : ℕ) [Fact p.Prime],
    2 ^ (8 * q) < p →
    p < 2 ^ (9 * q) →
    ∀ (n a : ℕ) [NeZero a],
      2 ≤ a →
      p ^ (a - 2) < n →
      n ≤ p ^ (a - 1) →
      ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)),
        IsGeneric q r M →
        ∀ (G : REdge n r → ℕ)
          (Activated : Finset (Fin n) → Prop)
          (pi : REdge n r → Fin n → Fin q),
          IsPiInj pi →
        ∀ (T : REdge n r → Fin (zOf q))
          (f : Fin n → GaloisField p a),
          Function.Injective f →
        ∀ (j : Fin (zOf q))
          (Q : Finset (Fin n))
          (phi : Fin q → Fin n)
          (phiw : Fin q × kerVec M → Fin n)
          (w : Fin q → GaloisField p a),
          IsAbsorber (Nat.le_of_lt hrq) M G Activated pi T j f Q phi phiw w →
          AbsorberDimConclusion M f phiw

end Audit.A3551s13
