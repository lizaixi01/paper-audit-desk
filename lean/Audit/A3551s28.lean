import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s28

open scoped Classical

abbrev REdge (n r : ℕ) := {e : Finset (Fin n) // e.card = r}

def HasAllEdges {n : ℕ} (r : ℕ) (G : Finset (Fin n) → ℕ) (s : Finset (Fin n)) : Prop :=
  ∀ e : Finset (Fin n), e ⊆ s → e.card = r → G e > 0

abbrev QClique (n q r : ℕ) (G : Finset (Fin n) → ℕ) :=
  {s : Finset (Fin n) // s.card = q ∧ HasAllEdges r G s}

def IsRMultigraph {n : ℕ} (r : ℕ) (G : Finset (Fin n) → ℕ) : Prop :=
  ∀ e : Finset (Fin n), e.card ≠ r → G e = 0

def GenericMatrix {q r p : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p) : Prop :=
  ∀ (k : ℕ) (ρ : Fin k → Fin q) (κ : Fin k → Fin r),
    Function.Injective ρ → Function.Injective κ →
    Matrix.det (Matrix.of (fun i j : Fin k => M (ρ i) (κ j))) ≠ 0

noncomputable def spanDim {n p dimA : ℕ} [Fact (Nat.Prime p)]
    (f : Fin n → GaloisField p dimA) (s : Finset (Fin n)) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (f '' (s : Set (Fin n))))

def imageOf {n q : ℕ} (φ : Fin q → Fin n) : Finset (Fin n) :=
  Finset.univ.image φ

noncomputable def matVec {q r p dimA : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p) (y : Fin r → GaloisField p dimA) :
    Fin q → GaloisField p dimA :=
  fun i => ∑ k : Fin r, (algebraMap (ZMod p) (GaloisField p dimA)) (M i k) * y k

noncomputable def dotKernel {q p dimA : ℕ} [Fact (Nat.Prime p)]
    (v : Fin q → ZMod p) (w : Fin q → GaloisField p dimA) :
    GaloisField p dimA :=
  ∑ j : Fin q, (algebraMap (ZMod p) (GaloisField p dimA)) (v j) * w j

def LeftKer {q r p : ℕ} (M : Fin q → Fin r → ZMod p) :=
  {v : Fin q → ZMod p // ∀ k : Fin r, ∑ j : Fin q, v j * M j k = 0}

def KernelRows {q r p : ℕ} (M : Fin q → Fin r → ZMod p) (I : REdge q r) :=
  {v : Fin q → Fin q → ZMod p //
    (∀ i : Fin q, i ∈ I.1 → ∀ k : Fin r, ∑ j : Fin q, v i j * M j k = 0) ∧
    (∀ i : Fin q, i ∉ I.1 → ∀ j : Fin q, v i j = 0)}

noncomputable def rowRank {ι : Type} {m p : ℕ} [Fact (Nat.Prime p)]
    (A : Fin m → ι → ZMod p) : ℕ :=
  Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range A))

noncomputable def rankY {q r p : ℕ} [Fact (Nat.Prime p)]
    (I : REdge q r) (a : Fin q → Fin q → ZMod p) (φ' : Fin q → ZMod p) : ℕ :=
  let J : Finset (Fin q) := Finset.univ.filter (fun i : Fin q => φ' i = 1)
  rowRank (fun (i : Fin q) (j : {x : Fin q // x ∉ J}) =>
    (if i ∈ I.1 then (if j.1 = i then (1 : ZMod p) else 0) else 0) + a i j.1)

def PartiteCliqueCommon {q p : ℕ} (f g : Fin q → ZMod p) : Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => f i = g i)

def PartiteDecomposition {q r p : ℕ} (Υ : Finset (Fin q → ZMod p)) : Prop :=
  ∀ (I : REdge q r) (v : {x : Fin q // x ∈ I.1} → ZMod p),
    Nat.card { f : Fin q → ZMod p //
      f ∈ Υ ∧ (∀ x : {x : Fin q // x ∈ I.1}, f x.1 = v x) } = 1

def IsExchangePair {q r p : ℕ} (Υ Υ' : Finset (Fin q → ZMod p)) : Prop :=
  PartiteDecomposition (r := r) Υ ∧
  PartiteDecomposition (r := r) Υ' ∧
  (fun _ : Fin q => (1 : ZMod p)) ∈ Υ ∧
  (∀ f ∈ Υ, ∀ g ∈ Υ', (PartiteCliqueCommon f g).card ≤ r) ∧
  (∀ f ∈ Υ, ∀ g ∈ Υ', ∀ h ∈ Υ', g ≠ h →
    (PartiteCliqueCommon f g).card = r →
    (PartiteCliqueCommon f h).card = r →
    ∀ i : Fin q, g i ≠ f i → h i ≠ f i → g i ≠ h i)

def PiCompatibleMap {n q r : ℕ}
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (φ : Fin q → Fin n) : Prop :=
  Function.Injective φ ∧
  ∀ (i : Fin q) (e : REdge n r), e.1 ⊆ imageOf φ →
    ∀ (h : φ i ∈ e.1), pi e ⟨φ i, h⟩ = i

def PiCompatibleClique {n q r : ℕ}
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (s : Finset (Fin n)) : Prop :=
  ∃ φ : Fin q → Fin n, PiCompatibleMap pi φ ∧ imageOf φ = s

def CompatibleJ {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (j : Fin z) (s : Finset (Fin n)) : Prop :=
  ∃ φ : Fin q → Fin n,
    Function.Injective φ ∧ imageOf φ = s ∧
    (∀ e : REdge n r, e.1 ⊆ s → T e = j ∧ spanDim (f j) e.1 = r) ∧
    ∃ y : Fin r → GaloisField p dimA,
      ∀ i : Fin q, f j (φ i) = matVec M y i

def InMstar {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (j : Fin z) (s : Finset (Fin n)) : Prop :=
  ∃ hs : s.card = q ∧ HasAllEdges r G s,
    A ⟨s, hs⟩ = true ∧
    PiCompatibleClique pi s ∧
    CompatibleJ M T f j s

def IsGstarEdge {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (j : Fin z) (e : Finset (Fin n)) : Prop :=
  e.card = r ∧ ∃ s : Finset (Fin n), InMstar M G A pi T f j s ∧ e ⊆ s

def IsGstarEdgeAny {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (e : Finset (Fin n)) : Prop :=
  ∃ j : Fin z, IsGstarEdge M G A pi T f j e

def IsQj {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (j : Fin z) (φ : Fin q → Fin n) : Prop :=
  PiCompatibleMap pi φ ∧
  spanDim (f j) (imageOf φ) = q ∧
  ∀ e : REdge n r, e.1 ⊆ imageOf φ → IsGstarEdge M G A pi T f j e.1

def IsAbsorbable {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (j : Fin z) (φ : Fin q → Fin n) : Prop :=
  Function.Injective φ ∧
  (∀ e : REdge n r, e.1 ⊆ imageOf φ → IsGstarEdge M G A pi T f j e.1) ∧
  spanDim (f j) (imageOf φ) = q ∧
  ∃ φw : Fin q → LeftKer M → Fin n,
    (∀ (i : Fin q) (v : LeftKer M),
      f j (φw i v) = f j (φ i) + dotKernel v.1 (fun k : Fin q => f j (φ k))) ∧
    (∀ ψ : Fin q → LeftKer M,
      (∃ y : Fin r → GaloisField p dimA,
        ∀ i : Fin q,
          f j (φ i) + dotKernel (ψ i).1 (fun k : Fin q => f j (φ k)) =
            matVec M y i) →
      InMstar M G A pi T f j
        (Finset.univ.image (fun i : Fin q => φw i (ψ i))))

noncomputable def InAbsorber {n q r p dimA : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (fj : Fin n → GaloisField p dimA)
    (w : Fin q → GaloisField p dimA)
    (e : Finset (Fin n)) : Prop :=
  ∃ (I : REdge q r) (v : KernelRows M I),
    ∀ y : GaloisField p dimA,
      (∃ x ∈ e, fj x = y) ↔
      (∃ i ∈ I.1, w i + dotKernel (v.1 i) w = y)

noncomputable def AbsorberEdgeEq {n q r p dimA : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (fj : Fin n → GaloisField p dimA)
    (I : REdge q r) (v : KernelRows M I)
    (e : Finset (Fin n)) (w : Fin q → GaloisField p dimA) : Prop :=
  ∀ y : GaloisField p dimA,
    (∃ x ∈ e, fj x = y) ↔
    (∃ i ∈ I.1, w i + dotKernel (v.1 i) w = y)

def PartiteTemplateEmbedding {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (j : Fin z) (φc : Fin q → ZMod p → Fin n) : Prop :=
  (∀ (i i' : Fin q) (x x' : ZMod p),
    φc i x = φc i' x' → i = i' ∧ x = x') ∧
  (∀ (I : REdge q r) (t : {x : Fin q // x ∈ I.1} → ZMod p),
    IsGstarEdge M G A pi T f j
      (I.1.attach.image (fun i : {x : Fin q // x ∈ I.1} => φc i.1 (t i))))

noncomputable def JGenericFor {n q p dimA : ℕ} [Fact (Nat.Prime p)]
    (fj : Fin n → GaloisField p dimA)
    (φc : Fin q → ZMod p → Fin n) (φ : Fin q → Fin n) : Prop :=
  let U : Finset (Fin n) :=
    Finset.univ.image (fun x : Fin q × ZMod p => φc x.1 x.2)
  let U' : Finset (Fin n) := imageOf φ
  spanDim fj U = spanDim fj U' + U.card - U'.card

def IsCascade {n q r p dimA z : ℕ} [Fact (Nat.Prime p)]
    (M : Fin q → Fin r → ZMod p)
    (G : Finset (Fin n) → ℕ)
    (A : QClique n q r G → Bool)
    (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
    (T : REdge n r → Fin z)
    (f : Fin z → Fin n → GaloisField p dimA)
    (Υ' : Finset (Fin q → ZMod p))
    (j : Fin z) (φ : Fin q → Fin n) (φc : Fin q → ZMod p → Fin n) : Prop :=
  IsQj M G A pi T f j φ ∧
  PartiteTemplateEmbedding M G A pi T f j φc ∧
  (∀ i : Fin q, φc i (1 : ZMod p) = φ i) ∧
  JGenericFor (f j) φc φ ∧
  (∀ φ' ∈ Υ', IsAbsorbable M G A pi T f j (fun i : Fin q => φc i (φ' i))) ∧
  (∀ φ1 ∈ Υ', ∀ φ2 ∈ Υ', φ1 ≠ φ2 →
    ∀ e : REdge n r,
      ¬ (InAbsorber M (f j) (fun i : Fin q => f j (φc i (φ1 i))) e.1 ∧
         InAbsorber M (f j) (fun i : Fin q => f j (φc i (φ2 i))) e.1))

def IsDivisible {n : ℕ} (q r : ℕ) (G : Finset (Fin n) → ℕ) : Prop :=
  ∀ (i : ℕ), i ≤ r →
    ∀ (f : Finset (Fin n)), f.card = i →
      Nat.choose (q - i) (r - i) ∣
        (∑ e : REdge n r, if f ⊆ e.1 then G e.1 else 0)

def IsRegular {n : ℕ} (q r : ℕ) (G : Finset (Fin n) → ℕ)
    (c omega : ℝ) : Prop :=
  ∃ w : QClique n q r G → ℝ,
    (∀ Q' : QClique n q r G,
      omega / (n : ℝ) ^ (q - r) ≤ w Q' ∧
      w Q' ≤ (1 / omega) / (n : ℝ) ^ (q - r)) ∧
    (∀ e : REdge n r,
      (1 - c) * (G e.1 : ℝ) ≤
        (∑ Q' : QClique n q r G, (if e.1 ⊆ Q'.1 then w Q' else 0)) ∧
      (∑ Q' : QClique n q r G, (if e.1 ⊆ Q'.1 then w Q' else 0)) ≤
        (1 + c) * (G e.1 : ℝ))

noncomputable def ExtensionCount {n : ℕ} (G : Finset (Fin n) → ℕ)
    (m : ℕ) (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
    (φ : {v : Fin m // v ∈ F} → Fin n) : ℕ :=
  Nat.card { ψ : Fin m → Fin n //
    Function.Injective ψ ∧
    (∀ (v : Fin m) (hv : v ∈ F), ψ v = φ ⟨v, hv⟩) ∧
    (∀ e : Finset (Fin m), e ∈ H → ¬ e ⊆ F → G (e.image ψ) > 0) }

def IsExtendable {n : ℕ} (r : ℕ) (G : Finset (Fin n) → ℕ)
    (omega : ℝ) (h : ℕ) : Prop :=
  ∀ (m : ℕ) (H : Finset (Finset (Fin m))) (F : Finset (Fin m))
    (φ : {v : Fin m // v ∈ F} → Fin n),
    (∀ e : Finset (Fin m), e ∈ H → e.card = r) →
    (∀ v : Fin m, ∃ e : Finset (Fin m), e ∈ H ∧ v ∈ e) →
    Function.Injective φ →
    (H.filter (fun e : Finset (Fin m) => ¬ e ⊆ F)).card = h →
    (ExtensionCount G m H F φ : ℝ) ≥ omega * (n : ℝ) ^ (m - F.card)

def claim_1 : Prop :=
  ∀ (q r : ℕ), 1 ≤ r → r < q →
    ∃ n0 : ℕ,
      ∀ (p : ℕ) (hp : Nat.Prime p),
        2 ^ (8 * q) < p → p < 2 ^ (9 * q) →
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let h : ℕ := 2 ^ (50 * q ^ 3)
        let b : ℕ := 2 ^ (3 ^ (r + q))
        let z : ℕ := h
        ∀ (n dimA : ℕ),
          n > n0 →
          p ^ (dimA - 2) < n →
          n ≤ p ^ (dimA - 1) →
          ∀ (omega : ℝ),
            0 < omega →
            omega < 1 →
            1 / Real.rpow (n : ℝ) (1 / ((b : ℝ) * ((h : ℝ) ^ 2))) < omega →
            ∀ (G : Finset (Fin n) → ℕ),
              IsRMultigraph r G →
              IsDivisible q r G →
              IsRegular q r G (omega ^ h) omega →
              IsExtendable r G omega h →
              ∀ (M : Fin q → Fin r → ZMod p),
                GenericMatrix M →
                ∀ (A : QClique n q r G → Bool)
                  (pi : (e : REdge n r) → {v : Fin n // v ∈ e.1} → Fin q)
                  (f : Fin z → Fin n → GaloisField p dimA)
                  (T : REdge n r → Fin z),
                  (∀ e : REdge n r, Function.Injective (pi e)) →
                  (∀ j : Fin z, Function.Injective (f j)) →
                  (∀ e : REdge n r,
                    z - 2 * r <
                      (Finset.univ.filter
                        (fun j : Fin z => spanDim (f j) e.1 = r)).card) →
                  ∀ (Υ Υ' : Finset (Fin q → ZMod p)),
                    IsExchangePair (r := r) Υ Υ' →
                    ∀ (j : Fin z) (φ : Fin q → Fin n) (e : REdge n r)
                      (φ' : Fin q → ZMod p) (I : REdge q r)
                      (a : KernelRows M I),
                      IsQj M G A pi T f j φ →
                      IsGstarEdgeAny M G A pi T f e.1 →
                      φ' ∈ Υ' →
                      Nat.card { φc : Fin q → ZMod p → Fin n //
                        IsCascade M G A pi T f Υ' j φ φc ∧
                        AbsorberEdgeEq M (f j) I a e.1
                          (fun i : Fin q => f j (φc i (φ' i))) } ≤
                      (p ^ dimA) ^ (q * (p - 1) - rankY I a.1 φ')

end Audit.A3551s28
