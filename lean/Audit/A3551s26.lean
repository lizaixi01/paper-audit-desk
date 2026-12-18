import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3551s26

open scoped BigOperators

abbrev Vector (n r : ℕ) := {e : Finset (Fin n) // e.card = r} → ℤ
abbrev Hypergraph (n : ℕ) := Finset (Finset (Fin n))

def uniform {n : ℕ} (L : Hypergraph n) (r : ℕ) : Prop := ∀ e ∈ L, e.card = r

noncomputable def density (n r : ℕ) (L : Hypergraph n) : ℝ :=
  (L.card : ℝ)/(Nat.choose n r : ℝ)

def common {n : ℕ} (L : Hypergraph n) (A : Hypergraph n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∀ f ∈ A, v ∉ f ∧ insert v f ∈ L)

def typical (n r : ℕ) (L : Hypergraph n) (c : ℝ) (s : ℕ) : Prop :=
  ∀ A : Hypergraph n, (∀ f ∈ A, f.card = r-1) → A.card ≤ s →
    let d := density n r L
    (1-(A.card : ℝ)*c)*d^A.card*(n : ℝ) ≤ ((common L A).card : ℝ) ∧
    ((common L A).card : ℝ) ≤ (1+(A.card : ℝ)*c)*d^A.card*(n : ℝ)

def degreeBound (n r : ℕ) (J : Vector n r) (θ : ℝ) : Prop :=
  ∀ f : Finset (Fin n), f.card = r-1 →
    (∑ e : {e : Finset (Fin n) // e.card = r},
      if f ⊆ e.val then (|J e| : ℝ) else 0) < θ*(n : ℝ)

def induced {m : ℕ} (H : Hypergraph m) (F : Finset (Fin m)) : Hypergraph m :=
  H.filter (fun f => f ⊆ F)

def outside {m : ℕ} (H : Hypergraph m) (F : Finset (Fin m)) : Hypergraph m :=
  H \ induced H F

def extension (r n m : ℕ) (H : Hypergraph m) (F : Finset (Fin m))
    (φ : {x // x ∈ F} → Fin n) : Prop :=
  uniform H r ∧ (∀ v : Fin m, ∃ f ∈ H, v ∈ f) ∧ Function.Injective φ

noncomputable def embeddings {n m : ℕ} (L : Hypergraph n) (H : Hypergraph m)
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n) : Finset (Fin m → Fin n) :=
  letI := Classical.decEq (Fin m → Fin n)
  Finset.univ.filter (fun ψ : Fin m → Fin n =>
    Function.Injective ψ ∧ (∀ x : {x // x ∈ F}, ψ x.1 = φ x) ∧
    (∀ f ∈ outside H F, f.image ψ ∈ L))

noncomputable def embeddingMass {n m : ℕ} (L : Hypergraph n) (r : ℕ) (J : Vector n r)
    (H : Hypergraph m) (e : Finset (Fin m)) (he : e.card = r)
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n) : ℝ :=
  ∑ ψ ∈ embeddings L (H.erase e) F φ,
    if hc : (e.image ψ).card = r then (|J ⟨e.image ψ,hc⟩| : ℝ) else 0

def relativeBound (n r : ℕ) (L : Hypergraph n) (J : Vector n r) (θ : ℝ) (s : ℕ) : Prop :=
  ∀ (m : ℕ) (H : Hypergraph m) (e : Finset (Fin m)) (he : e.card=r)
    (F : Finset (Fin m)) (φ : {x // x ∈ F} → Fin n),
    uniform H r → H.card ≤ s → e ∈ outside H F → extension r n m (H.erase e) F φ →
    embeddingMass L r J H e he F φ <
      θ * (density n r L)^(outside (H.erase e) F).card * (n : ℝ)^(Finset.univ \ F).card

def boundary (n q r : ℕ) (Φ : Vector n q) : Vector n r :=
  fun e => ∑ f : {f : Finset (Fin n) // f.card=q}, if e.val ⊆ f.val then Φ f else 0

def positiveBoundary (n q r : ℕ) (Φ : Vector n q) : Vector n r :=
  boundary n q r (fun f => max (Φ f) 0)

def negativeBoundary (n q r : ℕ) (Φ : Vector n q) : Vector n r :=
  boundary n q r (fun f => max (-Φ f) 0)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ q r : ℕ, 1 ≤ r → r < q → ∃ n0 : ℕ, ∀ n : ℕ, n0 < n →
    ∀ (J : Vector n r) (L : Hypergraph n) (θ c : ℝ),
      0 < θ → degreeBound n r J θ → uniform L r →
      typical n r L c (Nat.choose q r) → relativeBound n r L J θ (Nat.choose q r) →
      ∃ (J' : Vector n r) (Φ : Vector n q),
        (∀ e, e.val ∉ L → J' e = 0) ∧
        (∀ e, boundary n q r Φ e = J e-J' e) ∧
        degreeBound n r J' ((q : ℝ)^q*θ) ∧
        degreeBound n r (positiveBoundary n q r Φ) ((q : ℝ)^q*θ) ∧
        degreeBound n r (negativeBoundary n q r Φ) ((q : ℝ)^q*θ)

end Audit.A3551s26
