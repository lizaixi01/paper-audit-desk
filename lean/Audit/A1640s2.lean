import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1640s2

def IsMatroid (m : ℕ) (B : Finset (Finset (Fin m))) : Prop :=
  B.Nonempty ∧
    ∀ B₁ ∈ B, ∀ B₂ ∈ B, ∀ x ∈ B₁ \ B₂, ∃ y ∈ B₂ \ B₁, (B₁ \ {x}) ∪ {y} ∈ B

def baseVector (m : ℕ) (b : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ b then 1 else 0

noncomputable def matroidPolytope (m : ℕ) (B : Finset (Finset (Fin m))) : Set (Fin m → ℝ) :=
  convexHull ℝ (baseVector m '' (B : Set (Finset (Fin m))))

noncomputable def polyIndicator (m : ℕ) (B : Finset (Finset (Fin m))) (x : Fin m → ℝ) : ℝ :=
  Set.indicator (matroidPolytope m B) (fun _ => (1 : ℝ)) x

noncomputable def IsValuativeInvariant (A : Type) [AddCommGroup A] [Module ℚ A]
    (f : ∀ m : ℕ, Finset (Finset (Fin m)) → A) : Prop :=
  (∀ (m : ℕ) (B B' : Finset (Finset (Fin m))), IsMatroid m B → IsMatroid m B' →
      (∃ e : Equiv.Perm (Fin m), B' = B.image (fun b => b.map e.toEmbedding)) →
        f m B = f m B') ∧
    (∀ (m k l : ℕ) (M : Fin l → Finset (Finset (Fin m))) (c : Fin l → ℤ),
      (∀ i, IsMatroid m (M i)) →
      (∀ i, ∃ b ∈ M i, b.card = k) →
      (∀ x : Fin m → ℝ, ∑ i, (c i : ℝ) * polyIndicator m (M i) x = 0) →
        ∑ i, c i • f m (M i) = 0)

def uniformBases (k m : ℕ) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard k

def uniformFamily (a b t : ℕ) : Finset (Finset (Fin (t * (a + b)))) :=
  uniformBases (t * b) (t * (a + b))

def catalanSet (a b n : ℕ) : Finset (Fin (n * (a + b))) :=
  Finset.univ.filter (fun j => a ≤ j.val % (a + b))

def schubertBases (m : ℕ) (S : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  (Finset.univ : Finset (Fin m)).powersetCard S.card |>.filter
    (fun T => ∀ j : Fin m, (S.filter (fun i => i ≤ j)).card ≤ (T.filter (fun i => i ≤ j)).card)

def catalanFamily (a b n : ℕ) : Finset (Finset (Fin (n * (a + b)))) :=
  schubertBases (n * (a + b)) (catalanSet a b n)

def zValue (lam : Multiset ℕ) : ℕ :=
  ∏ i ∈ lam.toFinset, i ^ (lam.count i) * (lam.count i).factorial

def partitionsOf (n : ℕ) : Finset (Multiset ℕ) :=
  (Finset.univ.filter
      (fun s : Sym (Fin (n + 1)) n => (s.val.map (fun i => i.val)).sum = n)).image
    (fun s => Multiset.filter (fun k => 0 < k) (s.val.map (fun i => i.val)))

noncomputable def claim_1 : Prop :=
  ∀ (A : Type) (_ : AddCommGroup A) (_ : CommMonoid A) (_ : Module ℚ A)
    (f : ∀ m : ℕ, Finset (Finset (Fin m)) → A),
    IsValuativeInvariant A f →
    ∀ (a b n : ℕ), 1 ≤ a → 1 ≤ b →
      f (n * (a + b)) (catalanFamily a b n) =
        ∑ lam ∈ partitionsOf n,
          ((zValue lam : ℚ)⁻¹) • (lam.map (fun t => f (t * (a + b)) (uniformFamily a b t))).prod

end Audit.A1640s2
