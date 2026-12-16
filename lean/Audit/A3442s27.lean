import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3442s27

noncomputable def A3442s27_Ker {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    Set (Fin q → ZMod p) :=
  { v : Fin q → ZMod p | Matrix.vecMul v M = 0 }

noncomputable def A3442s27_ABRel {p a_exp q : ℕ} [Fact (Nat.Prime p)] [NeZero a_exp]
    (I I' J : Finset (Fin q)) (hJI' : J ⊆ I')
    (a : I → (Fin q → ZMod p))
    (x : I → GaloisField p a_exp) (x' : I' → GaloisField p a_exp) : Prop :=
  ∃ w : Fin q → ZMod p,
    (∀ i : I,
      algebraMap (ZMod p) (GaloisField p a_exp)
        (w i.1 + ∑ k : Fin q, a i k * w k) = x i) ∧
    (∀ j : J,
      algebraMap (ZMod p) (GaloisField p a_exp) (w j.1) = x' ⟨j.1, hJI' j.2⟩)

noncomputable def A3442s27_Y {p q : ℕ} (I J : Finset (Fin q))
    (a : I → (Fin q → ZMod p)) :
    Matrix I { k : Fin q // k ∉ J } (ZMod p) :=
  let eI : Matrix I (Fin q) (ZMod p) :=
    Matrix.of (fun i k => if i.1 = k then 1 else 0)
  let aMat : Matrix I (Fin q) (ZMod p) :=
    Matrix.of (fun i k => a i k)
  let eComplT : Matrix (Fin q) { k : Fin q // k ∉ J } (ZMod p) :=
    Matrix.of (fun k j => if k = j.1 then 1 else 0)
  (eI + aMat) * eComplT

noncomputable def A3442s27_BRel {p a_exp q r n z : ℕ} [Fact (Nat.Prime p)] [NeZero a_exp]
    (M : Matrix (Fin q) (Fin r) (ZMod p))
    (f : Fin z → Fin n → GaloisField p a_exp)
    (G_star : Fin z → Set (Finset (Fin n)))
    (one_p : Fin p)
    (j : Fin z) (φ' : Fin q → Fin q × Fin p)
    (I I' : Finset (Fin q))
    (a : I → (Fin q → ZMod p))
    (e e' : Finset (Fin n)) : Prop :=
  e ∈ G_star j ∧ e' ∈ G_star j ∧
  ∃ (φc : Fin q × Fin p → Fin n) (φw : Fin q × (Fin q → ZMod p) → Fin n),
    Function.Injective φc ∧
    e' = I'.image (fun i => φc (i, one_p)) ∧
    (∀ (i : Fin q) (b : Fin q → ZMod p), b ∈ A3442s27_Ker M →
      f j (φw (i, b)) =
        f j (φc (φ' i)) +
        ∑ k : Fin q, algebraMap (ZMod p) (GaloisField p a_exp) (b k) * f j (φc (φ' k))) ∧
    e = Finset.univ.image (fun i : I => φw (i.1, a i))

def claim_1 : Prop :=
  ∀ (p a_exp q r n z : ℕ) [Fact (Nat.Prime p)] [NeZero a_exp],
    r ≤ q →
    ∀ (M : Matrix (Fin q) (Fin r) (ZMod p)),
      (∀ (I : Finset (Fin q)) (b : Fin r ≃ I),
        (M.submatrix (fun i => (b i).1) id).det ≠ 0) →
      ∀ (f : Fin z → Fin n → GaloisField p a_exp),
        (∀ j, Function.Injective (f j)) →
        ∀ (π : Finset (Fin n) → Fin n → Fin q),
          (∀ e : Finset (Fin n), e.card = r → Set.InjOn (π e) e) →
          ∀ (G_star : Fin z → Set (Finset (Fin n))),
            (∀ j e, e ∈ G_star j → e.card = r) →
            ∀ (Upsilon' : Set (Fin q → Fin q × Fin p)),
              (∀ φ' ∈ Upsilon', ∀ i, (φ' i).1 = i) →
              ∀ (one_p : Fin p) (j : Fin z) (φ' : Fin q → Fin q × Fin p),
                φ' ∈ Upsilon' →
                ∀ (I I' : Finset (Fin q)),
                  I.card = r → I'.card = r →
                  let J : Finset (Fin q) := Finset.univ.filter (fun i => φ' i = (i, one_p))
                  ∀ (hJI' : J ⊆ I')
                    (a : I → (Fin q → ZMod p)),
                    (∀ i : I, a i ∈ A3442s27_Ker M) →
                    let AB := A3442s27_ABRel (p := p) (a_exp := a_exp) I I' J hJI' a
                    let r_aphi' : ℕ := (A3442s27_Y I J a).rank
                    (∀ e e' : Finset (Fin n),
                      A3442s27_BRel M f G_star one_p j φ' I I' a e e' →
                      ∃ (x : I → GaloisField p a_exp) (x' : I' → GaloisField p a_exp),
                        (∀ i : I, ∃ v ∈ e, π e v = i.1 ∧ x i = f j v) ∧
                        (∀ i' : I', ∃ v' ∈ e', π e' v' = i'.1 ∧ x' i' = f j v') ∧
                        AB x x') ∧
                    (∀ x : I → GaloisField p a_exp,
                      ∃ A : AffineSubspace (GaloisField p a_exp) (I' → GaloisField p a_exp),
                        (A : Set (I' → GaloisField p a_exp)) = { x' | AB x x' } ∧
                        (A : Set (I' → GaloisField p a_exp)).Nonempty ∧
                        Module.finrank (GaloisField p a_exp) A.direction = r_aphi') ∧
                    (∀ x' : I' → GaloisField p a_exp,
                      ∃ A : AffineSubspace (GaloisField p a_exp) (I → GaloisField p a_exp),
                        (A : Set (I → GaloisField p a_exp)) = { x | AB x x' } ∧
                        (A : Set (I → GaloisField p a_exp)).Nonempty ∧
                        Module.finrank (GaloisField p a_exp) A.direction = r_aphi')

end Audit.A3442s27
