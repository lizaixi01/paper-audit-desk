import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3039s3

noncomputable def powerProduct (xs : List ℝ) (exps : List Nat) : ℝ :=
  (xs.zip exps).foldr (fun p acc => p.1 ^ p.2 * acc) 1

structure PolynomialFunction (m : Nat) where
  terms : List (ℝ × List Nat)
  eval : List ℝ → ℝ
  termLength : ∀ term ∈ terms, term.2.length = m
  eval_eq : ∀ xs : List ℝ, xs.length = m →
    eval xs = (terms.map (fun term => term.1 * powerProduct xs term.2)).sum

structure DiagonalTensorNetwork (k : Nat) where
  verts : Nat
  edges : Finset (Fin verts × Fin verts)
  labels : Fin verts → PolynomialFunction (k + 1)

noncomputable def tensorNetworkValue {k n : Nat} (T : DiagonalTensorNetwork k)
    (W : Matrix (Fin n) (Fin n) ℝ) (u1 : Fin n → ℝ)
    (fs : List (Fin n → ℝ)) : ℝ :=
  (1 / (n : ℝ)) * ∑ idx : Fin T.verts → Fin n,
    (∏ v : Fin T.verts,
      (T.labels v).eval ((u1 (idx v)) :: fs.map (fun x => x (idx v)))) *
    (∏ e ∈ T.edges, W (idx e.1) (idx e.2))

noncomputable def claim_1 : Prop :=
  ∀ (t k n : Nat), 1 ≤ t →
    ∀ (W : Matrix (Fin n) (Fin n) ℝ) (u1 : Fin n → ℝ)
      (fs : List (Fin n → ℝ)), fs.length = k →
      (∀ i j : Fin n, W i j = W j i) →
      ∀ (b : Nat → Nat → ℝ)
        (poly : ∀ s : Nat, PolynomialFunction (s + k))
        (U Z : Nat → (Fin n → ℝ)),
        U 1 = u1 →
        (∀ s : Nat, 1 ≤ s →
          Z s = W.mulVec (U s) -
            ∑ j ∈ Finset.range s, b s (j + 1) • U (j + 1)) →
        (∀ s : Nat, 1 ≤ s →
          U (s + 1) = fun i =>
            (poly s).eval
              (((List.range s).map (fun j => Z (j + 1) i)) ++
                fs.map (fun x => x i))) →
        ∀ p : PolynomialFunction (2 * t + k),
          ∃ F : List (DiagonalTensorNetwork k),
            (1 / (n : ℝ)) * ∑ i : Fin n,
              p.eval
                ((((List.range t).map (fun j => U (j + 1) i)) ++
                  ((List.range t).map (fun j => Z (j + 1) i))) ++
                  fs.map (fun x => x i)) =
            (F.map (fun T => tensorNetworkValue T W u1 fs)).sum

end Audit.A3039s3
