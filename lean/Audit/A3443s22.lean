import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s22

open scoped BigOperators Classical
noncomputable def traceMap (F K : Type) [Field F] [Field K] [Fintype K] [Algebra F K]
    (a : Kˣ) (N : ℕ) : K →ₗ[F] (Fin ((Fintype.card K-1)/N) → F) where
  toFun b := fun i => Algebra.trace F K (b*((a:K)^N)^i.val)
  map_add' x y := by
    ext i
    simp [add_mul,map_add]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Algebra.smul_def,mul_assoc]
    rw [← Algebra.smul_def,LinearMap.map_smul,smul_eq_mul]
noncomputable def traceCode (F K : Type) [Field F] [Field K] [Fintype K] [Algebra F K]
    (a : Kˣ) (N : ℕ) := LinearMap.range (traceMap F K a N)
def weight {F : Type} [Zero F] [DecidableEq F] {n : ℕ} (w : Fin n → F) : ℕ :=
  (Finset.univ.filter (fun i => w i≠0)).card
noncomputable def enum {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Polynomial ℕ :=
  ∑ w∈Finset.univ.filter (fun w : Fin n → F => w∈C),Polynomial.X^(weight w)
def minDist {F : Type} [Field F] [DecidableEq F] {n : ℕ} (C : Submodule F (Fin n → F)) (d : ℕ) : Prop :=
  (∀ w∈C,w≠0 → d≤weight w) ∧ (∃ w∈C,w≠0 ∧ weight w=d)
def claim_1 : Prop :=
  ∀ p s t l d j : ℕ,p.Prime → 0 < s → t.Prime → Odd t → 0 < l → d<l →
    1 ≤ j → j≤l → orderOf ((p^s:ℕ):ZMod (t^l))=t^d →
    let q := p^s
    let m := t^d
    let r := q^m
    let N := (r-1)/t^j
    ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K],
    Fintype.card F=q → Fintype.card K=r →
      ∀ a : Kˣ,(∀ u : Kˣ,u∈Subgroup.zpowers a) →
        let C := traceCode F K a N
        (j≤l-d → Module.finrank F C=1 ∧ minDist C (t^j) ∧
            enum C=1+Polynomial.C (q-1)*Polynomial.X^(t^j)) ∧
        (l-d<j → Module.finrank F C=t^(j-(l-d)) ∧
          enum C=∑ w∈Finset.range (t^(r-l+d)+1),
            Polynomial.C (Nat.choose (t^(j-(l-d))) w)*Polynomial.X^(t^(l-d)*w))

end Audit.A3443s22
