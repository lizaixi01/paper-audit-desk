import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s21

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
  ∀ p s m N : ℕ,p.Prime → 0 < s → 0 < m → 1 < N → N∣(p^s)^m-1 →
    Nat.gcd (((p^s)^m-1)/(p^s-1)) N=4 →
    ∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K] [DecidableEq K] [Algebra F K],
      Fintype.card F=p^s → Fintype.card K=(p^s)^m → ∀ a : Kˣ,(∀ u : Kˣ,u∈Subgroup.zpowers a) →
      let q := p^s
      let r := q^m
      let sr := Nat.sqrt r
      let C := traceCode F K a N
      (p%4=1 →
        ∃ (u v : ℤ) (w1 w2 w3 w4 : ℕ),
          (q^(m/2):ℤ)=u^2+4*v^2 ∧ u ≡ 1 [ZMOD 4] ∧ Int.gcd u p=1 ∧
          (w1:ℤ)*(N*q:ℤ)=((q-1:ℕ):ℤ)*((r:ℤ)+(sr:ℤ)+2*u*(q^(m/4):ℤ)) ∧
          (w2:ℤ)*(N*q:ℤ)=((q-1:ℕ):ℤ)*((r:ℤ)+(sr:ℤ)-2*u*(q^(m/4):ℤ)) ∧
          (w3:ℤ)*(N*q:ℤ)=((q-1:ℕ):ℤ)*((r:ℤ)-(sr:ℤ)+4*v*(q^(m/4):ℤ)) ∧
          (w4:ℤ)*(N*q:ℤ)=((q-1:ℕ):ℤ)*((r:ℤ)-(sr:ℤ)-4*v*(q^(m/4):ℤ)) ∧
          Module.finrank F C=m ∧ enum C=
            1+Polynomial.C ((r-1)/4)*Polynomial.X^w1+
              Polynomial.C ((r-1)/4)*Polynomial.X^w2+
              Polynomial.C ((r-1)/4)*Polynomial.X^w3+
              Polynomial.C ((r-1)/4)*Polynomial.X^w4) ∧
      (p%4=3 →
        let w1 := (q-1)*(r-sr)/(N*q)
        let w2 := (q-1)*(r+3*sr)/(N*q)
        Module.finrank F C=m ∧ enum C=
          1+Polynomial.C (3*(r-1)/4)*Polynomial.X^w1+Polynomial.C ((r-1)/4)*Polynomial.X^w2)

end Audit.A3443s21
