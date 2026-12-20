import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s18

open scoped BigOperators Classical
noncomputable def root (p : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/(p:ℂ))
noncomputable def walsh {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) (lam : F) : ℂ :=
  ∑ x : F,root p^(Q x-Algebra.trace (ZMod p) F (lam*x)).val
def bent (p m : ℕ) [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Prop := ∀ lam : F,‖walsh Q lam‖=(p:ℝ)^((m:ℝ)/2)
noncomputable def zeros {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Fintype F] [Algebra (ZMod p) F]
    (Q : F → ZMod p) : Finset F :=
  Finset.univ.filter (fun x => x≠0 ∧ Q x=0)
noncomputable def traceMap (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (D : Finset F) : F →ₗ[ZMod p] (D → ZMod p) where
  toFun b x := Algebra.trace (ZMod p) F (b*x.val)
  map_add' b c := by ext x; simp [add_mul,map_add]
  map_smul' a b := by
    ext x
    change Algebra.trace (ZMod p) F ((a • b)*x.val)=a • Algebra.trace (ZMod p) F (b*x.val)
    rw [Algebra.smul_mul_assoc,map_smul]
noncomputable def traceCode (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod p) F] (D : Finset F) : Submodule (ZMod p) (D → ZMod p) :=
  LinearMap.range (traceMap p D)
noncomputable def count {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (C : Submodule (ZMod p) (I → ZMod p)) (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : C => hammingNorm u.val=w)).card
def tWeights {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (C : Submodule (ZMod p) (I → ZMod p)) (t : ℕ) : Prop :=
  ((Finset.Icc 1 (Fintype.card I)).filter (fun w => count C w≠0)).card=t
noncomputable def distribution {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (C : Submodule (ZMod p) (I → ZMod p)) : Multiset ℚ :=
  (Finset.univ : Finset C).val.map (fun u => (hammingNorm u.val:ℚ))
def reps (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F] (D R : Finset F) : Prop :=
  (∀ x : F,x∈D ↔ ∃ (a : ZMod p) (z : F),a≠0 ∧ z∈R ∧ x=algebraMap (ZMod p) F a*z) ∧
  (∀ z∈R,∀ w∈R,z≠w → ∀ a : ZMod p,a≠0 → z≠algebraMap (ZMod p) F a*w)
noncomputable def printed (p m : ℕ) : Multiset ℚ :=
  Multiset.replicate 1 (0:ℚ)+
  Multiset.replicate ((p-1)*(p^(m-1)+p^((m-1)/2))/2)
    ((p:ℚ)^((m:ℤ)-2)-(p:ℚ)^(((m:ℤ)-3)/2))+
  Multiset.replicate (p^(m-1)-1) ((p:ℚ)^((m:ℤ)-2))+
  Multiset.replicate ((p-1)*(p^(m-1)-p^((m-1)/2))/2)
    ((p:ℚ)^((m:ℤ)-2)+(p:ℚ)^(((m:ℤ)-3)/2))
def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime],Odd p → 0 < m → Odd m →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],Fintype.card F=p^m →
    ∀ (Q : QuadraticForm (ZMod p) F),bent p m Q →
      ∀ R : Finset F,reps p (zeros Q) R →
      R.card=(p^(m-1)-1)/(p-1) ∧ Module.finrank (ZMod p) (traceCode p R)=m ∧
      tWeights (traceCode p R) 3 ∧ distribution (traceCode p R)=printed p m

end Audit.A3140s18
