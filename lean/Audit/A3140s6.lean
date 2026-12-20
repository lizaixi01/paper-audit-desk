import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3140s6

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
noncomputable def hyperbolic (p m : ℕ) [Fact p.Prime] (j : ℕ) (hj : 2 * j ≤ m) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar
    (fun x => ∑ i : Fin j,x ⟨2*i.val,by omega⟩*x ⟨2*i.val+1,by omega⟩)
    (fun a x => by
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun x x' y => by
      simp only [QuadraticMap.polar,Pi.add_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun a x y => by
      simp only [QuadraticMap.polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
noncomputable def square (p m : ℕ) [Fact p.Prime] (i : Fin m) (s : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  QuadraticMap.ofPolar (fun x => s*(x i)^2)
    (fun a x => by simp only [Pi.smul_apply,smul_eq_mul];ring)
    (fun x x' y => by simp only [QuadraticMap.polar,Pi.add_apply];ring)
    (fun a x y => by simp only [QuadraticMap.polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring)
noncomputable def standardI (p m : ℕ) [Fact p.Prime] (hm : Even m) : QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  hyperbolic p m (m/2) (by obtain ⟨k,rfl⟩:=hm;omega)
noncomputable def standardIII (p m : ℕ) [Fact p.Prime] (hm : Even m) (hm2 : 2 ≤ m) (s : ZMod p) :
    QuadraticForm (ZMod p) (Fin m → ZMod p) :=
  hyperbolic p m ((m-2)/2) (by obtain ⟨k,rfl⟩:=hm;omega)+
    square p m ⟨m-2,by omega⟩ 1+square p m ⟨m-1,by omega⟩ (-s)
def typeI (p m : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) : Prop :=
  ∃ hm : Even m,Q.Equivalent (standardI p m hm)
def typeIII (p m : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (ZMod p) F]
    (Q : QuadraticForm (ZMod p) F) : Prop :=
  ∃ (hm : Even m) (hm2 : 2 ≤ m) (s : ZMod p),¬IsSquare s ∧ Q.Equivalent (standardIII p m hm hm2 s)
noncomputable def printed (p m : ℕ) (e : ℤ) : Multiset ℚ :=
  Multiset.replicate 1 (0:ℚ)+
  Multiset.replicate (((p:ℤ)^(m-1)+e*((p:ℤ)-1)*(p:ℤ)^((m-2)/2)-1).toNat)
    (((p:ℚ)-1)*(p:ℚ)^(m-2))+
  Multiset.replicate ((p-1)*((p:ℤ)^(m-1)-e*(p:ℤ)^((m-2)/2)).toNat)
    (((p:ℚ)-1)*((p:ℚ)^(m-2)+(e:ℚ)*(p:ℚ)^((m-2)/2)))
def claim_1 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime],Odd p → 0 < m → Even m →
    ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F],Fintype.card F=p^m →
    ∀ (Q : QuadraticForm (ZMod p) F),bent p m Q →
    ∀ e : ℤ,((e=1 ∧ typeI p m Q) ∨ (e= -1 ∧ typeIII p m Q)) →
    ((zeros Q).card:ℤ)=(p:ℤ)^(m-1)+e*((p:ℤ)-1)*(p:ℤ)^((m-2)/2)-1 ∧
    Module.finrank (ZMod p) (traceCode p (zeros Q))=m ∧
    tWeights (traceCode p (zeros Q)) 2 ∧ distribution (traceCode p (zeros Q))=printed p m e

end Audit.A3140s6
