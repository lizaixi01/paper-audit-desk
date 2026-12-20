import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3491s5

open BigOperators Finset Classical
abbrev Character (G : Type) [AddCommGroup G] := Additive (AddChar G Circle)
def charValue {G : Type} [AddCommGroup G] (c : Character G) (x : G) : ℂ :=
  ((Additive.toMul c x : Circle):ℂ)
private theorem characterFinite (G : Type) [AddCommGroup G] [Fintype G] : Finite (Character G) := by
  have pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  let R := {z : ℂ // z^Fintype.card G=1}
  have hR : Finite R := by
    have hn : (Polynomial.X^Fintype.card G-Polynomial.C 1 : Polynomial ℂ)≠0 := by
      intro h
      have hd := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_X_pow_sub_C,Polynomial.natDegree_zero] at hd
      omega
    have hsub : {z : ℂ | z^Fintype.card G=1} ⊆
        ((Polynomial.X^Fintype.card G-Polynomial.C 1 : Polynomial ℂ).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
      exact sub_eq_zero.mpr hz
    exact Set.Finite.to_subtype (Set.Finite.subset (Finset.finite_toSet _) hsub)
  let embed : Character G → (G → R) := fun c x =>
    ⟨charValue c x,by
      simp only [charValue]
      have hp : ∀ (z : Circle) (k : ℕ),((z:ℂ)^k)=((z^k:Circle):ℂ) := by
        intro z k
        induction k with
        | zero => rfl
        | succ m ih => rw [pow_succ,pow_succ,ih]; rfl
      rw [hp,← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero,AddChar.map_zero_eq_one]
      rfl⟩
  exact Finite.of_injective embed (by
    intro a b h
    apply Additive.toMul.injective
    ext x
    exact congrArg (fun f => (f x).val) h)
noncomputable def dualType (G : Type) [AddCommGroup G] [Fintype G] : Fintype (Character G) :=
  @Fintype.ofFinite _ (characterFinite G)
def dissociated {G : Type} [AddCommGroup G] (Gamma D : Finset (Character G)) : Prop :=
  ∀ k : ℕ,1≤k → ∀ t : Character G,
    ((D.powerset ×ˢ D.powerset).filter (fun ab =>
      Disjoint ab.1 ab.2 ∧ (ab.1∪ab.2).card=k ∧
      (∑ a∈ab.1,a)-(∑ b∈ab.2,b)∈Gamma.image (·+t))).card≤2^k
def dimIs {G : Type} [AddCommGroup G] (Gamma D : Finset (Character G)) (r : ℕ) : Prop :=
  (∃ S⊆D,dissociated Gamma S ∧ S.card=r) ∧
  (∀ T⊆D,dissociated Gamma T → T.card≤r)
def span {G : Type} [AddCommGroup G] (L : Finset (Character G)) : Set (Character G) :=
  {x | ∃ e : Character G → ℤ,
    (∀ l∈L,e l=-1 ∨ e l=0 ∨ e l=1) ∧ x=∑ l∈L,e l • l}
def covered {G : Type} [AddCommGroup G] (d : ℝ) (Gamma S : Finset (Character G)) : Prop :=
  ∃ L : Finset (Character G),(L.card:ℝ)≤d ∧
    ∀ s∈S,∃ a∈Gamma,∃ b∈Gamma,∃ x∈span L,s=a-b+x
def claim_1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (Gamma D : Finset (Character G)) (r : ℕ),
    (∀ x∈Gamma,-x∈Gamma) → dimIs Gamma D r →
    letI : Fintype (Character G) := dualType G
    ∃ U V : Finset (Character G),Disjoint U V ∧ U∪V=Finset.univ ∧
      covered (2*(r:ℝ)) Gamma U ∧ ∀ x∈V,dimIs Gamma (insert x D) (r+1)

end Audit.A3491s5
