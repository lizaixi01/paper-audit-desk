import Mathlib
import Audit.A1766

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8094

open Audit.A1766
variable {d q : ℕ}

def fixed (d : ℕ) (s : Fin q) : WordTail d q ≃ FiberWords d q s where
  toFun x := ⟨(s,x),rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.property.symm rfl)

abbrev Change (x : WordTail d q) := Σ i : Fin d, {v : Fin q // v ≠ x i}

def edit (x : WordTail d q) (a : Change x) : {y : WordTail d q // differOne x y} :=
  ⟨Function.update x a.1 a.2.val, a.1,by simpa using a.2.property.symm,
    fun j e => (Function.update_of_ne e _ _).symm⟩

theorem neighbors (x : WordTail d q) : Function.Bijective (edit x) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e : Function.update x i a.val = Function.update x j b.val :=
      congrArg Subtype.val h
    have ij : i=j := by
      by_contra ne
      have u := congrFun e i
      rw [Function.update_self,Function.update_of_ne ne] at u
      exact a.property u
    subst j
    have eq : a=b := by
      apply Subtype.ext
      simpa using congrFun e i
    rw [eq]
  · rintro ⟨y,h⟩
    obtain ⟨i,ne,rest⟩ := h
    refine ⟨⟨i,⟨y i,ne.symm⟩⟩,Subtype.ext ?_⟩
    change Function.update x i (y i)=y
    funext j
    by_cases e : j=i
    · subst j;simp
    · rw [Function.update_of_ne e,rest j e]

theorem prove_claim_1 : Audit.A1766.claim_1 := by
  intro d q s _
  refine ⟨⟨fixed d s,fun x y => by simp [fixed,hammingAdjacent]⟩,?_,?_⟩
  · rw [Nat.card_prod,Nat.card_fin,Nat.card_congr (fixed d s)]
  · intro x
    rw [←Nat.card_congr (Equiv.ofBijective (edit x) (neighbors x))]
    simp [Change,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_subtype_compl]

end Sub.S8094
