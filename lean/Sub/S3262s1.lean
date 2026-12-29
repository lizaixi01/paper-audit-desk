import Mathlib
import Audit.A3262
import Audit.A3262s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s1

open Audit.A3262 Audit.A3262s1

private theorem asEquiv {A : Type} {P : A × ℤ → Prop} {D : A → Prop}
    (h : ∀ p, P p → D p.1) :
    Function.Bijective (fun p : {x // P x} => (⟨p.val.1,h p.val p.property⟩ : {a // D a})) ↔
    ∃ e : {x // P x} ≃ {a // D a}, ∀ p, (e p).1 = p.1.1 := by
  constructor
  · intro u
    exact ⟨Equiv.ofBijective _ u, fun p => rfl⟩
  · rintro ⟨e,he⟩
    have t : (fun p : {x // P x} => (⟨p.val.1,h p.val p.property⟩ : {a // D a})) = (e : _ → _) :=
      funext fun p => Subtype.ext (he p).symm
    rw [t]
    exact e.bijective

private def projection {V A : Type} (s t : A → V) (g : A → ℤ) (x : V) (l : ℤ) : Prop :=
  (∃ e : {p : A × ℤ // (s p.1,p.2) = (x,l)} ≃ {a : A // s a = x},
    ∀ p, (e p).1 = p.1.1) ∧
  (∃ e : {p : A × ℤ // (t p.1,p.2-g p.1) = (x,l)} ≃ {a : A // t a = x},
    ∀ p, (e p).1 = p.1.1)

private theorem grade (Q : QuiverData) (b : Q.A → Bool) :
    arrowGrade Q {a | b a = true} = gradeInt b := by
  funext a
  by_cases h : b a = true <;> simp [arrowGrade, gradeInt, h]

theorem solution : Audit.A3262.claim_1 ↔ Audit.A3262s1.claim_1 := by
  have left : Audit.A3262.claim_1 ↔ ∀ (Q : QuiverData) (C : Set Q.A)
      (x : Q.V) (l : ℤ), projection Q.s Q.e (arrowGrade Q C) x l := by
    constructor
    · intro h Q C x l
      obtain ⟨f,g⟩ := h Q C x (x,l) rfl
      exact ⟨(asEquiv (A:=Q.A) (P:=fun p => (Q.s p.1,p.2) = (x,l)) (D:=fun a => Q.s a = x)
        (fun _ e => congrArg Prod.fst e)).mp f,
        (asEquiv (A:=Q.A) (P:=fun p => (Q.e p.1,p.2-arrowGrade Q C p.1) = (x,l)) (D:=fun a => Q.e a = x)
        (fun _ e => congrArg Prod.fst e)).mp g⟩
    · rintro h Q C x ⟨y,l⟩ p
      change y = x at p
      subst y
      obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := h Q C x l
      exact ⟨(asEquiv (A:=Q.A) (P:=fun p => (Q.s p.1,p.2) = (x,l)) (D:=fun a => Q.s a = x)
        (fun _ e => congrArg Prod.fst e)).mpr ⟨f,hf⟩,
        (asEquiv (A:=Q.A) (P:=fun p => (Q.e p.1,p.2-arrowGrade Q C p.1) = (x,l)) (D:=fun a => Q.e a = x)
        (fun _ e => congrArg Prod.fst e)).mpr ⟨g,hg⟩⟩
  rw [left]
  constructor
  · intro h V A s t b x l
    let Q : QuiverData := ⟨V,A,s,t⟩
    change projection Q.s Q.e (gradeInt b) x l
    rw [← grade Q b]
    exact h Q _ x l
  · intro h Q C x l
    classical
    let b : Q.A → Bool := fun a => decide (a ∈ C)
    have hb : {a | b a = true} = C := by ext a; simp [b]
    have u := grade Q b
    rw [hb] at u
    rw [u]
    exact h Q.V Q.A Q.s Q.e b x l

end Sub.S3262s1
