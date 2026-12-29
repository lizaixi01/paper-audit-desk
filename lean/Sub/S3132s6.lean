import Mathlib
import Audit.A3132
import Audit.A3132s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3132s6

open Audit.A3132 Finset
private abbrev Pm (n : ℕ) := Equiv.Perm (Fin n)
private abbrev Space (n : ℕ) := Fin 3 → Pm n
private abbrev Rel3 (n : ℕ) := doubleCosetSetoid (Space n) (diagSubgroup 3 n) (diagSubgroup 3 n)

private def act3 (n : ℕ) : MulAction (Pm n × Pm n) (Space n) where
  smul p x i := p.1 * x i * p.2⁻¹
  one_smul x := by funext i; change (1 : Pm n) * x i * (1 : Pm n)⁻¹ = _; simp
  mul_smul p q x := by
    funext i
    change (p.1*q.1)*x i*(p.2*q.2)⁻¹ = p.1*(q.1*x i*q.2⁻¹)*p.2⁻¹
    group

private theorem pairForm {n : ℕ} {x y : Space n} :
    (Rel3 n).r x y ↔ ∃ a b : Pm n, ∀ i, y i = a * x i * b := by
  constructor
  · rintro ⟨f,⟨a,hf⟩,g,⟨b,hg⟩,rfl⟩
    refine ⟨a,b,fun i => ?_⟩
    change f i * x i * g i = _
    rw [hf,hg]
  · rintro ⟨a,b,h⟩
    exact ⟨fun _ => a, ⟨a,fun _ => rfl⟩,fun _ => b, ⟨b,fun _ => rfl⟩,funext h⟩

private theorem orbitEq (n : ℕ) :
    letI := act3 n
    MulAction.orbitRel (Pm n × Pm n) (Space n) = Rel3 n := by
  letI := act3 n
  apply Setoid.ext
  intro x y
  rw [show (Rel3 n).r x y ↔ (Rel3 n).r y x from
    ⟨(Rel3 n).iseqv.symm,(Rel3 n).iseqv.symm⟩,pairForm]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨a,b⁻¹,fun _ => rfl⟩
  · rintro ⟨a,b,h⟩
    refine ⟨(a,b⁻¹),?_⟩
    funext i
    change a * y i * (b⁻¹)⁻¹ = x i
    rw [inv_inv,h]

private def unpack3 (n : ℕ) : (Pm n × Pm n × Pm n) ≃ Space n where
  toFun t := ![t.1,t.2.1,t.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private def kernel3 {n : ℕ} (a b x y z : Pm n) : ℚ :=
  gDelta (a*x*b*x⁻¹) * gDelta (a*y*b*y⁻¹) * gDelta (a*z*b*z⁻¹)

private theorem fixed3 {n : ℕ} (a b : Pm n) :
    letI := act3 n
    (Nat.card (MulAction.fixedBy (Space n) (a,b⁻¹)) : ℚ) =
      ∑ x : Pm n, ∑ y : Pm n, ∑ z : Pm n, kernel3 a b x y z := by
  classical
  letI := act3 n
  let pred (f : Space n) := (a,b⁻¹) • f = f
  have ind (x y z : Pm n) :
      (if pred (unpack3 n (x,y,z)) then (1:ℚ) else 0) = kernel3 a b x y z := by
    have e : pred (unpack3 n (x,y,z)) ↔ a*x*b = x ∧ a*y*b = y ∧ a*z*b = z := by
      change (fun i => a * (unpack3 n (x,y,z)) i * (b⁻¹)⁻¹) = _ ↔ _
      rw [inv_inv]
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
      · rintro ⟨hx,hy,hz⟩
        funext i
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
    simp only [kernel3, gDelta, mul_inv_eq_one, e]
    split_ifs <;> simp_all only [mul_one,zero_mul,mul_zero] <;> tauto
  change (Nat.card {x : Space n // pred x} : ℚ) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole]
  rw [← Equiv.sum_comp (unpack3 n), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun z _ => ind x y z))

private def raw (n : ℕ) : ℚ := 1 / (n.factorial : ℚ)^2 *
  ∑ a : Pm n, ∑ b : Pm n, ∑ x : Pm n, ∑ y : Pm n, ∑ z : Pm n, kernel3 a b x y z

private theorem anchor (n : ℕ) : (Z_colored 3 n : ℚ) = raw n := by
  classical
  letI := act3 n
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (Pm n × Pm n) (Space n)
  have e : (∑ p : Pm n × Pm n, (Nat.card (MulAction.fixedBy (Space n) p) : ℚ)) =
      (Z_colored 3 n : ℚ) * (n.factorial : ℚ)^2 := by
    have orbits : Fintype.card (Quotient (MulAction.orbitRel (Pm n × Pm n) (Space n))) =
        Z_colored 3 n := by
      rw [← Nat.card_eq_fintype_card,orbitEq]
      rfl
    have card : Fintype.card (Pm n × Pm n) = (n.factorial)^2 := by
      simp [Pm,Fintype.card_perm,pow_two]
    rw [orbits,card] at burn
    simp only [Nat.card_eq_fintype_card]
    exact_mod_cast burn
  have pos : (n.factorial : ℚ) ≠ 0 := by positivity
  unfold raw
  rw [one_div,← div_eq_inv_mul,eq_div_iff (pow_ne_zero 2 pos),← e,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Equiv.inv (Pm n))]
  exact sum_congr rfl (fun b _ => fixed3 a b)

private def normalize3 {n : ℕ} (f : Space n) : TripleOne n :=
  let a := f 1 * (f 0)⁻¹
  let b := f 2 * (f 0)⁻¹
  ⟨((a*b)⁻¹,a,b),by dsimp; group⟩

private def pick3 {n : ℕ} (p : TripleOne n) : Space n := ![1,p.1.2.1,p.1.2.2]

private theorem normRespects {n : ℕ} {x y : Space n} (h : (Rel3 n).r x y) :
    (conjTripleSetoid n).r (normalize3 x) (normalize3 y) := by
  obtain ⟨a,b,e⟩ := pairForm.mp h
  refine ⟨a,?_,?_,?_⟩ <;> simp only [normalize3,e] <;> group

private theorem pickRespects {n : ℕ} {p q : TripleOne n} (h : (conjTripleSetoid n).r p q) :
    (Rel3 n).r (pick3 p) (pick3 q) := by
  obtain ⟨a,_,e,f⟩ := h
  refine pairForm.mpr ⟨a,a⁻¹,?_⟩
  intro i
  fin_cases i
  · change (1 : Pm n) = a * 1 * a⁻¹
    group
  · exact e
  · exact f

private theorem unpick {n : ℕ} (p : TripleOne n) : normalize3 (pick3 p) = p := by
  obtain ⟨⟨u,v,w⟩,h⟩ := p
  change u*v*w = 1 at h
  have he : u = (v*w)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv,← mul_assoc,h]
  apply Subtype.ext
  change (((v*1⁻¹)*(w*1⁻¹))⁻¹,v*1⁻¹,w*1⁻¹) = (u,v,w)
  simp [he]

private def quotient3 (n : ℕ) : Quotient (Rel3 n) ≃ Quotient (conjTripleSetoid n) where
  toFun := Quotient.lift (fun f => Quotient.mk (conjTripleSetoid n) (normalize3 f))
    (fun _ _ h => Quotient.sound (normRespects h))
  invFun := Quotient.lift (fun p => Quotient.mk (Rel3 n) (pick3 p))
    (fun _ _ h => Quotient.sound (pickRespects h))
  left_inv q := by
    refine Quotient.inductionOn q (fun x => ?_)
    change Quotient.mk (Rel3 n) (pick3 (normalize3 x)) = Quotient.mk (Rel3 n) x
    symm
    refine Quotient.sound (pairForm.mpr ⟨1,(x 0)⁻¹,?_⟩)
    intro i
    fin_cases i
    · change 1 = 1*x 0*(x 0)⁻¹
      group
    · exact (by change x 1*(x 0)⁻¹ = 1*x 1*(x 0)⁻¹; rw [one_mul])
    · exact (by change x 2*(x 0)⁻¹ = 1*x 2*(x 0)⁻¹; rw [one_mul])
  right_inv q := by
    refine Quotient.inductionOn q (fun p => ?_)
    change Quotient.mk (conjTripleSetoid n) (normalize3 (pick3 p)) = Quotient.mk (conjTripleSetoid n) p
    rw [unpick]

private def reduced (n : ℕ) : ℚ := 1 / (n.factorial : ℚ)^2 *
  ∑ b : Pm n, ∑ x : Pm n, ∑ y : Pm n, ∑ z : Pm n,
    gDelta (x*b⁻¹*x⁻¹*y*b*y⁻¹) * gDelta (x*b⁻¹*x⁻¹*z*b*z⁻¹)

private theorem removeLeft (n : ℕ) : raw n = reduced n := by
  unfold raw reduced
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  let v := x*b⁻¹*x⁻¹
  have cond (a : Pm n) : a*x*b*x⁻¹ = 1 ↔ a = v := by
    dsimp [v]
    rw [mul_inv_eq_one,← eq_mul_inv_iff_mul_eq,← eq_mul_inv_iff_mul_eq]
  rw [sum_eq_single v]
  · have e : gDelta (v*x*b*x⁻¹) = 1 := by simp [gDelta,cond]
    unfold kernel3
    rw [e,one_mul]
  · intro a _ ha
    have e : gDelta (a*x*b*x⁻¹) = 0 := by simp [gDelta,cond,ha]
    simp [kernel3,e]
  · simp

private def two (n : ℕ) : ℚ := 1 / (n.factorial : ℚ) *
  ∑ a : Pm n, ∑ y : Pm n, ∑ z : Pm n,
    gDelta (a*y*a⁻¹*y⁻¹) * gDelta (a*z*a⁻¹*z⁻¹)

private def three (n : ℕ) : ℚ := 1 / (n.factorial : ℚ) *
  ∑ a : Pm n, ∑ x : Pm n, ∑ y : Pm n, ∑ z : Pm n,
    gDelta (a*y*a⁻¹*y⁻¹) * gDelta (a*z*a⁻¹*z⁻¹) * gDelta (x*y*z)

private def allThree (n : ℕ) : ℚ := 1 / (n.factorial : ℚ) *
  ∑ a : Pm n, ∑ x : Pm n, ∑ y : Pm n, ∑ z : Pm n,
    gDelta (a*x*a⁻¹*x⁻¹) * gDelta (a*y*a⁻¹*y⁻¹) * gDelta (a*z*a⁻¹*z⁻¹) * gDelta (x*y*z)

private theorem insertOne (n : ℕ) : two n = three n := by
  unfold two three
  congr 1
  apply sum_congr rfl
  intro a _
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have cond (x : Pm n) : x*y*z = 1 ↔ x = (y*z)⁻¹ := by
    rw [mul_assoc,mul_eq_one_iff_eq_inv]
  rw [sum_eq_single (y*z)⁻¹]
  · simp [gDelta,cond]
  · intro x _ hx
    simp only [gDelta,cond,if_neg hx,mul_zero]
  · simp

theorem solution : Audit.A3132.claim_6 ↔ Audit.A3132s6.claim_1 := by
  change (∀ n : ℕ, (Z_colored 3 n : ℚ) = raw n ∧ (Z_colored 3 n : ℚ) = two n ∧
      (Z_colored 3 n : ℚ) = allThree n ∧ Z_colored 3 n = Nat.card (Quotient (conjTripleSetoid n))) ↔
    (∀ n : ℕ, raw n = reduced n ∧ raw n = two n ∧ two n = three n ∧ three n = allThree n)
  constructor
  · intro h n
    obtain ⟨ha,hb,hc,_⟩ := h n
    exact ⟨removeLeft n,ha.symm.trans hb,insertOne n,(insertOne n).symm.trans (hb.symm.trans hc)⟩
  · intro h n
    obtain ⟨_,hb,hc,hd⟩ := h n
    have count := (anchor n).trans hb
    exact ⟨anchor n,count,(count.trans hc).trans hd,Nat.card_congr (quotient3 n)⟩

end Sub.S3132s6
