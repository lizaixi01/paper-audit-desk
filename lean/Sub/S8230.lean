import Mathlib
import Audit.A3749

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8230

open Audit.A3749

open Finset
open scoped Pointwise

variable {F : Type} [Field F] [DecidableEq F] {A S T X Y : Finset F} {K : ℝ} {m n : ℕ} {x y : F}

theorem auditProd (S T : Finset F) : auditMul S T = S*T := by
  ext z
  simp only [auditMul,mem_image,Prod.exists,mem_mul]
  aesop

theorem auditSum (S T : Finset F) : auditAdd S T = S+T := by
  ext z
  simp only [auditAdd,mem_image,Prod.exists,mem_add]
  aesop

theorem auditDiff (S T : Finset F) : auditSub S T = S-T := by
  ext z
  simp only [auditSub,mem_image,Prod.exists,mem_sub]
  aesop

structure SmallProd (A : Finset F) (K : ℝ) : Prop where
  unit : 1 ∈ A
  one : 1 ≤ K
  bound : (((A*A)-(A*A)).card:ℝ) ≤ K * A.card

theorem SmallProd.nonempty (h : SmallProd A K) : A.Nonempty := ⟨1,h.unit⟩

theorem SmallProd.base (h : SmallProd A K) : 1 ≤ 2*K := by linarith [h.one]

theorem SmallProd.sub (h : SmallProd A K) : A ⊆ A*A := by
  intro a ha
  exact mem_mul.mpr ⟨a,ha,1,h.unit,mul_one _⟩

theorem SmallProd.difference (h : SmallProd A K) :
    ((A-A).card:ℝ) ≤ K * A.card :=
  (Nat.cast_le.mpr (card_le_card (sub_subset_sub h.sub h.sub))).trans h.bound

-- Maintain a power of 2K as the bound on the number of translates.
-- Measuring S-A allows the centers to be chosen inside S itself.
def Thin (A : Finset F) (K : ℝ) (n : ℕ) (S : Finset F) : Prop :=
  ((S-A).card:ℝ) ≤ (2*K)^n * A.card

def Loose (A : Finset F) (K : ℝ) (n : ℕ) (S : Finset F) : Prop :=
  ∃ X : Finset F, (X.card:ℝ) ≤ (2*K)^n ∧ S ⊆ X + (A-A)

theorem Thin.mono (h : Thin A K n T) (hs : S ⊆ T) : Thin A K n S :=
  (Nat.cast_le.mpr (card_le_card (sub_subset_sub hs (Subset.refl A)))).trans h

theorem Thin.raise (h : Thin A K n T) (hk : 1 ≤ 2*K) (hn : n ≤ m) : Thin A K m T :=
  le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk hn) (by positivity))

theorem Thin.centers (h : Thin A K n S) (ha : A.Nonempty) :
    ∃ X ⊆ S, (X.card:ℝ) ≤ (2*K)^n ∧ S ⊆ X + (A-A) := by
  have he : -A - -A = A-A := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_neg.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_neg.mp hv
      exact mem_sub.mpr ⟨b,hb,a,ha,(neg_sub_neg _ _).symm⟩
    intro hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨-v,mem_neg.mpr ⟨_,hv,rfl⟩,-u,mem_neg.mpr ⟨_,hu,rfl⟩,neg_sub_neg _ _⟩
  have hb : ((S + -A).card:ℝ) ≤ (2*K)^n * (-A).card := by
    rw [← sub_eq_add_neg,card_neg]
    exact h
  simpa only [he] using ruzsa_covering_add ha.neg hb

theorem Thin.loose (h : Thin A K n S) (ha : A.Nonempty) : Loose A K n S := by
  obtain ⟨X,_,hx,hs⟩ := h.centers ha
  exact ⟨X,hx,hs⟩

theorem SmallProd.prodThin (h : SmallProd A K) : Thin A K 1 (A*A) := by
  apply le_trans (Nat.cast_le.mpr (card_le_card (sub_subset_sub (Subset.refl (A*A)) h.sub)))
  apply h.bound.trans
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (by linarith [h.one]) (by positivity)

theorem SmallProd.pluennecke (h : SmallProd A K) (u v : ℕ) :
    ((u • A - v • A).card:ℝ) ≤ (2*K)^(u+v) * A.card := by
  have hp : (0:ℝ) < A.card := Nat.cast_pos.mpr h.nonempty.card_pos
  have hu := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub h.nonempty A u v)
  push_cast at hu
  apply hu.trans
  have hd : ((A-A).card:ℝ) / A.card ≤ 2*K :=
    ((div_le_iff₀ hp).mpr h.difference).trans (by linarith [h.one])
  gcongr

theorem SmallProd.double (h : SmallProd A K) : Thin A K 5 ((A-A)+(A-A)) := by
  have hs : ((A-A)+(A-A))-A ⊆ (2:ℕ) • A - (3:ℕ) • A := by
    rw [show (3:ℕ) = 2+1 by decide,add_smul,one_smul,two_smul]
    intro z hz
    obtain ⟨s,hs,e,he,rfl⟩ := mem_sub.mp hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hs
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hu
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp hv
    exact mem_sub.mpr ⟨a+c,mem_add.mpr ⟨_,ha,_,hc,rfl⟩,b+d+e,
      mem_add.mpr ⟨_,mem_add.mpr ⟨_,hb,_,hd,rfl⟩,_,he,rfl⟩,by ring⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (h.pluennecke 2 3)

theorem Thin.translate (h : Thin A K n S) (hx : (X.card:ℝ) ≤ (2*K)^m) :
    Thin A K (m+n) (X+S) := by
  have hs : X+S-A ⊆ X+(S-A) := by
    intro z hz
    obtain ⟨s,hs,a,ha,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,u,hu,rfl⟩ := mem_add.mp hs
    exact mem_add.mpr ⟨_,hx,_,mem_sub.mpr ⟨_,hu,_,ha,rfl⟩,by ring⟩
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_add_le)
  rw [Nat.cast_mul] at hc
  apply hc.trans
  rw [pow_add,mul_assoc]
  exact mul_le_mul hx h (by positivity) ((Nat.cast_nonneg _).trans hx)

theorem smallJoin {α : Type} {X Y Z : Finset α} (hx : (X.card:ℝ) ≤ (2*K)^m)
    (hy : (Y.card:ℝ) ≤ (2*K)^n) (hz : Z.card ≤ X.card * Y.card) :
    (Z.card:ℝ) ≤ (2*K)^(m+n) := by
  rw [pow_add]
  refine (Nat.cast_le.mpr hz).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hx hy (by positivity) ((Nat.cast_nonneg _).trans hx)

theorem Loose.add (hs : Loose A K m S) (ht : Loose A K n T) (h : SmallProd A K) :
    Thin A K (m+n+5) (S+T) := by
  obtain ⟨X,hX,hs⟩ := hs
  obtain ⟨Y,hY,ht⟩ := ht
  apply (h.double.translate (smallJoin hX hY card_add_le)).mono
  rw [add_add_add_comm]
  exact add_subset_add hs ht

theorem Loose.sub (hs : Loose A K m S) (ht : Loose A K n T) (h : SmallProd A K) :
    Thin A K (m+n+5) (S-T) := by
  obtain ⟨X,hX,hs⟩ := hs
  obtain ⟨Y,hY,ht⟩ := ht
  apply (h.double.translate (smallJoin hX hY card_sub_le)).mono
  intro z hz
  obtain ⟨s,h₁,t,h₂,rfl⟩ := mem_sub.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (hs h₁)
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp (ht h₂)
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
  exact mem_add.mpr ⟨_,mem_sub.mpr ⟨_,ha,_,hc,rfl⟩,_,
    mem_add.mpr ⟨_,hb,_,mem_sub.mpr ⟨_,hv,_,hu,rfl⟩,rfl⟩,by ring⟩

theorem scaleMember (x : F) (ha : y ∈ A) : x*y ∈ auditDilate A x :=
  mem_image.mpr ⟨_,ha,rfl⟩

theorem SmallProd.scalar (h : SmallProd A K) (hx : x ∈ A) :
    Thin A K 1 (auditDilate A x) := by
  apply h.prodThin.mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_mul.mpr ⟨_,hx,_,ha,rfl⟩

theorem addScalar (hx : Loose A K m (auditDilate A x)) (hy : Loose A K n (auditDilate A y))
    (h : SmallProd A K) : Thin A K (m+n+5) (auditDilate A (x+y)) := by
  apply (hx.add hy h).mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_add.mpr ⟨_,scaleMember x ha,_,scaleMember y ha,(add_mul _ _ _).symm⟩

theorem subScalar (hx : Loose A K m (auditDilate A x)) (hy : Loose A K n (auditDilate A y))
    (h : SmallProd A K) : Thin A K (m+n+5) (auditDilate A (x-y)) := by
  apply (hx.sub hy h).mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact mem_sub.mpr ⟨_,scaleMember x ha,_,scaleMember y ha,(sub_mul _ _ _).symm⟩

theorem mulScalar (hx : Loose A K m (auditDilate A x)) (hy : Loose A K n (auditDilate A y))
    (h : SmallProd A K) : Thin A K (m+(n+n+5)) (auditDilate A (x*y)) := by
  obtain ⟨X,hX,hs⟩ := hx
  have hc : ((auditDilate X y).card : ℝ) ≤ (2*K)^m := (Nat.cast_le.mpr card_image_le).trans hX
  apply ((hy.sub hy h).translate hc).mono
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,d,hd,he⟩ := mem_add.mp (hs (scaleMember x ha))
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hd
  refine mem_add.mpr ⟨_,scaleMember y hv,_,mem_sub.mpr ⟨_,scaleMember y hs,_,scaleMember y ht,rfl⟩,?_⟩
  linear_combination y*he

theorem inputPower (C K : ℝ) (_hc : 0 < C) (hk : 1 ≤ K) :
    C * K^C ≤ (2*K)^⌈C⌉₊ := by
  have hh : C ≤ (2:ℝ)^⌈C⌉₊ := (Nat.le_ceil C).trans (by
    exact_mod_cast (Nat.lt_two_pow_self (n:=⌈C⌉₊)).le)
  have he := Real.rpow_le_rpow_of_exponent_le hk (Nat.le_ceil C)
  rw [Real.rpow_natCast] at he
  rw [mul_pow]
  exact mul_le_mul hh he (Real.rpow_nonneg (by linarith) _) (by positivity)

theorem outputPower (n : ℕ) (hk : 1 ≤ K) :
    (2*K)^n ≤ (2:ℝ)^n * K^((2:ℝ)^n) := by
  have hh : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have he := Real.rpow_le_rpow_of_exponent_le hk hh
  rw [Real.rpow_natCast] at he
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem fromAudit {C : ℝ} (hc : 0 < C) (hk : 1 ≤ K)
    (hs : auditCovered K C S (auditSub A A)) : Loose A K ⌈C⌉₊ S := by
  obtain ⟨X,hX,he⟩ := hs
  rw [auditDiff,auditSum] at he
  exact ⟨_,hX.trans (inputPower C K hc hk),he⟩

theorem Thin.toAudit (hs : Thin A K m S) (h : SmallProd A K) (he : m ≤ n) :
    auditCovered K ((2:ℝ)^n) S (auditSub A A) := by
  obtain ⟨X,hX,hsub⟩ := (hs.raise h.base he).loose h.nonempty
  exact ⟨X,hX.trans (outputPower n h.one),by rwa [auditDiff,auditSum]⟩

theorem prove_claim_9 : Audit.A3749.claim_9 := by
  refine ⟨2,by norm_num,?_⟩
  intro C D hc hd
  refine ⟨(2:ℝ)^(⌈C⌉₊+(⌈D⌉₊+⌈D⌉₊+5)),by positivity,?_⟩
  intro F _ _ _ A K h1 hk hb
  rw [auditDiff,auditProd] at hb
  have h : SmallProd A K := ⟨h1,hk,hb⟩
  constructor
  · intro x hx
    simpa using (h.scalar hx).toAudit h (le_refl 1)
  intro x y hx hy
  have hx' := fromAudit hc hk hx
  have hy' := fromAudit hd hk hy
  exact ⟨(addScalar hx' hy' h).toAudit h (by omega),
    (subScalar hx' hy' h).toAudit h (by omega),(mulScalar hx' hy' h).toAudit h le_rfl⟩

theorem Thin.cardBound (hs : Thin A K n S) (h : SmallProd A K) :
    (S.card:ℝ) ≤ (2*K)^n * A.card := by
  have hi : S.image (fun x => x-1) ⊆ S-A := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_sub.mpr ⟨_,hv,1,h.unit,rfl⟩
  have he := card_le_card hi
  rw [card_image_of_injective _ sub_left_injective] at he
  exact (Nat.cast_le.mpr he).trans hs

theorem Thin.singleton (v : F) : Thin A K 0 {v} := by
  rw [Thin,singleton_sub,pow_zero,one_mul]
  exact Nat.cast_le.mpr card_image_le

theorem thinSlices (h : SmallProd A K) (hx : (X.card:ℝ) ≤ (2*K)^m)
    (hw : ∀ x ∈ X, Thin A K n (auditDilate A x)) :
    Thin A K (m+n) (X*A) := by
  let U (x : F) := auditDilate A x - A
  have hs : X*A-A ⊆ X.biUnion U := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hu
    exact mem_biUnion.mpr ⟨x,hx,mem_sub.mpr ⟨_,scaleMember x hy,_,hv,rfl⟩⟩
  have hcard := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hcard
  apply hcard.trans
  apply le_trans (b:=∑ _x ∈ X, (2*K)^n * (A.card:ℝ)) (sum_le_sum hw)
  rw [sum_const,nsmul_eq_mul,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (mul_nonneg (pow_nonneg (by linarith [h.one]) _)
    (Nat.cast_nonneg _))

-- Track the size of the whole image as well as uniform bounds for
-- dilations by each of its elements. The exponent is independent of F.
structure PolyBounds (A : Finset F) (K : ℝ) (n : ℕ) (S : Finset F) : Prop where
  image : Thin A K n S
  values : ∀ x ∈ S, Thin A K n (auditDilate A x)

theorem PolyBounds.mono (hb : PolyBounds A K n T) (hs : S ⊆ T) : PolyBounds A K n S :=
  ⟨hb.image.mono hs,fun x hx => hb.values x (hs hx)⟩

theorem PolyBounds.add (hs : PolyBounds A K m S) (ht : PolyBounds A K n T)
    (h : SmallProd A K) : PolyBounds A K (m+n+5) (S+T) := by
  refine ⟨(hs.image.loose h.nonempty).add (ht.image.loose h.nonempty) h,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  exact addScalar ((hs.values _ hx).loose h.nonempty) ((ht.values _ hy).loose h.nonempty) h

theorem PolyBounds.timesVar (hs : PolyBounds A K n S) (h : SmallProd A K) :
    PolyBounds A K (n+n+7+5) (S*A) := by
  obtain ⟨X,hX,hcard,hsub⟩ := hs.image.centers h.nonempty
  have h₁ := thinSlices h hcard (fun _ hx => hs.values _ (hX hx))
  have h₂ := h.prodThin.loose h.nonempty
  have h₃ := (h₂.sub h₂ h).loose h.nonempty
  constructor
  · apply ((h₁.loose h.nonempty).add h₃ h).mono
    intro z hz
    obtain ⟨s,h₄,a,ha,rfl⟩ := mem_mul.mp hz
    obtain ⟨x,hx,d,hd,rfl⟩ := mem_add.mp (hsub h₄)
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
    exact mem_add.mpr ⟨_,mem_mul.mpr ⟨_,hx,_,ha,rfl⟩,_,
      mem_sub.mpr ⟨_,mem_mul.mpr ⟨_,hu,_,ha,rfl⟩,_,mem_mul.mpr ⟨_,hv,_,ha,rfl⟩,rfl⟩,by ring⟩
  intro z hz
  obtain ⟨s,h₄,a,ha,rfl⟩ := mem_mul.mp hz
  exact (mulScalar ((hs.values s h₄).loose h.nonempty)
    ((h.scalar ha).loose h.nonempty) h).raise h.base (by omega)

theorem scalarInteger (z : ℤ) :
    ∃ n : ℕ, ∀ (F : Type) [Field F] [DecidableEq F] (A : Finset F) (K : ℝ),
      SmallProd A K → Thin A K n (auditDilate A (z:F)) := by
  induction z using Int.induction_on with
  | zero =>
    refine ⟨0,?_⟩
    intro F _ _ A K _
    apply (Thin.singleton (0:F)).mono
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    simp
  | succ i ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1+5,?_⟩
    intro F _ _ A K h
    rw [Int.cast_add,Int.cast_one]
    exact addScalar ((hn _ A K h).loose h.nonempty) ((h.scalar h.unit).loose h.nonempty) h
  | pred i ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1+5,?_⟩
    intro F _ _ A K h
    rw [Int.cast_sub,Int.cast_one]
    exact subScalar ((hn _ A K h).loose h.nonempty) ((h.scalar h.unit).loose h.nonempty) h

open MvPolynomial

theorem polynomialUniform {r : ℕ} (P : MvPolynomial (Fin r) ℤ) :
    ∃ n : ℕ, ∀ (F : Type) [Field F] [DecidableEq F] (A : Finset F) (K : ℝ),
      SmallProd A K → PolyBounds A K n (auditPolynomialImage P A) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    obtain ⟨n,hn⟩ := scalarInteger z
    refine ⟨n,?_⟩
    intro F _ _ A K h
    have hv : PolyBounds A K n {(z:F)} := by
      refine ⟨(Thin.singleton _).raise h.base (Nat.zero_le _),?_⟩
      intro x hx
      rw [mem_singleton.mp hx]
      exact hn F A K h
    apply hv.mono
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    rw [mem_singleton,eval₂_C]
    rfl
  | add P Q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n+5,?_⟩
    intro F _ _ A K h
    apply ((hm F A K h).add (hn F A K h) h).mono
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [eval₂_add]
    exact mem_add.mpr ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,_,mem_image.mpr ⟨v,hv,rfl⟩,rfl⟩
  | mul_X P i hp =>
    obtain ⟨n,hn⟩ := hp
    refine ⟨n+n+7+5,?_⟩
    intro F _ _ A K h
    apply ((hn F A K h).timesVar h).mono
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [eval₂_mul,eval₂_X]
    exact mem_mul.mpr ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,_,(v i).property,rfl⟩

theorem prove_claim_8 : Audit.A3749.claim_8 := by
  intro r P
  obtain ⟨n,hn⟩ := polynomialUniform P
  refine ⟨(2:ℝ)^n,by positivity,?_⟩
  intro F _ _ _ A K _ h1 hk hb
  rw [auditDiff,auditProd] at hb
  have h : SmallProd A K := ⟨h1,hk,hb⟩
  exact ((hn F A K h).image.cardBound h).trans
    (mul_le_mul_of_nonneg_right (outputPower n hk) (Nat.cast_nonneg _))

open Finset

def collisionSum {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) : ℕ :=
  ∑ p ∈ S, ∑ q ∈ S, if f q = f p then 1 else 0

theorem collisionsLower {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β)
    (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) : S.card^2 ≤ T.card * collisionSum S f := by
  let R (y : β) := S.filter fun x => f x = y
  have hc : S.card = ∑ y ∈ T, (R y).card := card_eq_sum_card_fiberwise (f := f) (fun _ => hf _)
  have he : collisionSum S f = ∑ y ∈ T, (R y).card ^ 2 := by
    unfold collisionSum
    rw [← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl
    intro y _
    calc
      _ = ∑ _p ∈ R y, (R y).card := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2, sum_boole, Nat.cast_id]
      _ = _ := by rw [sum_const, smul_eq_mul, sq]
  rw [hc, he]
  exact sq_sum_le_card_mul_sum_sq

def sumProjection {F : Type} [Field F] (x : F) (p : F × F) := p.1 + x*p.2

theorem chargePair {F : Type} [Field F] [DecidableEq F] (U : Finset F) (p q : F × F) :
    (∑ x ∈ U, if sumProjection x q = sumProjection x p then 1 else 0) ≤
      (if q = p then U.card else 0) + 1 := by
  by_cases he : q = p
  · simp [he]
  rw [ite_eq_right he, zero_add, sum_boole, Nat.cast_id]
  apply card_le_one_iff.mpr
  intro x y hx hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  unfold sumProjection at h1 h2
  have hne : q.2 - p.2 ≠ 0 := by
    intro h
    have hq := sub_eq_zero.mp h
    rw [hq] at h1
    exact he (Prod.ext (add_right_cancel h1) hq)
  apply mul_right_cancel₀ hne
  linear_combination h1 - h2

theorem collisionsUpper {F : Type} [Field F] [DecidableEq F] (U : Finset F)
    (S : Finset (F × F)) :
    (∑ x ∈ U, collisionSum S (sumProjection x)) ≤ S.card * (U.card + S.card) := by
  unfold collisionSum
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ S, (U.card + S.card) := by
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      apply (sum_le_sum (fun q _ => chargePair U p q)).trans
      simp [sum_add_distrib, hp]
    _ = _ := by rw [sum_const, smul_eq_mul]

theorem projectBound {F : Type} [Field F] [DecidableEq F] (U : Finset F)
    (S : Finset (F × F)) (T : F → Finset F) (hu : U.Nonempty) (hs : S.Nonempty)
    (ht : ∀ x : F, ∀ p ∈ S, sumProjection x p ∈ T x) :
    ∃ x ∈ U, U.card * S.card ≤ (T x).card * (U.card + S.card) := by
  have hsum : (∑ x ∈ U, U.card * collisionSum S (sumProjection x)) ≤
      ∑ _x ∈ U, S.card * (U.card + S.card) := by
    rw [← mul_sum, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (collisionsUpper U S)
  obtain ⟨x,hx,he⟩ := exists_le_of_sum_le hu hsum
  refine ⟨x,hx, Nat.le_of_mul_le_mul_left ?_ (card_pos.mpr hs)⟩
  calc
    S.card * (U.card * S.card) = U.card * S.card ^ 2 := by ring
    _ ≤ U.card * ((T x).card * collisionSum S (sumProjection x)) :=
      Nat.mul_le_mul_left _ (collisionsLower _ _ _ (ht x))
    _ = (T x).card * (U.card * collisionSum S (sumProjection x)) := by ring
    _ ≤ (T x).card * (S.card * (U.card + S.card)) := Nat.mul_le_mul_left _ he
    _ = _ := by ring

-- A stronger multiplier is useful when the input set has just two
-- points. The projection grows by a factor 4|B|/5 up to density 1/10.
theorem projectGain {m n q t : ℝ} (hm : 0 < m) (hn : 0 < n) (hq : q ≤ 2*m)
    (h : m*n ≤ t*(m+n)) : min (4*n/5) (q/10) ≤ t := by
  by_contra! hbad
  have ht : t < m/5 := by linarith [lt_min_iff.mp hbad |>.2]
  have htm := mul_lt_mul_of_pos_right (lt_min_iff.mp hbad).1 hm
  have htn := mul_lt_mul_of_pos_right ht hn
  linarith

theorem growStep {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A B : Finset F) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ ξ : F, ξ ≠ 0 ∧
      min (4*((A.card : ℝ)*B.card)/5) ((Fintype.card F:ℝ)/10) ≤
        ((A + auditDilate B ξ).card : ℝ) := by
  let U := (univ : Finset F).erase 0
  have hu : U.Nonempty := ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  have hs : (A ×ˢ B).Nonempty := ha.product hb
  let T (x : F) := A + auditDilate B x
  have ht (x : F) (p : F × F) (hp : p ∈ A ×ˢ B) : sumProjection x p ∈ T x := by
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_add.mpr ⟨_,h1,_,mem_image.mpr ⟨p.2,h2,rfl⟩,rfl⟩
  obtain ⟨x,hx,he⟩ := projectBound U (A ×ˢ B) T hu hs ht
  refine ⟨x,(mem_erase.mp hx).1,?_⟩
  have hq : Fintype.card F ≤ 2*U.card := by
    rw [show U.card = Fintype.card F - 1 by
      unfold U
      rw [card_erase_of_mem (mem_univ _), card_univ]]
    have h := Fintype.one_lt_card (α := F)
    omega
  have hp := projectGain (m := U.card) (n := (A ×ˢ B).card)
    (q := Fintype.card F) (t := (T x).card)
    (by exact_mod_cast card_pos.mpr hu) (by exact_mod_cast card_pos.mpr hs)
    (by exact_mod_cast hq) (by exact_mod_cast he)
  rw [card_product, Nat.cast_mul] at hp
  exact hp

open scoped Pointwise

def Represents {L : Type} [Field L] (B : Finset L) (k : ℕ) (D : Finset L) : Prop :=
  ∃ ξ : Fin k → L, (∀ i, ξ i ≠ 0) ∧ ∀ y ∈ D, ∃ w : Fin k → {x : L // x ∈ B},
      (∑ i, (w i).val * ξ i) = y

variable {L : Type} [Field L] {B D E : Finset L} {u v : ℕ}

theorem Represents.one (B : Finset L) : Represents B 1 B := by
  refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
  intro y hy
  exact ⟨fun _ => ⟨y,hy⟩,by simp⟩

variable [DecidableEq L]

theorem Represents.scaled {x : L} (hx : x ≠ 0) : Represents B 1 (auditDilate B x) := by
  refine ⟨fun _ => x,fun _ => hx,?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  exact ⟨fun _ => ⟨a,ha⟩,by simp [mul_comm]⟩

theorem Represents.combine (h : Represents B u D) (h' : Represents B v E) :
    Represents B (u+v) (D+E) := by
  obtain ⟨ξ,hξ,h⟩ := h
  obtain ⟨η,hη,h'⟩ := h'
  refine ⟨Fin.append ξ η,?_,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact hξ _
    intro j
    rw [Fin.append_right]
    exact hη _
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨a,ha⟩ := h _ hx
  obtain ⟨b,hb⟩ := h' _ hy
  exact ⟨Fin.append a b,by simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,ha,hb]⟩

theorem manyRepresented [Fintype L] (B : Finset L) (hb : 2 ≤ B.card) (d : ℕ) :
    ∃ D, Represents B (1+d) D ∧ 2 ≤ D.card ∧
      min ((4*(B.card:ℝ)/5)^d) ((Fintype.card L:ℝ)/10) ≤ (D.card:ℝ) := by
  induction d with
  | zero =>
    refine ⟨B,Represents.one _,hb,?_⟩
    rw [pow_zero]
    exact min_le_of_left_le (by exact_mod_cast (show 1 ≤ B.card by omega))
  | succ d ih =>
    obtain ⟨D,hD,hcard,hsize⟩ := ih
    have hd : D.Nonempty := card_pos.mp (by omega)
    have hB : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,hg⟩ := growStep D B hd hB
    have hm : D.card ≤ (D+auditDilate B x).card :=
      card_le_card_add_right (hB.image _)
    refine ⟨_,hD.combine (Represents.scaled hx),hcard.trans hm,?_⟩
    rcases le_total ((Fintype.card L:ℝ)/10) ((4*(B.card:ℝ)/5)^d) with ht|ht
    · rw [min_eq_right ht] at hsize
      exact min_le_of_right_le (hsize.trans (Nat.cast_le.mpr hm))
    rw [min_eq_left ht] at hsize
    apply le_trans _ hg
    apply min_le_min _ le_rfl
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hsize (by positivity)).trans_eq (by ring)

-- Repeated addition in the prime field fills the whole field once
-- the starting set has density at least one tenth and size at least two.
theorem repeatedSum {p k : ℕ} [Fact p.Prime] {A D : Finset (ZMod p)}
    (hd : Represents A k D) (hc : 2 ≤ D.card) (j : ℕ) :
    ∃ E, Represents A ((j+1)*k) E ∧ min p ((j+1)*(D.card-1)+1) ≤ E.card := by
  have hp : p.Prime := Fact.out
  have hp' := hp.two_le
  induction j with
  | zero =>
    refine ⟨D,by simpa using hd,?_⟩
    rw [zero_add,one_mul]
    omega
  | succ j ih =>
    obtain ⟨E,hE,hcard⟩ := ih
    have hg := ZMod.cauchy_davenport hp (s:=E) (t:=D) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    rw [Nat.succ_mul (j+1) k,Nat.succ_mul (j+1) (D.card-1)]
    exact ⟨_,hE.combine hd,by omega⟩

theorem saturated {p k : ℕ} [Fact p.Prime] {A D : Finset (ZMod p)}
    (hd : Represents A k D) (hc : 2 ≤ D.card) (hl : (p:ℝ)/10 ≤ D.card) :
    Represents A (20*k) univ := by
  obtain ⟨E,hE,hcard⟩ := repeatedSum hd hc 19
  have hu := card_le_univ E
  rw [ZMod.card] at hu
  have hx : p ≤ 10*D.card := by
    have he : (p:ℝ) ≤ 10*D.card := by linarith
    exact_mod_cast he
  have he := eq_univ_of_card E (by rw [ZMod.card];omega)
  rw [he] at hE
  exact hE

theorem gainTarget {p a δ : ℝ} (hp : 1 < p) (ha : 2 ≤ a) (hδ : 0 < δ) (hs : p^δ < a) :
    p ≤ (4*a/5)^(2*⌈1/δ⌉₊) := by
  let d := ⌈1/δ⌉₊
  have he : 1 ≤ δ * (d:ℝ) := (div_le_iff₀' hδ).mp (Nat.le_ceil _)
  have ht : p ≤ (p^δ)^d := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ p)]
    simpa using Real.rpow_le_rpow_of_exponent_le hp.le he
  have hu : a ≤ (4*a/5)^2 := by nlinarith
  rw [pow_mul]
  exact ht.trans (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) (hs.le.trans hu) d)

theorem lengthBounds {δ : ℝ} (hδ : 0 < δ) (hs : δ < 1) :
    1/δ ≤ ((20*(1+2*⌈1/δ⌉₊):ℕ):ℝ) ∧ ((20*(1+2*⌈1/δ⌉₊):ℕ):ℝ) ≤ 100/δ := by
  have hh := Nat.le_ceil (1/δ)
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 1/δ by positivity)
  have he : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
  rw [show (100:ℝ)/δ=100*(1/δ) by ring]
  push_cast
  constructor <;> linarith

theorem prove_claim_10 : Audit.A3749.claim_10 := by
  refine ⟨1,100,by norm_num,by norm_num,?_⟩
  intro δ p _ A hδ h₁ h₂
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hcard : (1:ℝ) < A.card := by
    have := Real.rpow_lt_rpow_of_exponent_lt hp hδ
    rw [Real.rpow_zero] at this
    exact this.trans h₁
  have ha : 2 ≤ A.card := by
    have : 1 < A.card := by exact_mod_cast hcard
    omega
  have hs : δ < 1 := by
    by_contra! h
    have ht := Real.rpow_le_rpow_of_exponent_le hp.le (show 1-δ ≤ 0 by linarith)
    rw [Real.rpow_zero] at ht
    linarith
  obtain ⟨D,hd,hc,hl⟩ := manyRepresented A ha (2*⌈1/δ⌉₊)
  rw [ZMod.card] at hl
  have ht := gainTarget hp (a:=A.card) (by exact_mod_cast ha) hδ h₁
  rw [min_eq_right (le_trans (by linarith : (p:ℝ)/10 ≤ p) ht)] at hl
  obtain ⟨ξ,hξ,hfull⟩ := saturated hd hc hl
  obtain ⟨hb,hb'⟩ := lengthBounds hδ hs
  exact ⟨_,by omega,hb,hb',ξ,hξ,fun y => hfull y (mem_univ _)⟩

end Sub.S8230
