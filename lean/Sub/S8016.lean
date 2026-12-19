import Mathlib
import Audit.A4877

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8016

open Audit.A4877

universe w

-- Stability also holds in the reverse direction because both inverses
-- of lambda and inverse conjugations are among the allowed operations.
theorem prove_claim_8 : Audit.A4877.claim_8 := by
  intro T _ B X h
  have hL (a x : T) (hx : x ∈ X) : lamG B.toCircGroup a x ∈ X := by
    simpa only [one_mul,inv_one,mul_one] using h x hx a 1
  have hi (a x : T) (hx : x ∈ X) : lamInv B.toCircGroup a x ∈ X := by
    rw [← lamG_oinv_eq_lamInv]
    exact hL _ _ hx
  have hc (a x : T) (hx : x ∈ X) : a*x*a⁻¹ ∈ X := by
    simpa only [sb_oone_lamG] using h x hx B.oone a
  have hf (a b : T) : (rho B (a,b)).1 ∈ X ↔ b ∈ X := by
    change lamG B.toCircGroup a b ∈ X ↔ _
    exact ⟨fun hx => by simpa only [lam_lamInv] using hi a _ hx,hL a b⟩
  have hs (a b : T) : (rho B (a,b)).2 ∈ X ↔ a ∈ X := by
    change lamInv B.toCircGroup (lamG B.toCircGroup a b)
        ((B.omul a b)⁻¹*a*B.omul a b) ∈ X ↔ _
    constructor
    · intro hx
      have hy := hc (B.omul a b) _ (hL (lamG B.toCircGroup a b) _ hx)
      simpa only [lamInv_lam,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using hy
    · intro hx
      apply hi
      simpa only [inv_inv] using hc (B.omul a b)⁻¹ _ hx
  let R : X × X → X × X := fun p =>
    (⟨(rho B (p.1.val,p.2.val)).1,(hf _ _).mpr p.2.property⟩,
     ⟨(rho B (p.1.val,p.2.val)).2,(hs _ _).mpr p.1.property⟩)
  refine ⟨R,⟨⟨?_,?_⟩,?_,?_,?_⟩,fun _ => ⟨rfl,rfl⟩⟩
  · intro p q he
    have ht : rho B (p.1.val,p.2.val) = rho B (q.1.val,q.2.val) :=
      congrArg (fun r : X × X => (r.1.val,r.2.val)) he
    have he' := rho_inj B ht
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (Subtype.ext (congrArg Prod.snd he'))
  · rintro ⟨x,y⟩
    obtain ⟨⟨a,b⟩,he⟩ := rho_surj B (x.val,y.val)
    have ha := (hs a b).mp (by rw [he]; exact y.property)
    have hb := (hf a b).mp (by rw [he]; exact x.property)
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (Subtype.ext (congrArg Prod.snd he))⟩
  · intro x
    constructor
    · intro y z he
      exact Subtype.ext ((sigma_bij B x.val).1 (congrArg Subtype.val he))
    · intro y
      obtain ⟨b,hb⟩ := (sigma_bij B x.val).2 y.val
      change (rho B (x.val,b)).1 = y.val at hb
      exact ⟨⟨b,(hf x.val b).mp (by rw [hb]; exact y.property)⟩,Subtype.ext hb⟩
  · intro y
    constructor
    · intro x z he
      exact Subtype.ext ((tau_bij B y.val).1 (congrArg Subtype.val he))
    · intro x
      obtain ⟨a,ha⟩ := (tau_bij B y.val).2 x.val
      change (rho B (a,y.val)).2 = x.val at ha
      exact ⟨⟨a,(hs a y.val).mp (by rw [ha]; exact x.property)⟩,Subtype.ext ha⟩
  · rintro ⟨x,y,z⟩
    have hy := ybe B (x.val,y.val,z.val)
    have h₁ := congrArg Prod.fst hy
    have h₂ := congrArg (fun p => p.2.1) hy
    have h₃ := congrArg (fun p => p.2.2) hy
    exact Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))

variable {T : Type w} [Group T] {n : ℕ}

def prefixMul (y : Fin n → T) : ℕ → T
  | 0 => 1
  | k+1 => if h : k < n then prefixMul y k * y ⟨k,h⟩ else prefixMul y k

def undoGuitar (B : SkewLeftBrace T) (y : Fin n → T) (i : Fin n) :=
  lamInv B.toCircGroup (prefixMul y i.val) (y i)

-- Ordinary products along each initial segment of the image agree with
-- the corresponding circle products of the original tuple.
theorem prefixForward (B : SkewLeftBrace T) (x : Fin n → T) (k : ℕ) :
    prefixMul (guitar B n x) k = oprod B x k := by
  induction k with
  | zero => exact (oone_eq_one_of_brace B.toCircGroup B.compat).symm
  | succ k ih =>
    rw [prefixMul,oprod]
    split
    · rw [ih,guitar,mul_lamG_eq]
    · exact ih

theorem prefixBackward (B : SkewLeftBrace T) (y : Fin n → T) (k : ℕ) :
    oprod B (undoGuitar B y) k = prefixMul y k := by
  induction k with
  | zero => exact oone_eq_one_of_brace B.toCircGroup B.compat
  | succ k ih =>
    rw [oprod,prefixMul]
    split
    · rw [ih,undoGuitar,← mul_lamG_eq,lamInv_lam]
    · exact ih

theorem guitarInvertible (B : SkewLeftBrace T) (n : ℕ) : Function.Bijective (guitar B n) := by
  have h₁ : Function.LeftInverse (undoGuitar B) (guitar B n) := by
    intro x
    funext i
    rw [undoGuitar,prefixForward,guitar,lam_lamInv]
  have h₂ : Function.RightInverse (undoGuitar B) (guitar B n) := by
    intro y
    funext i
    rw [guitar,prefixBackward,undoGuitar,lamInv_lam]
  exact ⟨h₁.injective,h₂.surjective⟩

theorem guitarSwap (B : SkewLeftBrace T) (p a b : T) :
    lamG B.toCircGroup p (rho1 B a b) = lamG B.toCircGroup (B.omul p a) b :=
  (lamG_comp_of_brace B p a b).symm

theorem guitarConjugate (B : SkewLeftBrace T) (p a b : T) :
    lamG B.toCircGroup (B.omul p (rho1 B a b)) (rho2 B a b) =
      (lamG B.toCircGroup (B.omul p a) b)⁻¹ * lamG B.toCircGroup p a *
        lamG B.toCircGroup (B.omul p a) b := by
  rw [mul_assoc,eq_inv_mul_iff_mul_eq]
  apply mul_left_cancel (a:=p)
  rw [← mul_assoc,← guitarSwap B p a b,mul_lamG_eq,mul_lamG_eq,
    B.omul_assoc,rho_omul,← mul_assoc,mul_lamG_eq,guitarSwap B p a b,mul_lamG_eq,
    B.omul_assoc]

theorem prefixNext (B : SkewLeftBrace T) (x : Fin n → T) (k : ℕ) (hk : k < n) :
    oprod B x (k+1) = B.omul (oprod B x k) (x ⟨k,hk⟩) := by rw [oprod,dite_eq_left hk]

theorem actionFirst (B : SkewLeftBrace T) (i : Fin n) (hi : i.val+1 < n)
    (x : Fin n → T) : rAct B i hi x i = rho1 B (x i) (x ⟨i.val+1,hi⟩) := by
  simp only [rAct,ite_true,rho_pair]

theorem actionSecond (B : SkewLeftBrace T) (i : Fin n) (hi : i.val+1 < n)
    (x : Fin n → T) : rAct B i hi x ⟨i.val+1,hi⟩ = rho2 B (x i) (x ⟨i.val+1,hi⟩) := by
  simp only [rAct,show i.val+1 ≠ i.val by omega,ite_false,ite_true,rho_pair]

theorem prefixBefore (B : SkewLeftBrace T) (i : Fin n) (hi : i.val+1 < n)
    (x : Fin n → T) (k : ℕ) (hk : k ≤ i.val) :
    oprod B (rAct B i hi x) k = oprod B x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := by omega
    rw [prefixNext _ _ _ hkn,prefixNext _ x _ hkn,ih (by omega)]
    exact congrArg _ (show rAct B i hi x ⟨k,hkn⟩ = x ⟨k,hkn⟩ by
      simp only [rAct,show k ≠ i.val by omega,show k ≠ i.val+1 by omega,ite_false])

theorem prefixAfter (B : SkewLeftBrace T) (i : Fin n) (hi : i.val+1 < n)
    (x : Fin n → T) (k : ℕ) (hk : i.val+2 ≤ k) (hkn : k ≤ n) :
    oprod B (rAct B i hi x) k = oprod B x k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [prefixNext _ _ _ hi,prefixNext _ x _ hi,prefixNext _ _ _ i.isLt,prefixNext _ x _ i.isLt,
      prefixBefore B i hi x _ le_rfl,actionFirst,actionSecond,
      B.omul_assoc,rho_omul,B.omul_assoc]
  | succ k hk ih =>
    have ht : k < n := by omega
    rw [prefixNext _ _ _ ht,prefixNext _ x _ ht,ih (by omega)]
    exact congrArg _ (show rAct B i hi x ⟨k,ht⟩ = x ⟨k,ht⟩ by
      simp only [rAct,show k ≠ i.val by omega,show k ≠ i.val+1 by omega,ite_false])

theorem prove_claim_9 : Audit.A4877.claim_9 := by
  intro U _ B m
  refine ⟨guitarInvertible B m,?_⟩
  intro _ i hi x
  funext j
  by_cases h₁ : j.val = i.val
  · have : j = i := Fin.ext h₁
    subst j
    simp only [sAct,ite_true,guitar,prefixBefore B i hi x i.val le_rfl,
      actionFirst,prefixNext B x i.val i.isLt, guitarSwap]
  by_cases h₂ : j.val = i.val+1
  · have : j = ⟨i.val+1,hi⟩ := Fin.ext h₂
    subst j
    simp only [sAct,h₁,ite_false,ite_true,guitar,prefixNext _ _ _ i.isLt,
      prefixBefore B i hi x i.val le_rfl,actionFirst,actionSecond,guitarConjugate]
  have hpre : oprod B (rAct B i hi x) j.val = oprod B x j.val := by
    by_cases hw : j.val ≤ i.val
    · exact prefixBefore B i hi x _ hw
    · exact prefixAfter B i hi x _ (by omega) j.isLt.le
  have hj : rAct B i hi x j = x j := by simp only [rAct,h₁,h₂,ite_false]
  simp only [sAct,h₁,h₂,ite_false,guitar,hpre,hj]

end Sub.S8016
