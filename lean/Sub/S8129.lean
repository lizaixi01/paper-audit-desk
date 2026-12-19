import Mathlib
import Audit.A7300

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8129

open Audit.A7300

-- This is Conjecture 1.3 of arXiv:1801.03432v1 in the quantifier
-- order of the frozen claim. The estimate uses scale = 1 and logc = 1.
-- The dimension threshold p+1 depends on the field size. No threshold
-- independent of p is asserted here.

open Finset Matrix
variable {p m : ℕ} [Fact p.Prime]

-- A bordered identity matrix with determinant minus the number
-- of selected positions in the extra row.
theorem binaryBlock (t : ℕ) (ht : t ≤ m) :
    ∃ B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) (ZMod p),
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B.det = -(t:ZMod p) := by
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (n:=t)
    (s:=(Finset.univ: Finset (Fin m))) (by simpa using ht)
  let u : Matrix (Fin 1) (Fin m) (ZMod p) := Matrix.of fun _ j => if j ∈ S then 1 else 0
  let v : Matrix (Fin m) (Fin 1) (ZMod p) := Matrix.of fun _ _ => 1
  let _ : Invertible (1:Matrix (Fin m) (Fin m) (ZMod p)) := invertibleOne
  refine ⟨fromBlocks 0 u v 1,?_,?_⟩
  · rintro (i|i) (j|j)
    · exact Or.inl rfl
    · change u i j = 0 ∨ u i j = 1
      simp only [u,Matrix.of_apply]
      split <;> simp
    · exact Or.inr rfl
    · simp only [fromBlocks_apply₂₂,Matrix.one_apply]
      split <;> simp
  · rw [det_fromBlocks₂₂,det_one,invOf_one,Matrix.mul_one,one_mul,det_fin_one,
      Matrix.sub_apply,Matrix.zero_apply,zero_sub,Matrix.mul_apply]
    simp [u,v,hs]

theorem changeAlphabet {I : Type} [Fintype I] [DecidableEq I]
    (B : Matrix I I (ZMod p)) (hB : ∀ i j, B i j = 0 ∨ B i j = 1)
    {a b : ZMod p} (ha : a ≠ 0) :
    ∃ M : Matrix (Fin 1 ⊕ I) (Fin 1 ⊕ I) (ZMod p),
      (∀ i j, M i j = a ∨ M i j = b) ∧ M.det = a * ((b-a)^Fintype.card I * B.det) := by
  let A : Matrix (Fin 1) (Fin 1) (ZMod p) := Matrix.of fun _ _ => a
  let u : Matrix (Fin 1) I (ZMod p) := Matrix.of fun _ _ => a
  let v : Matrix I (Fin 1) (ZMod p) := Matrix.of fun _ _ => a
  let D : Matrix I I (ZMod p) := Matrix.of fun i j => a + (b-a)*B i j
  let _ : Invertible A :=
    ⟨Matrix.of fun _ _ => a⁻¹,by ext i j; simp [Matrix.mul_apply,A,ha,Matrix.one_apply,Subsingleton.elim i j],
      by ext i j; simp [Matrix.mul_apply,A,ha,Matrix.one_apply,Subsingleton.elim i j]⟩
  refine ⟨fromBlocks A u v D,?_,?_⟩
  · rintro (i|i) (j|j)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases hB i j with h|h
      · exact Or.inl (by simp [D,h])
      · exact Or.inr (by simp [D,h])
  · have hD : D - v * ⅟A * u = (b-a) • B := by
      have hinv : ⅟A = Matrix.of (fun _ _ => a⁻¹) := rfl
      ext i j
      simp [D,hinv,u,v,Matrix.mul_apply,ha]
    rw [det_fromBlocks₁₁,hD,det_smul,det_fin_one]
    rfl

open scoped Classical

theorem determinantRealized {d : ℕ} (hd : p+1 ≤ d)
    {a b : ZMod p} (ha : a ≠ 0) (hab : b ≠ a) (z : ZMod p) :
    ∃ M : Matrix (Fin d) (Fin d) (ZMod p),
      (∀ i j, M i j = a ∨ M i j = b) ∧ M.det = z := by
  let n := d-2
  let I := Fin 1 ⊕ Fin n
  let c := a * (b-a)^Fintype.card I
  have hc : c ≠ 0 := mul_ne_zero ha (pow_ne_zero _ (sub_ne_zero.mpr hab))
  let t := -(z / c)
  have ht : t.val ≤ n := by
    have h := ZMod.val_lt t
    unfold n
    omega
  obtain ⟨B,hB,hdet⟩ := binaryBlock (p:=p) t.val ht
  obtain ⟨M,hM,hMdet⟩ := changeAlphabet (b:=b) B hB ha
  have hI : Fintype.card (Fin 1 ⊕ I) = d := by
    have hp := (Fact.out : p.Prime).two_le
    simp only [I,n,Fintype.card_sum,Fintype.card_fin]
    omega
  let E := Fintype.equivFinOfCardEq hI
  refine ⟨reindex E E M,fun i j => hM (E.symm i) (E.symm j),?_⟩
  rw [det_reindex_self,hMdet,hdet,ZMod.natCast_zmod_val,← mul_assoc]
  change c * -(-(z/c)) = z
  rw [neg_neg,mul_div_cancel₀ z hc]

-- The threshold is explicit. For two or more symbols the determinant
-- image is the entire prime field, independently of the choice of A.
theorem fullDeterminants {d : ℕ} (hd : p+1 ≤ d) {A : Finset (ZMod p)} (h : 1 < A.card) :
    distDet d p A = p := by
  obtain ⟨x,hx,y,hy,he⟩ := one_lt_card.mp h
  obtain ⟨a,ha,b,hb,hn,hne⟩ :
      ∃ a ∈ A, ∃ b ∈ A, a ≠ 0 ∧ b ≠ a := by
    by_cases hz : x = 0
    · exact ⟨y,hy,x,hx,by rw [hz] at he; exact he.symm,he⟩
    exact ⟨x,hx,y,hy,hz,he.symm⟩
  have hs : (matSet d p A).image (fun M => M.det) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨M,hM,hdet⟩ := determinantRealized hd hn hne z
    refine mem_image.mpr ⟨M,?_,hdet⟩
    unfold matSet
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro i j
    rcases hM i j with h'|h'
    · exact h'.symm ▸ ha
    · exact h'.symm ▸ hb
  rw [distDet,hs,card_univ,ZMod.card]

theorem uniformBound {d : ℕ} (hd : p+1 ≤ d) (A : Finset (ZMod p)) :
    min ((A.card:ℝ)^4) (p:ℝ) ≤ (distDet d p A:ℝ) := by
  by_cases h : 1 < A.card
  · rw [fullDeterminants hd h]
    exact min_le_right _ _
  by_cases h₀ : A.card = 0
  · apply (min_le_left _ _).trans
    simp [h₀]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  have hM : (matSet d p A).Nonempty := by
    exact ⟨Matrix.of (fun _ _ => x),mem_filter.mpr ⟨mem_univ _,fun _ _ => hx⟩⟩
  have hn : 1 ≤ distDet d p A := card_pos.mpr (hM.image _)
  apply (min_le_left _ _).trans
  rw [show A.card = 1 by omega,Nat.cast_one,one_pow]
  exact_mod_cast hn

theorem prove_claim_3 : Audit.A7300.claim_3 := by
  intro q _ hq _ A
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨q+1,fun d hd => ⟨1,one_pos,1,one_pos,?_⟩⟩
  rw [one_mul]
  apply le_trans _ (uniformBound hd A)
  apply mul_le_of_le_one_right (by positivity)
  have hl : 0 ≤ Real.log (A.card:ℝ) := by
    by_cases h : A.card=0
    · simp [h]
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A.card))
  change (1 + Real.log (A.card:ℝ))^(-(1:ℝ)) ≤ 1
  rw [Real.rpow_neg_one]
  exact inv_le_one_of_one_le₀ (by linarith)

end Sub.S8129
