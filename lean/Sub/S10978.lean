import Audit.A10903
import Audit.A10903s1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10978

open Audit.A10903 Audit.A10903s1 Matrix Real
open scoped Matrix Classical
variable {m n r k : ℕ}

private theorem gramData (M : RMat m n) :
    ∃ (X : RMat m n) (Y : RMat n n) (d : GridV n),
      Xᵀ * X = diagonal d ∧ Yᵀ * Y = 1 ∧ X * Yᵀ = M ∧
      (∀ i, 0 ≤ d i) ∧ M.rank = Fintype.card {i // d i ≠ 0} := by
  have hp : PosSemidef (Mᵀ * M) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M
  let h := hp.isHermitian
  let Y : RMat n n := h.eigenvectorUnitary
  have hy : Yᵀ * Y = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hy' : Y * Yᵀ = 1 := mul_eq_one_comm.mp hy
  refine ⟨M * Y, Y, h.eigenvalues, ?_, hy, by rw [Matrix.mul_assoc,hy',Matrix.mul_one],
    hp.eigenvalues_nonneg, (rank_transpose_mul_self M).symm.trans h.rank_eq_card_non_zero_eigs⟩
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ]
  simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, RCLike.ofReal_real_eq_id, Function.id_comp]
      using h.conjStarAlgAut_star_eigenvectorUnitary

private theorem selectColumns (d : GridV n) (hd : ∀ i, 0 ≤ d i)
    (hr : r = Fintype.card {i // d i ≠ 0}) :
    ∃ f : Fin r → Fin n, Function.Injective f ∧ Antitone (d ∘ f) ∧
      (∀ a, 0 < d (f a)) ∧ ∀ j ∉ Set.range f, d j = 0 := by
  let e : Fin r ≃ {i // d i ≠ 0} := Fintype.equivOfCardEq ((Fintype.card_fin r).trans hr)
  let g := fun i => d (e i)
  let t := (Tuple.sortDesc g).trans e
  refine ⟨fun i => (t i).val, Subtype.val_injective.comp t.injective,
    Tuple.antitone_sortDesc g, fun i => lt_of_le_of_ne (hd _) (t i).property.symm, ?_⟩
  intro j hj
  by_contra hn
  obtain ⟨i, hi⟩ := t.surjective ⟨j, hn⟩
  exact hj ⟨i, congrArg Subtype.val hi⟩

private theorem gram_scale (X : RMat m n) (d : GridV n)
    (hx : Xᵀ * X = diagonal d) (f : Fin r → Fin n) (hf : Function.Injective f)
    (z : GridV r) (hz : ∀ i, (z i)^2 * d (f i) = (m:ℝ)) :
    frame (Matrix.of fun (i : Fin m) (j : Fin r) => z j * X i (f j)) := by
  unfold frame
  ext i j
  have hh := congrArg (fun A : RMat n n => A (f i) (f j)) hx
  simp only [Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply, hf.eq_iff] at hh
  simp only [Matrix.mul_apply, Matrix.transpose_apply, of_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  rw [Finset.sum_congr rfl (fun a _ => show z i * X a (f i) * (z j * X a (f j)) =
    z i * z j * (X a (f i) * X a (f j)) by ring), ← Finset.mul_sum, hh]
  by_cases h : i = j
  · subst j
    simpa [sq] using hz i
  · simp [h]

private theorem reducedSVD (M : RMat m n) (hr : M.rank = r) (hn : 0 < n) (hm : 0 < m) :
    ∃ (U : RMat m r) (s : GridV r) (V : RMat n r),
       frame U ∧ frame V ∧ Antitone s ∧ (∀ a, 0 < s a) ∧ makeM U s V = M := by
  obtain ⟨X, Y, d, hx, hy, hmxy, hd, hc⟩ := gramData M
  obtain ⟨f,hf,ht,hp,h0⟩ := selectColumns d hd (hr.symm.trans hc)
  let b := fun a => √(d (f a))
  let u := fun a => √(m:ℝ) / b a
  let U : RMat m r := Matrix.of fun i a => u a * X i (f a)
  let s := fun a => b a / (√(m:ℝ) * √(n:ℝ))
  let V : RMat n r := Matrix.of fun i a => √(n:ℝ) * Y i (f a)
  have hb (a : Fin r) : 0 < b a := Real.sqrt_pos.2 (hp a)
  have hm' : 0 < √(m:ℝ) := by positivity
  have hn' : 0 < √(n:ℝ) := by positivity
  refine ⟨U,s,V,gram_scale X d hx f hf u ?_,?_,?_,?_,?_⟩
  · intro i
    unfold u b
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hd _),
      div_mul_cancel₀ _ (hp i).ne']
  · have hh : Yᵀ * Y = diagonal (fun _ => 1) := by simpa using hy
    apply gram_scale Y _ hh f hf (fun _ => √(n:ℝ))
    intro i
    rw [mul_one, Real.sq_sqrt (by positivity)]
  · exact fun _ _ hij => div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (ht hij)) (by positivity)
  · intro a
    exact div_pos (hb a) (mul_pos hm' hn')
  · rw [← hmxy]
    ext i j
    rw [makeM,Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,
      U,V,Matrix.of_apply]
    apply Fintype.sum_of_injective f hf
    · intro l hl
      have t := congrArg (fun A : RMat n n => A l l) hx
      simp only [Matrix.mul_apply,Matrix.transpose_apply,diagonal_apply_eq,h0 l hl] at t
      have hv : X i l * X i l = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (X a l))).mp t i
          (Finset.mem_univ _)
      rw [mul_self_eq_zero.mp hv, zero_mul]
    · intro a
      dsimp only [s, u]
      have := hb a
      field_simp

private theorem rankFactors (U : RMat m r) (s : GridV r) (V : RMat n r)
    (h : sourceFactors U s V) : (makeM U s V).rank = r := by
  obtain ⟨⟨⟨hn,hnm⟩,_,_⟩,hu,hv,_,hs⟩ := h
  have hm := hn.trans_le hnm
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · have hr := (rank_mul_le_left (Uᵀ * makeM U s V) V).trans
       (rank_mul_le_right Uᵀ (makeM U s V))
    refine le_trans ?_ hr
    unfold frame at hu hv
    have he : (Uᵀ * makeM U s V) * V =
        diagonal (fun i => (m:ℝ) * ((n:ℝ) * s i)) := by
      unfold makeM
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.mul_assoc, hv,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
        ← diagonal_smul, ← diagonal_smul]
      rfl
    rw [he,rank_diagonal]
    have hp (i : Fin r) : (m:ℝ) * ((n:ℝ) * s i) ≠ 0 := by
      have := hs i
      positivity
    simp [hp]

private theorem trimAgree (M : RMat m n) (E : Obs m n) :
    ∀ i j, trimmed E M i j = mcTrim M E i j := by
  intro i j
  have er : dRow E i = (E.filter (fun e => e.1 = i)).card := by
    refine Finset.card_bij (fun a _ => (i,a)) ?_ ?_ ?_
    · simp
    · simp
    · rintro ⟨a,b⟩ hab
      simp at hab
      rcases hab with ⟨h,rfl⟩
      exact ⟨b, by simpa using h, rfl⟩
  have ec : dCol E j = (E.filter (fun e => e.2 = j)).card := by
    refine Finset.card_bij (fun a _ => (a,j)) ?_ ?_ ?_
    · simp
    · simp
    · rintro ⟨a,b⟩ hab
      simp at hab
      rcases hab with ⟨h,rfl⟩
      exact ⟨a, by simpa using h, rfl⟩
  simp only [trimmed,sample, Matrix.of_apply,kept,Finset.mem_filter, leftSet,rightSet,
    Finset.mem_univ,true_and,er,ec,mcTrim]
  rw [Nat.mul_comm m, Nat.mul_comm n]

private theorem colOrth (X : RMat m n) :
    Xᵀ * X = 1 ↔ ∀ a b, (∑ i, X i a * X i b) = if a = b then 1 else 0 := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply]

private theorem expandM (X : RMat m n) (s : GridV n) (Y : RMat n n) (i : Fin m) (j : Fin n) :
    makeM X s Y i j = ∑ a, s a * X i a * Y j a := by
  rw [makeM,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm (X i a)]

private theorem svAgree (M : RMat m n) (E : Obs m n) (X : RMat m n) (s : GridV n)
    (Y : RMat n n) :
    svData (trimmed E M) X s Y ↔ mcSvd (mcTrim M E) s (fun a i => X i a) (fun a j => Y j a) := by
  have e : trimmed E M = makeM X s Y ↔ ∀ i j, mcTrim M E i j = ∑ a, s a * X i a * Y j a := by
    rw [← Matrix.ext_iff]
    simp only [trimAgree, expandM]
  simp only [svData,mcSvd,colOrth,e,and_assoc,and_left_comm,and_comm]

private theorem estAgree (M : RMat m n) (X : RMat m n) (s : GridV n)
    (Y : RMat n n) (r k : ℕ) :
    fSq (M - spectral r k X s Y) =
    ∑ i, ∑ j, (M i j - mcEstimate r k s (fun a i => X i a) (fun a j => Y j a) i j)^2 := by
  have e (i : Fin m) (j : Fin n) :
      spectral r k X s Y i j = mcEstimate r k s (fun a i => X i a) (fun a j => Y j a) i j := by
    simp only [spectral,lowPart,Matrix.smul_apply,smul_eq_mul, expandM,mcEstimate,
      Finset.sum_filter,ite_mul,zero_mul]
  simp only [fSq,vSq,Matrix.sub_apply,e]

private theorem aspAgree (m n : ℕ) :
    (√(asp m n))^3 = ((m:ℝ)/n)^((3:ℝ)/2) := by
  rw [asp,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (by positivity)]
  norm_num

private theorem equalProb (M : RMat m n) (r k : ℕ) (B C : ℝ) :
    pFixed m n k (fun E => ∀ X s Y, svData (trimmed E M) X s Y →
       fSq (M - spectral r k X s Y)/(m*n*B^2) ≤ C * (√(asp m n))^3 * r * n / k) =
    pFixed m n k (mcGood M r B C) := by
  unfold pFixed
  dsimp only
  congr 3
  apply Finset.filter_congr
  intro E hE
  have hk := (Finset.mem_powersetCard.mp hE).2
  simp only [mcGood,hk,aspAgree,svAgree,estAgree]
  constructor
  · intro h s X Y
    exact h (Matrix.of fun i a => X a i) s (Matrix.of fun j a => Y a j)
  · intro h X s Y
    exact h s (fun a i => X i a) (fun a j => Y j a)

private theorem zeroCase (M : RMat m n) (hM : M = 0) (B C : ℝ)
    (hn : 0 < n) (hk : k ≤ m*n) :
    1 - 1 / (n:ℝ)^3 < pFixed m n k (mcGood M 0 B C) := by
  have hg (E : Obs m n) : mcGood M 0 B C E := by
    intro s X Y _
    simp [hM, mcEstimate]
  let t := (Finset.univ : Obs m n).powersetCard k
  have hpos : 0 < (t.card : ℝ) := by
    have hn' : 0 < t.card := by
      simp only [t,Finset.card_powersetCard,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
      exact Nat.choose_pos hk
    positivity
  have hsub : t.filter (mcGood M 0 B C) = t := Finset.filter_true_of_mem (fun E _ => hg E)
  change 1 - 1 / (n:ℝ)^3 < ((t.filter (mcGood M 0 B C)).card:ℝ) / t.card
  rw [hsub,div_self hpos.ne']
  exact sub_lt_self _ (by positivity)

theorem solution : Audit.A10903.claim_1 ↔ Audit.A10903s1.claim_1 := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro m n r k M B hn hnm hk hkm hB hr hb
    change 1 - 1 / (n:ℝ)^3 < pFixed m n k (mcGood M r B C)
    obtain ⟨U,s,V,hu,hv,hs,hp,hM⟩ := reducedSVD M hr hn (hn.trans_le hnm)
    by_cases hz : r = 0
    · clear hr
      subst r
      refine zeroCase M ?_ B C hn hkm
      rw [← hM]
      ext i j
      simp [makeM, Matrix.mul_apply]
    have hf : sourceFactors U s V :=
      ⟨⟨⟨hn,hnm⟩,Nat.pos_of_ne_zero hz,hr ▸ M.rank_le_width⟩,hu,hv,hs,hp⟩
    have hc : capped (makeM U s V) B := by rw [hM]; exact hb
    have res := h m n r k U s V B hf hB hc hk hkm
    dsimp only at res
    rw [hM,equalProb] at res
    exact res
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro m n r k U s V B hs hB hb hk hkm
    dsimp only
    rw [equalProb]
    exact h m n r k (makeM U s V) B hs.1.1.1 hs.1.1.2 hk hkm hB (rankFactors U s V hs) hb

end Sub.S10978
