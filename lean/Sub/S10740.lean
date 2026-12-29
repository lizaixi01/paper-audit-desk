import Audit.A10219
import Audit.A10219s65
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10740

open Audit.A10219 Audit.A10219s65
variable {m n : ℕ}

private theorem ontoFin (hm : 0 < m) (h : m ≤ n) :
    ∃ f : Fin n → Fin m, Function.Surjective f := by
  refine ⟨fun i => ⟨i.val % m, Nat.mod_lt _ hm⟩, ?_⟩
  intro a
  exact ⟨⟨a.val, a.isLt.trans_le h⟩, Fin.ext (Nat.mod_eq_of_lt a.isLt)⟩

private theorem crossSection {f : Fin n → Fin m} (hf : Function.Surjective f) (i : Fin n) :
    ∃ g : Fin m → Fin n, Function.RightInverse g f ∧ g (f i) = i := by
  choose g hg using hf
  refine ⟨fun j => if j = f i then i else g j, ?_, by simp⟩
  intro j
  by_cases h : j = f i
  · subst j
    simp
  · simpa [h] using hg j

private theorem spread {f : Fin n → Fin m} (hf : Function.Surjective f)
    {x : Fin m → ℝ} (hx : x ≠ 0) : x ∘ f ≠ 0 := by
  intro h
  apply hx
  funext a
  obtain ⟨i, rfl⟩ := hf a
  exact congrFun h i


private theorem toRect (H : Audit.A10219.claim_65) (S : Edges m n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (miss : missed S) : tangentKernel S x y := by
  obtain ⟨i0,_⟩ := Function.ne_iff.mp hx
  obtain ⟨j0,_⟩ := Function.ne_iff.mp hy
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i0.isLt
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j0.isLt
  obtain ⟨f,hf⟩ := ontoFin hm (le_max_left m n)
  obtain ⟨g,hg⟩ := ontoFin hn (le_max_right m n)
  let B : Edges (max m n) (max m n) :=
    Finset.univ.filter (fun p => (f p.1,g p.2) ∈ S)
  have link (i j) : (i,j) ∈ B ↔ (f i,g j) ∈ S := by simp [B]
  have missB : missed B := by
    rcases miss with ⟨i,hi⟩ | ⟨j,hj⟩
    · obtain ⟨p,rfl⟩ := hf i
      exact Or.inl ⟨p,fun q h => hi (g q) ((link p q).mp h)⟩
    · obtain ⟨q,rfl⟩ := hg j
      exact Or.inr ⟨q,fun p h => hj (f p) ((link p q).mp h)⟩
  obtain ⟨a,b,ne,eq⟩ := H _ B _ _
    (lt_of_lt_of_le hm (le_max_left _ _)) (spread hf hx) (spread hg hy) missB
  have has : ∃ p q, a p * y (g q) + x (f p) * b q ≠ 0 := by
    by_contra! h
    exact ne (Matrix.ext h)
  obtain ⟨p,q,hpq⟩ := has
  obtain ⟨u,hu,up⟩ := crossSection hf p
  obtain ⟨v,hv,vq⟩ := crossSection hg q
  refine ⟨a ∘ u, b ∘ v, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun X : RMat m n => X (f p) (g q)) hz
    change a (u (f p)) * y (g q) + x (f p) * b (v (g q)) = 0 at h
    exact hpq (by rwa [up,vq] at h)
  · intro i j hij
    have mem : (u i, v j) ∈ B := (link _ _).mpr (by rwa [hu i, hv j])
    have h := eq _ _ mem
    change a (u i) * y (g (v j)) + x (f (u i)) * b (v j) = 0 at h
    rw [hu i,hv j] at h
    exact h


private theorem norm_nonzero {x : Fin m → ℝ} (hx : x ≠ 0) :
    matrixCompletionEuclideanNorm x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact (Real.sqrt_pos.mpr (Finset.sum_pos' (fun j _ => sq_nonneg (x j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩)).ne'

private theorem tm {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (a : Fin m → ℝ) (b : Fin n → ℝ) :
    outer a y + outer x b ∈ matrixCompletionT
      (matrixCompletionNormalize x) (matrixCompletionNormalize y) := by
  apply Submodule.add_mem
  · apply Submodule.subset_span
    refine Or.inr ⟨matrixCompletionEuclideanNorm y • a, ?_⟩
    ext i j
    change (matrixCompletionEuclideanNorm y * a i) *
      ((matrixCompletionEuclideanNorm y)⁻¹ * y j) = a i * y j
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (norm_nonzero hy), one_mul]
  · apply Submodule.subset_span
    refine Or.inl ⟨matrixCompletionEuclideanNorm x • b, ?_⟩
    ext i j
    change ((matrixCompletionEuclideanNorm x)⁻¹ * x i) *
      (matrixCompletionEuclideanNorm x * b j) = x i * b j
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (norm_nonzero hx), one_mul]

private theorem unpack {x : Fin m → ℝ} {y : Fin n → ℝ} {X : RMat m n}
    (h : X ∈ matrixCompletionT (matrixCompletionNormalize x)
      (matrixCompletionNormalize y)) :
    ∃ (a : Fin m → ℝ) (b : Fin n → ℝ), X = outer a y + outer x b := by
  unfold matrixCompletionT at h
  induction h using Submodule.span_induction with
  | mem X h =>
    rcases h with ⟨b,rfl⟩ | ⟨a,rfl⟩
    · refine ⟨0,(matrixCompletionEuclideanNorm x)⁻¹ • b,?_⟩
      ext i j
      change ((matrixCompletionEuclideanNorm x)⁻¹ * x i) * b j =
        0 * y j + x i * ((matrixCompletionEuclideanNorm x)⁻¹ * b j)
      ring
    · refine ⟨(matrixCompletionEuclideanNorm y)⁻¹ • a,0,?_⟩
      ext i j
      change a i * ((matrixCompletionEuclideanNorm y)⁻¹ * y j) =
        (matrixCompletionEuclideanNorm y)⁻¹ * a i * y j + x i * 0
      ring
  | zero =>
    refine ⟨0,0,?_⟩
    ext i j
    simp [outer]
  | add X Y _ _ ih jh =>
    obtain ⟨a,b,rfl⟩ := ih
    obtain ⟨c,d,rfl⟩ := jh
    refine ⟨a+c,b+d,?_⟩
    ext i j
    simp only [outer, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    ring
  | smul r X _ ih =>
    obtain ⟨a,b,rfl⟩ := ih
    refine ⟨r • a,r • b,?_⟩
    ext i j
    simp only [outer, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    ring


private theorem seen_zero {S : Edges m n} {X : RMat m n}
    (h : matrixCompletionInner (matrixCompletionMask S X) X = 0) :
    agrees S X 0 := by
  let f (i : Fin m) (j : Fin n) := matrixCompletionMask S X i j * X i j
  have hn (i j) : 0 ≤ f i j := by
    unfold f matrixCompletionMask
    split
    · exact mul_self_nonneg _
    · simp
  change ∑ i, ∑ j, f i j = 0 at h
  intro i j hij
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hn i j))).mp h i (Finset.mem_univ i)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hn i j)).mp hi j (Finset.mem_univ j)
  simpa [f, matrixCompletionMask, hij] using h0

private theorem incomplete (S : Edges m n) :
    ¬ matrixCompletionCompleteCollection S ↔ missed S := by
  unfold matrixCompletionCompleteCollection missed
  rw [not_and_or]
  simp only [not_forall, not_exists]

theorem solution : Audit.A10219.claim_65 ↔ Audit.A10219s65.claim_1 := by
  classical
  constructor
  · intro h m n x y hx hy S hinv
    by_contra miss
    obtain ⟨a,b,hne,hagree⟩ := toRect h S x y hx hy ((incomplete S).mp miss)
    apply hne
    apply hinv _ (tm hx hy a b)
    intro Y _
    have hmask : matrixCompletionMask S (outer a y + outer x b) = 0 := by
      ext i j
      unfold matrixCompletionMask
      split
      · exact hagree _ _ (by assumption)
      · rfl
    simp [hmask,matrixCompletionInner]
  · intro h n S x y _ hx hy miss
    by_contra hker
    apply (incomplete S).mpr miss
    apply h _ _ x y hx hy S
    intro X hT horth
    have hseen := seen_zero (horth X hT)
    obtain ⟨a,b,rfl⟩ := unpack hT
    by_contra ne
    exact hker ⟨a,b,ne,hseen⟩

end Sub.S10740
