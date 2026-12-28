import Mathlib
import Audit.A3515
import Audit.A3515s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3515s1

open Matrix Finset Polynomial Audit.A3515 Audit.A3515s1

def oneRoot (p : Polynomial ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ p.eval a = 0 ∧ p.derivative.eval a ≠ 0 ∧
    ∀ r : ℝ, 0 < r → p.eval r = 0 → r = a

lemma rootCount {p : Polynomial ℝ} (hp : p ≠ 0) :
    (p.roots.filter (fun a => 0 < a)).card = 1 ↔ oneRoot p := by
  rw [Multiset.card_eq_one]
  constructor
  · rintro ⟨a,h⟩
    have m : a ∈ p.roots.filter (fun r => 0 < r) := by simp [h]
    obtain ⟨hr,ha⟩ := Multiset.mem_filter.mp m
    have he := (Polynomial.mem_roots hp).mp hr
    have ct : p.rootMultiplicity a = 1 := by
      have z := congrArg (Multiset.count a) h
      rw [Multiset.count_filter_of_pos ha, Polynomial.count_roots, Multiset.count_singleton_self] at z
      exact z
    refine ⟨a,ha,he,?_,?_⟩
    · intro d
      have more : 1 < p.rootMultiplicity a := by
        apply (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mpr
        intro i hi
        interval_cases i
        · exact he
        · exact d
      omega
    · intro x hx fx
      have hx' : x ∈ p.roots.filter (fun r => 0 < r) :=
        Multiset.mem_filter.mpr ⟨(Polynomial.mem_roots hp).mpr fx, hx⟩
      rw [h] at hx'
      exact Multiset.mem_singleton.mp hx'
  · rintro ⟨a,ha,hr,hd,hu⟩
    have pos : 0 < p.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hp).mpr hr
    have ct : p.rootMultiplicity a = 1 := by
      by_contra h
      have more : 1 < p.rootMultiplicity a := by omega
      exact hd ((Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).mp more 1 le_rfl)
    refine ⟨a, Multiset.ext.mpr ?_⟩
    intro x
    by_cases hx : x = a
    · subst x
      rw [Multiset.count_filter_of_pos ha, Polynomial.count_roots, ct, Multiset.count_singleton_self]
    · have nh : x ∉ p.roots.filter (fun r => 0 < r) := by
        intro hh
        obtain ⟨h1,h2⟩ := Multiset.mem_filter.mp hh
        exact hx (hu x h2 ((Polynomial.mem_roots hp).mp h1))
      rw [Multiset.count_eq_zero.mpr nh, Multiset.count_singleton, ite_eq_right hx]

lemma rootEq {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.IsHermitian) : ExactlyOnePosEig A ↔ oneRoot A.charpoly := by
  rw [← rootCount A.charpoly_monic.ne_zero, h.roots_charpoly_eq_eigenvalues,
    Multiset.filter_map, Multiset.card_map]
  simp only [RCLike.ofReal_real_eq_id, Function.comp_def]
  change ExactlyOnePosEig A ↔ posEigCard A h = 1
  exact ⟨fun he => by obtain ⟨_,p⟩ := he; exact p, fun h1 => ⟨h,h1⟩⟩

lemma psdEq {d : ℕ} (X : SymmMat d) :
    X.val.PosSemidef ↔ IsPositiveSemidefinite X := by
  have h : X.val.IsHermitian := isHermitian_iff_isSymm.mpr X.property
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right h]
  simp [IsPositiveSemidefinite, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

lemma mixed {k : ℕ} (P : Fin k → SymmMat (k + 2)) (X Y : SymmMat (k + 2)) :
    HR P X Y = mixedDisc (m := k) (Fin.cons X.val (Fin.cons Y.val (fun i => (P i).val))) := by
  have proj (i : Fin (k + 2)) : ((Fin.cons X (Fin.cons Y P) : Fin (k+2) → SymmMat (k+2)) i).val =
      (Fin.cons X.val (Fin.cons Y.val (fun j => (P j).val)) : Fin (k+2) → Mat (k+2)) i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  unfold HR mixedDiscriminant mixedDisc
  refine Finset.sum_congr rfl ?_
  intro σ _
  simp_rw [proj]

lemma swapMixed {k : ℕ} (P : Fin k → Mat (k + 2)) (X Y : Mat (k + 2)) :
    mixedDisc (m := k) (Fin.cons X (Fin.cons Y P)) =
      mixedDisc (m := k) (Fin.cons Y (Fin.cons X P)) := by
  let τ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 (Fin.succ 0)
  have pr (i : Fin (k+2)) : (Fin.cons X (Fin.cons Y P) : Fin (k+2) → Mat (k+2)) i =
      (Fin.cons Y (Fin.cons X P) : Fin (k+2) → Mat (k+2)) (τ i) := by
    cases i using Fin.cases with
    | zero => simp [τ]
    | succ i =>
      cases i using Fin.cases with
      | zero => simp [τ]
      | succ j =>
        have hn : (Fin.succ (Fin.succ j)) ≠ (Fin.succ 0 : Fin (k+2)) := fun he => Fin.succ_ne_zero j (Fin.succ_injective _ he)
        rw [show τ (Fin.succ (Fin.succ j)) = Fin.succ (Fin.succ j) from
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hn]
        rfl
  unfold mixedDisc
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  simp_rw [pr]
  rfl

lemma basisFor {d m : ℕ} (b : Fin m → Mat d) (hs : ∀ i, (b i).transpose = b i)
    (li : LinearIndependent ℝ b)
    (sp : ∀ A : Mat d, A.transpose = A → ∃ c : Fin m → ℝ, ∑ i, c i • b i = A) :
    ∃ B : Module.Basis (Fin m) ℝ (symmSub d), ∀ i, (B i).val = b i := by
  let f : Fin m → symmSub d := fun i => ⟨b i, hs i⟩
  have hli : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (symmSub d).subtype li
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro x _
    obtain ⟨c,hc⟩ := sp x.val x.property
    have e : ∑ i, c i • f i = x := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, f] using hc
    rw [← e]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨Module.Basis.mk hli hsp, ?_⟩
  intro i
  rw [Module.Basis.mk_apply]

lemma basisProps {d m : ℕ} (b : Module.Basis (Fin m) ℝ (symmSub d)) :
    LinearIndependent ℝ (fun i => (b i).val) ∧
    ∀ A : Mat d, A.transpose = A → ∃ c : Fin m → ℝ, ∑ i, c i • (b i).val = A := by
  refine ⟨b.linearIndependent.map' (symmSub d).subtype (Submodule.ker_subtype _),?_⟩
  intro A h
  let x : symmSub d := ⟨A,h⟩
  refine ⟨fun i => b.repr x i,?_⟩
  have e := congrArg (symmSub d).subtype (b.sum_repr x)
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

theorem solution : Audit.A3515.claim_1 ↔ Audit.A3515s1.claim_1 := by
  constructor
  · intro orig k P hp nonzero m b sym li sp M entries
    let Q : Fin k → Mat (k+2) := fun i => (P i).val
    have qpos : ∀ i, (Q i).PosSemidef := fun i => (psdEq (P i)).mpr (hp i)
    have qnz : ∃ X Y : symmSub (k+2), mixedDisc (m := k) (Fin.cons X.val (Fin.cons Y.val Q)) ≠ 0 := by
      obtain ⟨X,Y,e⟩ := nonzero
      rw [mixed] at e
      exact ⟨X,Y,e⟩
    obtain ⟨B,hB⟩ := basisFor b sym li sp
    have matrixEq (i j : Fin m) :
        M i j = mixedDisc (m := k) (Fin.cons (B i).val (Fin.cons (B j).val Q)) := by
      rw [hB, hB]
      exact (entries i j).trans (mixed P ⟨b i, sym i⟩ ⟨b j, sym j⟩)
    have hs : M.IsSymm := by
      ext i j
      change M j i = M i j
      rw [matrixEq, matrixEq]
      exact swapMixed _ _ _
    exact (rootEq (isHermitian_iff_isSymm.mpr hs)).mp (orig k Q qpos qnz _ B M matrixEq hs)
  · intro alt k P hp nonzero ι _ _ b A entries hs
    let Q : Fin k → SymmMat (k+2) := fun i =>
      ⟨P i, isHermitian_iff_isSymm.mp (hp i).isHermitian⟩
    have qpos : ∀ i, IsPositiveSemidefinite (Q i) := fun i => (psdEq (Q i)).mp (hp i)
    have qnz : ∃ X Y : SymmMat (k+2), HR Q X Y ≠ 0 := by
      obtain ⟨X,Y,h⟩ := nonzero
      refine ⟨X,Y,?_⟩
      intro eq
      exact h ((mixed Q X Y).symm.trans eq)
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let B := b.reindex e
    obtain ⟨li,sp⟩ := basisProps B
    have matrixEq (i j : Fin (Fintype.card ι)) :
        (Matrix.reindex e e A) i j = HR Q (B i) (B j) := by
      refine Eq.trans ?_ (mixed Q (B i) (B j)).symm
      have val (i : Fin (Fintype.card ι)) : (B i).val = (b (e.symm i)).val := by
        simp [B, Module.Basis.reindex_apply]
      rw [val, val]
      exact entries (e.symm i) (e.symm j)
    have er := alt k Q qpos qnz _ (fun i => (B i).val) (fun i => (B i).property)
      li sp (Matrix.reindex e e A) matrixEq
    change oneRoot (Matrix.reindex e e A).charpoly at er
    rw [Matrix.charpoly_reindex] at er
    exact (rootEq (isHermitian_iff_isSymm.mpr hs)).mpr er

end Sub.S3515s1
