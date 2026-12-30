import Mathlib
import Audit.A3036
import Audit.A3036s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s2

open SimpleGraph Audit.A3036 Audit.A3036s2
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
private theorem mapVertex (e : G ≃g H) (x : V) (d : G.edgeSet) :
    e x ∈ (e.mapEdgeSet d).val ↔ x ∈ d.val := by
  change e x ∈ d.val.map e ↔ _
  rw [Sym2.mem_map]
  exact ⟨fun ⟨_,p,h⟩ => e.injective h ▸ p,fun h => ⟨_,h,rfl⟩⟩

private def stepIso (e : G ≃g H) : oneStep G ≃g oneStep H where
  toEquiv := e.toEquiv.sumCongr e.mapEdgeSet
  map_rel_iff' := by
    intro x y
    cases x <;> cases y
    · exact e.map_adj_iff
    · exact mapVertex e _ _
    · exact mapVertex e _ _
    · exact Iff.rfl

private def iterIso (e : G ≃g H) (n : ℕ) : triGraph G n ≃g triGraph H n := by
  induction n with
  | zero => exact e
  | succ n ih => exact stepIso ih

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable [DecidableRel G.Adj] [DecidableRel H.Adj]

private theorem isoChar (e : G ≃g H) :
    (normLap G).charpoly = (normLap H).charpoly := by
  have m : Matrix.reindex e.toEquiv e.toEquiv (normLap G) = normLap H := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    have eq : Matrix.reindex e.toEquiv e.toEquiv (normLap G) (e a) (e b) = normLap G a b := by
      change normLap G (e.toEquiv.symm (e.toEquiv a)) (e.toEquiv.symm (e.toEquiv b)) = _
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rw [eq]
    simp only [normLap,e.degree_eq,e.map_adj_iff,e.injective.eq_iff]
  exact (Matrix.charpoly_reindex e.toEquiv (normLap G)).symm.trans (congrArg Matrix.charpoly m)

private theorem mult (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    specMult G a = Polynomial.rootMultiplicity a (normLap G).charpoly := by
  rw [← Polynomial.count_roots,(normLap_hermitian G).roots_charpoly_eq_eigenvalues,
    Multiset.count_map]
  simp only [specMult,specEig,Finset.card,Finset.filter_val,Function.comp_apply,
    RCLike.ofReal_real_eq_id,id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

private theorem eig (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    hasEig G a ↔ (normLap G).charpoly.IsRoot a := by
  rw [← Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero,← mult]
  simp [hasEig,specMult,Finset.card_pos,Finset.Nonempty]

private def invariant (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (n : ℕ) (a : ℝ), hasEig (triGraph G n) a → a ≠ 2 →
      hasEig (triGraph G (n+1)) (a/2) ∧
      specMult (triGraph G (n+1)) (a/2) = specMult (triGraph G n) a

private theorem transfer (e : G ≃g H) : invariant G ↔ invariant H := by
  simp only [invariant,eig,mult,isoChar (iterIso e _)]

private theorem matrixEig {U : Type} [Fintype U] [DecidableEq U]
    (A : Matrix U U ℝ) (a : ℝ) : matrixEigenvalue A a ↔ A.charpoly.IsRoot a := by
  rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · rintro ⟨x,hx,he⟩ h
    have mem : x ∈ Module.End.eigenspace (Matrix.toLin' A) a :=
      Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply,he])
    change Module.End.eigenspace (Matrix.toLin' A) a = ⊥ at h
    rw [h] at mem
    exact hx mem
  · intro h
    obtain ⟨x,hx⟩ := h.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.toLin'_apply] at hx
    exact ⟨x,hx.2,hx.1⟩

private def edges {U : Type} (X : SimpleGraph U) :
    triEdgeType X.Adj ≃ X.edgeSet :=
  Equiv.subtypeEquivRight (fun t => by
    constructor
    · rintro ⟨u,v,h,rfl⟩
      exact h
    · induction t using Sym2.inductionOn with
      | _ u v => exact fun h => ⟨u,v,h,rfl⟩)

private theorem mirror {U : Type} (R : U → U → Prop) (H : SimpleGraph V)
    (e : U ≃ V) (h : ∀ x y, R x y ↔ H.Adj (e x) (e y)) :
    ∃ f : (U ⊕ triEdgeType R) ≃ (V ⊕ ↥H.edgeSet),
      ∀ a b, triangulateRelation R a b ↔ (oneStep H).Adj (f a) (f b) := by
  let X := SimpleGraph.comap e H
  have eq : R = X.Adj := funext fun x => funext fun y => propext (h x y)
  subst R
  let i : X ≃g H := ⟨e, Iff.rfl⟩
  let f := (Equiv.refl U).sumCongr (edges X)
  refine ⟨f.trans (stepIso i).toEquiv,?_⟩
  intro a b
  apply Iff.trans _ ((stepIso i).map_adj_iff (v := f a) (w := f b)).symm
  cases a with
  | inl x =>
    cases b with
    | inl y => exact Iff.rfl
    | inr d => exact Sym2.mem_iff_exists.symm
  | inr d =>
    cases b with
    | inl y => exact Sym2.mem_iff_exists.symm
    | inr j => exact Iff.rfl

private theorem stage {U : Type} [Fintype U] (X : SimpleGraph U) (n : ℕ) :
    ∃ e : TriVertex X n ≃ triType X n, ∀ x y,
      triAdj X n x y ↔ (triGraph X n).Adj (e x) (e y) := by
  induction n with
  | zero => exact ⟨Equiv.refl U, fun _ _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨e,h⟩ := ih
    exact mirror (triAdj X n) (triGraph X n) e h

private theorem relChar {U : Type} [Fintype U] [DecidableEq U] (R : U → U → Prop)
    (e : U ≃ V) (h : ∀ x y, R x y ↔ G.Adj (e x) (e y)) :
    (normalizedLaplacian R).charpoly = (normLap G).charpoly := by
  have degree (x : U) : relationDegree R x = G.degree (e x) := by
    unfold relationDegree
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_equiv e
    intro y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_neighborFinset,h]
  have r : Matrix.reindex e e (normalizedLaplacian R) = normLap G := by
    ext i j
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    change normalizedLaplacian R (e.symm (e a)) (e.symm (e b)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    simp only [normalizedLaplacian,symTransition,Matrix.sub_apply,Matrix.one_apply,
      Matrix.of_apply,normLap,e.injective.eq_iff,degree,h,one_div,Nat.cast_mul]
    split_ifs <;> rfl
  exact (Matrix.charpoly_reindex e (normalizedLaplacian R)).symm.trans
    (congrArg Matrix.charpoly r)

private theorem sameChar {U : Type} [Fintype U] [DecidableEq U] (X : SimpleGraph U)
    [DecidableRel X.Adj] (n : ℕ) :
    (normalizedLaplacian (triAdj X n)).charpoly = (normLap (triGraph X n)).charpoly := by
  obtain ⟨e,h⟩ := stage X n
  exact relChar _ e h

private theorem expression {U : Type} [Fintype U] [DecidableEq U] (X : SimpleGraph U)
    [DecidableRel X.Adj] :
    invariant X ↔
      ∀ n : ℕ, 0 < n → ∀ a : ℝ, matrixEigenvalue (normalizedLaplacian (triAdj X (n - 1))) a →
        a ≠ 2 → matrixEigenvalue (normalizedLaplacian (triAdj X n)) (a/2) ∧
          eigMultiplicity (normalizedLaplacian (triAdj X n)) (a/2) =
            eigMultiplicity (normalizedLaplacian (triAdj X (n - 1))) a := by
  simp only [invariant,matrixEig,eigMultiplicity,sameChar,eig,mult]
  constructor
  · intro h n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h m
  · exact fun h n => h (n+1) (Nat.succ_pos n)

theorem solution : Audit.A3036.claim_2.{u} ↔ Audit.A3036s2.claim_1 := by
  constructor
  · intro h U _ X hc card
    haveI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp card
    have con : X.Connected := ⟨fun x y => (reachable_iff_reflTransGen x y).mpr (hc x y)⟩
    let j := Equiv.ulift.{u} (α := U)
    let e : SimpleGraph.comap j X ≃g X := ⟨j,Iff.rfl⟩
    apply (expression X).mp
    apply (transfer e).mp
    exact h _ (e.connected_iff.mpr con) j.nontrivial
  · intro h U _ _ X _ hc nt
    let j := (equivShrink.{0} U).symm
    let e : SimpleGraph.comap j X ≃g X := ⟨j,Iff.rfl⟩
    letI := j.nontrivial
    have con := e.connected_iff.mpr hc
    apply (transfer e).mp
    apply (expression _).mpr
    apply h
    · exact fun x y => (reachable_iff_reflTransGen x y).mp (con.preconnected x y)
    · exact Fintype.one_lt_card_iff_nontrivial.mpr j.nontrivial

end Sub.S3036s2
