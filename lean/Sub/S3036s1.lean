import Mathlib
import Audit.A3036
import Audit.A3036s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s1

open SimpleGraph Audit.A3036 Audit.A3036s1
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

private def hasNbr (G : SimpleGraph V) := ∀ x, ∃ y, G.Adj x y

private theorem starting (hc : G.Connected) [Nontrivial V] : hasNbr G := by
  intro x
  obtain ⟨z,hz⟩ := exists_ne x
  obtain ⟨p⟩ := hc.preconnected x z
  cases p with
  | nil => exact (hz rfl).elim
  | cons a _ => exact ⟨_,a⟩

private theorem many (h : hasNbr G) [Nonempty V] : Nontrivial V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨y,hy⟩ := h x
  exact ⟨x,y,hy.ne⟩

private theorem succNbr (h : hasNbr G) : hasNbr (oneStep G) := by
  rintro (x|⟨t,ht⟩)
  · obtain ⟨y,hy⟩ := h x
    exact ⟨.inl y,hy⟩
  · induction t using Sym2.inductionOn with
    | _ u v =>
      exact ⟨.inl u,show u ∈ s(u,v) from Sym2.mem_mk_left u v⟩

private theorem newNbr (h : hasNbr G) (n : ℕ) : hasNbr (triGraph G n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact succNbr (G := triGraph G n) ih

private theorem triNonempty [Nonempty V] (G : SimpleGraph V) (n : ℕ) :
    Nonempty (triType G n) := by
  induction n with
  | zero => exact ‹Nonempty V›
  | succ n ih =>
    obtain ⟨x⟩ := ih
    exact ⟨.inl x⟩

private theorem zeroEig [Nonempty V] (h : hasNbr G) : hasEig G 0 := by
  let r (i : V) := Real.sqrt (G.degree i : ℝ)
  have pos (i : V) : 0 < r i := by
    have hd := (G.degree_pos_iff_exists_adj i).mpr (h i)
    exact Real.sqrt_pos.2 (Nat.cast_pos.mpr hd)
  have nz : r ≠ 0 := by
    intro hr
    obtain ⟨i⟩ := ‹Nonempty V›
    exact (pos i).ne' (congrFun hr i)
  have row (x y : V) :
      normLap G x y * r y =
      (if x = y then r y else 0) - (if G.Adj x y then (r x)⁻¹ else 0) := by
    unfold normLap
    rw [sub_mul,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]
    have k : (r x * r y)⁻¹ * r y = (r x)⁻¹ := by
      rw [mul_inv, mul_assoc,inv_mul_cancel₀ (pos y).ne',mul_one]
    split_ifs <;> simp only [one_mul,zero_mul,show
      (Real.sqrt (G.degree x : ℝ) * Real.sqrt (G.degree y : ℝ))⁻¹ * r y = (r x)⁻¹ from k]
  have sum (x : V) : (∑ y, if G.Adj x y then (r x)⁻¹ else 0) = r x := by
    have e : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by ext; simp
    rw [← Finset.sum_filter,e,Finset.sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul]
    have sq : r x * r x = (G.degree x : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    rw [← sq,mul_assoc,mul_inv_cancel₀ (pos x).ne',mul_one]
  apply (eig G _).mpr
  rw [← Matrix.charpoly_toLin',← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := r)
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.toLin'_apply]
  refine ⟨?_,nz⟩
  ext i
  simp only [Matrix.mulVec,dotProduct,row,Finset.sum_sub_distrib,Fintype.sum_ite_eq,sum,
    zero_smul,Pi.zero_apply,sub_self]

private def rule (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ n : ℕ, (∀ a : ℝ, hasEig (triGraph G (n+1)) a → a ≠ 1 → a ≠ 3/2 →
      hasEig (triGraph G n) (2*a) ∧
        specMult (triGraph G n) (2*a) = specMult (triGraph G (n+1)) a) ∧
      specMult (triGraph G (n+1)) (3/2) = Nat.card (triType G n)

private theorem transfer (e : G ≃g H) : rule G ↔ rule H := by
  have card (n : ℕ) : Nat.card (triType G n) = Nat.card (triType H n) :=
    Nat.card_congr (iterIso e n).toEquiv
  simp only [rule,eig,mult,isoChar (iterIso e _),card]

private theorem first :
    Audit.A3036.claim_1.{u} ↔
    ∀ (U : Type u) [Fintype U] [DecidableEq U] (X : SimpleGraph U) [DecidableRel X.Adj],
      X.Connected → Nontrivial U → rule X := by
  constructor
  · intro h U _ _ X _ hc ht n
    constructor
    · intro a ha x y
      obtain ⟨⟨b,m⟩,_⟩ := h X hc ht n a ha x y
      exact ⟨b,m.symm⟩
    · haveI := hc.nonempty
      haveI := triNonempty X (n+1)
      have ev := zeroEig (G := triGraph X (n+1)) (newNbr (starting hc) _)
      exact (h X hc ht n 0 ev (by norm_num) (by norm_num)).2
  · intro h U _ _ X _ hc ht n a ha x y
    obtain ⟨f,m⟩ := h U X hc ht n
    obtain ⟨b,d⟩ := f a ha x y
    exact ⟨⟨b,d.symm⟩,m⟩

private theorem paperStep (P : PaperGraph) : (triangulate P).graph = oneStep P.graph := by
  ext x y
  cases x <;> cases y
  · rename_i a b
    simp only [triangulate,SimpleGraph.fromRel_adj,ne_eq,Sum.inl.injEq,oneStep,oneStepAdj]
    exact ⟨fun h => h.2.elim id (fun z => z.symm), fun h => ⟨h.ne,Or.inl h⟩⟩
  all_goals simp [triangulate,SimpleGraph.fromRel_adj,oneStep,oneStepAdj]

private noncomputable def paperIso (P : PaperGraph) (n : ℕ) :
    triGraph P.graph n ≃g (triangulateIter P n).graph := by
  induction n with
  | zero => exact SimpleGraph.Iso.refl
  | succ n ih =>
    change oneStep (triGraph P.graph n) ≃g (triangulate (triangulateIter P n)).graph
    have h := paperStep (triangulateIter P n)
    exact h.symm ▸ stepIso ih

private theorem paperV (P : PaperGraph) (n : ℕ) :
    vertexCount (triangulateIter P n) = Nat.card (triType P.graph n) := by
  letI := (triangulateIter P n).fintype
  exact Nat.card_eq_fintype_card.symm.trans (Nat.card_congr (paperIso P n).toEquiv.symm)

private theorem deg (P : PaperGraph) (x : P.V) :
    letI := P.fintype
    graphDegree P x = (P.graph.degree x : ℝ) := by
  letI := P.fintype
  change graphDegree P x = (P.graph.degree x : ℝ)
  have e : Finset.univ.filter (P.graph.Adj x) = P.graph.neighborFinset x := by
    ext y
    simp
  have ax (y) : adjValue P x y = if P.graph.Adj x y then (1:ℝ) else 0 := by
    unfold adjValue
    split_ifs <;> rfl
  simp only [graphDegree,ax,← Finset.sum_filter,e,Finset.sum_const,card_neighborFinset_eq_degree,
    nsmul_eq_mul,mul_one]

private theorem degPos (P : PaperGraph) :
    (∀ x, 0 < graphDegree P x) ↔ hasNbr P.graph := by
  letI := P.fintype
  unfold hasNbr
  apply forall_congr'
  intro x
  rw [deg,Nat.cast_pos,degree_pos_iff_exists_adj]

private theorem normEq (P : PaperGraph) :
    letI := P.fintype
    letI := P.decEq
    normalizedLaplacian P = normLap P.graph := by
  letI := P.fintype
  letI := P.decEq
  ext x y
  simp only [normalizedLaplacian,normLap,deg,adjValue,Nat.cast_mul]
  split_ifs <;> simp [one_div]

private theorem chEq (P : PaperGraph) (n : ℕ) :
    letI := P.fintype
    letI := P.decEq
    letI := (triangulateIter P n).fintype
    letI := (triangulateIter P n).decEq
    (normalizedLaplacian (triangulateIter P n)).charpoly =
      (normLap (triGraph P.graph n)).charpoly := by
  letI := P.fintype
  letI := P.decEq
  letI := (triangulateIter P n).fintype
  letI := (triangulateIter P n).decEq
  rw [normEq]
  exact (isoChar (paperIso P n)).symm

private theorem paperRule (P : PaperGraph) :
    letI := P.fintype
    letI := P.decEq
    rule P.graph ↔
    ∀ n : ℕ, 0 < n →
      (∀ a : ℝ, graphEigenvalue (triangulateIter P n) a → a ≠ 1 → a ≠ 3/2 →
        graphEigenvalue (triangulateIter P (n-1)) (2*a) ∧
        graphEigenMultiplicity (triangulateIter P (n-1)) (2*a) =
          graphEigenMultiplicity (triangulateIter P n) a) ∧
      graphEigenMultiplicity (triangulateIter P n) (3/2) = vertexCount (triangulateIter P (n-1)) := by
  letI := P.fintype
  letI := P.decEq
  simp only [rule,graphEigenvalue,graphEigenMultiplicity,paperV,chEq,eig,Polynomial.IsRoot,mult]
  constructor
  · intro h n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact h k
  · exact fun h k => h (k+1) (Nat.succ_pos k)

private theorem baseSmall (h : Audit.A3036s1.claim_1)
    (T : Type) [Fintype T] [DecidableEq T] (Y : SimpleGraph T) [D : DecidableRel Y.Adj]
    (hc : Y.Connected) (nt : Nontrivial T) : rule Y := by
  let P : PaperGraph := ⟨T,inferInstance,inferInstance,Y⟩
  have p : P.graph.Connected := hc
  have a : hasNbr Y := starting hc
  have e := (paperRule P).mpr (h P p ((degPos P).mpr a))
  have he : D = Classical.decRel Y.Adj := Subsingleton.elim _ _
  rw [he]
  exact e

theorem solution : Audit.A3036.claim_1.{u} ↔ Audit.A3036s1.claim_1 := by
  rw [first]
  constructor
  · intro h X hc degs
    letI := X.fintype
    letI := X.decEq
    haveI := hc.nonempty
    haveI := many ((degPos X).mp degs)
    let j := Equiv.ulift.{u} (α := X.V)
    let e : SimpleGraph.comap j X.graph ≃g X.graph := ⟨j,Iff.rfl⟩
    exact (paperRule X).mp ((transfer e).mp (h _ _ (e.connected_iff.mpr hc) j.nontrivial))
  · intro h U _ _ X _ hc _
    let j := (equivShrink.{0} U).symm
    let e : SimpleGraph.comap j X ≃g X := ⟨j,Iff.rfl⟩
    letI := j.nontrivial
    have con := e.connected_iff.mpr hc
    exact (transfer e).mp (baseSmall h _ _ con j.nontrivial)

end Sub.S3036s1
