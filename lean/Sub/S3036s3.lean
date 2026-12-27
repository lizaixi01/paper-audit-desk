import Mathlib
import Audit.A3036
import Audit.A3036s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3036s3

open Audit.A3036
open Audit.A3036s3 (FinGraph EdgeType)
open scoped Classical
universe u

structure MatchGraph {V : Type u} (G : SimpleGraph V) (H : FinGraph) where
  e : V ≃ H.V
  adj : ∀ x y, G.Adj x y ↔ H.adj (e x) (e y)

variable {V : Type u} {G : SimpleGraph V} {H : FinGraph}

noncomputable def edgeImage (m : MatchGraph G H) (f : ↥G.edgeSet) : EdgeType H := by
  refine ⟨f.val.toFinset.map m.e.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map]
    exact f.val.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet f.property)
  · have he := f.property
    generalize f.val = z at he ⊢
    induction z using Sym2.inductionOn with
    | _ a b =>
      refine ⟨m.e a, m.e b, ?_, ?_, (m.adj a b).mp he⟩
      · exact Finset.mem_map.mpr ⟨a, Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (.inl rfl)), rfl⟩
      · exact Finset.mem_map.mpr ⟨b, Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (.inr rfl)), rfl⟩

theorem edge_mem (m : MatchGraph G H) (f : ↥G.edgeSet) (v : V) :
    m.e v ∈ (edgeImage m f).1 ↔ v ∈ f.val := by
  change m.e.toEmbedding v ∈ f.val.toFinset.map m.e.toEmbedding ↔ _
  rw [Finset.mem_map', Sym2.mem_toFinset]

noncomputable def edgeEquiv (m : MatchGraph G H) : ↥G.edgeSet ≃ EdgeType H :=
  Equiv.ofBijective (edgeImage m) (by
    constructor
    · intro f g h
      apply Subtype.ext
      apply Sym2.ext
      intro v
      rw [← edge_mem m f, ← edge_mem m g, h]
    · rintro ⟨s, hc, a, b, ha, hb, hab⟩
      obtain ⟨x, rfl⟩ := m.e.surjective a
      obtain ⟨y, rfl⟩ := m.e.surjective b
      let f : ↥G.edgeSet := ⟨s(x,y), (m.adj x y).mpr hab⟩
      refine ⟨f, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · intro v hv
        obtain ⟨w, rfl⟩ := m.e.surjective v
        rcases Sym2.mem_iff.mp ((edge_mem m f w).mp hv) with rfl | rfl
        · exact ha
        · exact hb
      · exact le_of_eq (hc.trans (edgeImage m f).property.1.symm))

noncomputable def matchStep (m : MatchGraph G H) :
    MatchGraph (oneStep G) (Audit.A3036s3.triGraph H) where
  e := Equiv.sumCongr m.e (edgeEquiv m)
  adj := by
    rintro (v | f) (w | g)
    · exact m.adj v w
    · exact (edge_mem m g v).symm
    · exact (edge_mem m f w).symm
    · exact Iff.rfl

noncomputable def matchIter (m : MatchGraph G H) (k : ℕ) :
    MatchGraph (triGraph G k) (Audit.A3036s3.iterGraph H k) := by
  induction k with
  | zero => exact m
  | succ k ih => exact matchStep ih

theorem matchVerts (m : MatchGraph G H) (k : ℕ) :
    Nat.card (triType G k) = Audit.A3036s3.vertexCount H k := by
  let _ := (Audit.A3036s3.iterGraph H k).fintype
  rw [Nat.card_congr (matchIter m k).e, Nat.card_eq_fintype_card]
  rfl

theorem matchBase (m : MatchGraph G H) :
    Nat.card V = Audit.A3036s3.vertexCount H 0 := by
  let _ := H.fintype
  rw [Nat.card_congr m.e, Nat.card_eq_fintype_card]
  rfl

theorem matchEdges (m : MatchGraph G H) :
    edgeCardVal G = Audit.A3036s3.edgeCount H 0 := by
  let _ := H.fintype
  let _ := H.decEq
  let _ : DecidablePred (fun s : Finset H.V => s.card = 2 ∧ ∃ a b : H.V, a ∈ s ∧ b ∈ s ∧ H.adj a b) :=
    Classical.decPred _
  exact (Nat.card_congr (edgeEquiv m)).trans (@Nat.card_eq_fintype_card (EdgeType H) _)


theorem matchLater (m : MatchGraph G H) (k : ℕ) :
    ((3^k+1)/2) * edgeCardVal G - Nat.card V = (Audit.A3036s3.r H (k+1)).toNat := by
  rw [matchEdges m, matchBase m]
  unfold Audit.A3036s3.r
  simp only [Nat.add_sub_cancel]
  omega

variable [Fintype V] [DecidableRel G.Adj]

theorem matchDegree (m : MatchGraph G H) (v : V) :
    G.degree v = Audit.A3036s3.degree H (m.e v) := by
  rw [← G.card_neighborSet_eq_degree]
  let _ := H.fintype
  unfold Audit.A3036s3.degree
  apply Fintype.card_congr
  exact m.e.subtypeEquiv (p := fun x => G.Adj v x) (fun x => m.adj v x)

variable [DecidableEq V]

theorem matchMatrix (m : MatchGraph G H) :
    Matrix.reindex m.e m.e (normLap G) = Audit.A3036s3.normLap H := by
  ext i j
  obtain ⟨x, rfl⟩ := m.e.surjective i
  obtain ⟨y, rfl⟩ := m.e.surjective j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    normLap_apply, Audit.A3036s3.normLap, Audit.A3036s3.probMat, Audit.A3036s3.adjMat,
    m.e.injective.eq_iff, ← m.adj, ← matchDegree m, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  by_cases h : G.Adj x y <;> simp [h]

theorem matchSpec (m : MatchGraph G H) :
    specMS G = Audit.A3036s3.spectrum H := by
  let _ := H.fintype
  let _ : DecidableEq H.V := fun _ _ => Classical.propDecidable _
  unfold Audit.A3036s3.spectrum
  rw [← matchMatrix m, Matrix.charpoly_reindex, (normLap_hermitian G).roots_charpoly_eq_eigenvalues,
    RCLike.ofReal_real_eq_id, Function.id_comp]
  rfl

theorem matchMult (m : MatchGraph G H) :
    specMult G 2 = Audit.A3036s3.mult (Audit.A3036s3.spectrum H) 2 := by
  rw [← matchSpec m]
  unfold Audit.A3036s3.mult specMult specMS
  rw [Multiset.count_map]
  simp only [eq_comm (a := (2:ℝ))]
  rfl

theorem matchSigma (m : MatchGraph G H) (k : ℕ) :
    specMS (triGraph G k) = Audit.A3036s3.sigma H k :=
  matchSpec (matchIter m k)


open Audit.A3036s3 (sigma Rinv removeTwo onesFirst vertexCount edgeCount r mult)

def leftRule (J : SimpleGraph V) [DecidableRel J.Adj] : Prop :=
  (specMS (triGraph J 1) = Multiset.map (fun x => x/2) ((specMS J).filter fun x => x ≠ 2) +
    Multiset.replicate (Nat.card V) (3/2) +
    Multiset.replicate ((edgeCardVal J + specMult J 2) - Nat.card V) 1) ∧
  (∀ k : ℕ, 1 ≤ k → specMS (triGraph J (k+1)) = Multiset.map (fun x => x/2) (specMS (triGraph J k)) +
    Multiset.replicate (Nat.card (triType J k)) (3/2) +
    Multiset.replicate ((((3^k+1)/2) * edgeCardVal J) - Nat.card V) 1)

def rightRule (K : FinGraph) : Prop :=
  (sigma K 1 = Rinv (removeTwo (sigma K 0)) +
    Multiset.replicate (vertexCount K 0) (3/2) + Multiset.replicate (onesFirst K) 1) ∧
  (∀ n : ℕ, 1 < n → sigma K n = Rinv (sigma K (n-1)) +
    Multiset.replicate (vertexCount K (n-1)) (3/2) +
    Multiset.replicate (Int.toNat (r K n)) 1)

theorem matchFirst (m : MatchGraph G H) :
    (edgeCardVal G + specMult G 2) - Nat.card V = onesFirst H := by
  rw [matchEdges m, matchMult m, matchBase m]
  unfold onesFirst r
  simp only [Nat.sub_self, pow_zero, show (1+1)/2 = (1:ℕ) from rfl, one_mul,
    sigma, Audit.A3036s3.iterGraph]
  omega

theorem matchFilter (s : Multiset ℝ) : s.filter (fun x => x ≠ 2) = removeTwo s := by
  unfold removeTwo
  exact congrArg (fun d => @Multiset.filter ℝ (fun x => x ≠ (2:ℝ)) d s) (Subsingleton.elim _ _)

theorem matchRules (m : MatchGraph G H) : leftRule G ↔ rightRule H := by
  unfold leftRule rightRule
  apply and_congr
  · rw [matchFirst m, matchBase m, matchSigma m, matchSpec m, matchFilter]
    rfl
  · constructor
    · rintro a (_|k) hk
      · omega
      · have b := a k (by omega)
        rw [matchLater m, matchSigma m, matchSigma m, matchVerts m] at b
        exact b
    · intro b k hk
      rw [matchLater m, matchSigma m, matchSigma m, matchVerts m]
      exact b (k+1) (by omega)

theorem solution : Audit.A3036.claim_3.{u} ↔ Audit.A3036s3.claim_1 := by
  constructor
  · intro h K hcard irr symm conn
    let T := ULift.{u} K.V
    let e : T ≃ K.V := Equiv.ulift
    let _ := K.fintype
    let _ : Fintype T := Fintype.ofEquiv K.V e.symm
    let J : SimpleGraph T :=
      { Adj := fun a b => K.adj (e a) (e b)
        symm := ⟨fun {x y} => symm (e x) (e y)⟩
        loopless := ⟨fun a => irr (e a)⟩ }
    let m : MatchGraph J K := ⟨e, fun _ _ => Iff.rfl⟩
    have nt : Nontrivial T := by
      apply Fintype.one_lt_card_iff_nontrivial.mp
      rw [Fintype.card_congr e]
      exact hcard
    have jc : J.Connected := by
      refine ⟨?_⟩
      intro a b
      apply (J.reachable_iff_reflTransGen a b).mpr
      have back : ∀ x y, K.adj x y → J.Adj (e.symm x) (e.symm y) := by
        intro x y hxy
        apply (m.adj _ _).mpr
        change K.adj (e (e.symm x)) (e (e.symm y))
        simpa only [Equiv.apply_symm_apply] using hxy
      have rflx : Relation.ReflTransGen J.Adj (e.symm (e a)) (e.symm (e b)) :=
        Relation.ReflTransGen.lift (p := J.Adj) e.symm back _ _ (conn (e a) (e b))
      simpa only [Equiv.symm_apply_apply] using rflx
    exact (matchRules m).mp (h J jc nt)
  · intro h X fX eqX J dJ con nt
    let T := Fin (Fintype.card X)
    let e : X ≃ T := Fintype.equivFin X
    let K : FinGraph :=
      ⟨T, inferInstance, inferInstance, fun x y => J.Adj (e.symm x) (e.symm y)⟩
    let m : MatchGraph J K :=
      ⟨e, fun x y => by
        change J.Adj x y ↔ J.Adj (e.symm (e x)) (e.symm (e y))
        simp only [Equiv.symm_apply_apply]⟩
    have size : 2 ≤ vertexCount K 0 := by
      rw [← matchBase m, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff_nontrivial.mpr nt
    have irr : ∀ v, ¬ K.adj v v := fun v => J.loopless.irrefl (e.symm v)
    have symm : ∀ a b, K.adj a b → K.adj b a :=
      fun a b hab => SimpleGraph.Adj.symm (show J.Adj (e.symm a) (e.symm b) from hab)
    have kc : ∀ a b, Relation.ReflTransGen K.adj a b := by
      intro a b
      obtain ⟨x, rfl⟩ := m.e.surjective a
      obtain ⟨y, rfl⟩ := m.e.surjective b
      exact Relation.ReflTransGen.lift (p := K.adj) m.e (fun v w => (m.adj v w).mp) x y
        ((J.reachable_iff_reflTransGen x y).mp (con.preconnected x y))
    exact (matchRules m).mpr (h K size irr symm kc)

end Sub.S3036s3
