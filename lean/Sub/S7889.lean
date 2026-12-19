import Mathlib
import Audit.A7215

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7889

open Audit.A7215

theorem wallCriterion {V : Type} {Γ : SimpleGraph V} (U W : Wall Γ) :
    U.intersects W ↔ U.commutes W ∧ U.base⁻¹ * W.base ∈
      setProduct (linkSubgroup Γ U.dir : Set (RAAG Γ)) (linkSubgroup Γ W.dir : Set (RAAG Γ)) := by
  constructor
  · rintro ⟨x,⟨a,ha,hx⟩,⟨b,hb,hy⟩,hc⟩
    refine ⟨hc,a,ha,b⁻¹,(linkSubgroup Γ W.dir).inv_mem hb,?_⟩
    have he : W.base = U.base * a * b⁻¹ := (eq_mul_inv_iff_mul_eq.mpr (hy.symm.trans hx))
    rw [he]
    group
  · rintro ⟨hc,a,ha,b,hb,he⟩
    refine ⟨U.base*a,⟨a,ha,rfl⟩,⟨b⁻¹,(linkSubgroup Γ W.dir).inv_mem hb,?_⟩,hc⟩
    rw [inv_mul_eq_iff_eq_mul.mp he]
    group

theorem prove_claim_1 : Audit.A7215.claim_1 := by
  intro V Γ U W
  refine ⟨wallCriterion U W, ?_⟩
  constructor
  · rintro ⟨H,hu,hw⟩
    obtain ⟨hc,a,ha,b,hb,h1⟩ := (wallCriterion U H).mp hu
    obtain ⟨hd,c,hc',d,hd',h2⟩ := (wallCriterion W H).mp hw
    have su : H.dir ∈ starSet Γ U.dir := hc.imp Eq.symm id
    have sw : H.dir ∈ starSet Γ W.dir := hd.imp Eq.symm id
    refine ⟨H.dir, ⟨su,sw⟩, a*(b*d⁻¹), ⟨a,ha,b*d⁻¹, ?_,rfl⟩, c⁻¹, ?_, ?_⟩
    · exact (linkSubgroup Γ H.dir).mul_mem hb ((linkSubgroup Γ H.dir).inv_mem hd')
    · exact (linkSubgroup Γ W.dir).inv_mem hc'
    · calc
        _ = U.base⁻¹ * H.base * (W.base⁻¹ * H.base)⁻¹ := by group
        _ = _ := by rw [h1,h2]; group
  · rintro ⟨u,⟨su,sw⟩,_,⟨a,ha,b,hb,rfl⟩,c,hc,he⟩
    let H : Wall Γ := ⟨U.base*a,u⟩
    refine ⟨H,(wallCriterion U H).mpr ?_,(wallCriterion W H).mpr ?_⟩
    · have hu : U.commutes H := Or.imp Eq.symm id su
      refine ⟨hu,a,ha,1,(linkSubgroup Γ u).one_mem,?_⟩
      change U.base⁻¹*(U.base*a) = a*1
      group
    · have hw : W.commutes H := Or.imp Eq.symm id sw
      refine ⟨hw,c⁻¹,(linkSubgroup Γ W.dir).inv_mem hc,b⁻¹,(linkSubgroup Γ u).inv_mem hb,?_⟩
      change W.base⁻¹*(U.base*a) = c⁻¹*b⁻¹
      rw [inv_mul_eq_iff_eq_mul.mp he]
      group

-- Sending one generator to 1 in the additive integers and all others to 0
-- shows that a subgroup spanned by a proper vertex set misses a generator.
theorem spanSupport {V : Type} {Γ : SimpleGraph V} {J : Set V}
    (h : ∀ v : V, generator (Γ := Γ) v ∈ vertexSpan Γ J) : J = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro v
  by_contra hv
  let f (u : V) : Multiplicative ℤ := if u = v then Multiplicative.ofAdd 1 else 1
  have hf : ∀ r ∈ commRelators Γ, FreeGroup.lift f r = 1 := by
    rintro _ ⟨x,y,_,rfl⟩
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      mul_right_comm (f x), mul_inv_cancel, one_mul, mul_inv_cancel]
  let φ : RAAG Γ →* Multiplicative ℤ := PresentedGroup.toGroup hf
  have hg (u : V) : φ (generator u) = f u := PresentedGroup.toGroup.of hf
  have hker : vertexSpan Γ J ≤ φ.ker := by
    apply (Subgroup.closure_le φ.ker).mpr
    rintro _ ⟨u,hu,rfl⟩
    have hne : u ≠ v := fun he => hv (he ▸ hu)
    exact MonoidHom.mem_ker.mpr ((hg u).trans (ite_eq_right hne))
  have he := MonoidHom.mem_ker.mp (hker (h v))
  rw [hg, show f v = Multiplicative.ofAdd 1 from ite_eq_left rfl] at he
  exact one_ne_zero (congrArg Multiplicative.toAdd he : (1:ℤ) = 0)

-- No join decomposition can cover the full four-vertex path, even if
-- completeness of the subgraph is dropped. Nonadjacent vertices must be
-- on the same side, and the nonedges 02, 03 and 13 connect all vertices.
theorem pathNotJoin : ¬ IsNontrivialJoin (SimpleGraph.pathGraph 4) Set.univ := by
  rintro ⟨A,B,⟨a,ha⟩,⟨b,hb⟩,hdis,hcover,hcross⟩
  have hmem (x : Fin 4) : x ∈ A ∨ x ∈ B := by
    change x ∈ A ∪ B
    rw [← hcover]
    exact Set.mem_univ _
  have same (x y : Fin 4) (hn : ¬ (SimpleGraph.pathGraph 4).Adj x y) :
      x ∈ A ↔ y ∈ A := by
    constructor
    · intro hx
      exact (hmem y).resolve_right (fun hy => hn (hcross x hx y hy))
    · intro hy
      exact (hmem x).resolve_right (fun hx => hn (hcross y hy x hx).symm)
  have h02 := same 0 2 (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h03 := same 0 3 (by rw [SimpleGraph.pathGraph_adj]; decide)
  have h13 := same 1 3 (by rw [SimpleGraph.pathGraph_adj]; decide)
  have all (x : Fin 4) : x ∈ A ↔ 0 ∈ A := by
    fin_cases x
    · exact Iff.rfl
    · exact h13.trans h03.symm
    · exact h02.symm
    · exact h03.symm
  exact Set.disjoint_left.mp hdis ((all b).mpr ((all a).mp ha)) hb

theorem edgeJoin : IsJoinSubgroup (SimpleGraph.pathGraph 4)
    (vertexSpan (SimpleGraph.pathGraph 4) {0,1}) := by
  refine ⟨{0,1},?_,?_,rfl⟩
  · intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact (hne rfl).elim | rw [SimpleGraph.pathGraph_adj]; decide
  · refine ⟨{0},{1},⟨0,rfl⟩,⟨1,rfl⟩,by simp,by ext u; simp [or_comm],?_⟩
    rintro x rfl y rfl
    rw [SimpleGraph.pathGraph_adj]
    decide

theorem pathWitness :
    (SimpleGraph.pathGraph 4).Connected ∧
    IsCyclicallyReduced (Γ := SimpleGraph.pathGraph 4) 1 ∧
    InSomeJoinSubgroup (Γ := SimpleGraph.pathGraph 4) 1 ∧
    ¬ CentralizerInSomeJoinSubgroup (Γ := SimpleGraph.pathGraph 4) 1 := by
  refine ⟨SimpleGraph.connected_pathGraph_add_one 3, ?_, ⟨_,edgeJoin,Subgroup.one_mem _⟩, ?_⟩
  · intro h
    simp
  · rintro ⟨_,⟨J,_,hj,rfl⟩,hc⟩
    have he : J = Set.univ := by
      apply spanSupport (Γ := SimpleGraph.pathGraph 4)
      intro v
      apply hc
      rw [Subgroup.mem_centralizer_iff]
      simp
    exact pathNotJoin (he ▸ hj)

theorem refute_claim_3 : ¬ Audit.A7215.claim_3 := by
  intro h
  obtain ⟨_,hr,hj,hc⟩ := pathWitness
  exact hc ((h (Fin 4) (SimpleGraph.pathGraph 4) 1 hr).2.mp hj)

end Sub.S7889
