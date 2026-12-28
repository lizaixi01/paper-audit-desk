import Mathlib
import Audit.A3322
import Audit.A3322s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3322s9

open SimpleGraph Finset Audit.A3322
open scoped Classical

private theorem carry {V W : Type} [Fintype V] (e : V ≃ W)
    (P : Finset V → Prop) (Q : Set W → Prop)
    (iff : ∀ S, P S ↔ Q (e '' (S : Set V))) :
    sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ P S} =
    sInf {k : ℕ | ∃ S : Set W, Q S ∧ Nat.card S = k} := by
  have ct (S : Finset V) : Nat.card (e '' (S : Set V)) = S.card := by
    rw [Nat.card_coe_set_eq,Set.ncard_image_of_injective _ e.injective,
      Set.ncard_coe_finset]
  apply congrArg sInf
  ext k
  constructor
  · rintro ⟨S,rfl,h⟩
    exact ⟨_,(iff S).mp h,ct S⟩
  · rintro ⟨S,h,rfl⟩
    let T := (e ⁻¹' S).toFinset
    have eq : e '' (T : Set V) = S := by
      rw [show (T : Set V) = _ from Set.coe_toFinset _,Set.image_preimage_eq _ e.surjective]
    refine ⟨T,?_,(iff T).mpr ?_⟩
    · rw [← ct T,eq]
    · rwa [eq]

private theorem transport {V W X Y : Type} [Nontrivial X]
    (e : V ≃ W) (i : X ≃ Y)
    (L : X → V → ℕ) (R : Y → W → ℕ) (dist : ∀ x v, R (i x) (e v) = L x v)
    (S : Finset V) :
    (S.Nonempty ∧ ∀ x y : X, x ≠ y → ∃ w ∈ S, L x w ≠ L y w) ↔
      (∀ a b : Y, a ≠ b → ∃ w ∈ e '' (S : Set V), R a w ≠ R b w) := by
  constructor
  · rintro ⟨_,h⟩ a b ne
    obtain ⟨x,rfl⟩ := i.surjective a
    obtain ⟨y,rfl⟩ := i.surjective b
    obtain ⟨w,hw,p⟩ := h x y (fun eq => ne (congrArg i eq))
    exact ⟨e w,⟨w,hw,rfl⟩,by rwa [dist,dist]⟩
  · intro h
    constructor
    · obtain ⟨x,y,ne⟩ := exists_pair_ne X
      obtain ⟨_,⟨w,hw,_⟩,_⟩ := h (i x) (i y) (i.injective.ne ne)
      exact ⟨w,hw⟩
    · intro x y ne
      obtain ⟨_,⟨w,hw,rfl⟩,p⟩ := h (i x) (i y) (i.injective.ne ne)
      exact ⟨w,hw,by rwa [dist,dist] at p⟩

private theorem distances {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a : G.edgeSet) (w : V) :
    Audit.A3322s9.edgeDist H (e w) (e.mapEdgeSet a).val = edgeDist G a.val w := by
  have normal (b : Sym2 W) : Audit.A3322s9.edgeDist H (e w) b = edgeDist H b (e w) := by
    have q : s(b.out.1,b.out.2) = b := Quot.out_eq b
    unfold Audit.A3322s9.edgeDist
    conv => rhs; rw [← q]
    change _ = min (H.dist b.out.1 (e w)) (H.dist b.out.2 (e w))
    rw [SimpleGraph.dist_comm (u := e w),SimpleGraph.dist_comm (u := e w)]
  rw [normal]
  change edgeDist H (Sym2.map e a.val) (e w) = _
  obtain ⟨a,ha⟩ := a
  change edgeDist H (Sym2.map e a) (e w) = edgeDist G a w
  induction a using Sym2.inductionOn with
  | _ x y =>
    change min (H.dist (e x) (e w)) (H.dist (e y) (e w)) =
      min (G.dist x w) (G.dist y w)
    rw [e.dist_eq,e.dist_eq]

private theorem both {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hh : G.Connected) (big : 3 ≤ Fintype.card V) :
    metricDim G = Audit.A3322s9.metricDim H ∧
    edgeMetricDim G = Audit.A3322s9.edgeMetricDim H := by
  have nt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have nt' : Nontrivial G.edgeSet := by
    have low := hh.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at low
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · exact carry e.toEquiv (IsMetricGenerator G) (Audit.A3322s9.isMetricGenerator H)
      (transport e.toEquiv e.toEquiv (fun x v => G.dist v x) (fun x v => H.dist v x)
        (fun x v => e.dist_eq v x))
  · refine carry e.toEquiv (IsEdgeMetricGenerator G) (Audit.A3322s9.isEdgeMetricGenerator H) ?_
    intro S
    have tr := transport e.toEquiv e.mapEdgeSet (fun x v => edgeDist G x.val v)
      (fun x v => Audit.A3322s9.edgeDist H v x.val) (distances e) S
    apply Iff.trans _ tr
    constructor
    · rintro ⟨ne,gen⟩
      exact ⟨ne,fun a b h => gen a.val a.property b.val b.property (fun t => h (Subtype.ext t))⟩
    · rintro ⟨ne,gen⟩
      exact ⟨ne,fun a ha b hb h => gen ⟨a,ha⟩ ⟨b,hb⟩ (fun t => h (congrArg Subtype.val t))⟩

theorem solution : Audit.A3322.claim_9 ↔ Audit.A3322s9.claim_1 := by
  constructor
  · intro h r t n low rt up hn
    obtain ⟨G,conn,p,q⟩ := h r t n low rt up hn
    have eq := both SimpleGraph.Iso.refl conn (by rw [Fintype.card_fin];omega)
    exact ⟨Fin n,G,conn,Nat.card_fin n,eq.1.symm.trans p,eq.2.symm.trans q⟩
  · intro h r t n low rt up hn
    obtain ⟨V,G,conn,num,p,q⟩ := h r t n low rt up hn
    have finite : Finite V := Nat.finite_of_card_ne_zero (by omega)
    letI := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at num
    let e := (Fintype.equivFinOfCardEq num).symm
    let f := SimpleGraph.Iso.comap e G
    have connected := f.connected_iff.mpr conn
    have eq := both f connected (by rw [Fintype.card_fin];omega)
    exact ⟨G.comap e,connected,eq.1.trans p,eq.2.trans q⟩

end Sub.S3322s9
