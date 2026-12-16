import Audit.A5111
import Audit.A5111s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5199

open Audit.A5111

theorem bidual (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ontoBidual E ↔ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := by
  constructor
  · intro h L
    obtain ⟨x,u⟩ := h L
    exact ⟨x,ContinuousLinearMap.ext fun g => (u g).symm⟩
  intro h L
  obtain ⟨x,u⟩ := h L
  exact ⟨x,fun g => (congrArg (fun Z : StrongDual ℝ (StrongDual ℝ E) => Z g) u).symm⟩

open Audit.A5111s4 Filter

theorem lowerClosed {E : Type} [TopologicalSpace E] (K : Set E) (g : E → ℝ) :
    (∀ b : ℝ, IsClosed {x : ↥K | g x.val ≤ b}) ↔ LowerSemicontinuousOn g K :=
  (lowerSemicontinuous_iff_isClosed_preimage (f := K.domRestrict g)).symm.trans
    lowerSemicontinuous_restrict_iff

theorem upperClosed {F : Type} [TopologicalSpace F] (B : Set F) (g : F → ℝ) :
    (∀ b : ℝ, IsClosed {x : ↥B | b ≤ g x.val}) ↔ UpperSemicontinuousOn g B :=
  (upperSemicontinuous_iff_isClosed_preimage (f := B.domRestrict g)).symm.trans
    upperSemicontinuousOn_iff_restrict

theorem growth {E : Type} [NormedAddCommGroup E] (K : Set E) (g : E → ℝ) :
    coerciveOnSet K g ↔ coerciveOnSeq K g := by
  constructor
  · intro h u k l
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨R,v⟩ := h b
    exact (l.eventually (eventually_ge_atTop R)).mono fun n hn => v _ (k n) hn
  intro h b
  by_contra! w
  choose u k m v using fun n : ℕ => w (n : ℝ)
  have l : Tendsto (fun n => ‖u n‖) atTop atTop :=
    tendsto_atTop_mono m tendsto_natCast_atTop_atTop
  obtain ⟨n,a⟩ := ((h u k l).eventually (eventually_ge_atTop b)).exists
  exact (v n).not_ge a

theorem saddle_bounds {E F : Type} {K : Set E} {H : Set F} {a : E} {b : F}
    {f : E → F → ℝ} (ha : a ∈ K) (hb : b ∈ H)
    (l : ∀ x ∈ K, f a b ≤ f x b) (u : ∀ y ∈ H, f a y ≤ f a b) :
    (IsLeast {v : ℝ | ∃ x ∈ K, ∀ y ∈ H, f x y ≤ v} (f a b) ∧
     IsGreatest {v : ℝ | ∃ y ∈ H, ∀ x ∈ K, v ≤ f x y} (f a b)) ↔
    (let hi := fun x => ⨆ y : ↥H, (f x y : EReal)
     let lo := fun y => ⨅ x : ↥K, (f x y : EReal)
     IsLeast (hi '' K) (f a b : EReal) ∧ IsGreatest (lo '' H) (f a b : EReal)) := by
  let hi := fun x => ⨆ y : ↥H, (f x y : EReal)
  let lo := fun y => ⨅ x : ↥K, (f x y : EReal)
  have up (x : E) (y : F) (k : y ∈ H) : (f x y : EReal) ≤ hi x :=
    le_iSup (fun z : ↥H => (f x z : EReal)) ⟨y,k⟩
  have dn (x : E) (y : F) (k : x ∈ K) : lo y ≤ (f x y : EReal) :=
    iInf_le (fun z : ↥K => (f z y : EReal)) ⟨x,k⟩
  constructor
  · rintro ⟨m,n⟩
    refine ⟨⟨⟨a,ha,le_antisymm ?_ (up a b hb)⟩,?_⟩,
      ⟨⟨b,hb,le_antisymm (dn a b ha) ?_⟩,?_⟩⟩
    · exact iSup_le fun y => EReal.coe_le_coe_iff.mpr (u y y.property)
    · rintro _ ⟨x,hx,rfl⟩
      by_contra! j
      obtain ⟨r,i,o⟩ := EReal.exists_between_coe_real j
      exact o.not_ge (EReal.coe_le_coe_iff.mpr (m.2
        ⟨x,hx,fun y hy => EReal.coe_le_coe_iff.mp ((up x y hy).trans i.le)⟩))
    · exact le_iInf fun x => EReal.coe_le_coe_iff.mpr (l x x.property)
    rintro _ ⟨y,hy,rfl⟩
    by_contra! j
    obtain ⟨r,i,o⟩ := EReal.exists_between_coe_real j
    exact i.not_ge (EReal.coe_le_coe_iff.mpr (n.2
      ⟨y,hy,fun x hx => EReal.coe_le_coe_iff.mp (o.le.trans (dn x y hx))⟩))
  rintro ⟨m,n⟩
  refine ⟨⟨⟨a,ha,u⟩,?_⟩,⟨⟨b,hb,l⟩,?_⟩⟩
  · rintro r ⟨x,hx,w⟩
    exact EReal.coe_le_coe_iff.mp ((m.2 ⟨x,hx,rfl⟩).trans
      (iSup_le fun y => EReal.coe_le_coe_iff.mpr (w y y.property)))
  rintro r ⟨y,hy,w⟩
  apply EReal.coe_le_coe_iff.mp
  apply le_trans _ (n.2 ⟨y,hy,rfl⟩)
  exact le_iInf fun x => EReal.coe_le_coe_iff.mpr (w x x.property)

theorem solution : Audit.A5111.claim_4 ↔ Audit.A5111s4.claim_1 := by
  constructor
  · intro h E F _ _ _ _ _ _ i j A B f a b c d s t k
    obtain ⟨x,hx,y,hy,l,r⟩ := k
    obtain ⟨u,p,v,q,m,n,e⟩ :=
      h E F ((bidual _).mpr i) ((bidual _).mpr j) A B a b c d f
        (fun w hw => ⟨(s w hw).1,(lowerClosed _ _).mpr (s w hw).2⟩)
        (fun w hw => ⟨(t w hw).1,(upperClosed _ _).mpr (t w hw).2⟩)
        ⟨x,hx,y,hy,(growth _ _).mpr l,(growth _ _).mpr r⟩
    exact ⟨u,p,v,q,m,n,(saddle_bounds p q m n).mp e⟩
  intro h E F _ _ _ _ _ _ i j A B a b c d f s t k
  obtain ⟨x,hx,y,hy,l,r⟩ := k
  obtain ⟨u,p,v,q,m,n,e⟩ :=
    h E F ((bidual _).mp i) ((bidual _).mp j) A B f a b c d
      (fun w hw => ⟨(s w hw).1,(lowerClosed _ _).mp (s w hw).2⟩)
      (fun w hw => ⟨(t w hw).1,(upperClosed _ _).mp (t w hw).2⟩)
      ⟨x,hx,y,hy,(growth _ _).mp l,(growth _ _).mp r⟩
  exact ⟨u,p,v,q,m,n,(saddle_bounds p q m n).mpr e⟩

end Sub.S5199
