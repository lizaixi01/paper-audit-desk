import Audit.A3307
import Audit.A3307s26
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10142

open Filter Audit.A3307 Audit.A3307s26
open scoped Classical ENNReal Topology

def toN : ℕ+ ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
abbrev Seq26 := ℕ → Set ℕ
def rest26 (f : ℕ → ℂ) : CF ℕ+ := fun n => f n.val
def extend26 (f : CF ℕ+) : ℕ → ℂ := fun n => if h : 0 < n then f ⟨n,h⟩ else 0
theorem lift26 (f : CF ℕ+) : rest26 (extend26 f) = f := by
  funext n
  unfold rest26 extend26
  split
  · rfl
  · rename_i h; exact (h n.property).elim

def sendW (F : W ℕ+) : W ℕ := fun i => (F i).map toN

theorem moveAdd (D : Finset ℕ+) (m : ℕ+) :
    (D.map toN).image (· + m.val) = (D.image (· + m)).map toN := by
  ext z
  simp only [Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨_,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨_,⟨n,hn,rfl⟩,rfl⟩
  · rintro ⟨_,⟨n,hn,rfl⟩,rfl⟩
    exact ⟨_,⟨n,hn,rfl⟩,rfl⟩

def sigmaStable {X : Type} [DecidableEq X] (F : W X) (T : X → X) :=
  Tendsto (fun n =>
    ((((F n) \ ((F n).image T)) ∪ (((F n).image T) \ (F n))).card : ℝ) /
      ((F n).card : ℝ)) atTop (𝓝 0)

theorem stableEq {X : Type} [e : DecidableEq X] (F : W X) (T : X → X) :
    stableShifts F T ↔ sigmaStable F T := by
  have h : @sigmaStable X (Classical.typeDecidableEq X) F T ↔ @sigmaStable X e F T := by
    rw [Subsingleton.elim (Classical.typeDecidableEq X) e]
  exact h

def wrap26 (F : W ℕ+) : Seq26 := fun i => ↑(sendW F i)
def fits26 (G : Seq26) (F : W ℕ+) := ∀ i : ℕ, 0 < i → G i = wrap26 F i

theorem simpleCard (D : Finset ℕ) : setCard ↑D = D.card := by
  simp [setCard,D.finite_toSet]

theorem simpleSum (D : Finset ℕ) {α : Type} [AddCommMonoid α] (g : ℕ → α) :
    setSum ↑D g = ∑ j ∈ D, g j := by
  simp [setSum,D.finite_toSet]

theorem transDiff (D : Finset ℕ) (m : ℕ) :
    symmDiffSet (translateSet ↑D m) ↑D =
      (↑(((D.image (· + m)) \ D) ∪ (D \ D.image (· + m))) : Set ℕ) := by
  ext i
  simp [symmDiffSet,translateSet,eq_comm]

theorem sameShift (G : Seq26) (F : W ℕ+) (hg : fits26 G F) (m : ℕ+) :
    stableShifts F (· + m) ↔ Tendsto (fun i => folnerRatio G m.val i) atTop (𝓝 0) := by
  rw [stableEq]
  unfold sigmaStable
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  unfold folnerRatio
  rw [hg i hi]
  simp only [wrap26, transDiff, simpleCard,sendW, moveAdd, ← Finset.map_sdiff,
    ← Finset.map_union, Finset.card_map]
  rw [Finset.union_comm]

theorem wrapFits (F : W ℕ+) : fits26 (wrap26 F) F := fun _ _ => rfl

theorem sendFol (F : W ℕ+) (hF : fol F) : IsFolner (wrap26 F) := by
  refine ⟨fun i hi => ⟨(sendW F i).finite_toSet,?_,?_⟩,?_⟩
  · exact (Finset.map_nonempty.mpr (hF.1 i) : (sendW F i).Nonempty)
  · intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_map.mp hn
    exact z.property
  · intro m hm
    exact (sameShift _ F (wrapFits F) ⟨m,hm⟩).mp (hF.2 _)

theorem fillFol (G : Seq26) (hG : IsFolner G) :
    ∃ F : W ℕ+, fol F ∧ fits26 G F := by
  let H : W ℕ := fun i => if hi : 0 < i then (hG.1 i hi).1.toFinset else {1}
  have he (i : ℕ) (hi : 0 < i) : G i = ↑(H i) := by simp [H,hi]
  let F : W ℕ+ := fun i => if i = 0 then {1}
    else (H i).preimage toN toN.injective.injOn
  have hg : fits26 G F := by
    intro i hi
    rw [he i hi]
    ext n
    simp only [wrap26,sendW,F,ite_eq_right hi.ne',Finset.mem_map,Finset.mem_preimage,
      Finset.mem_coe]
    constructor
    · intro hn
      have hpos := (hG.1 i hi).2.2 n (by rw [he i hi]; exact hn)
      exact ⟨⟨n,hpos⟩,hn,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact hy
  refine ⟨F,⟨?_,fun m => (sameShift _ _ hg m).mpr (hG.2 _ m.property)⟩,hg⟩
  intro i
  by_cases hi : i = 0
  · simp [F,hi]
  · have ht := (hG.1 i (Nat.pos_of_ne_zero hi)).2.1
    rw [hg i (Nat.pos_of_ne_zero hi)] at ht
    exact Finset.map_nonempty.mp (show (sendW F i).Nonempty from ht)

theorem fitsSub {G : Seq26} {F : W ℕ+} (hg : fits26 G F)
    {σ : ℕ → ℕ} (hs : StrictMono σ) {H : Seq26}
    (he : ∀ i, 0 < i → H i = G (σ i)) : fits26 H (F ∘ σ) := by
  intro i hi
  exact (he i hi).trans (hg _ (hi.trans_le (hs.id_le _)))

theorem energySame {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f : ℕ → ℂ) :
    energy F (rest26 f) =ᶠ[atTop] avgSq G f := by
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [energy, avgR, avgSq,hg i hi,wrap26,simpleCard,simpleSum,sendW,
    Finset.card_map,Finset.sum_map]
  rfl

def cutSq (u : ℕ → ℝ) (ε : ℝ) :=
  ∃ b : ℝ, b < ε^2 ∧ ∀ᶠ i in atTop, u i ≤ b

theorem cutBridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f : ℕ → ℂ)
    (ε : ℝ) (hp : 0 < ε) :
    sn F (rest26 f) < ENNReal.ofReal ε ↔ cutSq (avgSq G f) ε := by
  have hav := energySame hg f
  have pos (i : ℕ) : 0 ≤ energy F (rest26 f) i :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  constructor
  · intro h
    have htop : sn F (rest26 f) ≠ ⊤ := (lt_of_lt_of_le h le_top).ne
    obtain ⟨c,hc,hce⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt htop).mp h)
    have hc0 := lt_of_le_of_lt ENNReal.toReal_nonneg hc
    have hu : sn F (rest26 f) < ENNReal.ofReal c := (ENNReal.lt_ofReal_iff_toReal_lt htop).mpr hc
    refine ⟨c^2,by nlinarith,?_⟩
    unfold sn at hu
    filter_upwards [hav, eventually_lt_of_limsup_lt hu] with i hi hlt
    rw [← hi]
    exact ((Real.sqrt_lt (pos i) hc0.le).mp
      ((ENNReal.ofReal_lt_ofReal_iff hc0).mp hlt)).le
  · rintro ⟨b,hb,ht⟩
    obtain ⟨i,hi,hi'⟩ := (hav.and ht).exists
    have h0 : 0 ≤ b := (pos i).trans (hi.symm ▸ hi' : energy F (rest26 f) i ≤ b)
    refine lt_of_le_of_lt ?_
      ((ENNReal.ofReal_lt_ofReal_iff hp).mpr ((Real.sqrt_lt h0 hp.le).mpr hb))
    unfold sn
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hav,ht] with j he hj
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (he.le.trans hj))


theorem boundedOfTail (u : ℕ → ℝ) (b : ℝ) (h : ∀ᶠ i in atTop, u i ≤ b) :
    BddAbove (Set.range u) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  obtain ⟨c,hc⟩ := ((Set.finite_Iic N).image u).bddAbove
  refine ⟨max b c,?_⟩
  rintro _ ⟨i,rfl⟩
  rcases le_total N i with hi | hi
  · exact le_max_of_le_left (hN _ hi)
  · exact le_max_of_le_right (hc (Set.mem_image_of_mem _ hi))

theorem l2Bridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f : ℕ → ℂ) :
    inL F (rest26 f) ↔ InL2 G f := by
  constructor
  · intro h
    let a := (sn F (rest26 f)).toReal + 1
    have ha : 0 < a := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
    have ht : sn F (rest26 f) < ENNReal.ofReal a :=
      (ENNReal.lt_ofReal_iff_toReal_lt (ne_of_lt h)).mpr (lt_add_one _)
    obtain ⟨b,_,hb⟩ := (cutBridge hg f a ha).mp ht
    exact boundedOfTail _ b hb
  · rintro ⟨b,hb⟩
    let a := |b| + 1
    have ha : 0 < a := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
    have he : b < a^2 := by
      unfold a
      nlinarith [le_abs_self b,abs_nonneg b,sq_nonneg |b|]
    have h := (cutBridge hg f a ha).mpr
      ⟨b,he,Eventually.of_forall (fun i => hb (Set.mem_range_self i))⟩
    exact h.trans_le le_top

theorem normBridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f : ℕ → ℂ)
    (ε : ℝ) (hp : 0 < ε) :
    sn F (rest26 f) < ENNReal.ofReal ε ↔ InL2 G f ∧ besNorm G f < ε := by
  let S := {b : ℝ | ∀ᶠ i in atTop, avgSq G f i ≤ b}
  have hb : (0:ℝ) ∈ lowerBounds S := by
    intro b hx
    have ht : ∀ᶠ i in atTop, avgSq G f i ≤ b := hx
    obtain ⟨i,ha,hh⟩ := ((energySame hg f).and ht).exists
    have he : 0 ≤ energy F (rest26 f) i :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
    exact he.trans (ha.le.trans hh)
  change _ ↔ InL2 G f ∧ Real.sqrt (sInf S) < ε
  constructor
  · intro h
    obtain ⟨b,hb',ht⟩ := (cutBridge hg f ε hp).mp h
    have hm : b ∈ S := ht
    refine ⟨(l2Bridge hg f).mp (h.trans_le le_top),?_⟩
    exact (Real.sqrt_lt (le_csInf ⟨b,hm⟩ hb) hp.le).mpr
      ((csInf_le ⟨0,hb⟩ hm).trans_lt hb')
  · rintro ⟨⟨b,hb'⟩,ht⟩
    have hn : S.Nonempty := ⟨b,Eventually.of_forall fun i => hb' (Set.mem_range_self i)⟩
    apply (cutBridge hg f ε hp).mpr
    by_contra h
    have hlu : ε^2 ≤ sInf S := le_csInf hn (fun c hc => le_of_not_gt (fun hl => h ⟨c,hl,hc⟩))
    exact (not_lt.mpr hlu) ((Real.sqrt_lt (le_csInf hn hb) hp.le).mp ht)

theorem compactBridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f : ℕ → ℂ) :
    cmp F (rest26 f) ↔ CompactAlong G f := by
  constructor
  · rintro ⟨hf,hc⟩
    refine ⟨(l2Bridge hg f).mp hf,?_⟩
    intro ε he
    obtain ⟨K,hK⟩ := hc ε he
    refine ⟨K.val,K.property,?_⟩
    intro m hm
    obtain ⟨k,hk,hlt⟩ := hK ⟨m,hm⟩
    exact ⟨k.val,k.property,hk,(normBridge hg (shiftDiff f m k.val) ε he).mp hlt⟩
  · rintro ⟨hf,hc⟩
    refine ⟨(l2Bridge hg f).mpr hf,?_⟩
    intro ε he
    obtain ⟨K,hpos,hK⟩ := hc ε he
    refine ⟨⟨K,hpos⟩,?_⟩
    intro m
    obtain ⟨k,hk,hk',ht⟩ := hK m.val m.property
    exact ⟨⟨k,hk⟩,hk',(normBridge hg (shiftDiff f m.val k) ε he).mpr ht⟩

theorem boundBridge (h : ℕ → ℂ) : bd (rest26 h) ↔ IsBoundedFunction h := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(norm_nonneg _).trans (hb 1),fun n hn => hb ⟨n,hn⟩⟩
  · rintro ⟨b,_,hb⟩
    exact ⟨b,fun n => hb _ n.property⟩

theorem prodBridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f h : ℕ → ℂ)
    (n : ℕ+) (z : ℂ) :
    ip F (shift (rest26 f) n) (rest26 h) z ↔
      Tendsto (avgInner G (shiftNat f n.val) h) atTop (𝓝 z) := by
  unfold ip
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [avr,avgInner,hg i hi,wrap26,simpleCard,simpleSum,sendW,
    Finset.card_map,Finset.sum_map]
  rfl

theorem densBridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F)
    (A : Set ℕ+) (B : Set ℕ) (hAB : ∀ n : ℕ+, n ∈ A ↔ n.val ∈ B) :
    upper F A = upperDens G B := by
  have h : (fun i => proportion A (F i)) =ᶠ[atTop]
      (fun i => (setCard (B ∩ G i) : ℝ) / (setCard (G i) : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with i hi
    have hB : B ∩ wrap26 F i = (↑(((F i).filter (· ∈ A)).map toN) : Set ℕ) := by
      ext n
      simp only [Set.mem_inter_iff, Finset.mem_coe,wrap26,sendW,Finset.mem_map,Finset.mem_filter]
      constructor
      · rintro ⟨hn,y,hy,rfl⟩
        exact ⟨y,⟨hy,(hAB _).mpr hn⟩,rfl⟩
      · rintro ⟨y,⟨hy,hn⟩,rfl⟩
        exact ⟨(hAB _).mp hn,y,hy,rfl⟩
    rw [hg i hi,hB,simpleCard,Finset.card_map]
    simp only [proportion,wrap26,sendW,simpleCard,Finset.card_map]
  exact limsup_congr h

theorem valBridge (G : Seq26) (f h : ℕ → ℂ) (hx : HasInner G f h) :
    Tendsto (avgInner G f h) atTop (𝓝 (innerVal G f h)) := by
  unfold innerVal
  split
  · rename_i hp; exact hp.choose_spec
  · contradiction

theorem weakBridge {G : Seq26} {F : W ℕ+} (hg : fits26 G F) (f : ℕ → ℂ) :
    wm F (rest26 f) ↔ WeakMixingAlong G f := by
  constructor
  · rintro ⟨hf,hw⟩
    refine ⟨(l2Bridge hg f).mp hf,?_⟩
    rintro h hh H ⟨σ,hs,he⟩ hinner ε hε
    have hg' := fitsSub hg hs he
    let z : CF ℕ+ := fun n => innerVal H (shiftNat f n.val) h
    have hz : ∀ n, ip (F ∘ σ) (shift (rest26 f) n) (rest26 h) (z n) := by
      intro n
      exact (prodBridge hg' f h n _).mpr (valBridge H _ _ (hinner _ n.property))
    have ha := hw _ ((boundBridge h).mpr hh) _ ⟨σ,hs,rfl⟩ z hz ε hε
    refine Eq.trans (densBridge hg' {n : ℕ+ | ε < ‖z n‖} _ ?_).symm ha
    exact fun n => ⟨fun hn => ⟨n.property,hn⟩,fun hn => hn.2⟩
  · rintro ⟨hf,hw⟩
    refine ⟨(l2Bridge hg f).mpr hf,?_⟩
    rintro h hh _ ⟨σ,hs,rfl⟩ z hz ε hε
    let H := G ∘ σ
    have hg' : fits26 H (F ∘ σ) := fitsSub hg hs (fun _ _ => rfl)
    let t := extend26 h
    have ht : rest26 t = h := lift26 h
    have hb := (boundBridge t).mp (ht.symm ▸ hh)
    have hl (n : ℕ+) : Tendsto (avgInner H (shiftNat f n.val) t) atTop (𝓝 (z n)) :=
      (prodBridge hg' f t n _).mp (by rw [ht]; exact hz n)
    have hi (n : ℕ) (hn : 0 < n) : HasInner H (shiftNat f n) t := ⟨_,hl ⟨n,hn⟩⟩
    have he (n : ℕ+) : z n = innerVal H (shiftNat f n.val) t :=
      tendsto_nhds_unique (hl n) (valBridge H _ _ (hi _ n.property))
    have ha := hw t hb H ⟨σ,hs,fun _ _ => rfl⟩ hi ε hε
    refine Eq.trans (densBridge hg' _ _ ?_) ha
    intro n
    change ε < ‖z n‖ ↔ 0 < n.val ∧ ε < ‖innerVal H (shiftNat f n.val) t‖
    rw [he n]
    exact ⟨fun h0 => ⟨n.property,h0⟩,fun h0 => h0.2⟩

theorem inheritBridge (f u : ℕ → ℂ) :
    inheritI (rest26 f) (rest26 u) ↔
      (∀ a b : ℝ, a ≤ b → RealValued f →
        (∀ n : ℕ, 0 < n → a ≤ (f n).re ∧ (f n).re ≤ b) →
        RealValued u ∧ (∀ n : ℕ, 0 < n → a ≤ (u n).re ∧ (u n).re ≤ b)) := by
  constructor
  · intro h a b hab h1 h2
    obtain ⟨hu,hv⟩ := h a b hab
      ⟨fun n => h1 _ n.property,fun n => h2 _ n.property⟩
    exact ⟨fun n hn => hu ⟨n,hn⟩,fun n hn => hv ⟨n,hn⟩⟩
  · rintro h a b hab ⟨h1,h2⟩
    obtain ⟨hu,hv⟩ := h a b hab (fun n hn => h1 ⟨n,hn⟩) (fun n hn => h2 ⟨n,hn⟩)
    exact ⟨fun n => hu _ n.property,fun n => hv _ n.property⟩

theorem solution : Audit.A3307.claim_26 ↔ Audit.A3307s26.claim_1 := by
  constructor
  · intro hp G hg f hf
    obtain ⟨F,hF,fit⟩ := fillFol G hg
    obtain ⟨_,u,v,⟨σ,hs,rfl⟩,hu,hv,hsum,hi⟩ :=
      hp F hF _ ((l2Bridge fit f).mpr hf)
    have ht : fits26 (G ∘ σ) (F ∘ σ) := fitsSub fit hs (fun _ _ => rfl)
    have a := (compactBridge ht (extend26 u)).mp (by rwa [lift26])
    have b := (weakBridge ht (extend26 v)).mp (by rwa [lift26])
    refine ⟨G ∘ σ,⟨σ,hs,fun _ _ => rfl⟩,extend26 u,extend26 v,a.1,b.1,a,b,?_,?_⟩
    · intro n hn
      suffices h : rest26 f = rest26 (extend26 u) + rest26 (extend26 v) from
        congrFun h ⟨n,hn⟩
      rwa [lift26,lift26]
    · exact (inheritBridge f (extend26 u)).mp (by rwa [lift26])
  · intro hn F hf f hL
    obtain ⟨G,⟨σ,hs,he⟩,u,v,_,_,hu,hv,hsum,hi⟩ :=
      hn _ (sendFol F hf) (extend26 f)
        ((l2Bridge (wrapFits F) (extend26 f)).mp (by rwa [lift26]))
    have ht := fitsSub (wrapFits F) hs he
    refine ⟨F ∘ σ,rest26 u,rest26 v,⟨σ,hs,rfl⟩,(compactBridge ht u).mpr hu,
      (weakBridge ht v).mpr hv,?_,?_⟩
    · have h : rest26 (extend26 f) = rest26 u + rest26 v :=
        funext fun n => hsum n.val n.property
      rwa [lift26] at h
    · have h := (inheritBridge (extend26 f) u).mpr hi
      rwa [lift26] at h

end Sub.S10142
