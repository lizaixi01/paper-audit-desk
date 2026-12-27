import Mathlib
import Audit.A8402

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10385

open Finset Colex Audit.A8402
open scoped Classical symmDiff
-- Boundary minimization inside a finite binary group.
def eligibleAt24 (G A X : Family) : Prop :=
  X ⊆ G ∧ X.Nonempty ∧ plus A X ≠ G

def tightAt24 (G A H : Family) : Prop :=
  eligibleAt24 G A H ∧ ∀ X, eligibleAt24 G A X →
    (plus A H).card + X.card ≤ (plus A X).card + H.card ∧
    ((plus A X).card + H.card ≤ (plus A H).card + X.card → H.card ≤ X.card)

theorem containedAt24 {G A X : Family} (g : linear G) (a : A ⊆ G) (x : X ⊆ G) :
    plus A X ⊆ G := by
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := plusMem.mp ht
  exact g.2 (plusMem.mpr ⟨u,a hu,v,x hv,rfl⟩)

theorem minAt24 {G A : Family} (e : eligibleAt24 G A A) :
    ∃ H, tightAt24 G A H := by
  let F := G.powerset.filter (eligibleAt24 G A)
  let b := fun X => ((plus A X).card : ℤ) - X.card
  have m (X) (t : eligibleAt24 G A X) : X ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr t.1,t⟩
  obtain ⟨B,hB,hb⟩ := exists_min_image F b ⟨A,m _ e⟩
  obtain ⟨H,hH,hh⟩ := exists_min_image (F.filter fun X => b X = b B) Finset.card
    ⟨B,mem_filter.mpr ⟨hB,rfl⟩⟩
  obtain ⟨u,v⟩ := mem_filter.mp hH
  refine ⟨H,(mem_filter.mp u).2,?_⟩
  intro X t
  have ht := hb X (m X t)
  dsimp [b] at v ht
  refine ⟨by omega,fun l => hh X (mem_filter.mpr ⟨m X t,?_⟩)⟩
  dsimp [b]
  omega

def trAt24 (H : Family) (x : Word) : Family := H.image (· ∆ x)

theorem trCardAt24 (H : Family) (x : Word) : (trAt24 H x).card = H.card :=
  card_image_of_injective _ (show Function.Injective (fun y : Word => y ∆ x) from
    fun _ _ e => by simpa only [symmDiff_symmDiff_cancel_right] using congrArg (· ∆ x) e)

theorem trPlusAt24 (A H : Family) (x : Word) :
    plus A (trAt24 H x) = trAt24 (plus A H) x := by
  ext y
  constructor
  · intro p
    obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp p
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,plusMem.mpr ⟨a,ha,c,hc,rfl⟩,symmDiff_assoc _ _ _⟩
  intro p
  obtain ⟨b,hb,rfl⟩ := mem_image.mp p
  obtain ⟨a,ha,c,hc,rfl⟩ := plusMem.mp hb
  exact plusMem.mpr ⟨a,ha,_,mem_image.mpr ⟨c,hc,rfl⟩,(symmDiff_assoc _ _ _).symm⟩

theorem trTightAt24 {G A H : Family} {x : Word} (g : linear G) (a : A ⊆ G)
    (t : tightAt24 G A H) (m : x ∈ H) : tightAt24 G A (trAt24 H x) := by
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨containedAt24 g a t.1.1,t.1.2.2⟩)
  refine ⟨⟨?_,t.1.2.1.image _,?_⟩,?_⟩
  · intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact g.2 (plusMem.mpr ⟨u,t.1.1 hu,x,t.1.1 m,rfl⟩)
  · intro q
    have w := congrArg Finset.card q
    rw [trPlusAt24,trCardAt24] at w
    omega
  rw [trPlusAt24,trCardAt24,trCardAt24]
  exact t.2

-- The complementary region also minimizes the boundary. It has at least
-- as many points as a smallest minimizer.
theorem dualAt24 {G A H : Family} (g : linear G) (a : A ⊆ G) (t : tightAt24 G A H) :
    H.card + (plus A H).card ≤ G.card := by
  let Y := G \ plus A H
  have yh : plus A Y ⊆ G \ H := by
    intro x hx
    refine mem_sdiff.mpr ⟨containedAt24 g a sdiff_subset hx,?_⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := plusMem.mp hx
    intro p
    exact (mem_sdiff.mp hv).2 (plusMem.mpr ⟨u,hu,_,p,symmDiff_symmDiff_cancel_left _ _⟩)
  have ys : Y.Nonempty :=
    sdiff_nonempty.mpr (fun m => t.1.2.2 (Subset.antisymm (containedAt24 g a t.1.1) m))
  have yp : plus A Y ≠ G := by
    intro e
    obtain ⟨x,hx⟩ := t.1.2.1
    rw [e] at yh
    exact (mem_sdiff.mp (yh (t.1.1 hx))).2 hx
  have w := card_le_card yh
  rw [card_sdiff_of_subset t.1.1] at w
  have h : Y.card = G.card - (plus A H).card :=
    card_sdiff_of_subset (containedAt24 g a t.1.1)
  have m := card_le_card (containedAt24 g a t.1.1)
  have n := card_le_card t.1.1
  have v := (t.2 Y ⟨sdiff_subset,ys,yp⟩).2 (by omega)
  omega

theorem pairAt24 (A H J : Family) :
    (plus A (H ∩ J)).card + (plus A (H ∪ J)).card ≤ (plus A H).card + (plus A J).card := by
  have p : plus A (H ∩ J) ⊆ plus A H ∩ plus A J := by
    intro x hx
    obtain ⟨a,ha,y,hy,rfl⟩ := plusMem.mp hx
    obtain ⟨u,v⟩ := mem_inter.mp hy
    exact mem_inter.mpr ⟨plusMem.mpr ⟨a,ha,y,u,rfl⟩,plusMem.mpr ⟨a,ha,y,v,rfl⟩⟩
  have q : plus A (H ∪ J) ⊆ plus A H ∪ plus A J := by
    intro x hx
    obtain ⟨a,ha,y,hy,rfl⟩ := plusMem.mp hx
    rcases mem_union.mp hy with m|m
    · exact mem_union_left _ (plusMem.mpr ⟨a,ha,y,m,rfl⟩)
    · exact mem_union_right _ (plusMem.mpr ⟨a,ha,y,m,rfl⟩)
  exact (Nat.add_le_add (card_le_card p) (card_le_card q)).trans_eq
    ((Nat.add_comm _ _).trans (card_union_add_card_inter _ _))

theorem meetAt24 {G A H : Family} (g : linear G) (a : A ⊆ G) (t : tightAt24 G A H)
    (z : (∅:Word) ∈ H) {x : Word} (m : x ∈ H) : H = trAt24 H x := by
  let J := trAt24 H x
  have j := trTightAt24 g a t m
  have cm : J.card = H.card := trCardAt24 _ _
  have cp : (plus A J).card = (plus A H).card := by rw [trPlusAt24,trCardAt24]
  have nz : (H ∩ J).Nonempty :=
    ⟨x,mem_inter.mpr ⟨m,mem_image.mpr ⟨∅,z,by simp [Finset.symmDiff_def]⟩⟩⟩
  have ss : plus A (H ∩ J) ⊆ plus A H := by
    intro p hp
    obtain ⟨u,hu,v,hv,rfl⟩ := plusMem.mp hp
    exact plusMem.mpr ⟨u,hu,v,(mem_inter.mp hv).1,rfl⟩
  have small : plus A (H ∩ J) ≠ G :=
    fun e => t.1.2.2 (Subset.antisymm (containedAt24 g a t.1.1) (by rwa [e] at ss))
  have v := t.2 (H ∩ J) ⟨inter_subset_left.trans t.1.1,nz,small⟩
  have p := pairAt24 A H J
  have proper : plus A (H ∪ J) ≠ G := by
    intro q
    rw [q] at p
    have := dualAt24 g a t
    have := card_pos.mpr nz
    omega
  have w := (t.2 (H ∪ J) ⟨union_subset t.1.1 j.1.1,nz.mono
    (inter_subset_left.trans subset_union_left),proper⟩).1
  have := card_union_add_card_inter H J
  have same : H ∩ J = H := eq_of_subset_of_card_le inter_subset_left (v.2 (by omega))
  exact eq_of_subset_of_card_le (same.symm.trans_subset inter_subset_right) cm.le

theorem atom24 {G A : Family} (g : linear G) (a : A ⊆ G) (z : (∅:Word) ∈ A)
    (s : plus A A ≠ G) : ∃ H : Family, H ⊆ G ∧ linear H ∧ plus A H ≠ G ∧
    (plus A H).card + A.card ≤ (plus A A).card + H.card := by
  have e : eligibleAt24 G A A := ⟨a,⟨∅,z⟩,s⟩
  obtain ⟨B,b⟩ := minAt24 e
  obtain ⟨u,hu⟩ := b.1.2.1
  let H := trAt24 B u
  have t : tightAt24 G A H := trTightAt24 g a b hu
  have m : (∅:Word) ∈ H := mem_image.mpr ⟨u,hu,symmDiff_self _⟩
  refine ⟨H,t.1.1,⟨m,?_⟩,t.1.2.2,(t.2 A e).1⟩
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := plusMem.mp hx
  rw [meetAt24 g a t m hw]
  exact mem_image.mpr ⟨v,hv,rfl⟩

-- Pick a maximal family of representatives including the empty support.
def sepQ24 (H R : Family) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ u ∈ H, ∀ v ∈ H, x ∆ u = y ∆ v → x = y

theorem repsQ24 {A H : Family} (h : linear H) (z : (∅:Word) ∈ A) :
    ∃ R : Family, R ⊆ A ∧ (∅:Word) ∈ R ∧ sepQ24 H R ∧ plus R H = plus A H ∧
      (plus A H).card = R.card * H.card := by
  let P : Finset Family := A.powerset.filter fun R => (∅:Word) ∈ R ∧ sepQ24 H R
  have ne : P.Nonempty := by
    refine ⟨{∅}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr z),
      mem_singleton_self _,?_⟩⟩
    intro x hx y hy _ _ _ _ _
    exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  obtain ⟨R,mem,largest⟩ := exists_max_image P card ne
  obtain ⟨sub,zero,distinct⟩ := mem_filter.mp mem
  have ra := mem_powerset.mp sub
  have sits (x) (hx : x ∈ A) : x ∈ plus R H := by
    by_contra bad
    have dis (y) (hy : y ∈ R) (u) (hu : u ∈ H) (v) (hv : v ∈ H)
        (e : x ∆ u = y ∆ v) : False := by
      apply bad
      refine plusMem.mpr ⟨y,hy,v ∆ u,h.2 (plusMem.mpr ⟨v,hv,u,hu,rfl⟩),?_⟩
      rw [← symmDiff_assoc,← e,symmDiff_symmDiff_cancel_right]
    have new : insert x R ∈ P := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx ra),
        mem_insert_of_mem zero,?_⟩
      intro a ha b hb u hu v hv e
      rcases mem_insert.mp ha with rfl|a'
      · rcases mem_insert.mp hb with rfl|b'
        · rfl
        exact (dis _ b' u hu v hv e).elim
      rcases mem_insert.mp hb with rfl|b'
      · exact (dis _ a' v hv u hu e.symm).elim
      exact distinct a a' b b' u hu v hv e
    have nr : x ∉ R := fun t => bad (plusMem.mpr ⟨x,t,∅,h.1,by simp⟩)
    have le := largest _ new
    rw [card_insert_of_notMem nr] at le
    omega
  have eq : plus R H = plus A H := by
    refine Subset.antisymm ?_ ?_
    · intro t ht
      obtain ⟨x,hx,u,hu,rfl⟩ := plusMem.mp ht
      exact plusMem.mpr ⟨x,ra hx,u,hu,rfl⟩
    intro t ht
    obtain ⟨x,hx,u,hu,rfl⟩ := plusMem.mp ht
    obtain ⟨y,hy,v,hv,rfl⟩ := plusMem.mp (sits x hx)
    exact plusMem.mpr ⟨y,hy,v ∆ u,h.2 (plusMem.mpr ⟨v,hv,u,hu,rfl⟩),
      (symmDiff_assoc y v u).symm⟩
  refine ⟨R,ra,zero,distinct,eq,?_⟩
  rw [← eq,plus,← card_product]
  apply card_image_of_injOn
  rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
  obtain ⟨xr,uh⟩ := mem_product.mp hx
  obtain ⟨yr,vh⟩ := mem_product.mp hy
  have e' : x ∆ u = y ∆ v := e
  obtain rfl := distinct x xr y yr u uh v vh e'
  exact Prod.ext rfl (symmDiff_right_inj.mp e')

-- For two different cosets, a missing sum would force at least one
-- omitted element per pair. The chosen omitted elements are distinct.
theorem pairsQ24 {A H R : Family} (h : linear H) (ra : R ⊆ A)
    (distinct : sepQ24 H R) (x y : Word) (xr : x ∈ R) (yr : y ∈ R) (ne : x ≠ y)
    (t : Word) (ht : t ∈ H) (bad : x ∆ y ∆ t ∉ plus A A) :
    H.card ≤ (plus A H \ A).card := by
  let pick := fun u : Word => if x ∆ u ∈ A then y ∆ (t ∆ u) else x ∆ u
  have th (u) (hu : u ∈ H) := h.2 (plusMem.mpr ⟨t,ht,u,hu,rfl⟩)
  refine card_le_card_of_injOn pick ?_ ?_
  · intro u hu
    unfold pick
    split
    · rename_i p
      refine mem_sdiff.mpr ⟨plusMem.mpr ⟨y,ra yr,t ∆ u, th u hu,rfl⟩,fun q => bad
        (plusMem.mpr ⟨_,p,_,q,?_⟩)⟩
      rw [← symmDiff_assoc y,← symmDiff_assoc,symmDiff_comm _ (y ∆ t),
        symmDiff_assoc (y ∆ t),symmDiff_symmDiff_cancel_right,symmDiff_comm _ x,
        ← symmDiff_assoc]
    · rename_i p
      exact mem_sdiff.mpr ⟨plusMem.mpr ⟨x,ra xr,u,hu,rfl⟩,p⟩
  intro u hu v hv e
  unfold pick at e
  split at e <;> split at e
  · exact symmDiff_right_inj.mp (symmDiff_right_inj.mp e)
  · exact (ne (distinct x xr y yr v hv _ (th u hu) e.symm)).elim
  · exact (ne (distinct x xr y yr u hu _ (th v hv) e)).elim
  · exact symmDiff_right_inj.mp e

theorem denseCos24 {A H : Family} (h : linear H) (z : (∅:Word) ∈ A)
    (lt : (plus A H).card < A.card + H.card) :
    ∃ R : Family, R ⊆ A ∧ (∅:Word) ∈ R ∧ plus R H = plus A H ∧
      (plus A H).card = R.card * H.card ∧ (1 < R.card → plus (plus R R) H ⊆ plus A A) := by
  obtain ⟨R,ra,zero,distinct,eq,size⟩ := repsQ24 h z
  refine ⟨R,ra,zero,eq,size,?_⟩
  intro big w hw
  obtain ⟨d,hd,t,ht,rfl⟩ := plusMem.mp hw
  obtain ⟨x,xr,y,yr,rfl⟩ := plusMem.mp hd
  have sub : A ⊆ plus A H := fun a ha => plusMem.mpr ⟨a,ha,∅,h.1,by simp⟩
  have few : (plus A H \ A).card < H.card := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  by_contra bad
  rcases eq_or_ne x y with rfl|ne
  · simp only [symmDiff_self,bot_symmDiff] at bad
    have m : A.card ≤ (plus A H \ A).card := by
      refine card_le_card_of_injOn (fun a => a ∆ t) ?_ (fun _ _ _ _ e =>
        symmDiff_left_inj.mp e)
      intro a ha
      refine mem_sdiff.mpr ⟨plusMem.mpr ⟨a,ha,t,ht,rfl⟩,fun b => ?_⟩
      exact bad (plusMem.mpr ⟨a,ha,_,b,symmDiff_symmDiff_cancel_left a t⟩)
    have l := Nat.mul_le_mul_right H.card (show 2 ≤ R.card from big)
    omega
  exact few.not_ge (pairsQ24 h ra distinct x y xr yr ne t ht bad)


-- A triple outside the pair sum uses every nonzero representative once.
theorem outSp24 {R : Family} {a b c : Word}
    (z : (∅ : Word) ∈ R) (t : R.card ≤ 4)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (e : a ∆ b ∆ c ∉ plus R R) :
    R = {∅,a,b,c} ∧ R.card = 4 ∧ a ∆ b ∆ c = R.fold (fun x y : Word => x ∆ y) (∅:Word) id := by
  have single (x : Word) (p : x ∈ R) : x ∈ plus R R :=
    plusMem.mpr ⟨x,p,∅,z,by simp [Finset.symmDiff_def]⟩
  have za : a ≠ ∅ := by
    rintro rfl
    rw [show (∅ : Word) ∆ b = b by simp [Finset.symmDiff_def]] at e
    exact e (plusMem.mpr ⟨_,hb,_,hc,rfl⟩)
  have zb : b ≠ ∅ := by
    rintro rfl
    rw [show a ∆ (∅ : Word) = a by simp [Finset.symmDiff_def]] at e
    exact e (plusMem.mpr ⟨_,ha,_,hc,rfl⟩)
  have zc : c ≠ ∅ := by
    rintro rfl
    rw [show (a ∆ b) ∆ (∅ : Word) = a ∆ b by simp [Finset.symmDiff_def]] at e
    exact e (plusMem.mpr ⟨_,ha,_,hb,rfl⟩)
  have ab : a ≠ b := by
    rintro rfl
    rw [symmDiff_self,bot_symmDiff] at e
    exact e (single _ hc)
  have ac : a ≠ c := by
    rintro rfl
    rw [symmDiff_comm a b,symmDiff_symmDiff_cancel_right] at e
    exact e (single _ hb)
  have bc : b ≠ c := by
    rintro rfl
    rw [symmDiff_symmDiff_cancel_right] at e
    exact e (single _ ha)
  have hs : ({∅,a,b,c} : Family) ⊆ R := insert_subset z (insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)))
  have h₀ : (∅:Word) ∉ ({a,b,c}:Family) := by simp [Ne.symm za,Ne.symm zb,Ne.symm zc]
  have h₁ : a ∉ ({b,c}:Family) := by simp [ab,ac]
  have h₂ : b ∉ ({c}:Family) := by simp [bc]
  have sz : ({∅,a,b,c}:Family).card = 4 := by
    rw [card_insert_of_notMem h₀,card_insert_of_notMem h₁,card_insert_of_notMem h₂,card_singleton]
  have eq := (eq_of_subset_of_card_le hs (t.trans sz.ge)).symm
  refine ⟨eq,eq ▸ sz,?_⟩
  rw [eq,fold_insert h₀,fold_insert h₁,fold_insert h₂,fold_singleton]
  simp only [id_eq,symmDiff_assoc]
  simp [Finset.symmDiff_def]

theorem stepSp24 {R : Family} (z : (∅ : Word) ∈ R) (t : R.card ≤ 4)
    {x d : Word} (hx : x ∈ plus (plus R R) R) (hd : d ∈ R) :
    x ∆ d ∈ plus (plus R R) R := by
  by_cases h : x ∈ plus R R
  · exact plusMem.mpr ⟨x,h,d,hd,rfl⟩
  obtain ⟨p,hp,c,hc,rfl⟩ := plusMem.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp hp
  rw [(outSp24 z t ha hb hc h).1] at hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl
  · rw [show (a ∆ b ∆ c) ∆ (∅:Word) = a ∆ b ∆ c by simp [Finset.symmDiff_def]]
    exact hx
  · rw [symmDiff_right_comm _ c d,symmDiff_comm d b,symmDiff_symmDiff_cancel_right]
    exact plusMem.mpr ⟨_,plusMem.mpr ⟨b,hb,∅,z,rfl⟩,c,hc,by simp [Finset.symmDiff_def]⟩
  · rw [symmDiff_right_comm _ c d,symmDiff_symmDiff_cancel_right]
    exact plusMem.mpr ⟨_,plusMem.mpr ⟨a,ha,∅,z,rfl⟩,c,hc,by simp [Finset.symmDiff_def]⟩
  · rw [symmDiff_symmDiff_cancel_right]
    exact plusMem.mpr ⟨_,plusMem.mpr ⟨a,ha,b,hb,rfl⟩,∅,z,by simp [Finset.symmDiff_def]⟩

theorem span24 {R : Family} (z : (∅ : Word) ∈ R) (t : R.card ≤ 4) :
    linear (plus (plus R R) R) ∧ ∃ x : Word, plus (plus R R) R ⊆ insert x (plus R R) ∧
      (R.card ≤ 3 → plus (plus R R) R ⊆ plus R R) := by
  refine ⟨⟨?_,?_⟩,R.fold (fun x y : Word => x ∆ y) (∅:Word) id,?_,?_⟩
  · exact plusMem.mpr ⟨_,plusMem.mpr ⟨∅,z,∅,z,rfl⟩,∅,z,by simp⟩
  · intro y hy
    obtain ⟨x,hx,v,hv,rfl⟩ := plusMem.mp hy
    obtain ⟨p,hp,c,hc,rfl⟩ := plusMem.mp hv
    obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp hp
    rw [←symmDiff_assoc,←symmDiff_assoc]
    exact stepSp24 z t (stepSp24 z t (stepSp24 z t hx ha) hb) hc
  · intro x hx
    by_cases h : x ∈ plus R R
    · exact mem_insert_of_mem h
    obtain ⟨p,hp,c,hc,rfl⟩ := plusMem.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp hp
    exact mem_insert.mpr (Or.inl (outSp24 z t ha hb hc h).2.2)
  intro small x hx
  by_contra h
  obtain ⟨p,hp,c,hc,rfl⟩ := plusMem.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp hp
  have := (outSp24 z t ha hb hc h).2.1
  omega

-- A product of the independent points on d coordinates and a free n-cube.
theorem pools24 (n d : ℕ) : ∃ (I : Word) (S : Family), I.card = d+n ∧
    standard I ⊆ S ∧ S ⊆ I.powerset ∧ S.card = (d+1)*2^n ∧
    (plus S S).card ≤ (d+1+d.choose 2)*2^n := by
  let I := range (d+n)
  let D := range d
  let J := I \ D
  have a : D ⊆ I := range_mono (by omega)
  have b : J ⊆ I := sdiff_subset
  have hD : D.card=d := card_range d
  have hJ : J.card=n := by
    unfold J
    rw [card_sdiff_of_subset a,hD,card_range]
    omega
  have stack : standard D ⊆ D.powerset := by
    rw [standardBall]
    exact ballSub _ _
  let S := plus (standard D) J.powerset
  have lift (x y : Word) (u : (x,y) ∈ standard D ×ˢ J.powerset) :
      ((x ∆ y) ∩ D,(x ∆ y) \ D) = (x,y) := by
    obtain ⟨p,q⟩ := mem_product.mp u
    have w := mem_powerset.mp (stack p)
    have z := mem_powerset.mp q
    apply Prod.ext <;> ext i <;> simp only [mem_sdiff,mem_inter,mem_symmDiff] <;>
      have g : i ∈ x → i ∈ D := fun t => w t
    · have l : i ∈ y → i ∉ D := fun t => (mem_sdiff.mp (z t)).2
      tauto
    have l : i ∈ y → i ∉ D := fun t => (mem_sdiff.mp (z t)).2
    tauto
  refine ⟨I,S,card_range _,?_,plusIn (stack.trans (powerset_mono.mpr a)) (powerset_mono.mpr b),?_,?_⟩
  · intro x h
    have z : (∅ : Word) ∈ standard D := by simp [standard]
    rcases standardMem.mp h with rfl|⟨i,t,rfl⟩
    · exact plusMem.mpr ⟨_,z,∅,by simp,by simp⟩
    by_cases p : i ∈ D
    · exact plusMem.mpr ⟨_,standardMem.mpr (Or.inr ⟨i,p,rfl⟩),∅,by simp,by simp⟩
    exact plusMem.mpr ⟨_,z,{i},mem_powerset.mpr (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨t,p⟩)),by simp⟩
  · unfold S plus
    rw [card_image_iff.mpr,card_product,standardSize,hD,card_powerset,hJ]
    rintro ⟨x,y⟩ p ⟨z,w⟩ q e
    exact (lift x y p).symm.trans ((congrArg (fun v => (v ∩ D,v \ D)) e).trans (lift z w q))
  have s : plus S S ⊆ plus (plus (standard D) (standard D)) J.powerset := by
    intro x m
    obtain ⟨_,p,_,q,rfl⟩ := plusMem.mp m
    obtain ⟨u,t,v,l,rfl⟩ := plusMem.mp p
    obtain ⟨y,g,z,k,rfl⟩ := plusMem.mp q
    refine plusMem.mpr ⟨_,plusMem.mpr ⟨_,t,_,g,rfl⟩,v ∆ z,
      mem_powerset.mpr (xorIn (mem_powerset.mp l) (mem_powerset.mp k)),?_⟩
    rw [←symmDiff_assoc, symmDiff_right_comm u y v, symmDiff_assoc (u ∆ v)]
  refine (card_le_card s).trans (card_image_le.trans ?_)
  rw [card_product,card_powerset,hJ]
  have u := standardSum D
  rw [hD] at u
  exact Nat.mul_le_mul_right _ u

theorem quadratic24 {n : ℕ} (h : 4 ≤ n) : (n:ℝ)^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have t : (4:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ (2:ℝ) n,Nat.cast_succ]
    nlinarith

-- Keep every basis vector when thinning the product. This gives full affine span.
theorem thin24 (n d b : ℕ) (hb : d+1+d.choose 2=b)
    (K c : ℝ) (hk : 1 ≤ K) (h : (b:ℝ) ≤ K * (d+1))
    (f : Fbound anySet K c) (hn : 4 ≤ n) (big : K*(d+2) ≤ n) :
    (2:ℝ)^d * 2^n ≤ c * ((b:ℝ)*2^n/K + 1) := by
  obtain ⟨I,S,t,u,v,z,w⟩ := pools24 n d
  have pk : 0 < K := by linarith
  have pb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have nr : (4:ℝ) ≤ n := by exact_mod_cast hn
  let m := ⌈(b:ℝ)*2^n/K⌉₊
  have l : (standard I).card ≤ m := by
    rw [standardSize,t]
    apply (Nat.cast_le (α:=ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ pk]
    push_cast
    calc
      _ ≤ ((n:ℝ)*(d+2))*K := mul_le_mul_of_nonneg_right
        (by nlinarith [show (0:ℝ) ≤ d by positivity]) pk.le
      _ = K*(d+2)*n := by ring
      _ ≤ (n:ℝ)^2 := by rw [sq];gcongr
      _ ≤ (2:ℝ)^n := quadratic24 hn
      _ ≤ _ := le_mul_of_one_le_left (by positivity) pb
  have g : m ≤ S.card := by
    rw [z]
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ pk]
    push_cast
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0:ℝ)≤2) n)).trans_eq (by ring)
  obtain ⟨A,p,q,e⟩ := exists_subsuperset_card_eq u l g
  have ne : A.Nonempty := ⟨∅,p (by simp [standard])⟩
  have ap : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have sub : plus A A ⊆ plus S S := by
    intro x y
    obtain ⟨i,a,j,r,rfl⟩ := plusMem.mp y
    exact plusMem.mpr ⟨_,q a,_,q r,rfl⟩
  have dbl : doubling A ≤ K := by
    apply (div_le_iff₀ ap).mpr
    rw [e,mul_comm]
    have a := (card_le_card sub).trans w
    rw [hb] at a
    exact le_trans (by exact_mod_cast a : ((plus A A).card:ℝ) ≤ b*2^n)
      ((div_le_iff₀ pk).mp (Nat.le_ceil _))
  obtain ⟨V,_,av,mv,cost⟩ := f I A (q.trans v) ne trivial dbl
  have span := card_le_card (standardSpan av (p.trans mv))
  rw [card_powerset,t,pow_add] at span
  have full : (2:ℝ)^d*2^n ≤ c*A.card := le_trans (by exact_mod_cast span) cost
  have cp := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) full) ap.le
  rw [e] at full
  exact full.trans (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by positivity)).le cp.le)

theorem approx24 (d b : ℕ) (hb : d+1+d.choose 2=b)
    (K c : ℝ) (hk : 1 ≤ K) (h : (b:ℝ) ≤ K * (d+1))
    (f : Fbound anySet K c) : (2:ℝ)^d * K ≤ b*c := by
  by_contra! lt
  have pos : 0 < (2:ℝ)^d * K - b*c := sub_pos.mpr lt
  obtain ⟨n,t⟩ := exists_nat_gt (max 4 (max (K*(d+2)) (c*K/(2^d*K-b*c))))
  have l : (4:ℝ) ≤ n := (le_max_left _ _).trans t.le
  have hn : 4 ≤ n := by exact_mod_cast l
  have q := lt_of_le_of_lt (le_max_right _ _) t
  have w := thin24 n d b hb K c hk h f hn ((le_max_left _ _).trans q.le)
  have pk : 0 < K := by linarith
  have e : c*K < (2:ℝ)^n * (2^d*K-b*c) := by
    have g := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) q)
    exact g.trans_le (mul_le_mul_of_nonneg_right
      ((by nlinarith : (n:ℝ) ≤ n^2).trans (quadratic24 hn)) pos.le)
  have m := mul_le_mul_of_nonneg_right w pk.le
  rw [mul_assoc c, add_mul, div_mul_cancel₀ _ pk.ne'] at m
  linarith

theorem frac24 (K : ℝ) (h : 1 ≤ K) : lower (Fbound anySet K) K ∧
    (7/4 ≤ K → K < 9/5 → lower (Fbound anySet K) (8/7*K)) := by
  constructor
  · intro c f
    have p := approx24 0 1 (by decide) K c h (by norm_num; exact h) f
    simpa using p
  intro hk _ c f
  have p := approx24 3 7 (by decide) K c h (by push_cast; linarith) f
  push_cast at p
  linarith

theorem costSmall24 (a h t s v : ℕ)
    (_hp : 0 < h) (ha : a ≤ t*h) (e : t*h+a ≤ s+h) (l : 5*s < 9*a) :
    t ≤ 4 ∧ (h ∣ s → v ≤ s+h → (t ≤ 3 → v ≤ s) →
      7*v ≤ 8*s ∧ (4*s < 7*a → v ≤ s)) := by
  have m : t ≤ 4 := by
    by_contra! hi
    have z := Nat.mul_le_mul_right h hi
    omega
  refine ⟨m,?_⟩
  intro d b c
  by_cases t3 : t ≤ 3
  · have := c t3
    omega
  rw [show t=4 by omega] at ha e
  obtain ⟨k,hk⟩ := d
  have tt : 7*h ≤ s := by
    by_contra! hh
    have kc : k < 7 := by
      by_contra! ku
      have := Nat.mul_le_mul_left h ku
      omega
    have := Nat.mul_le_mul_left h (show k ≤ 6 by omega)
    omega
  omega

theorem mix24 {G H : Family} (g : linear G) (h : linear H) : linear (plus G H) := by
  refine ⟨plusMem.mpr ⟨∅,g.1,∅,h.1,by simp⟩,?_⟩
  intro t ht
  obtain ⟨x,hx,y,hy,rfl⟩ := plusMem.mp ht
  obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := plusMem.mp hy
  refine plusMem.mpr ⟨_,g.2 (plusMem.mpr ⟨a,ha,c,hc,rfl⟩),_,
    h.2 (plusMem.mpr ⟨b,hb,d,hd,rfl⟩),?_⟩
  rw [symmDiff_assoc,← symmDiff_assoc c,symmDiff_comm c b,symmDiff_assoc b,symmDiff_assoc a]

theorem gapSum24 {A H R : Family} (h : linear H) (az : (∅:Word) ∈ A) (eq : plus R H = plus A H)
    (big : plus (plus R R) H ⊆ plus A A) : H.card ∣ (plus A A).card := by
  let S := plus (plus R R) H
  have sub : plus A A ⊆ S := by
    have w : A ⊆ plus R H := by
      rw [eq]
      exact fun t ht => plusMem.mpr ⟨t,ht,∅,h.1,by simp⟩
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := plusMem.mp ht
    obtain ⟨a,ha,b,hb,rfl⟩ := plusMem.mp (w hx)
    obtain ⟨c,hc,d,hd,rfl⟩ := plusMem.mp (w hy)
    refine plusMem.mpr ⟨_,plusMem.mpr ⟨a,ha,c,hc,rfl⟩,_,
      h.2 (plusMem.mpr ⟨b,hb,d,hd,rfl⟩),?_⟩
    rw [symmDiff_assoc,← symmDiff_assoc c,symmDiff_comm c b,symmDiff_assoc b,symmDiff_assoc a]
  have t : plus S H = S := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨u,hu,v,hv,rfl⟩ := plusMem.mp hx
      obtain ⟨z,hz,w,hw,rfl⟩ := plusMem.mp hu
      exact plusMem.mpr ⟨z,hz,_,h.2 (plusMem.mpr ⟨w,hw,v,hv,rfl⟩),(symmDiff_assoc _ _ _).symm⟩
    exact fun x hx => plusMem.mpr ⟨x,hx,∅,h.1,by simp⟩
  have z : (∅:Word) ∈ S := by
    exact sub (plusMem.mpr ⟨∅,az,∅,az,by simp⟩)
  obtain ⟨B,_,_,_,_,e⟩ := repsQ24 h z
  rw [Subset.antisymm sub big,← t,e]
  exact dvd_mul_left _ _

theorem minSpace24 {I : Word} {A : Family} (a : A ⊆ I.powerset) :
    ∃ G ⊆ I.powerset, linear G ∧ A ⊆ G ∧ ∀ H ⊆ G, linear H → A ⊆ H → H=G := by
  let P := I.powerset.powerset.filter fun G => linear G ∧ A ⊆ G
  have lp : linear I.powerset :=
    ⟨mem_powerset.mpr (empty_subset _),plusIn (Subset.refl _) (Subset.refl _)⟩
  have ne : P.Nonempty := ⟨I.powerset,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),lp,a⟩⟩
  obtain ⟨G,m,s⟩ := exists_min_image P Finset.card ne
  obtain ⟨sub,l,z⟩ := mem_filter.mp m
  have u := mem_powerset.mp sub
  exact ⟨G,u,l,z,fun H b h c => eq_of_subset_of_card_le b
    (s H (mem_filter.mpr ⟨mem_powerset.mpr (b.trans u),h,c⟩))⟩

theorem has24 {A H : Family} (h : linear H) : A ⊆ plus A H :=
  fun t ht => plusMem.mpr ⟨t,ht,∅,h.1,by simp⟩

theorem extend24 {R H A : Family} (z : (∅:Word) ∈ R) (t : R.card ≤ 4)
    (sub : A ⊆ plus R H) (big : plus (plus R R) H ⊆ plus A A) (h : linear H) :
    ∃ V : Family, linear V ∧ A ⊆ V ∧ V.card ≤ (plus A A).card + H.card ∧
      (R.card ≤ 3 → V.card ≤ (plus A A).card) ∧ V = plus (plus (plus R R) R) H := by
  obtain ⟨w,x,s,l⟩ := span24 z t
  let V := plus (plus (plus R R) R) H
  have a : A ⊆ V := by
    intro u hu
    obtain ⟨i,hi,j,hj,rfl⟩ := plusMem.mp (sub hu)
    exact plusMem.mpr ⟨_,plusMem.mpr ⟨_,plusMem.mpr ⟨i,hi,∅,z,rfl⟩,∅,z,rfl⟩,j,hj,by simp⟩
  refine ⟨V,mix24 w h,a,?_,?_,rfl⟩
  · have r : V ⊆ plus A A ∪ trAt24 H x := by
      intro u hu
      obtain ⟨i,hi,j,hj,rfl⟩ := plusMem.mp hu
      rcases mem_insert.mp (s hi) with e|e
      · subst i
        exact mem_union_right _ (mem_image.mpr ⟨j,hj,symmDiff_comm _ _⟩)
      exact mem_union_left _ (big (plusMem.mpr ⟨i,e,j,hj,rfl⟩))
    exact (card_le_card r).trans ((card_union_le _ _).trans_eq (by rw [trCardAt24]))
  · intro b
    apply card_le_card
    intro u hu
    obtain ⟨i,hi,j,hj,rfl⟩ := plusMem.mp hu
    exact big (plusMem.mpr ⟨i,l b hi,j,hj,rfl⟩)

theorem spaceSize24 {I : Word} {A : Family} (a : A ⊆ I.powerset) (z : (∅:Word) ∈ A)
    (l : 5*(plus A A).card < 9*A.card) :
    ∃ V ⊆ I.powerset, linear V ∧ A ⊆ V ∧ 7*V.card ≤ 8*(plus A A).card ∧
      (4*(plus A A).card < 7*A.card → V.card ≤ (plus A A).card) := by
  obtain ⟨G,u,g,aG,m⟩ := minSpace24 a
  by_cases eq : plus A A = G
  · exact ⟨G,u,g,aG,by rw [eq];omega,by rw [eq];omega⟩
  obtain ⟨H,w,h,p,b⟩ := atom24 g aG z eq
  have pos : 0 < H.card := card_pos.mpr ⟨∅,h.1⟩
  have small : (plus A H).card < A.card + H.card := by omega
  obtain ⟨R,ra,r0,e,j,d⟩ := denseCos24 h z small
  have t : 1 < R.card := by
    by_contra! le
    have sing : R = {∅} := eq_of_subset_of_card_le (singleton_subset_iff.mpr r0)
      (by simpa using le) |>.symm
    have aH : A ⊆ H := by
      intro x hx
      have mem := has24 h hx
      rw [← e,sing] at mem
      obtain ⟨y,hy,v,hv,rfl⟩ := plusMem.mp mem
      rw [mem_singleton.mp hy]
      simpa [Finset.symmDiff_def] using hv
    have same := m H w h aH
    apply p
    apply Subset.antisymm (containedAt24 g aG w)
    intro x hx
    exact plusMem.mpr ⟨∅,z,x,same.symm ▸ hx,by simp⟩
  have b' := d t
  have rhs := card_le_card (has24 (A:=A) h)
  rw [j] at rhs b
  have cost := costSmall24 A.card H.card R.card (plus A A).card G.card pos rhs b l
  have rg := ra.trans aG
  have sg : A ⊆ plus R H := e.symm ▸ has24 h
  obtain ⟨V,v,av,cap,tiny,eqv⟩ := extend24 r0 cost.1 sg b' h
  have vg : V ⊆ G := by
    rw [eqv]
    exact containedAt24 g (containedAt24 g (containedAt24 g rg rg) rg) w
  have same := m V vg v av
  rw [same] at cap tiny
  obtain ⟨q,q'⟩ := cost.2 (gapSum24 h z e b') cap tiny
  exact ⟨G,u,g,aG,q,q'⟩

theorem upper24 (K : ℝ) (l : K < 9/5) :
    Fbound smd K (if K < 7/4 then K else 8/7*K) := by
  intro I A a n s d
  obtain ⟨x,hx⟩ := n
  have z := s.1 x hx ∅ (empty_subset x)
  have pos : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have u := (div_le_iff₀ pos).mp d
  have p : 5*((plus A A).card:ℝ) < 9*A.card := by
    linarith [mul_lt_mul_of_pos_right l pos]
  obtain ⟨V,v,h,sub,b,t⟩ := spaceSize24 a z (by exact_mod_cast p)
  have ne : V.Nonempty := ⟨∅,h.1⟩
  refine ⟨V,v,⟨ne,?_⟩,sub,?_⟩
  · exact containedAt24 h h.2 (Subset.refl V)
  split
  · next k =>
      have strict : 4*((plus A A).card:ℝ) < 7*A.card := by
        linarith [mul_lt_mul_of_pos_right k pos]
      exact le_trans (by exact_mod_cast t (by exact_mod_cast strict)) u
  · have b' : 7*(V.card:ℝ) ≤ 8*(plus A A).card := by exact_mod_cast b
    linarith

-- [REPAIR] Proof only L633-638. Lower bounds use subsets of prescribed size containing a spanning set, with rounding error tending to zero. Upper bounds use a minimal-expansion subgroup and count its cosets, preserving both endpoints, all real K and the same constants.
theorem prove_claim_24 : Audit.A8402.claim_24 := by
  intro K h
  obtain ⟨a,b⟩ := frac24 K h
  constructor
  · intro l
    have f := upper24 K (by linarith)
    rw [ite_eq_left l] at f
    exact ⟨reduction f,a⟩
  · intro k l
    have f := upper24 K l
    rw [ite_eq_right (not_lt.mpr k)] at f
    exact ⟨reduction f,b k l⟩

end Sub.S10385
