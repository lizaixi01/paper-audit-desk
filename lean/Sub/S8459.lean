import Mathlib
import Audit.A7389

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8459

open Audit.A7389

variable {P : Type} {L : Set (Set P)} {S T E F : Set P} {p x y z : P}

def meeting (L : Set (Set P)) (a b c d : P) :=
  ∃ l ∈ L, ∃ m ∈ L, a ∈ l ∧ b ∈ l ∧ c ∈ m ∧ d ∈ m ∧ ∃ w, w ∈ l ∧ w ∈ m

structure PlaneAxioms (L : Set (Set P)) : Prop where
  line : ∀ a b : P, a ≠ b → ∃! l, l ∈ L ∧ a ∈ l ∧ b ∈ l
  swap : ∀ a b c d : P, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (∀ l ∈ L, ¬ (a ∈ l ∧ b ∈ l ∧ c ∈ l)) →
    (∀ l ∈ L, ¬ (a ∈ l ∧ b ∈ l ∧ d ∈ l)) →
    (∀ l ∈ L, ¬ (a ∈ l ∧ c ∈ l ∧ d ∈ l)) →
    (∀ l ∈ L, ¬ (b ∈ l ∧ c ∈ l ∧ d ∈ l)) →
    meeting L a b c d → meeting L a c b d

lemma PlaneAxioms.meet (H : PlaneAxioms L) {a b c d : P} (h : meeting L a b c d) :
    meeting L a c b d := by
  obtain ⟨l,hl,m,hm,ha,hb,hc,hd,hw⟩ := h
  have hline (x y : P) (hx : x ∈ l) : ∃ u ∈ L, x ∈ u ∧ y ∈ u := by
    by_cases he : x=y
    · exact ⟨l,hl,hx,he ▸ hx⟩
    exact (H.line x y he).exists
  obtain ⟨u,hu,hau,hcu⟩ := hline a c ha
  obtain ⟨v,hv,hbv,hdv⟩ := hline b d hb
  by_cases h1 : ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ c ∈ t
  · obtain ⟨t,ht,h1,h2,h3⟩ := h1
    exact ⟨t,ht,v,hv,h1,h3,hbv,hdv,b,h2,hbv⟩
  by_cases h2 : ∃ t ∈ L, a ∈ t ∧ b ∈ t ∧ d ∈ t
  · obtain ⟨t,ht,h1,h2,h3⟩ := h2
    exact ⟨u,hu,t,ht,hau,hcu,h2,h3,a,hau,h1⟩
  by_cases h3 : ∃ t ∈ L, a ∈ t ∧ c ∈ t ∧ d ∈ t
  · obtain ⟨t,ht,h1,h2,h3⟩ := h3
    exact ⟨t,ht,v,hv,h1,h2,hbv,hdv,d,h3,hdv⟩
  by_cases h4 : ∃ t ∈ L, b ∈ t ∧ c ∈ t ∧ d ∈ t
  · obtain ⟨t,ht,h1,h2,h3⟩ := h4
    exact ⟨u,hu,t,ht,hau,hcu,h1,h3,c,hcu,h2⟩
  apply H.swap a b c d
  · rintro rfl; exact h1 ⟨u,hu,hau,hau,hcu⟩
  · rintro rfl; exact h1 ⟨l,hl,ha,hb,ha⟩
  · rintro rfl; exact h2 ⟨l,hl,ha,hb,ha⟩
  · rintro rfl; exact h1 ⟨l,hl,ha,hb,hb⟩
  · rintro rfl; exact h2 ⟨l,hl,ha,hb,hb⟩
  · rintro rfl; exact h3 ⟨u,hu,hau,hcu,hcu⟩
  · exact fun t ht hh => h1 ⟨t,ht,hh⟩
  · exact fun t ht hh => h2 ⟨t,ht,hh⟩
  · exact fun t ht hh => h3 ⟨t,ht,hh⟩
  · exact fun t ht hh => h4 ⟨t,ht,hh⟩
  exact ⟨l,hl,m,hm,ha,hb,hc,hd,hw⟩

def joinPoint (L : Set (Set P)) (S : Set P) (p : P) :=
  {x | x=p ∨ ∃ a ∈ S, ∃ l ∈ L, p ∈ l ∧ a ∈ l ∧ x ∈ l}

lemma through_base (H : PlaneAxioms L) (hs : IsProjSubspace L S)
    (hx : x ∈ S) (hy : y ∈ joinPoint L S p)
    (hxy : x ≠ y) (hl : T ∈ L) (hxt : x ∈ T) (hyt : y ∈ T) (hz : z ∈ T) :
    z ∈ joinPoint L S p := by
  rcases hy with rfl|⟨a,ha,l,hll,hp,hal,hyl⟩
  · exact Or.inr ⟨x,hx,T,hl,hyt,hxt,hz⟩
  by_cases he : x=a
  · subst a
    have he := (H.line x y hxy).unique ⟨hl,hxt,hyt⟩ ⟨hll,hal,hyl⟩
    exact Or.inr ⟨x,hx,l,hll,hp,hal,he ▸ hz⟩
  have mh : meeting L x z a p := ⟨T,hl,l,hll,hxt,hz,hal,hp,y,hyt,hyl⟩
  obtain ⟨u,hu,v,hv,hxu,hau,hzv,hpv,w,hwu,hwv⟩ := H.meet mh
  exact Or.inr ⟨w,hs x a hx ha he u hu hxu hau w hwu,v,hv,hpv,hwv,hzv⟩

lemma join_subspace (H : PlaneAxioms L) (hs : IsProjSubspace L S) (hp : p ∉ S) :
    IsProjSubspace L (joinPoint L S p) := by
  intro x y hx hy hxy T ht hxt hyt z hz
  have hh (a : P) (ha : a ∈ S) (l : Set P) (hl : l ∈ L) (hpl : p ∈ l) (hal : a ∈ l)
      (hxl : x ∈ l) (hyl : y ∈ l) : z ∈ joinPoint L S p := by
    have he := (H.line x y hxy).unique ⟨ht,hxt,hyt⟩ ⟨hl,hxl,hyl⟩
    exact Or.inr ⟨a,ha,l,hl,hpl,hal,he ▸ hz⟩
  have hx' := hx
  have hy' := hy
  rcases hx with hxp|⟨a,ha,u,hu,hpu,hau,hxu⟩
  · rcases hy with hyp|⟨b,hb,v,hv,hpv,hbv,hyv⟩
    · exact (hxy (hxp.trans hyp.symm)).elim
    exact hh b hb v hv hpv hbv (by rwa [hxp]) hyv
  rcases hy with hyp|⟨b,hb,v,hv,hpv,hbv,hyv⟩
  · exact hh a ha u hu hpu hau hxu (by rwa [hyp])
  by_cases hab : a=b
  · subst b
    have he := (H.line p a (fun h => hp (h.symm ▸ ha))).unique
      ⟨hu,hpu,hau⟩ ⟨hv,hpv,hbv⟩
    exact hh a ha u hu hpu hau hxu (by rwa [he])
  have mh : meeting L x a y b := ⟨u,hu,v,hv,hxu,hau,hyv,hbv,p,hpu,hpv⟩
  obtain ⟨l,hl,m,hm,hxl,hyl,ham,hbm,w,hwl,hwm⟩ := H.meet mh
  have he := (H.line x y hxy).unique ⟨hl,hxl,hyl⟩ ⟨ht,hxt,hyt⟩
  have hw := hs a b ha hb hab m hm ham hbm w hwm
  by_cases hwx : w=x
  · exact through_base H hs (hwx ▸ hw) hy' hxy ht hxt hyt hz
  exact through_base H hs hw hx' hwx ht (he ▸ hwl) hxt hz

def hull (L : Set (Set P)) (F : Set P) :=
  {u | ∀ X, IsProjSubspace L X → F ⊆ X → u ∈ X}

lemma hull_closed (L : Set (Set P)) (F : Set P) : IsProjSubspace L (hull L F) :=
  fun a b ha hb hab l hl hal hbl z hz X hX hf =>
    hX a b (ha X hX hf) (hb X hX hf) hab l hl hal hbl z hz

lemma join_contains (H : PlaneAxioms L) (F : Set P) (p : P) : F ⊆ joinPoint L (hull L F) p := by
  intro x hx
  by_cases h : p=x
  · exact Or.inl h.symm
  obtain ⟨l,hl,hp,hx'⟩ := (H.line p x h).exists
  exact Or.inr ⟨x,fun _ _ hX => hX hx,l,hl,hp,hx',hx'⟩

lemma join_le (hs : IsProjSubspace L S) (hf : F ⊆ S) (hp : p ∈ S) (hn : p ∉ hull L F) :
    joinPoint L (hull L F) p ⊆ S := by
  rintro x (rfl|⟨a,ha,l,hl,hpl,hal,hxl⟩)
  · exact hp
  exact hs p a hp (ha S hs hf) (fun h => hn (h.symm ▸ ha)) l hl hpl hal x hxl

lemma join_exchange (hs : IsProjSubspace L S) (hf : F ⊆ S) (hx : x ∈ S)
    (h : x ∈ joinPoint L (hull L F) p) (hn : x ∉ hull L F) : p ∈ S := by
  rcases h with rfl|⟨a,ha,l,hl,hpl,hal,hxl⟩
  · exact hx
  exact hs x a hx (ha S hs hf) (fun h => hn (h.symm ▸ ha)) l hl hxl hal p hpl

def flatsOf (L : Set (Set P)) (E : Set P) :=
  {F | ∃ S, IsProjSubspace L S ∧ F = E ∩ S}

lemma unique_flat (H : PlaneAxioms L) (hf : F ∈ flatsOf L E) (hp : p ∈ E) (hn : p ∉ F) :
    ∃! G, G ∈ flatsOf L E ∧ F ⊂ G ∧ p ∈ G ∧
      (∀ G' ∈ flatsOf L E, F ⊂ G' → G' ⊆ G → G' = G) := by
  obtain ⟨S,hS,hf⟩ := hf
  have hle : F ⊆ E := hf.symm ▸ Set.inter_subset_left
  have hmin (x) (hx : x ∈ E) (hm : x ∈ hull L F) : x ∈ F :=
    hf.symm ▸ (show x ∈ E ∩ S from ⟨hx,hm S hS (hf.symm ▸ Set.inter_subset_right)⟩)
  have hpn : p ∉ hull L F := fun h => hn (hmin p hp h)
  let G := E ∩ joinPoint L (hull L F) p
  have hsub : G ∈ flatsOf L E := ⟨_,join_subspace H (hull_closed _ _) hpn,rfl⟩
  have hpg : p ∈ G := ⟨hp,Or.inl rfl⟩
  have hs : F ⊂ G :=
    ⟨fun x hx => ⟨hle hx,join_contains H F p hx⟩,fun h => hn (h hpg)⟩
  refine ⟨G,⟨hsub,hs,hpg,?_⟩,?_⟩
  · rintro _ ⟨T,hT,rfl⟩ hft ht
    obtain ⟨x,hx,hxf⟩ := Set.exists_of_ssubset hft
    have hFT := hft.1.trans Set.inter_subset_right
    have hpT := join_exchange hT hFT hx.2 (ht hx).2 (fun h => hxf (hmin x hx.1 h))
    exact Set.Subset.antisymm ht (Set.inter_subset_inter_right E (join_le hT hFT hpT hpn))
  rintro _ ⟨⟨T,hT,rfl⟩,hft,hpT,hcover⟩
  have hFT := hft.1.trans Set.inter_subset_right
  exact (hcover G hsub hs (Set.inter_subset_inter_right E (join_le hT hFT hpT.2 hpn))).symm

theorem prove_claim_13 : Audit.A7389.claim_13 := by
  intro P L _ hline hswap E
  have H : PlaneAxioms L := ⟨hline,hswap⟩
  refine ⟨⟨Set.univ,fun _ _ _ _ _ _ _ _ _ _ _ => trivial,by simp⟩,?_,
    ⟨∅,fun _ _ h => h.elim,by simp⟩,fun _ hf _ hp hn => unique_flat H hf hp hn⟩
  rintro _ ⟨S,hS,rfl⟩ _ ⟨T,hT,rfl⟩
  refine ⟨S ∩ T,?_,by ext; simp; tauto⟩
  intro x y hx hy h l hl hxl hyl z hz
  exact ⟨hS x y hx.1 hy.1 h l hl hxl hyl z hz,hT x y hx.2 hy.2 h l hl hxl hyl z hz⟩

end Sub.S8459
