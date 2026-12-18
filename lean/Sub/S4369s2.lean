import Audit.A4369
import Audit.A4369s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4369s2

open Set

theorem coreBridge {L : Type} [PartialOrder L] [BoundedOrder L] (x : L) :
    x ∈ Audit.A4369.core L ↔ x ∈ Audit.A4369s2.coreSet L := by
  change (x = ⊥ ∨ x = ⊤ ∨ IsAtom x) ↔ (IsAtom x ∨ x = ⊥ ∨ x = ⊤)
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem normBridge {L : Type} [PartialOrder L] [BoundedOrder L] (U : L → L → L) :
    Audit.A4369.TriNorm U ↔ Audit.A4369s2.tNorm U := by
  unfold Audit.A4369.TriNorm Audit.A4369s2.tNorm
  constructor
  · rintro ⟨hunit,hcomm,hmono,hassoc⟩
    refine ⟨?_,hcomm,hassoc,hunit⟩
    intro a b c d hab hcd
    have h := hmono a c d hcd
    exact h.trans (by rw [hcomm a d, hcomm b d]; exact hmono d a b hab)
  · rintro ⟨hmono,hcomm,hassoc,hunit⟩
    exact ⟨hunit,hcomm,fun a b c hbc => hmono a a b c le_rfl hbc,hassoc⟩

theorem coreNormBridge {L : Type} [PartialOrder L] [BoundedOrder L]
    (T : L → L → L) (t : Audit.A4369s2.Core L → Audit.A4369s2.Core L → Audit.A4369s2.Core L)
    (rel : ∀ a b, T a.val b.val = (t a b).val) :
    Audit.A4369.NormOn (Audit.A4369.core L) T ↔ Audit.A4369s2.coreTNorm t := by
  unfold Audit.A4369.NormOn Audit.A4369.ClosedOn Audit.A4369s2.coreTNorm
  have mem (a : Audit.A4369s2.Core L) : a.val ∈ Audit.A4369.core L := (coreBridge a.val).mpr a.property
  constructor
  · rintro ⟨_,hunit,hcomm,hmono,hassoc⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro a b c d hab hcd
      rw [← rel a c, ← rel b d]
      exact (hmono a.val (mem a) c.val (mem c) d.val (mem d) hcd).trans
        (by
          rw [hcomm a.val (mem a) d.val (mem d), hcomm b.val (mem b) d.val (mem d)]
          exact hmono d.val (mem d) a.val (mem a) b.val (mem b) hab)
    · intro a b
      apply Subtype.ext
      rw [← rel a b, ← rel b a]
      exact hcomm a.val (mem a) b.val (mem b)
    · intro a b c
      apply Subtype.ext
      rw [← rel (t a b) c, ← rel a (t b c), ← rel a b, ← rel b c]
      exact hassoc a.val (mem a) b.val (mem b) c.val (mem c)
    · intro a
      apply Subtype.ext
      rw [← rel a ⟨⊤,Or.inr (Or.inr rfl)⟩]
      exact hunit a.val (mem a)
  · rintro ⟨hmono,hcomm,hassoc,hunit⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a ha b hb
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha⟩
      let b' : Audit.A4369s2.Core L := ⟨b,(coreBridge b).mp hb⟩
      change T a'.val b'.val ∈ Audit.A4369.core L
      rw [rel a' b']
      exact mem (t a' b')
    · intro a ha
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha⟩
      change T a'.val (⟨⊤,Or.inr (Or.inr rfl)⟩ : Audit.A4369s2.Core L).val = a'.val
      rw [rel a' ⟨⊤,Or.inr (Or.inr rfl)⟩, hunit a']
    · intro a ha b hb
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha⟩
      let b' : Audit.A4369s2.Core L := ⟨b,(coreBridge b).mp hb⟩
      change T a'.val b'.val = T b'.val a'.val
      rw [rel a' b', rel b' a', hcomm a' b']
    · intro a ha b hb c hc hbc
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha⟩
      let b' : Audit.A4369s2.Core L := ⟨b,(coreBridge b).mp hb⟩
      let c' : Audit.A4369s2.Core L := ⟨c,(coreBridge c).mp hc⟩
      change T a'.val b'.val ≤ T a'.val c'.val
      rw [rel a' b', rel a' c']
      exact hmono a' a' b' c' le_rfl hbc
    · intro a ha b hb c hc
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha⟩
      let b' : Audit.A4369s2.Core L := ⟨b,(coreBridge b).mp hb⟩
      let c' : Audit.A4369s2.Core L := ⟨c,(coreBridge c).mp hc⟩
      change T (T a'.val b'.val) c'.val = T a'.val (T b'.val c'.val)
      rw [rel a' b', rel b' c', rel (t a' b') c', rel a' (t b' c'), hassoc a' b' c']

theorem extensionBridge {L : Type} [Lattice L] [BoundedOrder L]
    (T U : L → L → L) (t : Audit.A4369s2.Core L → Audit.A4369s2.Core L → Audit.A4369s2.Core L)
    (rel : ∀ a b, T a.val b.val = (t a b).val) :
    Audit.A4369.ExtendsBy T U ↔ ∀ x y, IsLUB (Audit.A4369s2.generatedValues t x y) (U x y) := by
  constructor
  · intro h x y
    refine ⟨?_,?_⟩
    · intro z hz
      rcases hz with ⟨a,b,ha0,hax,hb0,hby,rfl⟩
      rw [← rel a b]
      exact (h x y (U x y)).mp le_rfl a.val ⟨(coreBridge a.val).mpr a.property,ha0,hax⟩
        b.val ⟨(coreBridge b.val).mpr b.property,hb0,hby⟩
    · intro z hz
      apply (h x y z).mpr
      intro a ha b hb
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha.1⟩
      let b' : Audit.A4369s2.Core L := ⟨b,(coreBridge b).mp hb.1⟩
      change T a'.val b'.val ≤ z
      rw [rel a' b']
      exact hz ⟨a',b',ha.2.1,ha.2.2,hb.2.1,hb.2.2,rfl⟩
  · intro h x y z
    constructor
    · intro hle a ha b hb
      let a' : Audit.A4369s2.Core L := ⟨a,(coreBridge a).mp ha.1⟩
      let b' : Audit.A4369s2.Core L := ⟨b,(coreBridge b).mp hb.1⟩
      change T a'.val b'.val ≤ z
      rw [rel a' b']
      exact ((h x y).1 ⟨a',b',ha.2.1,ha.2.2,hb.2.1,hb.2.2,rfl⟩).trans hle
    · intro hle
      apply (h x y).2
      intro v hv
      obtain ⟨a,b,ha0,hax,hb0,hby,rfl⟩ := hv
      rw [← rel a b]
      exact hle a.val ⟨(coreBridge a.val).mpr a.property,ha0,hax⟩ b.val
        ⟨(coreBridge b.val).mpr b.property,hb0,hby⟩

noncomputable def totalize {L : Type} [PartialOrder L] [BoundedOrder L]
    (t : Audit.A4369s2.Core L → Audit.A4369s2.Core L → Audit.A4369s2.Core L) (x y : L) : L := by
  classical
  exact if hx : x ∈ Audit.A4369s2.coreSet L then
    if hy : y ∈ Audit.A4369s2.coreSet L then (t ⟨x,hx⟩ ⟨y,hy⟩).val else ⊥
    else ⊥

theorem totalizeRel {L : Type} [PartialOrder L] [BoundedOrder L]
    (t : Audit.A4369s2.Core L → Audit.A4369s2.Core L → Audit.A4369s2.Core L)
    (a b : Audit.A4369s2.Core L) : totalize t a.val b.val = (t a b).val := by
  unfold totalize
  rw [dif_pos a.property, dif_pos b.property]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4369.claim_2 ↔ Audit.A4369s2.claim_1 := by
  unfold Audit.A4369.claim_2 Audit.A4369s2.claim_1
  constructor
  · intro h L lat bd atom size t ht
    let T := totalize t
    have hr : ∀ a b, T a.val b.val = (t a b).val := totalizeRel t
    obtain ⟨U,hExt,hNorm⟩ := h L size T ((coreNormBridge T t hr).mpr ht)
    exact ⟨U,(extensionBridge T U t hr).mp hExt,(normBridge U).mp hNorm⟩
  · intro h L lat bd atom size T hT
    let t : Audit.A4369s2.Core L → Audit.A4369s2.Core L → Audit.A4369s2.Core L :=
      fun a b => ⟨T a.val b.val,(coreBridge _).mp
        (hT.1 a.val ((coreBridge a.val).mpr a.property) b.val ((coreBridge b.val).mpr b.property))⟩
    have hr : ∀ a b, T a.val b.val = (t a b).val := fun _ _ => rfl
    obtain ⟨U,hExt,hNorm⟩ := h L size t ((coreNormBridge T t hr).mp hT)
    exact ⟨U,(extensionBridge T U t hr).mpr hExt,(normBridge U).mpr hNorm⟩

end Sub.S4369s2
