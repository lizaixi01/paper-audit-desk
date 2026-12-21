import Mathlib
import Audit.A8656

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9294

open Audit.A8656
variable {G: Type} [Group G] [Finite G] {H: Subgroup G}
theorem w64_qmem_dcSet {x w: G} :
    w ∈ dcSet H x ↔ ∃ a ∈ H, ∃ b ∈ H, w = a * x * b:=Iff.rfl
theorem w64_qself_mem_dcSet (x: G): x ∈ dcSet H x :=
  ⟨1, H.one_mem, 1, H.one_mem, by group⟩
theorem w64_qdcSet_eq_of_mem {x w: G} (hw: w ∈ dcSet H x) :
    dcSet H w = dcSet H x:=by
  obtain ⟨a, ha, b, hb, rfl⟩:=hw
  ext u
  constructor
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨c * a, H.mul_mem hc ha, b * d, H.mul_mem hb hd, by group⟩
  · rintro ⟨c, hc, d, hd, rfl⟩
    exact ⟨c * a⁻¹, H.mul_mem hc (H.inv_mem ha), b⁻¹ * d,
      H.mul_mem (H.inv_mem hb) hd, by group⟩
theorem w64_qmem_dcSet_inv {x w: G} (hw: w ∈ dcSet H x) :
    w⁻¹ ∈ dcSet H x⁻¹:=by
  obtain ⟨a, ha, b, hb, rfl⟩:=hw
  exact ⟨b⁻¹, H.inv_mem hb, a⁻¹, H.inv_mem ha, by group⟩
theorem w64_qmem_conjSub {g y: G} :
    y ∈ conjSub H g ↔ g⁻¹ * y * g ∈ H:=by
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hconj: (MulAut.conj g: G →* G) h = g * h * g⁻¹:=rfl
    rw [hconj]
    have: g⁻¹ * (g * h * g⁻¹) * g = h:=by group
    rw [this]; exact hh
  · intro hy
    refine ⟨g⁻¹ * y * g, hy, ?_⟩
    show g * (g⁻¹ * y * g) * g⁻¹ = y; group
theorem w64_qcoset_eq_iff {u v: G} :
    (Quotient.mk'' u: Quotient (QuotientGroup.rightRel H)) =
      Quotient.mk'' v ↔ v * u⁻¹ ∈ H:=by
  rw [Quotient.eq'', QuotientGroup.rightRel_eq]
def w64_qcosetSet (H: Subgroup G) (x: G) :
    Set (Quotient (QuotientGroup.rightRel H)) :=
  Quotient.mk'' '' dcSet H x
theorem w64_qcard_cosetSet (x: G) :
    Nat.card (w64_qcosetSet H x) = (conjSub H x⁻¹).relIndex H:=by
  classical
  set K': Subgroup H:=Subgroup.comap H.subtype (conjSub H x⁻¹) with hK'
  set ψ: Quotient (QuotientGroup.rightRel K') → w64_qcosetSet H x :=
    Quotient.lift
      (fun h: H => ⟨Quotient.mk'' (x * h),
        ⟨x * h, ⟨1, H.one_mem, h, h.2, by group⟩, rfl⟩⟩)
      (by
        intro h₁ h₂ hh
        apply Subtype.ext
        rw [w64_qcoset_eq_iff]
        have hh': ((h₂ * h₁⁻¹: H): G) ∈ conjSub H x⁻¹:=by
          have hh2: h₂ * h₁⁻¹ ∈ K':=QuotientGroup.rightRel_apply.mp hh
          exact hh2
        rw [w64_qmem_conjSub] at hh'
        have heq: (x * (h₂: G)) * (x * (h₁: G))⁻¹ =
            x * ((h₂ * h₁⁻¹: H): G) * x⁻¹:=by
          push_cast; group
        rw [heq]
        simpa using hh') with hψ
  have hψbij: Function.Bijective ψ:=by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with
      | _ h₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ h₂ =>
        apply Quotient.sound
        have hq': (Quotient.mk'' (x * (h₁: G)) :
            Quotient (QuotientGroup.rightRel H)) =
            Quotient.mk'' (x * (h₂: G)):=congrArg Subtype.val hq
        rw [w64_qcoset_eq_iff] at hq'
        apply QuotientGroup.rightRel_apply.mpr
        show ((h₂ * h₁⁻¹: H): G) ∈ conjSub H x⁻¹
        rw [w64_qmem_conjSub]
        have heq: x * ((h₂ * h₁⁻¹: H): G) * x⁻¹ =
            (x * (h₂: G)) * (x * (h₁: G))⁻¹:=by
          push_cast; group
        simp only [inv_inv]
        rw [heq]; exact hq'
    · rintro ⟨q, w, hw, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩:=hw
      refine ⟨Quotient.mk'' ⟨b, hb⟩, ?_⟩
      apply Subtype.ext
      show (Quotient.mk'' (x * b) :
          Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' (a * x * b)
      rw [w64_qcoset_eq_iff]
      have: (a * x * b) * (x * b)⁻¹ = a:=by group
      rw [this]; exact ha
  have hcard1: Nat.card (w64_qcosetSet H x) = K'.index:=by
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψbij)]
    haveI: Fintype (H ⧸ K'):=Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, QuotientGroup.card_quotient_rightRel,
      ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
  rw [hcard1]
  have hcardK: Nat.card K' = Nat.card ↥(conjSub H x⁻¹ ⊓ H):=by
    apply Nat.card_congr
    exact {
      toFun:=fun h => ⟨(h: G), h.2, h.1.2⟩
      invFun:=fun g => ⟨⟨(g: G), g.2.2⟩, g.2.1⟩
      left_inv:=fun h => by ext; rfl
      right_inv:=fun g => by ext; rfl }
  have h1:=Subgroup.relIndex_mul_card (conjSub H x⁻¹) H
  have h2:=Subgroup.index_mul_card K'
  rw [hcardK] at h2
  have hcpos: 0 < Nat.card ↥(conjSub H x⁻¹ ⊓ H):=Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hcpos (h2.trans h1.symm)
theorem w64_qinvolution_parity {α: Type} [DecidableEq α] (s: Finset α)
    (f: α → α) (hmem: ∀ a ∈ s, f a ∈ s) (hinv: ∀ a ∈ s, f (f a) = a) :
    s.card % 2 = (s.filter (fun a => f a = a)).card % 2:=by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    by_cases hfa: f a = a
    · have hsub: s \ {a} ⊂ s:=by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.sdiff_subset, ?_⟩
        intro hEq
        have: a ∈ s \ {a}:=hEq.symm ▸ ha
        simp at this
      have hmem': ∀ b ∈ s \ {a}, f b ∈ s \ {a}:=by
        intro b hb
        rw [Finset.mem_sdiff] at hb ⊢
        refine ⟨hmem b hb.1, ?_⟩
        simp only [Finset.mem_singleton]
        intro hfb
        apply hb.2
        simp only [Finset.mem_singleton]
        have:=hinv b hb.1
        rw [hfb, hfa] at this
        exact this.symm
      have hinv': ∀ b ∈ s \ {a}, f (f b) = b :=
        fun b hb => hinv b (Finset.mem_sdiff.mp hb).1
      have hih:=ih (s \ {a}) hsub hmem' hinv'
      have hcard: (s \ {a}).card = s.card - 1:=by
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha)]
        simp
      have hfilt: (s.filter (fun b => f b = b)).card =
          ((s \ {a}).filter (fun b => f b = b)).card + 1:=by
        have: s.filter (fun b => f b = b) =
            insert a ((s \ {a}).filter (fun b => f b = b)):=by
          ext b
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_sdiff,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hb, hfb⟩
            by_cases hba: b = a
            · exact Or.inl hba
            · exact Or.inr ⟨⟨hb, hba⟩, hfb⟩
          · rintro (rfl | ⟨⟨hb, -⟩, hfb⟩)
            · exact ⟨ha, hfa⟩
            · exact ⟨hb, hfb⟩
        rw [this, Finset.card_insert_of_notMem]
        simp
      have hpos: 0 < s.card:=Finset.card_pos.mpr ⟨a, ha⟩
      omega
    · have hfa_mem: f a ∈ s:=hmem a ha
      have hsub: s \ {a, f a} ⊂ s:=by
        apply Finset.sdiff_ssubset _ ⟨a, by simp⟩
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact ha
        · exact hmem a ha
      have hmem': ∀ b ∈ s \ {a, f a}, f b ∈ s \ {a, f a}:=by
        intro b hb
        rw [Finset.mem_sdiff] at hb ⊢
        refine ⟨hmem b hb.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb ⊢
        constructor
        · intro hfb
          apply hb.2.2
          have:=hinv b hb.1
          rw [hfb] at this
          exact this.symm
        · intro hfb
          apply hb.2.1
          have h1:=hinv b hb.1
          have h2:=hinv a ha
          rw [hfb] at h1
          rw [h2] at h1
          exact h1.symm
      have hinv': ∀ b ∈ s \ {a, f a}, f (f b) = b :=
        fun b hb => hinv b (Finset.mem_sdiff.mp hb).1
      have hih:=ih (s \ {a, f a}) hsub hmem' hinv'
      have hcard: (s \ {a, f a}).card = s.card - 2:=by
        rw [Finset.card_sdiff_of_subset]
        · have: ({a, f a}: Finset α).card = 2:=by
            rw [Finset.card_pair (Ne.symm hfa)]
          omega
        · intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact ha
          · exact hfa_mem
      have hfilt: (s.filter (fun b => f b = b)) =
          (s \ {a, f a}).filter (fun b => f b = b):=by
        ext b
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hb, hfb⟩
          refine ⟨⟨hb, ?_⟩, hfb⟩
          rintro (rfl | rfl)
          · exact hfa hfb
          · rw [hinv a ha] at hfb
            exact hfa hfb.symm
        · rintro ⟨⟨hb, -⟩, hfb⟩
          exact ⟨hb, hfb⟩
      have hpos: 2 ≤ s.card:=by
        have: ({a, f a}: Finset α) ⊆ s:=by
          intro b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact ha
          · exact hfa_mem
        have h2:=Finset.card_le_card this
        rw [Finset.card_pair (Ne.symm hfa)] at h2
        exact h2
      have hfilt':=congrArg Finset.card hfilt
      omega
theorem w64_qrelIndex_inv (x: G) :
    (conjSub H x).relIndex H = (conjSub H x⁻¹).relIndex H:=by
  have hcard: Nat.card ↥(conjSub H x ⊓ H) =
      Nat.card ↥(conjSub H x⁻¹ ⊓ H):=by
    apply Nat.card_congr
    refine {
      toFun:=fun g => ⟨x⁻¹ * g * x, ?_, ?_⟩
      invFun:=fun g => ⟨x * g * x⁻¹, ?_, ?_⟩
      left_inv:=fun g => by ext; group
      right_inv:=fun g => by ext; group }
    · apply w64_qmem_conjSub.mpr
      simp only [inv_inv]
      have: x * (x⁻¹ * (g: G) * x) * x⁻¹ = g:=by group
      rw [this]; exact g.2.2
    · -- x⁻¹ g x ∈ H since g ∈ conjSub H x
      have hg:=w64_qmem_conjSub.mp g.2.1
      exact hg
    · apply w64_qmem_conjSub.mpr
      have: x⁻¹ * (x * (g: G) * x⁻¹) * x = g:=by group
      rw [this]; exact g.2.2
    · have hg:=w64_qmem_conjSub.mp g.2.1
      simp only [inv_inv] at hg
      exact hg
  have h1:=Subgroup.relIndex_mul_card (conjSub H x) H
  have h2:=Subgroup.relIndex_mul_card (conjSub H x⁻¹) H
  rw [hcard] at h1
  have hcpos: 0 < Nat.card ↥(conjSub H x⁻¹ ⊓ H):=Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hcpos (h1.trans h2.symm)
theorem w64_qperfect_iff_transversal :
    perfectCode H ↔ invTransversal H:=by
  constructor
  · rintro ⟨S, h1S, hSinv, hS⟩
    refine ⟨S ∪ {1}, by simp, ?_, ?_⟩
    · intro t ht
      rcases ht with ht | ht
      · exact Or.inl (hSinv t ht)
      · simp only [Set.mem_singleton_iff] at ht
        rw [ht]; simp
    · intro g
      obtain ⟨h, ⟨hhH, hh⟩, huniq⟩:=hS g⁻¹
      refine ⟨h * g, ⟨?_, by
          have heq: (h * g) * g⁻¹ = h:=by group
          rw [heq]; exact hhH⟩, ?_⟩
      · -- h * g ∈ S ∪ {1}
        rcases hh with hh | hh
        · right
          simp only [Set.mem_singleton_iff]
          have: h = g⁻¹:=hh.symm
          rw [this]; group
        · left
          have hmem:=hSinv _ hh
          have heq: (g⁻¹ * h⁻¹)⁻¹ = h * g:=by group
          rwa [heq] at hmem
      · rintro t ⟨htT, htH⟩
        set h':=t * g⁻¹ with hh'
        have hh'H: h' ∈ H:=htH
        have ht_eq: t = h' * g:=by rw [hh']; group
        have hnear: g⁻¹ = h' ∨ g⁻¹ * h'⁻¹ ∈ S:=by
          rcases htT with htT | htT
          · right
            have: g⁻¹ * h'⁻¹ = t⁻¹:=by rw [hh']; group
            rw [this]
            exact hSinv t htT
          · left
            simp only [Set.mem_singleton_iff] at htT
            rw [htT] at hh'
            simp only [one_mul] at hh'
            exact hh'.symm
        have: h' = h:=huniq h' ⟨hh'H, hnear⟩
        rw [ht_eq, this]
  · rintro ⟨T, h1T, hTinv, hT⟩
    refine ⟨T \ {1}, by simp, ?_, ?_⟩
    · intro s hs
      exact ⟨hTinv s hs.1, by
        simp only [Set.mem_singleton_iff, ne_eq]
        intro hcon
        apply hs.2
        simp only [Set.mem_singleton_iff]
        have: s⁻¹⁻¹ = (1: G)⁻¹:=congrArg Inv.inv hcon
        simpa using this⟩
    · intro g
      obtain ⟨t, ⟨htT, htH⟩, huniq⟩:=hT g⁻¹
      simp only [inv_inv] at htH
      refine ⟨t * g, ⟨htH, ?_⟩, ?_⟩
      · by_cases ht1: t = 1
        · left; rw [ht1]; simp
        · right
          constructor
          · have: g * (t * g)⁻¹ = t⁻¹:=by group
            rw [this]; exact hTinv t htT
          · simp only [Set.mem_singleton_iff, ne_eq]
            intro hcon
            apply ht1
            have: g * (t * g)⁻¹ = t⁻¹:=by group
            rw [this] at hcon
            have h2: t⁻¹⁻¹ = (1: G)⁻¹:=congrArg Inv.inv hcon
            simpa using h2
      · rintro h' ⟨hh'H, hh'⟩
        have ht'T: h' * g⁻¹ ∈ T:=by
          rcases hh' with hh' | hh'
          · rw [hh']; simp only [mul_inv_cancel]; exact h1T
          · have:=hTinv _ hh'.1
            have heq: (g * h'⁻¹)⁻¹ = h' * g⁻¹:=by group
            rwa [heq] at this
        have ht'eq: h' * g⁻¹ = t:=huniq _ ⟨ht'T, by
          simp only [inv_inv]
          have heq: h' * g⁻¹ * g = h':=by group
          rw [heq]; exact hh'H⟩
        have: h' = t * g:=by
          have:=congrArg (· * g) ht'eq
          simpa using this
        exact this
def w64_qpart (H: Subgroup G) (T: Finset G): Prop :=
  (∀ t ∈ T, t⁻¹ ∈ T) ∧ ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ * t₂⁻¹ ∈ H → t₁ = t₂
open Classical in
theorem w64_qimage_filter_card {T: Finset G} (hT: w64_qpart H T) (x: G) :
    ((T.filter (fun t => t ∈ dcSet H x)).image
      (fun t => (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel H)))).card =
      (T.filter (fun t => t ∈ dcSet H x)).card ∧
    ((T.filter (fun t => t ∈ dcSet H x)).image
      (fun t => (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel H))): Set _) ⊆
      w64_qcosetSet H x:=by
  classical
  constructor
  · apply Finset.card_image_of_injOn
    intro t₁ ht₁ t₂ ht₂ hEq
    rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
    apply hT.2 t₁ ht₁.1 t₂ ht₂.1
    have:=(w64_qcoset_eq_iff (H:=H)).mp hEq
    have:=H.inv_mem this
    have heq: (t₂ * t₁⁻¹)⁻¹ = t₁ * t₂⁻¹:=by group
    rwa [heq] at this
  · intro q hq
    rw [Finset.coe_image, Set.mem_image] at hq
    obtain ⟨t, ht, rfl⟩:=hq
    rw [Finset.mem_coe, Finset.mem_filter] at ht
    exact ⟨t, ht.2, rfl⟩
theorem w64_qtransversal_imp_c (hT: invTransversal H) :
    ∀ x: G, x ^ 2 ∈ H → Odd ((conjSub H x⁻¹).relIndex H) →
      ∃ y: G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1:=by
  classical
  obtain ⟨T, h1T, hTinv, hTcov⟩:=hT
  intro x hx2 hodd
  haveI: Fintype G:=Fintype.ofFinite G
  set Tf: Finset G:=T.toFinset with hTf
  have hTmem: ∀ t, t ∈ Tf ↔ t ∈ T:=fun t => Set.mem_toFinset
  have hpart: w64_qpart H Tf:=by
    constructor
    · intro t ht
      rw [hTmem] at ht ⊢
      exact hTinv t ht
    · intro t₁ ht₁ t₂ ht₂ hmem
      rw [hTmem] at ht₁ ht₂
      obtain ⟨t, ⟨htT, htH⟩, huniq⟩:=hTcov t₂
      have e1: t₁ = t:=huniq t₁ ⟨ht₁, hmem⟩
      have e2: t₂ = t:=huniq t₂ ⟨ht₂, by rw [mul_inv_cancel]; exact H.one_mem⟩
      rw [e1, e2]
  set X: Finset G:=Tf.filter (fun t => t ∈ dcSet H x) with hX
  have hXcard: X.card = (conjSub H x⁻¹).relIndex H:=by
    have h1:=(w64_qimage_filter_card (H:=H) hpart x).1
    have h2: ((X.image (fun t => (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel H)))): Set _) =
        w64_qcosetSet H x:=by
      apply Set.Subset.antisymm
      · exact (w64_qimage_filter_card (H:=H) hpart x).2
      · intro q hq
        obtain ⟨w, hw, rfl⟩:=hq
        obtain ⟨t, ⟨htT, htH⟩, -⟩:=hTcov w
        rw [Finset.coe_image, Set.mem_image]
        refine ⟨t, ?_, ?_⟩
        · rw [Finset.mem_coe, hX, Finset.mem_filter, hTmem]
          refine ⟨htT, ?_⟩
          obtain ⟨a, ha, b, hb, rfl⟩:=hw
          exact ⟨(t * (a * x * b)⁻¹) * a, H.mul_mem htH ha, b, hb, by group⟩
        · rw [w64_qcoset_eq_iff]
          have hinv:=H.inv_mem htH
          have heq: (t * w⁻¹)⁻¹ = w * t⁻¹:=by group
          rwa [heq] at hinv
    have h3: (w64_qcosetSet H x).ncard =
        (conjSub H x⁻¹).relIndex H:=by
      rw [← Nat.card_coe_set_eq, w64_qcard_cosetSet]
    have h4: (X.image (fun t => (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel H)))).card =
        (w64_qcosetSet H x).ncard:=by
      rw [← h2, Set.ncard_coe_finset]
    rw [← h1, h4, h3]
  have hdc: dcSet H x⁻¹ = dcSet H x:=by
    apply w64_qdcSet_eq_of_mem
    refine ⟨(x ^ 2)⁻¹, H.inv_mem hx2, 1, H.one_mem, ?_⟩
    group
  have hmemX: ∀ t ∈ X, t⁻¹ ∈ X:=by
    intro t ht
    rw [hX, Finset.mem_filter, hTmem] at ht ⊢
    refine ⟨hTinv t ht.1, ?_⟩
    have:=w64_qmem_dcSet_inv ht.2
    rwa [hdc] at this
  have hpar:=w64_qinvolution_parity X (fun t => t⁻¹) hmemX
    (fun t _ => inv_inv t)
  rw [hXcard] at hpar
  have hfixed: (X.filter (fun t => t⁻¹ = t)).Nonempty:=by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at hpar
    simp at hpar
    obtain ⟨k, hk⟩:=hodd
    omega
  obtain ⟨y, hy⟩:=hfixed
  rw [Finset.mem_filter] at hy
  have hyX: y ∈ X:=hy.1
  rw [hX, Finset.mem_filter] at hyX
  obtain ⟨a, ha, b, hb, hy_eq⟩:=hyX.2
  refine ⟨b * y * b⁻¹, ⟨b * a, H.mul_mem hb ha, by rw [hy_eq]; group⟩, ?_⟩
  have hy2: y ^ 2 = 1:=by
    have: y⁻¹ = y:=hy.2
    calc y ^ 2 = y⁻¹ * y:=by rw [this, pow_two]
    _ = 1:=inv_mul_cancel y
  calc (b * y * b⁻¹) ^ 2 = b * y ^ 2 * b⁻¹:=by simp only [pow_two]; group
  _ = 1:=by rw [hy2]; group
theorem w64_qc_imp_d
    (hc: ∀ x: G, x ^ 2 ∈ H → Odd ((conjSub H x⁻¹).relIndex H) →
      ∃ y: G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1) :
    ∀ x: G, dcSet H x = dcSet H x⁻¹ →
      Odd ((conjSub H x⁻¹).relIndex H) →
      ∃ y: G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1:=by
  intro x hdc hodd
  have hxinv: x⁻¹ ∈ dcSet H x:=by
    have: x⁻¹ ∈ dcSet H x⁻¹:=w64_qself_mem_dcSet x⁻¹
    rwa [← hdc] at this
  obtain ⟨a, ha, b, hb, hab⟩:=hxinv
  set z:=b * x with hz
  have hz2: z ^ 2 ∈ H:=by
    have heq: z ^ 2 = b * a⁻¹:=by
      rw [hz]
      have h1: x * b = a⁻¹ * x⁻¹:=by
        calc x * b = a⁻¹ * (a * x * b):=by group
        _ = a⁻¹ * x⁻¹:=by rw [← hab]
      calc (b * x) ^ 2 = b * (x * b) * x:=by simp only [pow_two]; group
      _ = b * a⁻¹:=by rw [h1]; group
    rw [heq]
    exact H.mul_mem hb (H.inv_mem ha)
  have hz_dc: z ∈ dcSet H x:=⟨b, hb, 1, H.one_mem, by rw [hz]; group⟩
  have hodd_z: Odd ((conjSub H z⁻¹).relIndex H):=by
    have h1: Nat.card (w64_qcosetSet H z) = Nat.card (w64_qcosetSet H x):=by
      unfold w64_qcosetSet
      rw [w64_qdcSet_eq_of_mem hz_dc]
    rw [w64_qcard_cosetSet, w64_qcard_cosetSet] at h1
    rwa [h1]
  obtain ⟨y, ⟨h, hh, hy_eq⟩, hy2⟩:=hc z hz2 hodd_z
  exact ⟨y, ⟨h * b, H.mul_mem hh hb, by rw [hy_eq, hz]; group⟩, hy2⟩
open Classical in
theorem w64_qcard_filter_le {T: Finset G} (hT: w64_qpart H T) (x: G) :
    (T.filter (fun t => t ∈ dcSet H x)).card ≤
      (conjSub H x⁻¹).relIndex H:=by
  have h:=w64_qimage_filter_card (H:=H) hT x
  have hle:=Set.ncard_le_ncard h.2 (Set.toFinite _)
  rw [Set.ncard_coe_finset, h.1] at hle
  have hm: (w64_qcosetSet H x).ncard = (conjSub H x⁻¹).relIndex H:=by
    rw [← Nat.card_coe_set_eq, w64_qcard_cosetSet]
  omega
open Classical in
theorem w64_quncovered_of_card_lt {T: Finset G} (hT: w64_qpart H T)
    {x: G} (hlt: (T.filter (fun t => t ∈ dcSet H x)).card <
      (conjSub H x⁻¹).relIndex H) :
    ∃ y ∈ dcSet H x, ∀ t ∈ T, t * y⁻¹ ∉ H:=by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub: w64_qcosetSet H x ⊆
      ((T.filter (fun t => t ∈ dcSet H x)).image
        (fun t => (Quotient.mk'' t :
          Quotient (QuotientGroup.rightRel H))): Set _):=by
    intro q hq
    obtain ⟨y, hy, rfl⟩:=hq
    obtain ⟨t, htT, htH⟩:=hcon y hy
    rw [Finset.coe_image, Set.mem_image]
    refine ⟨t, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨htT, ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩:=hy
      exact ⟨(t * (a * x * b)⁻¹) * a, H.mul_mem htH ha, b, hb, by group⟩
    · rw [w64_qcoset_eq_iff]
      have hinv:=H.inv_mem htH
      have heq: (t * y⁻¹)⁻¹ = y * t⁻¹:=by group
      rwa [heq] at hinv
  have hle:=Set.ncard_le_ncard hsub (Set.toFinite _)
  have himg:=(w64_qimage_filter_card (H:=H) hT x).1
  rw [Set.ncard_coe_finset, himg] at hle
  have hm: (w64_qcosetSet H x).ncard = (conjSub H x⁻¹).relIndex H:=by
    rw [← Nat.card_coe_set_eq, w64_qcard_cosetSet]
  omega
open Classical in
theorem w64_quncovered_ne_of_card_add_two_le {T: Finset G}
    (hT: w64_qpart H T) {x: G}
    (hle: (T.filter (fun t => t ∈ dcSet H x)).card + 2 ≤
      (conjSub H x⁻¹).relIndex H) :
    ∃ y ∈ dcSet H x,
      (Quotient.mk'' y: Quotient (QuotientGroup.rightRel H)) ≠
        Quotient.mk'' x ∧ ∀ t ∈ T, t * y⁻¹ ∉ H:=by
  classical
  by_contra hcon
  push_neg at hcon
  have hsub: w64_qcosetSet H x ⊆
      insert (Quotient.mk'' x)
        ((T.filter (fun t => t ∈ dcSet H x)).image
          (fun t => (Quotient.mk'' t :
            Quotient (QuotientGroup.rightRel H))): Set _):=by
    intro q hq
    obtain ⟨y, hy, rfl⟩:=hq
    by_cases hyx: (Quotient.mk'' y :
        Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' x
    · rw [hyx]; exact Set.mem_insert _ _
    · obtain ⟨t, htT, htH⟩:=hcon y hy hyx
      apply Set.mem_insert_of_mem
      rw [Finset.coe_image, Set.mem_image]
      refine ⟨t, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨htT, ?_⟩
        obtain ⟨a, ha, b, hb, rfl⟩:=hy
        exact ⟨(t * (a * x * b)⁻¹) * a, H.mul_mem htH ha, b, hb, by group⟩
      · rw [w64_qcoset_eq_iff]
        have hinv:=H.inv_mem htH
        have heq: (t * y⁻¹)⁻¹ = y * t⁻¹:=by group
        rwa [heq] at hinv
  have hle2:=Set.ncard_le_ncard hsub (Set.toFinite _)
  have himg:=(w64_qimage_filter_card (H:=H) hT x).1
  have hins:=Set.ncard_insert_le (Quotient.mk'' x)
    (↑((T.filter (fun t => t ∈ dcSet H x)).image
      (fun t => (Quotient.mk'' t :
        Quotient (QuotientGroup.rightRel H)))) :
      Set (Quotient (QuotientGroup.rightRel H)))
  rw [Set.ncard_coe_finset, himg] at hins
  have hm: (w64_qcosetSet H x).ncard = (conjSub H x⁻¹).relIndex H:=by
    rw [← Nat.card_coe_set_eq, w64_qcard_cosetSet]
  omega
theorem w64_qpair_contra {T: Finset G} (hT: w64_qpart H T) (h1T: 1 ∈ T)
    (hmax: ∀ T': Finset G, 1 ∈ T' → w64_qpart H T' →
      T'.card ≤ T.card)
    {x y: G} (hx: ∀ t ∈ T, t * x⁻¹ ∉ H)
    (hy: (∀ t ∈ T, t * y⁻¹ ∉ H) ∨ (y ∈ T ∧ y⁻¹ = y))
    (hydc: y ∈ dcSet H x⁻¹)
    (hcoset: (Quotient.mk'' y :
        Quotient (QuotientGroup.rightRel H)) ≠ Quotient.mk'' x) :
    False:=by
  classical
  obtain ⟨a, ha, b, hb, hy_eq⟩:=hydc
  set z:=b⁻¹ * x with hz
  have hz_coset: (Quotient.mk'' z :
      Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' x:=by
    rw [w64_qcoset_eq_iff, hz]
    have heq: x * (b⁻¹ * x)⁻¹ = b:=by group
    rw [heq]; exact hb
  have hzinv_coset: (Quotient.mk'' z⁻¹ :
      Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' y:=by
    rw [w64_qcoset_eq_iff, hz, hy_eq]
    have heq: (a * x⁻¹ * b) * (b⁻¹ * x)⁻¹⁻¹ = a:=by group
    rw [heq]; exact ha
  have hz_ne: z ≠ z⁻¹:=by
    intro hEq
    apply hcoset
    rw [← hzinv_coset, ← hEq, hz_coset]
  have hz_notin: z ∉ T:=by
    intro hzT
    apply hx z hzT
    rw [hz]
    have heq: b⁻¹ * x * x⁻¹ = b⁻¹:=by group
    rw [heq]; exact H.inv_mem hb
  have hcross_z1: ∀ s ∈ T, z * s⁻¹ ∉ H:=by
    intro s hs hmem
    apply hx s hs
    have h1: (Quotient.mk'' s :
        Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' x:=by
      rw [← hz_coset, w64_qcoset_eq_iff]
      exact hmem
    exact (w64_qcoset_eq_iff (H:=H)).mp h1.symm
  have hcross_z: ∀ s ∈ T, z * s⁻¹ ∉ H ∧ s * z⁻¹ ∉ H:=by
    intro s hs
    refine ⟨hcross_z1 s hs, ?_⟩
    intro hmem
    have hinv:=H.inv_mem hmem
    have heq: (s * z⁻¹)⁻¹ = z * s⁻¹:=by group
    rw [heq] at hinv
    exact hcross_z1 s hs hinv
  obtain ⟨T₀, hT₀sub, hT₀part, h1T₀, hcard₀, hzinv_notin, hcross_zinv⟩ :
      ∃ T₀: Finset G, T₀ ⊆ T ∧ w64_qpart H T₀ ∧ 1 ∈ T₀ ∧
        T.card < T₀.card + 2 ∧ z⁻¹ ∉ T₀ ∧
        ∀ s ∈ T₀, z⁻¹ * s⁻¹ ∉ H ∧ s * z ∉ H:=by
    rcases hy with hy | ⟨hyT, hyinv⟩
    · have hcross1: ∀ s ∈ T, z⁻¹ * s⁻¹ ∉ H:=by
        intro s hs hmem
        apply hy s hs
        have h1: (Quotient.mk'' s :
            Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' y:=by
          rw [← hzinv_coset, w64_qcoset_eq_iff]
          exact hmem
        exact (w64_qcoset_eq_iff (H:=H)).mp h1.symm
      refine ⟨T, Finset.Subset.rfl, hT, h1T, by omega, ?_, ?_⟩
      · intro hzT
        apply hy z⁻¹ hzT
        have heq: z⁻¹ * y⁻¹ = a⁻¹:=by
          rw [hz, hy_eq]; group
        rw [heq]; exact H.inv_mem ha
      · intro s hs
        refine ⟨hcross1 s hs, ?_⟩
        intro hmem
        have hinv:=H.inv_mem hmem
        have heq: (s * z)⁻¹ = z⁻¹ * s⁻¹:=by group
        rw [heq] at hinv
        exact hcross1 s hs hinv
    · -- Singleton case: remove y from T. First y ≠ 1.
      have hy_ne_one: y ≠ 1:=by
        intro hy1
        apply hx 1 h1T
        have hdc: dcSet H x⁻¹ = dcSet H (1: G):=by
          have h1: (1: G) ∈ dcSet H x⁻¹:=hy1 ▸ ⟨a, ha, b, hb, hy_eq⟩
          exact (w64_qdcSet_eq_of_mem h1).symm
        have hxH: x⁻¹ ∈ H:=by
          have hmem: x⁻¹ ∈ dcSet H (1: G):=by
            rw [← hdc]; exact w64_qself_mem_dcSet x⁻¹
          obtain ⟨c, hc, d, hd, hcd⟩:=hmem
          have: x⁻¹ = c * d:=by rw [hcd]; group
          rw [this]; exact H.mul_mem hc hd
        simpa using hxH
      have hcross1: ∀ s ∈ T \ {y}, z⁻¹ * s⁻¹ ∉ H:=by
        intro s hs hmem
        rw [Finset.mem_sdiff] at hs
        have h1: (Quotient.mk'' s :
            Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' y:=by
          rw [← hzinv_coset, w64_qcoset_eq_iff]
          exact hmem
        have h2: s * y⁻¹ ∈ H:=(w64_qcoset_eq_iff (H:=H)).mp h1.symm
        have hsy: s = y:=hT.2 s hs.1 y hyT h2
        apply hs.2
        rw [hsy]; simp
      refine ⟨T \ {y}, Finset.sdiff_subset, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_sdiff] at ht ⊢
        refine ⟨hT.1 t ht.1, ?_⟩
        simp only [Finset.mem_singleton]
        intro hEq
        apply ht.2
        simp only [Finset.mem_singleton]
        have: t⁻¹⁻¹ = y⁻¹:=congrArg Inv.inv hEq
        rw [inv_inv, hyinv] at this
        exact this
      · intro t₁ ht₁ t₂ ht₂ hmem
        rw [Finset.mem_sdiff] at ht₁ ht₂
        exact hT.2 t₁ ht₁.1 t₂ ht₂.1 hmem
      · rw [Finset.mem_sdiff]
        exact ⟨h1T, by simp only [Finset.mem_singleton]; exact fun h => hy_ne_one h.symm⟩
      · have hcard: (T \ {y}).card = T.card - 1:=by
          rw [Finset.card_sdiff_of_subset
            (Finset.singleton_subset_iff.mpr hyT)]
          simp
        have hpos: 0 < T.card:=Finset.card_pos.mpr ⟨y, hyT⟩
        omega
      · intro hzT
        rw [Finset.mem_sdiff] at hzT
        have hmem: z⁻¹ * y⁻¹ ∈ H:=by
          have heq: z⁻¹ * y⁻¹ = a⁻¹:=by
            rw [hz, hy_eq]; group
          rw [heq]; exact H.inv_mem ha
        have hEq: z⁻¹ = y:=hT.2 z⁻¹ hzT.1 y hyT hmem
        apply hzT.2
        rw [hEq]; simp
      · intro s hs
        refine ⟨hcross1 s hs, ?_⟩
        intro hmem
        have hinv:=H.inv_mem hmem
        have heq: (s * z)⁻¹ = z⁻¹ * s⁻¹:=by group
        rw [heq] at hinv
        exact hcross1 s hs hinv
  set T': Finset G:=insert z (insert z⁻¹ T₀) with hT'
  have hz_notin₀: z ∉ T₀:=fun hzT => hz_notin (hT₀sub hzT)
  have hcard': T'.card = T₀.card + 2:=by
    rw [hT',
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hz_ne, hz_notin₀⟩),
      Finset.card_insert_of_notMem hzinv_notin]
  have h1T': 1 ∈ T':=by
    rw [hT']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1T₀)
  have hpart': w64_qpart H T':=by
    constructor
    · intro t ht
      rw [hT'] at ht ⊢
      simp only [Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · simp only [inv_inv]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (hT₀part.1 t ht))
    · intro t₁ ht₁ t₂ ht₂ hmem
      rw [hT'] at ht₁ ht₂
      simp only [Finset.mem_insert] at ht₁ ht₂
      rcases ht₁ with rfl | rfl | ht₁ <;> rcases ht₂ with rfl | rfl | ht₂
      · rfl
      · -- z * (z⁻¹)⁻¹ ∈ H gives equal cosets, contradiction
        exfalso
        apply hcoset
        rw [← hzinv_coset, ← hz_coset, w64_qcoset_eq_iff]
        exact hmem
      · exfalso
        exact (hcross_z t₂ (hT₀sub ht₂)).1 hmem
      · exfalso
        apply hcoset
        rw [← hzinv_coset, ← hz_coset, w64_qcoset_eq_iff]
        have hinv:=H.inv_mem hmem
        have heq: (z⁻¹ * z⁻¹)⁻¹ = z * z:=by group; exact_mod_cast pow_two z
        rw [heq] at hinv
        have heq2: z * (z⁻¹)⁻¹ = z * z:=by group
        rw [heq2]; exact hinv
      · rfl
      · exfalso
        exact (hcross_zinv t₂ ht₂).1 hmem
      · exfalso
        exact (hcross_z t₁ (hT₀sub ht₁)).2 hmem
      · exfalso
        have hmem': t₁ * z ∈ H:=by
          have heq: t₁ * (z⁻¹)⁻¹ = t₁ * z:=by group
          rwa [heq] at hmem
        exact (hcross_zinv t₁ ht₁).2 hmem'
      · exact hT₀part.2 t₁ ht₁ t₂ ht₂ hmem
  have:=hmax T' h1T' hpart'
  omega
theorem w64_qd_imp_transversal
    (hd: ∀ x: G, dcSet H x = dcSet H x⁻¹ →
      Odd ((conjSub H x⁻¹).relIndex H) →
      ∃ y: G, (∃ h ∈ H, y = h * x) ∧ y ^ 2 = 1) :
    invTransversal H:=by
  classical
  haveI: Fintype G:=Fintype.ofFinite G
  set 𝒯: Finset (Finset G) :=
    Finset.univ.filter (fun T => 1 ∈ T ∧ w64_qpart H T) with h𝒯
  have h𝒯ne: 𝒯.Nonempty:=by
    refine ⟨{1}, ?_⟩
    rw [h𝒯, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp, ⟨?_, ?_⟩⟩
    · intro t ht
      simp only [Finset.mem_singleton] at ht
      rw [ht]; simp
    · intro t₁ ht₁ t₂ ht₂ _
      simp only [Finset.mem_singleton] at ht₁ ht₂
      rw [ht₁, ht₂]
  obtain ⟨T, hT𝒯, hTmax⟩ :=
    Finset.exists_max_image 𝒯 Finset.card h𝒯ne
  rw [h𝒯, Finset.mem_filter] at hT𝒯
  obtain ⟨-, h1T, hTpart⟩:=hT𝒯
  have hmax: ∀ T': Finset G, 1 ∈ T' → w64_qpart H T' →
      T'.card ≤ T.card:=by
    intro T' h1T' hT'part
    apply hTmax
    rw [h𝒯, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, h1T', hT'part⟩
  have hcover: ∀ g: G, ∃ t ∈ T, t * g⁻¹ ∈ H:=by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hx⟩:=hcon
    set m:=(conjSub H x⁻¹).relIndex H with hm
    set TA: Finset G:=T.filter (fun t => t ∈ dcSet H x) with hTA
    set TB: Finset G:=T.filter (fun t => t ∈ dcSet H x⁻¹) with hTB
    have hTA_lt: TA.card < m:=by
      by_contra hge
      push_neg at hge
      have hle:=w64_qcard_filter_le (H:=H) hTpart x
      rw [← hTA] at hle
      have hEq: TA.card = m:=by omega
      have himg:=w64_qimage_filter_card (H:=H) hTpart x
      have hsub:=himg.2
      have hcard_img: (TA.image (fun t => (Quotient.mk'' t :
          Quotient (QuotientGroup.rightRel H)))).card = m:=by
        rw [himg.1]; exact hEq
      have hEqSet: ((TA.image (fun t => (Quotient.mk'' t :
            Quotient (QuotientGroup.rightRel H)))): Set _) =
          w64_qcosetSet H x:=by
        apply Set.eq_of_subset_of_ncard_le hsub
        rw [Set.ncard_coe_finset, hcard_img]
        have hm2: (w64_qcosetSet H x).ncard = m:=by
          rw [← Nat.card_coe_set_eq, w64_qcard_cosetSet]
        omega
      have hxmem: (Quotient.mk'' x :
          Quotient (QuotientGroup.rightRel H)) ∈
          ((TA.image (fun t => (Quotient.mk'' t :
            Quotient (QuotientGroup.rightRel H)))): Set _):=by
        rw [hEqSet]
        exact ⟨x, w64_qself_mem_dcSet x, rfl⟩
      rw [Finset.coe_image, Set.mem_image] at hxmem
      obtain ⟨t, ht, htEq⟩:=hxmem
      rw [Finset.mem_coe, hTA, Finset.mem_filter] at ht
      apply hx t ht.1
      have h1: t * x⁻¹ ∈ H:=(w64_qcoset_eq_iff (H:=H)).mp htEq.symm
      exact h1
    by_cases hdc: dcSet H x = dcSet H x⁻¹
    · -- Equal double cosets: TA = TB, inversion preserves TA.
      by_cases hge2: TA.card + 2 ≤ m
      · obtain ⟨y, hydc, hycoset, hyunc⟩ :=
          w64_quncovered_ne_of_card_add_two_le (H:=H) hTpart hge2
        exact w64_qpair_contra hTpart h1T hmax hx (Or.inl hyunc)
          (hdc ▸ hydc) hycoset
      · have hmEq: m = TA.card + 1:=by omega
        have hmemTA: ∀ t ∈ TA, t⁻¹ ∈ TA:=by
          intro t ht
          rw [hTA, Finset.mem_filter] at ht ⊢
          refine ⟨hTpart.1 t ht.1, ?_⟩
          have:=w64_qmem_dcSet_inv ht.2
          rwa [← hdc] at this
        have hpar:=w64_qinvolution_parity TA (fun t => t⁻¹) hmemTA
          (fun t _ => inv_inv t)
        by_cases hsing: ∃ t ∈ TA, t⁻¹ = t
        · obtain ⟨t, htTA, htinv⟩:=hsing
          rw [hTA, Finset.mem_filter] at htTA
          have hcoset: (Quotient.mk'' t :
              Quotient (QuotientGroup.rightRel H)) ≠ Quotient.mk'' x:=by
            intro hEq
            apply hx t htTA.1
            exact (w64_qcoset_eq_iff (H:=H)).mp hEq.symm
          exact w64_qpair_contra hTpart h1T hmax hx
            (Or.inr ⟨htTA.1, htinv⟩) (hdc ▸ htTA.2) hcoset
        · push_neg at hsing
          have hfixed_empty: TA.filter (fun t => t⁻¹ = t) = ∅:=by
            rw [Finset.filter_false_of_mem]
            intro t ht
            exact hsing t ht
          rw [hfixed_empty] at hpar
          simp at hpar
          have hmodd: Odd m:=by
            have heven: Even TA.card:=Nat.even_iff.mpr hpar
            obtain ⟨k, hk⟩:=heven
            exact ⟨k, by omega⟩
          obtain ⟨y, ⟨h, hh, hy_eq⟩, hy2⟩:=hd x hdc hmodd
          have hy_notin: y ∉ T:=by
            intro hyT
            apply hx y hyT
            rw [hy_eq]
            have heq: h * x * x⁻¹ = h:=by group
            rw [heq]; exact hh
          have hy_coset: (Quotient.mk'' y :
              Quotient (QuotientGroup.rightRel H)) = Quotient.mk'' x:=by
            rw [w64_qcoset_eq_iff, hy_eq]
            have heq: x * (h * x)⁻¹ = h⁻¹:=by group
            rw [heq]; exact H.inv_mem hh
          have hcross: ∀ s ∈ T, y * s⁻¹ ∉ H ∧ s * y⁻¹ ∉ H:=by
            intro s hs
            have h1: y * s⁻¹ ∉ H:=by
              intro hmem
              apply hx s hs
              have hEq: (Quotient.mk'' s :
                  Quotient (QuotientGroup.rightRel H)) =
                  Quotient.mk'' x:=by
                rw [← hy_coset, w64_qcoset_eq_iff]
                exact hmem
              exact (w64_qcoset_eq_iff (H:=H)).mp hEq.symm
            refine ⟨h1, ?_⟩
            intro hmem
            have hinv:=H.inv_mem hmem
            have heq: (s * y⁻¹)⁻¹ = y * s⁻¹:=by group
            rw [heq] at hinv
            exact h1 hinv
          have hyinv: y⁻¹ = y:=by
            have h: y * y = 1:=by
              have:=hy2
              rwa [pow_two] at this
            exact inv_eq_of_mul_eq_one_left h
          set T': Finset G:=insert y T with hT'
          have hcard': T'.card = T.card + 1 :=
            Finset.card_insert_of_notMem hy_notin
          have hpart': w64_qpart H T':=by
            constructor
            · intro t ht
              rw [hT'] at ht ⊢
              simp only [Finset.mem_insert] at ht
              rcases ht with rfl | ht
              · rw [hyinv]; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hTpart.1 t ht)
            · intro t₁ ht₁ t₂ ht₂ hmem
              rw [hT'] at ht₁ ht₂
              simp only [Finset.mem_insert] at ht₁ ht₂
              rcases ht₁ with rfl | ht₁ <;> rcases ht₂ with rfl | ht₂
              · rfl
              · exact absurd hmem (hcross t₂ ht₂).1
              · exact absurd hmem (hcross t₁ ht₁).2
              · exact hTpart.2 t₁ ht₁ t₂ ht₂ hmem
          have h1T': 1 ∈ T' :=
            Finset.mem_insert_of_mem h1T
          have:=hmax T' h1T' hpart'
          omega
    · -- Distinct double cosets: inversion bijects TA with TB.
      have hcard_eq: TA.card = TB.card:=by
        apply Finset.card_bij (fun t _ => t⁻¹)
        · intro t ht
          rw [hTA, Finset.mem_filter] at ht
          rw [hTB, Finset.mem_filter]
          exact ⟨hTpart.1 t ht.1, w64_qmem_dcSet_inv ht.2⟩
        · intro t₁ _ t₂ _ hEq
          have:=congrArg Inv.inv hEq
          simpa using this
        · intro s hs
          rw [hTB, Finset.mem_filter] at hs
          refine ⟨s⁻¹, ?_, inv_inv s⟩
          rw [hTA, Finset.mem_filter]
          refine ⟨hTpart.1 s hs.1, ?_⟩
          have:=w64_qmem_dcSet_inv hs.2
          rwa [inv_inv] at this
      have hTB_lt: TB.card <
          (conjSub H (x⁻¹)⁻¹).relIndex H:=by
        rw [inv_inv, w64_qrelIndex_inv]
        omega
      obtain ⟨y, hydc, hyunc⟩ :=
        w64_quncovered_of_card_lt (H:=H) hTpart hTB_lt
      have hcoset: (Quotient.mk'' y :
          Quotient (QuotientGroup.rightRel H)) ≠ Quotient.mk'' x:=by
        intro hEq
        apply hdc
        have hyx: y ∈ dcSet H x:=by
          have hmem: y * x⁻¹ ∈ H :=
            (w64_qcoset_eq_iff (H:=H)).mp hEq.symm
          exact ⟨y * x⁻¹, hmem, 1, H.one_mem, by group⟩
        have e1: dcSet H y = dcSet H x:=w64_qdcSet_eq_of_mem hyx
        have e2: dcSet H y = dcSet H x⁻¹:=w64_qdcSet_eq_of_mem hydc
        rw [← e1, e2]
      exact w64_qpair_contra hTpart h1T hmax hx (Or.inl hyunc)
        hydc hcoset
  refine ⟨(T: Set G), by exact_mod_cast h1T, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_coe] at ht ⊢
    exact hTpart.1 t ht
  · intro g
    obtain ⟨t, htT, htH⟩:=hcover g
    refine ⟨t, ⟨by exact_mod_cast htT, htH⟩, ?_⟩
    rintro t' ⟨ht'T, ht'H⟩
    rw [Finset.mem_coe] at ht'T
    apply hTpart.2 t' ht'T t htT
    have heq: t' * t⁻¹ = (t' * g⁻¹) * (t * g⁻¹)⁻¹:=by group
    rw [heq]
    exact H.mul_mem ht'H (H.inv_mem htH)
theorem prove_claim_1: claim_1:=by
  intro G _ _ H
  refine ⟨w64_qperfect_iff_transversal, ⟨w64_qtransversal_imp_c, ?_⟩,
    ⟨w64_qc_imp_d, ?_⟩⟩
  · intro hc
    exact w64_qd_imp_transversal (w64_qc_imp_d hc)
  · intro hd
    exact w64_qtransversal_imp_c (w64_qd_imp_transversal hd)
theorem prove_claim_2: claim_2:=by
  intro G _ _ hodd H
  have h1:=prove_claim_1 G H
  rw [h1.1, h1.2.1]
  intro x hx2 _
  have horder_dvd: orderOf x ∣ Nat.card G:=orderOf_dvd_natCard x
  have horder_odd: Odd (orderOf x):=Odd.of_dvd_nat hodd horder_dvd
  obtain ⟨k, hk⟩:=horder_odd
  have hxH: x ∈ H:=by
    have heq: x = (x ^ 2) ^ (k + 1):=by
      rw [← pow_mul]
      have h1: 2 * (k + 1) = orderOf x + 1:=by omega
      rw [h1, pow_succ, pow_orderOf_eq_one, one_mul]
    rw [heq]
    exact H.pow_mem hx2 _
  exact ⟨1, ⟨x⁻¹, H.inv_mem hxH, by group⟩, by group⟩
theorem w64_qrelIndex_eq_one_of_normalizer {x: G}
    (hx: x ∈ Subgroup.normalizer H) :
    (conjSub H x⁻¹).relIndex H = 1:=by
  rw [Subgroup.relIndex_eq_one]
  intro h hh
  rw [w64_qmem_conjSub]
  simp only [inv_inv]
  exact (Subgroup.mem_normalizer_iff.mp hx h).mp hh
theorem w64_qnormalizer_of_relIndex_odd {n: ℕ} (hcard: Nat.card H = 2 ^ n)
    {x: G} (hodd: Odd ((conjSub H x⁻¹).relIndex H)) :
    x ∈ Subgroup.normalizer H:=by
  have hdvd: (conjSub H x⁻¹).relIndex H ∣ 2 ^ n:=by
    have h:=Subgroup.relIndex_dvd_card (conjSub H x⁻¹) H
    rwa [hcard] at h
  have hm1: (conjSub H x⁻¹).relIndex H = 1:=by
    obtain ⟨i, hi, hEq⟩ :=
      (Nat.dvd_prime_pow (by norm_num: Nat.Prime 2)).mp hdvd
    rw [hEq] at hodd
    have hi0: i = 0:=by
      by_contra hi0
      obtain ⟨j, rfl⟩:=Nat.exists_eq_succ_of_ne_zero hi0
      rw [pow_succ] at hodd
      obtain ⟨k, hk⟩:=hodd
      omega
    rw [hEq, hi0, pow_zero]
  have hle: H ≤ conjSub H x⁻¹:=Subgroup.relIndex_eq_one.mp hm1
  have hcard_conj: Nat.card (conjSub H x⁻¹) = Nat.card H:=by
    apply Nat.card_congr
    exact {
      toFun:=fun g => ⟨x * g * x⁻¹, by
        have hg:=w64_qmem_conjSub.mp g.2
        simp only [inv_inv] at hg
        exact hg⟩
      invFun:=fun h => ⟨x⁻¹ * h * x, by
        apply w64_qmem_conjSub.mpr
        simp only [inv_inv]
        have heq: x * (x⁻¹ * (h: G) * x) * x⁻¹ = h:=by group
        rw [heq]; exact h.2⟩
      left_inv:=fun g => by ext; group
      right_inv:=fun h => by ext; group }
  have hEq: H = conjSub H x⁻¹ :=
    Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_conj)
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have: h ∈ conjSub H x⁻¹:=hEq ▸ hh
    have:=w64_qmem_conjSub.mp this
    simpa using this
  · intro hh
    have hmem: h ∈ conjSub H x⁻¹:=by
      apply w64_qmem_conjSub.mpr
      simpa using hh
    rw [← hEq] at hmem
    exact hmem
theorem prove_claim_3: claim_3:=by
  intro G _ _ H n hcard
  have h1:=prove_claim_1 G H
  constructor
  · constructor
    · intro hperf x hxN hx2
      have hc:=h1.2.1.mp (h1.1.mp hperf)
      exact hc x hx2 (by
        rw [w64_qrelIndex_eq_one_of_normalizer hxN]; exact odd_one)
    · intro hb
      apply h1.1.mpr
      apply h1.2.1.mpr
      intro x hx2 hodd
      exact hb x (w64_qnormalizer_of_relIndex_odd hcard hodd) hx2
  · constructor
    · intro hb x hxN hxH hx2
      obtain ⟨y, ⟨h, hh, hy_eq⟩, hy2⟩:=hb x hxN hx2
      refine ⟨y, ⟨h, hh, hy_eq⟩, ?_, hy2⟩
      intro hy1
      apply hxH
      have: x = h⁻¹:=by
        have h2: h * x = 1:=hy_eq ▸ hy1
        calc x = h⁻¹ * (h * x):=by group
        _ = h⁻¹:=by rw [h2]; group
      rw [this]; exact H.inv_mem hh
    · intro hc x hxN hx2
      by_cases hxH: x ∈ H
      · exact ⟨1, ⟨x⁻¹, H.inv_mem hxH, by group⟩, by group⟩
      · obtain ⟨y, hy, -, hy2⟩:=hc x hxN hxH hx2
        exact ⟨y, hy, hy2⟩
theorem prove_claim_4: claim_4:=by
  intro G _ _ P
  haveI: Fact (Nat.Prime 2):=⟨by norm_num⟩
  set H: Subgroup G:=(P: Subgroup G) with hH
  have hcard: Nat.card H = 2 ^ (Nat.card G).factorization 2 :=
    Sylow.card_eq_multiplicity P
  have h3:=prove_claim_3 G H _ hcard
  apply h3.1.mpr
  apply h3.2.mpr
  intro x hxN hxH hx2
  exfalso
  set K: Subgroup G:=H ⊔ Subgroup.zpowers x with hK
  have hKpgroup: IsPGroup 2 K:=by
    apply IsPGroup.to_sup_of_normal_left'
    · exact P.isPGroup
    · -- ⟨x⟩ is a 2-group since x ^ (2 ^ (n+1)) = 1.
      have hpow: x ^ (2 ^ ((Nat.card G).factorization 2 + 1)) = 1:=by
        have h1: (x ^ 2) ^ (2 ^ (Nat.card G).factorization 2) = 1:=by
          have h2: (⟨x ^ 2, hx2⟩: H) ^ Nat.card H = 1 :=
            pow_card_eq_one'
          rw [hcard] at h2
          have h3:=congrArg (fun g: H => (g: G)) h2
          simpa using h3
        calc x ^ (2 ^ ((Nat.card G).factorization 2 + 1))
            = (x ^ 2) ^ (2 ^ (Nat.card G).factorization 2):=by
              rw [pow_succ, ← pow_mul, mul_comm]
          _ = 1:=h1
      have horder: orderOf x ∣ 2 ^ ((Nat.card G).factorization 2 + 1) :=
        orderOf_dvd_of_pow_eq_one hpow
      obtain ⟨i, -, hEq⟩ :=
        (Nat.dvd_prime_pow (by norm_num: Nat.Prime 2)).mp horder
      apply IsPGroup.of_card (n:=i)
      have hcard_z: Nat.card (Subgroup.zpowers x) = orderOf x :=
        Nat.card_zpowers x
      rw [hcard_z, hEq]
    · exact Subgroup.zpowers_le.mpr hxN
  have hKH: K ≤ H :=
    P.maximal_isPGroup.2 hKpgroup le_sup_left
  apply hxH
  apply hKH
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
theorem w64_qnormalizer_of_conj_le {x: G} (hle: conjSub H x⁻¹ ≤ H) :
    x ∈ Subgroup.normalizer H:=by
  have hcard_conj: Nat.card (conjSub H x⁻¹) = Nat.card H:=by
    apply Nat.card_congr
    exact {
      toFun:=fun g => ⟨x * g * x⁻¹, by
        have hg:=w64_qmem_conjSub.mp g.2
        simp only [inv_inv] at hg
        exact hg⟩
      invFun:=fun h => ⟨x⁻¹ * h * x, by
        apply w64_qmem_conjSub.mpr
        simp only [inv_inv]
        have heq: x * (x⁻¹ * (h: G) * x) * x⁻¹ = h:=by group
        rw [heq]; exact h.2⟩
      left_inv:=fun g => by ext; group
      right_inv:=fun h => by ext; group }
  have hEq: conjSub H x⁻¹ = H :=
    Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_conj.symm)
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hmem: h ∈ conjSub H x⁻¹:=hEq.symm ▸ hh
    have:=w64_qmem_conjSub.mp hmem
    simpa using this
  · intro hh
    have hmem: h ∈ conjSub H x⁻¹:=by
      apply w64_qmem_conjSub.mpr
      simpa using hh
    rw [hEq] at hmem
    exact hmem
theorem w64_qnormalizer_of_le_conj {x: G} (hle: H ≤ conjSub H x⁻¹) :
    x ∈ Subgroup.normalizer H:=by
  have hcard_conj: Nat.card (conjSub H x⁻¹) = Nat.card H:=by
    apply Nat.card_congr
    exact {
      toFun:=fun g => ⟨x * g * x⁻¹, by
        have hg:=w64_qmem_conjSub.mp g.2
        simp only [inv_inv] at hg
        exact hg⟩
      invFun:=fun h => ⟨x⁻¹ * h * x, by
        apply w64_qmem_conjSub.mpr
        simp only [inv_inv]
        have heq: x * (x⁻¹ * (h: G) * x) * x⁻¹ = h:=by group
        rw [heq]; exact h.2⟩
      left_inv:=fun g => by ext; group
      right_inv:=fun h => by ext; group }
  have hEq: H = conjSub H x⁻¹ :=
    Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_conj)
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    have hmem: h ∈ conjSub H x⁻¹:=hEq ▸ hh
    have:=w64_qmem_conjSub.mp hmem
    simpa using this
  · intro hh
    have hmem: h ∈ conjSub H x⁻¹:=by
      apply w64_qmem_conjSub.mpr
      simpa using hh
    rw [← hEq] at hmem
    exact hmem
theorem w64_qexists_normalizer_sq (hG: IsPGroup 2 G) (hH: H ≠ ⊤) :
    ∃ y: G, y ∈ Subgroup.normalizer H ∧ y ∉ H ∧ y ^ 2 ∈ H:=by
  classical
  haveI: Fact (Nat.Prime 2):=⟨by norm_num⟩
  obtain ⟨m, hm⟩:=hG.exists_card_eq
  have hHpgroup: IsPGroup 2 H:=hG.to_subgroup H
  have hindex_even: 2 ∣ H.index:=by
    obtain ⟨i, hi⟩:=hG.index H
    have hindex_ne_one: H.index ≠ 1:=by
      intro h1
      apply hH
      exact Subgroup.index_eq_one.mp h1
    rw [hi]
    obtain ⟨j, hj⟩:=Nat.exists_eq_succ_of_ne_zero (n:=i) (fun hi0 => by
      apply hindex_ne_one
      rw [hi, hi0, pow_zero])
    rw [hj, pow_succ]
    exact dvd_mul_left 2 _
  letI: MulAction H (G ⧸ H):=MulAction.compHom (G ⧸ H) H.subtype
  have hcard_quot: Nat.card (G ⧸ H) = H.index:=by
    rw [← Subgroup.index_eq_card]
  have hfixed_one: (QuotientGroup.mk 1: G ⧸ H) ∈
      MulAction.fixedPoints H (G ⧸ H):=by
    intro h
    show (h: G) • (QuotientGroup.mk 1: G ⧸ H) = QuotientGroup.mk 1
    change QuotientGroup.mk ((h: G) * 1) = QuotientGroup.mk 1
    rw [mul_one]
    exact (QuotientGroup.eq).mpr (by
      have: (h: G)⁻¹ * 1 ∈ H:=by
        rw [mul_one]; exact H.inv_mem h.2
      exact this)
  obtain ⟨b, hb_fixed, hb_ne⟩ :=
    hHpgroup.exists_fixed_point_of_prime_dvd_card_of_fixed_point
      (G ⧸ H) (by rw [hcard_quot]; exact hindex_even) hfixed_one
  obtain ⟨g, rfl⟩:=QuotientGroup.mk_surjective b
  have hgH: g ∉ H:=by
    intro hg
    apply hb_ne
    exact (QuotientGroup.eq).mpr (by
      simpa using H.inv_mem hg)
  have hgN: g ∈ Subgroup.normalizer H:=by
    have hle: H ≤ conjSub H g:=by
      intro h hh
      apply w64_qmem_conjSub.mpr
      have hfix:=hb_fixed ⟨h⁻¹, H.inv_mem hh⟩
      have hEq: (QuotientGroup.mk (h⁻¹ * g): G ⧸ H) =
          QuotientGroup.mk g:=hfix
      have hmem: (h⁻¹ * g)⁻¹ * g ∈ H:=(QuotientGroup.eq).mp hEq
      have heq: (h⁻¹ * g)⁻¹ * g = g⁻¹ * h * g:=by group
      rwa [heq] at hmem
    have hginvN: g⁻¹ ∈ Subgroup.normalizer H:=by
      apply w64_qnormalizer_of_le_conj (x:=g⁻¹)
      rwa [inv_inv]
    have:=(Subgroup.normalizer (H:Set G)).inv_mem hginvN
    rwa [inv_inv] at this
  have hex: ∃ i: ℕ, g ^ (2 ^ i) ∈ H:=by
    refine ⟨m, ?_⟩
    have h1: g ^ Nat.card G = 1:=pow_card_eq_one'
    rw [hm] at h1
    rw [h1]; exact H.one_mem
  set i:=Nat.find hex with hi
  have hi_mem: g ^ (2 ^ i) ∈ H:=Nat.find_spec hex
  have hi_pos: 0 < i:=by
    by_contra hi0
    push_neg at hi0
    interval_cases i
    simp at hi_mem
    exact hgH hi_mem
  obtain ⟨j, hj⟩:=Nat.exists_eq_succ_of_ne_zero (n:=i) (Nat.pos_iff_ne_zero.mp hi_pos)
  rw [hj] at hi_mem
  refine ⟨g ^ (2 ^ j), ?_, ?_, ?_⟩
  · exact (Subgroup.normalizer (H:Set G)).pow_mem hgN _
  · intro hmem
    exact Nat.find_min hex (by omega) hmem
  · have heq: (g ^ (2 ^ j)) ^ 2 = g ^ (2 ^ (j + 1)):=by
      rw [← pow_mul, pow_succ]
    rw [heq]
    exact hi_mem
def w64_qextend (H: Subgroup G) (x: G)
    (hxN: x ∈ Subgroup.normalizer H) (hx2: x ^ 2 ∈ H) :
    Subgroup G where
  carrier:=(H: Set G) ∪ {u | ∃ h ∈ H, u = h * x}
  one_mem':=Or.inl H.one_mem
  mul_mem':=by
    rintro u v (hu | ⟨h₁, hh₁, rfl⟩) (hv | ⟨h₂, hh₂, rfl⟩)
    · exact Or.inl (H.mul_mem hu hv)
    · exact Or.inr ⟨u * h₂, H.mul_mem hu hh₂, by group⟩
    · refine Or.inr ⟨h₁ * (x * v * x⁻¹), H.mul_mem hh₁ ?_, by group⟩
      exact (Subgroup.mem_normalizer_iff.mp hxN v).mp hv
    · refine Or.inl ?_
      have h1: x * h₂ * x⁻¹ ∈ H :=
        (Subgroup.mem_normalizer_iff.mp hxN h₂).mp hh₂
      have heq: h₁ * x * (h₂ * x) = (h₁ * (x * h₂ * x⁻¹)) * x ^ 2:=by
        simp only [pow_two]; group
      rw [heq]
      exact H.mul_mem (H.mul_mem hh₁ h1) hx2
  inv_mem':=by
    rintro u (hu | ⟨h, hh, rfl⟩)
    · exact Or.inl (H.inv_mem hu)
    · refine Or.inr ⟨(x⁻¹ * h⁻¹ * x) * (x ^ 2)⁻¹, ?_, by
        simp only [pow_two]; group⟩
      apply H.mul_mem _ (H.inv_mem hx2)
      have hxinvN: x⁻¹ ∈ Subgroup.normalizer H :=
        (Subgroup.normalizer (H:Set G)).inv_mem hxN
      have h1: x⁻¹ * h⁻¹ * x⁻¹⁻¹ ∈ H :=
        (Subgroup.mem_normalizer_iff.mp hxinvN h⁻¹).mp (H.inv_mem hh)
      rwa [inv_inv] at h1
theorem w64_qmem_extend {x u: G}
    (hxN: x ∈ Subgroup.normalizer H) (hx2: x ^ 2 ∈ H) :
    u ∈ w64_qextend H x hxN hx2 ↔ u ∈ H ∨ ∃ h ∈ H, u = h * x :=
  Iff.rfl
theorem w64_qcard_extend {x: G}
    (hxN: x ∈ Subgroup.normalizer H) (hx2: x ^ 2 ∈ H)
    (hxH: x ∉ H) :
    Nat.card (w64_qextend H x hxN hx2) = 2 * Nat.card H:=by
  classical
  have hdisj: Disjoint (H: Set G) {u | ∃ h ∈ H, u = h * x}:=by
    rw [Set.disjoint_left]
    rintro u huH ⟨h, hh, rfl⟩
    apply hxH
    have: x = h⁻¹ * (h * x):=by group
    rw [this]
    exact H.mul_mem (H.inv_mem hh) huH
  have hcard1: ((H: Set G) ∪ {u | ∃ h ∈ H, u = h * x}).ncard =
      (H: Set G).ncard + {u | ∃ h ∈ H, u = h * x}.ncard :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hcard2: {u | ∃ h ∈ H, u = h * x}.ncard = Nat.card H:=by
    have hset: {u | ∃ h ∈ H, u = h * x} = (· * x) '' (H: Set G):=by
      ext u
      constructor
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
    rw [hset, Set.ncard_image_of_injective _ (fun a b hab => by
      have:=congrArg (· * x⁻¹) hab
      simpa using this), ← Nat.card_coe_set_eq]
    rfl
  have hcard3: (H: Set G).ncard = Nat.card H:=by
    rw [← Nat.card_coe_set_eq]
    rfl
  have hcard4: Nat.card (w64_qextend H x hxN hx2) =
      ((H: Set G) ∪ {u | ∃ h ∈ H, u = h * x}).ncard:=by
    rw [← Nat.card_coe_set_eq]
    rfl
  rw [hcard4, hcard1, hcard2, hcard3]
  omega
theorem w64_qexists_involution {n: ℕ} (hcard: Nat.card H = 2 ^ n)
    (hH: H ≠ ⊥) :
    ∃ u: G, u ∈ H ∧ u ≠ 1 ∧ u ^ 2 = 1:=by
  haveI: Fact (Nat.Prime 2):=⟨by norm_num⟩
  have hdvd: 2 ∣ Nat.card H:=by
    rw [hcard]
    obtain ⟨j, hj⟩: ∃ j, n = j + 1:=by
      by_contra hcon
      push_neg at hcon
      have hn: n = 0:=by
        by_contra hn
        obtain ⟨k, hk⟩:=Nat.exists_eq_add_of_lt (Nat.pos_of_ne_zero hn)
        exact hcon k (by omega)
      apply hH
      rw [Subgroup.eq_bot_iff_card]
      rw [hcard, hn, pow_zero]
    rw [hj, pow_succ]
    exact dvd_mul_left 2 _
  obtain ⟨u, hu⟩:=exists_prime_orderOf_dvd_card' 2 hdvd
  refine ⟨(u: G), u.2, ?_, ?_⟩
  · intro hEq
    have: u = 1:=Subtype.ext hEq
    rw [this] at hu
    simp at hu
  · have h2: u ^ 2 = 1:=by
      rw [← hu]
      exact pow_orderOf_eq_one u
    have h3:=congrArg (fun g: H => (g: G)) h2
    simpa using h3
theorem prove_claim_5: claim_5:=by
  intro G _ _ hcomp
  obtain ⟨a, b, hcard_eq, ha, hb⟩:=hcomp
  have hcard_gt_one: 1 < Nat.card G:=by
    rw [hcard_eq]
    nlinarith
  constructor
  · intro hno
    have heven: 2 ∣ Nat.card G:=by
      by_contra hodd_dvd
      have hodd: Odd (Nat.card G):=by
        rw [Nat.odd_iff]
        omega
      obtain ⟨p, hp_prime, hp_dvd⟩ :=
        Nat.exists_prime_and_dvd (by omega: Nat.card G ≠ 1)
      haveI: Fact (Nat.Prime p):=⟨hp_prime⟩
      obtain ⟨K, hKcard⟩ :=
        Sylow.exists_subgroup_card_pow_prime (G:=G) p (n:=1) (by
          simpa using hp_dvd)
      rw [pow_one] at hKcard
      have hK_ne_bot: K ≠ ⊥:=by
        intro hEq
        rw [hEq] at hKcard
        simp at hKcard
        have:=hp_prime.two_le
        omega
      have hK_ne_top: K ≠ ⊤:=by
        intro hEq
        have hp_eq: p = Nat.card G:=by
          rw [← hKcard, hEq]
          simp
        have ha_dvd: a ∣ Nat.card G:=by
          rw [hcard_eq]; exact dvd_mul_right a b
        rw [← hp_eq] at ha_dvd
        rcases (hp_prime.eq_one_or_self_of_dvd a ha_dvd) with h1 | h1
        · omega
        · rw [hcard_eq] at hp_eq
          nlinarith
      exact hno K hK_ne_bot hK_ne_top (prove_claim_2 G hodd K)
    haveI: Fact (Nat.Prime 2):=⟨by norm_num⟩
    obtain ⟨P, hPcard⟩:=Sylow.exists_subgroup_card_pow_prime (G:=G) 2
      (n:=(Nat.card G).factorization 2)
      (Nat.ordProj_dvd _ _)
    set Psyl: Sylow 2 G:=Sylow.ofCard P hPcard with hPsyl
    have hPtop: P = ⊤:=by
      by_contra hne
      have hP_ne_bot: P ≠ ⊥:=by
        intro hEq
        rw [hEq] at hPcard
        simp at hPcard
        have hfact: 0 < (Nat.card G).factorization 2 :=
          (by norm_num: Nat.Prime 2).factorization_pos_of_dvd
            (by omega) heven
        obtain ⟨j, hj⟩:=Nat.exists_eq_add_of_lt hfact
        rw [hj] at hPcard
        have h2: 2 ≤ 2 ^ (j + 1):=Nat.le_self_pow (by omega) 2
        omega
      have hperf: perfectCode P:=by
        have h:=prove_claim_4 G Psyl
        exact h
      exact hno P hP_ne_bot hne hperf
    have hGcard_pow: ∃ m, Nat.card G = 2 ^ m :=
      ⟨(Nat.card G).factorization 2, by
        rw [← hPcard, hPtop]; simp⟩
    obtain ⟨m, hm⟩:=hGcard_pow
    have hGpgroup: IsPGroup 2 G:=IsPGroup.of_card hm
    refine ⟨hGpgroup, ?_⟩
    have hm_pos: 0 < m:=by
      by_contra hm0
      push_neg at hm0
      interval_cases m
      simp at hm
      omega
    have hchain: ∀ i: ℕ, 1 ≤ i → i ≤ m →
        ∃ H: Subgroup G, Nat.card H = 2 ^ i ∧
          ∃ u: G, u ∈ H ∧ u ≠ 1 ∧ u ^ 2 = 1 ∧
            ∀ v: G, v ∈ H → v ≠ 1 → v ^ 2 = 1 → v = u:=by
      intro i
      induction i with
      | zero => intro h1; omega
      | succ i ih =>
        intro hi1 him
        by_cases hi0: i = 0
        · subst hi0
          obtain ⟨H, hHcard⟩ :=
            Sylow.exists_subgroup_card_pow_prime (G:=G) 2 (n:=1) (by
              simpa using heven)
          rw [pow_one] at hHcard
          have hH_ne_bot: H ≠ ⊥:=by
            intro hEq
            rw [hEq] at hHcard
            simp at hHcard
          obtain ⟨u, huH, hu1, hu2⟩ :=
            w64_qexists_involution (H:=H) (n:=1) (by
              rw [hHcard]; norm_num) hH_ne_bot
          refine ⟨H, by rw [hHcard]; norm_num, u, huH, hu1, hu2, ?_⟩
          intro v hvH hv1 hv2
          have hset: ({1, u}: Set G) = (H: Set G):=by
            apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
            · intro w hw
              rcases hw with rfl | rfl
              · exact H.one_mem
              · exact huH
            · rw [Set.ncard_pair (Ne.symm hu1), ← Nat.card_coe_set_eq]
              change Nat.card H ≤ 2
              rw [hHcard]
          have: v ∈ ({1, u}: Set G):=hset.symm ▸ hvH
          rcases this with hEq | hEq
          · exact absurd hEq hv1
          · exact hEq
        · have hi_pos: 1 ≤ i:=by omega
          obtain ⟨H, hHcard, u, huH, hu1, hu2, huuniq⟩ :=
            ih hi_pos (by omega)
          have hH_ne_bot: H ≠ ⊥:=by
            intro hEq
            rw [hEq] at hHcard
            simp at hHcard
            obtain ⟨j, hj⟩:=Nat.exists_eq_add_of_lt hi_pos
            rw [hj] at hHcard
            have h2: 2 ≤ 2 ^ (0 + j + 1) :=
              Nat.le_self_pow (by omega) 2
            omega
          have hH_ne_top: H ≠ ⊤:=by
            intro hEq
            rw [hEq] at hHcard
            simp at hHcard
            rw [hm] at hHcard
            have: i = m:=by
              have h:=Nat.pow_right_injective (le_refl 2) hHcard
              omega
            omega
          have hnotperf: ¬ perfectCode H:=hno H hH_ne_bot hH_ne_top
          have h3:=prove_claim_3 G H i hHcard
          have hnotc: ¬ ∀ x: G,
              x ∈ Subgroup.normalizer H → x ∉ H → x ^ 2 ∈ H →
              ∃ y: G, (∃ h ∈ H, y = h * x) ∧ y ≠ 1 ∧ y ^ 2 = 1:=by
            intro hc
            exact hnotperf (h3.1.mpr (h3.2.mpr hc))
          push_neg at hnotc
          obtain ⟨x, hxN, hxH, hx2, hxno⟩:=hnotc
          refine ⟨w64_qextend H x hxN hx2, ?_, u, ?_, hu1, hu2, ?_⟩
          · rw [w64_qcard_extend hxN hx2 hxH, hHcard, pow_succ]
            ring
          · exact Or.inl huH
          · intro v hvK hv1 hv2
            rw [w64_qmem_extend hxN hx2] at hvK
            rcases hvK with hvH | ⟨h, hh, hv_eq⟩
            · exact huuniq v hvH hv1 hv2
            · exact absurd hv2 (hxno v ⟨h, hh, hv_eq⟩ hv1)
    obtain ⟨H, hHcard, u, huH, hu1, hu2, huuniq⟩ :=
      hchain m hm_pos le_rfl
    have hHtop: H = ⊤:=by
      apply Subgroup.eq_top_of_card_eq
      rw [hHcard, hm]
    exact ⟨u, ⟨hu1, hu2⟩, fun v hv => huuniq v (hHtop.symm ▸
      Subgroup.mem_top v) hv.1 hv.2⟩
  · rintro ⟨hGpgroup, u, ⟨hu1, hu2⟩, huuniq⟩
    intro H hH_ne_bot hH_ne_top hperf
    haveI: Fact (Nat.Prime 2):=⟨by norm_num⟩
    obtain ⟨n, hn⟩:=(hGpgroup.to_subgroup H).exists_card_eq
    have h3:=prove_claim_3 G H n hn
    have hc:=h3.2.mp (h3.1.mp hperf)
    obtain ⟨y, hyN, hyH, hy2⟩:=w64_qexists_normalizer_sq hGpgroup hH_ne_top
    obtain ⟨v, ⟨h, hh, hv_eq⟩, hv1, hv2⟩:=hc y hyN hyH hy2
    have hv_eq_u: v = u:=huuniq v ⟨hv1, hv2⟩
    obtain ⟨w, hwH, hw1, hw2⟩:=w64_qexists_involution hn hH_ne_bot
    have hw_eq_u: w = u:=huuniq w ⟨hw1, hw2⟩
    apply hyH
    have huH: u ∈ H:=hw_eq_u ▸ hwH
    have: y = h⁻¹ * v:=by
      rw [hv_eq]; group
    rw [this, hv_eq_u]
    exact H.mul_mem (H.inv_mem hh) huH

end Sub.S9294
