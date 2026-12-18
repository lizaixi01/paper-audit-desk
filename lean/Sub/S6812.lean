import Audit.A4765
import Audit.A4765s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6812

open scoped Classical

private lemma sup_mem_Icc {X : Type} [CompleteLattice X] {a b : X}
    {V : Set X} (hV : V ⊆ Set.Icc a b) (hne : V.Nonempty) : sSup V ∈ Set.Icc a b := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨(hV hv).1.trans (le_sSup hv), sSup_le fun w hw => (hV hw).2⟩

private lemma mono_of_join_Icc {X : Type} [CompleteLattice X] {a b : X} {f : X → X}
    (hjoin : ∀ V : Set X, V ⊆ Set.Icc a b → V.Nonempty → f (sSup V) = sSup (f '' V))
    {x y : X} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    f x ≤ f y := by
  have hsub : ({x, y} : Set X) ⊆ Set.Icc a b := by
    rintro z (rfl | rfl)
    · exact hx
    · exact hy
  have hsup : sSup ({x, y} : Set X) = y := by
    simp [sup_eq_right.mpr hxy]
  have h1 := hjoin {x, y} hsub ⟨x, by simp⟩
  rw [hsup] at h1
  rw [h1]
  exact le_sSup ⟨x, by simp, rfl⟩

private lemma localMeet_eq_f_inf {X : Type} [CompleteLattice X] {a b : X} {f : X → X}
    (h1 : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc a b ∧ f x ≤ x ∧ f (f x) = f x)
    (hmono : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f x ≤ f y)
    {u v : X} (hu : u ∈ f '' Set.Icc a b) (hv : v ∈ f '' Set.Icc a b) :
    Audit.A4765.localMeet (Set.Icc a b) f u v = f (u ⊓ v) := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  have hfx : f x ∈ Set.Icc a b := (h1 x hx).1
  have hfy : f y ∈ Set.Icc a b := (h1 y hy).1
  have hinf : f x ⊓ f y ∈ Set.Icc a b := ⟨le_inf hfx.1 hfy.1, inf_le_left.trans hfx.2⟩
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨⟨w, hw, rfl⟩, hle⟩
    rw [← (h1 w hw).2.2]
    exact hmono (f w) (h1 w hw).1 (f x ⊓ f y) hinf hle
  · exact le_sSup ⟨⟨f x ⊓ f y, hinf, rfl⟩, (h1 (f x ⊓ f y) hinf).2.1⟩

private lemma localInd_eq {X : Type} [CompleteLattice X] {a b : X} {f : X → X}
    (hw : Audit.A4765.weakOn a b f) {x y : X} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    Audit.A4765.localInd a b f x y = f (f x ⊓ f y) := by
  have hmono : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v → f u ≤ f v :=
    fun _ hu _ hv huv => mono_of_join_Icc hw.2.1 hu hv huv
  exact localMeet_eq_f_inf hw.1 hmono ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

private lemma weakOn_iff_icc {X : Type} [CompleteLattice X] {a b : X}
    (f : X → X) (fi : Set.Icc a b → Set.Icc a b)
    (hfeq : ∀ x : Set.Icc a b, (fi x).1 = f x.1) :
    Audit.A4765.weakOn a b f ↔ Audit.A4765s33.IsWeakFMapIcc fi := by
  constructor
  · rintro ⟨h1, hjoin, _, hdist⟩
    have hmono : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f x ≤ f y :=
      fun _ hx _ hy hxy => mono_of_join_Icc hjoin hx hy hxy
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      rw [hfeq]
      exact (h1 x.1 x.2).2.1
    · intro x
      apply Subtype.ext
      rw [hfeq, hfeq]
      exact (h1 x.1 x.2).2.2
    · intro S hSne hs
      rw [hfeq]
      have hsub : Subtype.val '' S ⊆ Set.Icc a b := by
        rintro _ ⟨s, _, rfl⟩
        exact s.2
      rw [hjoin (Subtype.val '' S) hsub (hSne.image _)]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hsS, rfl⟩, rfl⟩
        exact ⟨s, hsS, hfeq s⟩
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨s.1, ⟨s, hsS, rfl⟩, (hfeq s).symm⟩
    · intro x S hSne hs hm
      let V : Set X := (fun s : Set.Icc a b => (fi s).1) '' S
      have hVsub : V ⊆ f '' Set.Icc a b := by
        rintro _ ⟨s, _, rfl⟩
        exact ⟨s.1, s.2, (hfeq s).symm⟩
      have hVne : V.Nonempty := hSne.image _
      have hVsup_mem : sSup V ∈ f '' Set.Icc a b := by
        have hVicc : V ⊆ Set.Icc a b := fun v hv => by
          obtain ⟨w, hw, rfl⟩ := hVsub hv
          exact (h1 w hw).1
        have hfix : f '' V = V := by
          ext v
          constructor
          · rintro ⟨u, hu, rfl⟩
            obtain ⟨w, hw, rfl⟩ := hVsub hu
            rwa [(h1 w hw).2.2]
          · intro hv
            obtain ⟨w, hw, rfl⟩ := hVsub hv
            exact ⟨f w, hv, (h1 w hw).2.2⟩
        refine ⟨sSup V, sup_mem_Icc hVicc hVne, ?_⟩
        rw [hjoin V hVicc hVne, hfix]
      have hfx : (fi x).1 ∈ f '' Set.Icc a b := ⟨x.1, x.2, (hfeq x).symm⟩
      rw [hfeq]
      change f ((fi x).1 ⊓ sSup V) = _
      rw [← localMeet_eq_f_inf h1 hmono hfx hVsup_mem]
      rw [hdist (fi x).1 hfx V hVsub hVne]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨v, ⟨s, hsS, rfl⟩, rfl⟩
        refine ⟨s, hsS, ?_⟩
        rw [hfeq]
        exact (localMeet_eq_f_inf h1 hmono hfx ⟨s.1, s.2, (hfeq s).symm⟩).symm
      · rintro ⟨s, hsS, rfl⟩
        refine ⟨(fi s).1, ⟨s, hsS, rfl⟩, ?_⟩
        rw [hfeq ⟨(fi x).1 ⊓ (fi s).1, _⟩]
        exact localMeet_eq_f_inf h1 hmono hfx ⟨s.1, s.2, (hfeq s).symm⟩
  · rintro ⟨hcon, hidem, hjoin, hdist⟩
    have h1 : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc a b ∧ f x ≤ x ∧ f (f x) = f x := by
      intro x hx
      refine ⟨?_, ?_, ?_⟩
      · rw [← hfeq ⟨x, hx⟩]
        exact (fi ⟨x, hx⟩).2
      · rw [← hfeq ⟨x, hx⟩]
        exact hcon ⟨x, hx⟩
      · have hfx : f x ∈ Set.Icc a b := by
          rw [← hfeq ⟨x, hx⟩]
          exact (fi ⟨x, hx⟩).2
        have hsub : (⟨f x, hfx⟩ : Set.Icc a b) = fi ⟨x, hx⟩ := Subtype.ext (hfeq ⟨x, hx⟩).symm
        rw [← hfeq ⟨f x, hfx⟩, hsub, hidem, hfeq]
    have hjoin' : ∀ V : Set X, V ⊆ Set.Icc a b → V.Nonempty → f (sSup V) = sSup (f '' V) := by
      intro V hV hVne
      let S : Set (Set.Icc a b) := { s : Set.Icc a b | s.1 ∈ V }
      have hSne : S.Nonempty := by
        obtain ⟨v, hv⟩ := hVne
        exact ⟨⟨v, hV hv⟩, hv⟩
      have hSV : Subtype.val '' S = V := by
        ext v
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact hs
        · intro hv
          exact ⟨⟨v, hV hv⟩, hv, rfl⟩
      have hs : sSup (Subtype.val '' S) ∈ Set.Icc a b := by
        rw [hSV]
        exact sup_mem_Icc hV hVne
      have h2 := hjoin S hSne hs
      rw [hfeq] at h2
      simp only [hSV] at h2
      rw [h2]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨s.1, hsS, (hfeq s).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hV hv⟩, hv, hfeq ⟨v, hV hv⟩⟩
    have hmono : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f x ≤ f y :=
      fun _ hx _ hy hxy => mono_of_join_Icc hjoin' hx hy hxy
    have hcl_im : ∀ V : Set X, V ⊆ f '' Set.Icc a b → V.Nonempty → sSup V ∈ f '' Set.Icc a b := by
      intro V hV hVne
      have hVicc : V ⊆ Set.Icc a b := fun v hv => by
        obtain ⟨w, hw, rfl⟩ := hV hv
        exact (h1 w hw).1
      have hfix : f '' V = V := by
        ext v
        constructor
        · rintro ⟨u, hu, rfl⟩
          obtain ⟨w, hw, rfl⟩ := hV hu
          rwa [(h1 w hw).2.2]
        · intro hv
          obtain ⟨w, hw, rfl⟩ := hV hv
          exact ⟨f w, hv, (h1 w hw).2.2⟩
      refine ⟨sSup V, sup_mem_Icc hVicc hVne, ?_⟩
      rw [hjoin' V hVicc hVne, hfix]
    refine ⟨h1, hjoin', hcl_im, ?_⟩
    intro x hx V hV hVne
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    let S : Set (Set.Icc a b) := { s : Set.Icc a b | (fi s).1 ∈ V }
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := hVne
      obtain ⟨w, hw, rfl⟩ := hV hv
      exact ⟨⟨w, hw⟩, by change (fi ⟨w, hw⟩).1 ∈ V; rw [hfeq]; exact hv⟩
    have hSV : (fun s : Set.Icc a b => (fi s).1) '' S = V := by
      ext v
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro hv
        obtain ⟨w, hw, rfl⟩ := hV hv
        exact ⟨⟨w, hw⟩, by change (fi ⟨w, hw⟩).1 ∈ V; rw [hfeq]; exact hv, hfeq ⟨w, hw⟩⟩
    have hVicc : V ⊆ Set.Icc a b := fun v hv => by
      obtain ⟨w, hw, rfl⟩ := hV hv
      exact (h1 w hw).1
    have hs : sSup ((fun s : Set.Icc a b => (fi s).1) '' S) ∈ Set.Icc a b := by
      rw [hSV]
      exact sup_mem_Icc hVicc hVne
    have hfx_eq : (fi ⟨x₀, hx₀⟩).1 = f x₀ := hfeq ⟨x₀, hx₀⟩
    have hm : (fi ⟨x₀, hx₀⟩).1 ⊓ sSup ((fun s : Set.Icc a b => (fi s).1) '' S) ∈ Set.Icc a b :=
      ⟨le_inf (fi ⟨x₀, hx₀⟩).2.1 hs.1, inf_le_left.trans (fi ⟨x₀, hx₀⟩).2.2⟩
    have h2 := hdist ⟨x₀, hx₀⟩ S hSne hs hm
    rw [hfeq] at h2
    simp only [hSV, hfx_eq] at h2
    rw [localMeet_eq_f_inf h1 hmono ⟨x₀, hx₀, rfl⟩ (hcl_im V hV hVne), h2]
    congr 1
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hsS, rfl⟩
      refine ⟨(fi s).1, hsS, ?_⟩
      trans f (f x₀ ⊓ (fi s).1)
      · exact localMeet_eq_f_inf h1 hmono ⟨x₀, hx₀, rfl⟩ ⟨s.1, s.2, (hfeq s).symm⟩
      · exact (hfeq ⟨f x₀ ⊓ (fi s).1, _⟩).symm
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hV hv
      refine ⟨⟨w, hw⟩, by change (fi ⟨w, hw⟩).1 ∈ V; rw [hfeq]; exact hv, ?_⟩
      trans f (f x₀ ⊓ (fi ⟨w, hw⟩).1)
      · exact hfeq ⟨f x₀ ⊓ (fi ⟨w, hw⟩).1, _⟩
      · rw [hfeq ⟨w, hw⟩]
        exact (localMeet_eq_f_inf h1 hmono ⟨x₀, hx₀, rfl⟩ ⟨w, hw, rfl⟩).symm

private lemma onLeftSub_iff_icc {X : Type} [CompleteLattice X] {a b : X}
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onLeftSub (Set.Icc a b) R ↔
      (Audit.A4765s33.IsTSubnormIcc T ∧ Audit.A4765s33.IsLeftContinuousIcc T) := by
  constructor
  · rintro ⟨⟨_, hmono, hcomm, hassoc, hinf⟩, hlc⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y z hyz
      rw [heq, heq]
      exact hmono x.1 x.2 y.1 y.2 z.1 z.2 hyz
    · intro x y
      apply Subtype.ext
      rw [heq, heq]
      exact hcomm x.1 x.2 y.1 y.2
    · intro x y z
      apply Subtype.ext
      rw [heq, heq, heq, heq]
      exact hassoc x.1 x.2 y.1 y.2 z.1 z.2
    · intro x y
      rw [heq]
      exact hinf x.1 x.2 y.1 y.2
    · intro x S hSne hs
      rw [heq]
      have hsub : Subtype.val '' S ⊆ Set.Icc a b := by
        rintro _ ⟨s, _, rfl⟩
        exact s.2
      rw [hlc x.1 x.2 (Subtype.val '' S) hsub (hSne.image _)]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hsS, rfl⟩, rfl⟩
        exact ⟨s, hsS, heq x s⟩
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨s.1, ⟨s, hsS, rfl⟩, (heq x s).symm⟩
  · rintro ⟨⟨hmono, hcomm, hassoc, hinf⟩, hlc⟩
    refine ⟨⟨hclosed, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy z hz hyz
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩, ← heq ⟨x, hx⟩ ⟨z, hz⟩]
      exact hmono ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hyz
    · intro x hx y hy
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩, ← heq ⟨y, hy⟩ ⟨x, hx⟩, hcomm]
    · intro x hx y hy z hz
      have hxy : R x y ∈ Set.Icc a b := hclosed x hx y hy
      have hyz : R y z ∈ Set.Icc a b := hclosed y hy z hz
      have h1 : (⟨R x y, hxy⟩ : Set.Icc a b) = T ⟨x, hx⟩ ⟨y, hy⟩ :=
        Subtype.ext (heq ⟨x, hx⟩ ⟨y, hy⟩).symm
      have h2 : (⟨R y z, hyz⟩ : Set.Icc a b) = T ⟨y, hy⟩ ⟨z, hz⟩ :=
        Subtype.ext (heq ⟨y, hy⟩ ⟨z, hz⟩).symm
      rw [← heq ⟨R x y, hxy⟩ ⟨z, hz⟩, ← heq ⟨x, hx⟩ ⟨R y z, hyz⟩, h1, h2, hassoc]
    · intro x hx y hy
      rw [← heq ⟨x, hx⟩ ⟨y, hy⟩]
      exact hinf ⟨x, hx⟩ ⟨y, hy⟩
    · intro x hx V hV hVne
      let S : Set (Set.Icc a b) := { s : Set.Icc a b | s.1 ∈ V }
      have hSne : S.Nonempty := by
        obtain ⟨v, hv⟩ := hVne
        exact ⟨⟨v, hV hv⟩, hv⟩
      have hSV : Subtype.val '' S = V := by
        ext v
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact hs
        · intro hv
          exact ⟨⟨v, hV hv⟩, hv, rfl⟩
      have hs : sSup (Subtype.val '' S) ∈ Set.Icc a b := by
        rw [hSV]
        exact sup_mem_Icc hV hVne
      have h1 := hlc ⟨x, hx⟩ S hSne hs
      rw [heq] at h1
      simp only [hSV] at h1
      rw [h1]
      congr 1
      ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨s, hsS, rfl⟩
        exact ⟨s.1, hsS, (heq ⟨x, hx⟩ s).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, hV hv⟩, hv, heq ⟨x, hx⟩ ⟨v, hV hv⟩⟩

private lemma onLeftT_iff_icc {X : Type} [CompleteLattice X] {a b : X} (hab : a ≤ b)
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onLeftT (Set.Icc a b) b R ↔
      (Audit.A4765s33.IsTNormIcc hab T ∧ Audit.A4765s33.IsLeftContinuousIcc T) := by
  constructor
  · rintro ⟨⟨⟨_, hmono, hcomm, hassoc, _⟩, _, htop⟩, hlc⟩
    have hsub : Audit.A4765s33.IsTSubnormIcc T ∧ Audit.A4765s33.IsLeftContinuousIcc T :=
      (onLeftSub_iff_icc R T hclosed heq).mp ⟨⟨hclosed, hmono, hcomm, hassoc, by
        intro x hx y hy
        have hx' : R x y ≤ x := by
          calc R x y ≤ R x b := hmono x hx y hy b ⟨hab, le_rfl⟩ hy.2
            _ = R b x := hcomm x hx b ⟨hab, le_rfl⟩
            _ = x := htop x hx
        have hy' : R x y ≤ y := by
          calc R x y = R y x := hcomm x hx y hy
            _ ≤ R y b := hmono y hy x hx b ⟨hab, le_rfl⟩ hx.2
            _ = R b y := hcomm y hy b ⟨hab, le_rfl⟩
            _ = y := htop y hy
        exact le_inf hx' hy'⟩, hlc⟩
    refine ⟨⟨?_, hsub.1.1, hsub.1.2.1, hsub.1.2.2.1⟩, hsub.2⟩
    intro x
    apply Subtype.ext
    rw [heq]
    exact htop x.1 x.2
  · rintro ⟨⟨htop, hmono, hcomm, hassoc⟩, hlc⟩
    have hinf : ∀ x y : Set.Icc a b, (T x y).1 ≤ x.1 ⊓ y.1 := fun x y => by
      have hx : (T x y).1 ≤ x.1 := by
        calc (T x y).1 ≤ (T x ⟨b, hab, le_rfl⟩).1 := hmono x y ⟨b, hab, le_rfl⟩ y.2.2
          _ = (T ⟨b, hab, le_rfl⟩ x).1 := by rw [hcomm]
          _ = x.1 := by rw [htop]
      have hy : (T x y).1 ≤ y.1 := by
        calc (T x y).1 = (T y x).1 := by rw [hcomm]
          _ ≤ (T y ⟨b, hab, le_rfl⟩).1 := hmono y x ⟨b, hab, le_rfl⟩ x.2.2
          _ = (T ⟨b, hab, le_rfl⟩ y).1 := by rw [hcomm]
          _ = y.1 := by rw [htop]
      exact le_inf hx hy
    have hsub := (onLeftSub_iff_icc R T hclosed heq).mpr ⟨⟨hmono, hcomm, hassoc, hinf⟩, hlc⟩
    refine ⟨⟨hsub.1, ⟨hab, le_rfl⟩, ?_⟩, hsub.2⟩
    intro x hx
    rw [← heq ⟨b, hab, le_rfl⟩ ⟨x, hx⟩, htop]

private lemma leftT_iff {X : Type} [CompleteLattice X] (T : X → X → X) :
    Audit.A4765.leftT T ↔ (Audit.A4765s33.IsTNorm T ∧ Audit.A4765s33.IsLeftContinuous T) := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hlc⟩
    exact ⟨⟨h1, fun x y z hyz => h2 x hyz, h3, h4⟩, hlc⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hlc⟩
    exact ⟨⟨h1, fun x _ _ hyz => h2 x _ _ hyz, h3, h4⟩, hlc⟩

private lemma sls_b_le_b {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s33.IsSemiLinearSum a b) {i j : Fin (m + 1)} (hij : i ≤ j) :
    b i ≤ b j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hs.2.1 i j hlt).trans (hs.1 j).le

private lemma sls_a_le_a {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s33.IsSemiLinearSum a b) {i j : Fin (m + 1)} (hij : i ≤ j) :
    a i ≤ a j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hs.1 i).le.trans (hs.2.1 i j hlt)

private lemma sls_T_unique {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s33.IsSemiLinearSum a b) {i j : Fin (m + 1)} {x : X}
    (hi : a i < x ∧ x ≤ b i) (hj : a j < x ∧ x ≤ b j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hj.1.not_ge (hi.2.trans (hs.2.1 i j hlt))
  · exact hi.1.not_ge (hj.2.trans (hs.2.1 j i hlt))

private lemma sls_f_unique {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s33.IsSemiLinearSum a b) {i j : Fin m} {x : X}
    (hi : b i.castSucc < x ∧ x ≤ a i.succ) (hj : b j.castSucc < x ∧ x ≤ a j.succ) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hlt
    exact hj.1.not_ge (hi.2.trans ((hs.1 i.succ).le.trans (sls_b_le_b hs hle)))
  · have hle : j.succ ≤ i.castSucc := Nat.succ_le_of_lt hlt
    exact hi.1.not_ge (hj.2.trans ((hs.1 j.succ).le.trans (sls_b_le_b hs hle)))

private lemma sls_T_disj_f {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s33.IsSemiLinearSum a b) {j : Fin (m + 1)} {i : Fin m} {x : X}
    (hT : a j < x ∧ x ≤ b j) (hf : b i.castSucc < x ∧ x ≤ a i.succ) : False := by
  by_cases hji : j.1 ≤ i.1
  · have hle : j ≤ i.castSucc := hji
    exact hf.1.not_ge (hT.2.trans (sls_b_le_b hs hle))
  · have hle : i.succ ≤ j := Nat.succ_le_of_lt (Nat.lt_of_not_ge hji)
    exact hT.1.not_ge (hf.2.trans (sls_a_le_a hs hle))

private lemma Ti_congr {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    {i j : Fin (m + 1)} (hij : i = j) {x y : X}
    (hx1 : x ∈ Set.Icc (a i) (b i)) (hy1 : y ∈ Set.Icc (a i) (b i))
    (hx2 : x ∈ Set.Icc (a j) (b j)) (hy2 : y ∈ Set.Icc (a j) (b j)) :
    (Ti i ⟨x, hx1⟩ ⟨y, hy1⟩).1 = (Ti j ⟨x, hx2⟩ ⟨y, hy2⟩).1 := by
  subst hij
  rfl

private lemma fi_congr {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    {i j : Fin m} (hij : i = j) {x y : X}
    (hx1 : x ∈ Set.Icc (b i.castSucc) (a i.succ)) (hy1 : y ∈ Set.Icc (b i.castSucc) (a i.succ))
    (hx2 : x ∈ Set.Icc (b j.castSucc) (a j.succ)) (hy2 : y ∈ Set.Icc (b j.castSucc) (a j.succ)) :
    let fx1 := fi i ⟨x, hx1⟩
    let fy1 := fi i ⟨y, hy1⟩
    let fx2 := fi j ⟨x, hx2⟩
    let fy2 := fi j ⟨y, hy2⟩
    (fi i ⟨fx1.1 ⊓ fy1.1, ⟨le_inf fx1.2.1 fy1.2.1, inf_le_left.trans fx1.2.2⟩⟩).1 =
    (fi j ⟨fx2.1 ⊓ fy2.1, ⟨le_inf fx2.2.1 fy2.2.1, inf_le_left.trans fx2.2.2⟩⟩).1 := by
  subst hij
  rfl

private lemma semiOrdinalSum_top {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X}
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {x y : X} (h : Audit.A4765.inside (b (Fin.last m)) ⊤ x y) :
    Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (Ttop ⟨x, h.1.1.le, h.1.2⟩ ⟨y, h.2.1.le, h.2.2⟩).1 := by
  have hlt : b (Fin.last m) < ⊤ := h.1.1.trans_le h.1.2
  unfold Audit.A4765s33.semiOrdinalSum
  rw [dif_pos ⟨hlt, h.1, h.2⟩]

private lemma semiOrdinalSum_T {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X} (hs : Audit.A4765s33.IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {i : Fin (m + 1)} {x y : X} (h : Audit.A4765.inside (a i) (b i) x y) :
    Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (Ti i ⟨x, h.1.1.le, h.1.2⟩ ⟨y, h.2.1.le, h.2.2⟩).1 := by
  have hnot_top : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => ht.2.1.1.not_ge (h.1.2.trans (sls_b_le_b hs (Fin.le_last i)))
  have hT : ∃ j : Fin (m + 1), (a j < x ∧ x ≤ b j) ∧ (a j < y ∧ y ≤ b j) := ⟨i, h.1, h.2⟩
  unfold Audit.A4765s33.semiOrdinalSum
  rw [dif_neg hnot_top, dif_pos hT]
  exact Ti_congr Ti (sls_T_unique hs (Classical.choose_spec hT).1 h.1) _ _ _ _

private lemma semiOrdinalSum_fi {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X} (hs : Audit.A4765s33.IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {i : Fin m} {x y : X} (h : Audit.A4765.inside (b i.castSucc) (a i.succ) x y) :
    let fx := fi i ⟨x, h.1.1.le, h.1.2⟩
    let fy := fi i ⟨y, h.2.1.le, h.2.2⟩
    Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (fi i ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1 := by
  have hnot_top : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => ht.2.1.1.not_ge (h.1.2.trans ((hs.1 i.succ).le.trans (sls_b_le_b hs (Fin.le_last i.succ))))
  have hnot_T : ¬ ∃ j : Fin (m + 1), (a j < x ∧ x ≤ b j) ∧ (a j < y ∧ y ≤ b j) := by
    rintro ⟨j, hjx, _⟩
    exact sls_T_disj_f hs hjx h.1
  have hf : ∃ j : Fin m, (b j.castSucc < x ∧ x ≤ a j.succ) ∧ (b j.castSucc < y ∧ y ≤ a j.succ) :=
    ⟨i, h.1, h.2⟩
  unfold Audit.A4765s33.semiOrdinalSum
  rw [dif_neg hnot_top, dif_neg hnot_T, dif_pos hf]
  exact fi_congr fi (sls_f_unique hs (Classical.choose_spec hf).1 h.1) _ _ _ _

private lemma semiOrdinalSum_f0 {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X} (hs : Audit.A4765s33.IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {x y : X} (h : Audit.A4765.inside ⊥ (a 0) x y) :
    let fx := f0 ⟨x, h.1.1.le, h.1.2⟩
    let fy := f0 ⟨y, h.2.1.le, h.2.2⟩
    Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (f0 ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1 := by
  have hnot_top : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => ht.2.1.1.not_ge (h.1.2.trans ((hs.1 0).le.trans (sls_b_le_b hs (Fin.le_last 0))))
  have hnot_T : ¬ ∃ j : Fin (m + 1), (a j < x ∧ x ≤ b j) ∧ (a j < y ∧ y ≤ b j) := by
    rintro ⟨j, hjx, _⟩
    exact hjx.1.not_ge (h.1.2.trans (sls_a_le_a hs (Fin.zero_le j)))
  have hnot_f : ¬ ∃ j : Fin m, (b j.castSucc < x ∧ x ≤ a j.succ) ∧ (b j.castSucc < y ∧ y ≤ a j.succ) := by
    rintro ⟨j, hjx, _⟩
    exact hjx.1.not_ge (h.1.2.trans ((hs.1 0).le.trans (sls_b_le_b hs (Fin.zero_le j.castSucc))))
  unfold Audit.A4765s33.semiOrdinalSum
  rw [dif_neg hnot_top, dif_neg hnot_T, dif_neg hnot_f, dif_pos ⟨h.1, h.2⟩]

private lemma semiOrdinalSum_else {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X}
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {x y : X}
    (htop : ¬ Audit.A4765.inside (b (Fin.last m)) ⊤ x y)
    (hT : ∀ i : Fin (m + 1), ¬ Audit.A4765.inside (a i) (b i) x y)
    (hf : ∀ i : Fin m, ¬ Audit.A4765.inside (b i.castSucc) (a i.succ) x y)
    (h0 : ¬ Audit.A4765.inside ⊥ (a 0) x y) :
    Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop x y = x ⊓ y := by
  have h1 : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => htop ⟨ht.2.1, ht.2.2⟩
  have h2 : ¬ ∃ i : Fin (m + 1), (a i < x ∧ x ≤ b i) ∧ (a i < y ∧ y ≤ b i) := by
    rintro ⟨i, hi⟩
    exact hT i hi
  have h3 : ¬ ∃ i : Fin m, (b i.castSucc < x ∧ x ≤ a i.succ) ∧ (b i.castSucc < y ∧ y ≤ a i.succ) := by
    rintro ⟨i, hi⟩
    exact hf i hi
  have h4 : ¬ ((⊥ < x ∧ x ≤ a 0) ∧ (⊥ < y ∧ y ≤ a 0)) := h0
  unfold Audit.A4765s33.semiOrdinalSum
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]

theorem solution : Audit.A4765.claim_33 ↔ Audit.A4765s33.claim_1 := by
  constructor
  · intro h L _ m a b hs Ti f0 fi Ttop hTi_ann hf0 hfi hTtop_ann htop_eq
    let P : Audit.A4765.Bands L := {
      n := m
      a := fun i => if hi : i < m + 1 then a ⟨i, hi⟩ else ⊤
      b := fun i => if hi : i < m + 1 then b ⟨i, hi⟩ else ⊤
      R := fun i x y =>
        if hi : i < m + 1 then
          if hx : x ∈ Set.Icc (a ⟨i, hi⟩) (b ⟨i, hi⟩) then
            if hy : y ∈ Set.Icc (a ⟨i, hi⟩) (b ⟨i, hi⟩) then
              (Ti ⟨i, hi⟩ ⟨x, hx⟩ ⟨y, hy⟩).1
            else a ⟨i, hi⟩
          else a ⟨i, hi⟩
        else ⊥
      f := fun i x => match i with
        | 0 => if hx : x ∈ Set.Icc (⊥ : L) (a 0) then (f0 ⟨x, hx⟩).1 else ⊥
        | k + 1 =>
          if hk : k < m then
            if hx : x ∈ Set.Icc (b (Fin.castSucc ⟨k, hk⟩)) (a (Fin.succ ⟨k, hk⟩)) then
              (fi ⟨k, hk⟩ ⟨x, hx⟩).1
            else b (Fin.castSucc ⟨k, hk⟩)
          else ⊥
      U := fun x y =>
        if hx : x ∈ Set.Icc (b (Fin.last m)) ⊤ then
          if hy : y ∈ Set.Icc (b (Fin.last m)) ⊤ then
            (Ttop ⟨x, hx⟩ ⟨y, hy⟩).1
          else b (Fin.last m)
        else b (Fin.last m)
    }
    have hPa : ∀ (i : ℕ) (hi : i < m + 1), P.a i = a ⟨i, hi⟩ := fun i hi => dif_pos hi
    have hPb : ∀ (i : ℕ) (hi : i < m + 1), P.b i = b ⟨i, hi⟩ := fun i hi => dif_pos hi
    have hPalast : P.a P.n = a (Fin.last m) := hPa m (Nat.lt_succ_self m)
    have hPblast : P.b P.n = b (Fin.last m) := hPb m (Nat.lt_succ_self m)
    have hPsemi : P.semi false := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        rw [hPa i hi', hPb i hi']
        exact ⟨b ⟨i, hi'⟩, hs.1 ⟨i, hi'⟩, le_rfl⟩
      · intro i hi j hj hij
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        have hj' : j < m + 1 := Nat.lt_succ_of_le hj
        rw [hPb i hi', hPa j hj']
        exact hs.2.1 ⟨i, hi'⟩ ⟨j, hj'⟩ hij
      · intro i hi j hj hij
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        have hj' : j < m + 1 := Nat.lt_succ_of_le hj
        rw [hPa i hi', hPb i hi', hPa j hj', hPb j hj']
        exact hs.2.2.1 ⟨i, hi'⟩ ⟨j, hj'⟩ (fun heq => hij (congrArg Fin.val heq))
      · intro i hi
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        rw [hPa i hi', hPb i hi']
        exact ⟨fun x => (hs.2.2.2 x ⟨i, hi'⟩).1.symm, fun x => (hs.2.2.2 x ⟨i, hi'⟩).2.symm⟩
    have hP_R_eq : ∀ (i : ℕ) (hi : i < m + 1) (x y : Set.Icc (a ⟨i, hi⟩) (b ⟨i, hi⟩)),
        (Ti ⟨i, hi⟩ x y).1 = P.R i x.1 y.1 := by
      intro i hi x y
      simp only [P, hi, x.2, y.2, ↓reduceDIte]
    have hP_U_eq : ∀ x y : Set.Icc (b (Fin.last m)) ⊤, (Ttop x y).1 = P.U x.1 y.1 := by
      intro x y
      simp only [P, x.2, y.2, ↓reduceDIte]
    have hP_f0_eq : ∀ x : Set.Icc (⊥ : L) (a 0), (f0 x).1 = P.f 0 x.1 := by
      intro x
      simp only [P, x.2, ↓reduceDIte]
    have hP_fi_eq : ∀ (k : ℕ) (hk : k < m)
        (x : Set.Icc (b (Fin.castSucc ⟨k, hk⟩)) (a (Fin.succ ⟨k, hk⟩))),
        (fi ⟨k, hk⟩ x).1 = P.f (k + 1) x.1 := by
      intro k hk x
      simp only [P, hk, x.2, ↓reduceDIte]
    have hPready : P.ready := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        rw [hPa i hi', hPb i hi']
        refine ⟨?_, ?_⟩
        · intro x hx y hy
          rw [← hP_R_eq i hi' ⟨x, hx⟩ ⟨y, hy⟩]
          exact (Ti ⟨i, hi'⟩ ⟨x, hx⟩ ⟨y, hy⟩).2
        · intro y hy
          rw [← hP_R_eq i hi' ⟨a ⟨i, hi'⟩, le_rfl, (hs.1 ⟨i, hi'⟩).le⟩ ⟨y, hy⟩]
          exact hTi_ann ⟨i, hi'⟩ ⟨y, hy⟩
      · intro i hi
        cases i with
        | zero =>
          have hlo : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
          rw [hlo, hPa 0 (Nat.zero_lt_succ m)]
          exact (weakOn_iff_icc (P.f 0) f0 hP_f0_eq).mpr hf0
        | succ k =>
          have hk : k < m := Nat.lt_of_succ_le hi
          have hlo : P.lo (k + 1) = b (Fin.castSucc ⟨k, hk⟩) := by
            simp only [Audit.A4765.Bands.lo, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel]
            exact hPb k (Nat.lt_trans hk (Nat.lt_succ_self m))
          have ha' : P.a (k + 1) = a (Fin.succ ⟨k, hk⟩) := hPa (k + 1) (Nat.succ_lt_succ hk)
          rw [hlo, ha']
          exact (weakOn_iff_icc (P.f (k + 1)) (fi ⟨k, hk⟩) (hP_fi_eq k hk)).mpr (hfi ⟨k, hk⟩)
      · rw [hPblast]
        refine ⟨?_, ?_⟩
        · intro x hx y hy
          rw [← hP_U_eq ⟨x, hx⟩ ⟨y, hy⟩]
          exact (Ttop ⟨x, hx⟩ ⟨y, hy⟩).2
        · intro y hy
          rw [← hP_U_eq ⟨b (Fin.last m), le_rfl, le_top⟩ ⟨y, hy⟩]
          exact hTtop_ann ⟨y, hy⟩
    have hPrules : P.rules (Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop) := by
      intro x y
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro htop
        rw [hPblast] at htop
        rw [semiOrdinalSum_top Ti f0 fi Ttop htop, hP_U_eq]
      · intro i hi hin
        have hi' : i < m + 1 := Nat.lt_succ_of_le hi
        rw [hPa i hi', hPb i hi'] at hin
        rw [semiOrdinalSum_T hs Ti f0 fi Ttop hin, hP_R_eq i hi']
      · intro i hi hin
        cases i with
        | zero =>
          have hlo : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
          have ha0 : P.a 0 = a 0 := hPa 0 (Nat.zero_lt_succ m)
          rw [hlo, ha0] at hin ⊢
          have hw0 : Audit.A4765.weakOn ⊥ (a 0) (P.f 0) :=
            (weakOn_iff_icc (P.f 0) f0 hP_f0_eq).mpr hf0
          rw [localInd_eq hw0 ⟨hin.1.1.le, hin.1.2⟩ ⟨hin.2.1.le, hin.2.2⟩]
          rw [semiOrdinalSum_f0 hs Ti f0 fi Ttop hin]
          rw [hP_f0_eq]
          simp only [hP_f0_eq]
        | succ k =>
          have hk : k < m := Nat.lt_of_succ_le hi
          have hlo : P.lo (k + 1) = b (Fin.castSucc ⟨k, hk⟩) := by
            simp only [Audit.A4765.Bands.lo, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel]
            exact hPb k (Nat.lt_trans hk (Nat.lt_succ_self m))
          have ha' : P.a (k + 1) = a (Fin.succ ⟨k, hk⟩) := hPa (k + 1) (Nat.succ_lt_succ hk)
          rw [hlo, ha'] at hin ⊢
          have hwk : Audit.A4765.weakOn (b (Fin.castSucc ⟨k, hk⟩)) (a (Fin.succ ⟨k, hk⟩))
              (P.f (k + 1)) :=
            (weakOn_iff_icc (P.f (k + 1)) (fi ⟨k, hk⟩) (hP_fi_eq k hk)).mpr (hfi ⟨k, hk⟩)
          rw [localInd_eq hwk ⟨hin.1.1.le, hin.1.2⟩ ⟨hin.2.1.le, hin.2.2⟩]
          rw [semiOrdinalSum_fi hs Ti f0 fi Ttop hin]
          rw [hP_fi_eq k hk]
          simp only [hP_fi_eq k hk]
      · intro hntop hnT hnf
        rw [hPblast] at hntop
        apply semiOrdinalSum_else Ti f0 fi Ttop hntop
        · intro i hin
          have h1 := hnT i.1 (Nat.le_of_lt_succ i.2)
          rw [hPa i.1 i.2, hPb i.1 i.2] at h1
          exact h1 hin
        · intro i hin
          have h1 := hnf (i.1 + 1) (Nat.succ_le_of_lt i.2)
          have hlo : P.lo (i.1 + 1) = b i.castSucc := by
            simp only [Audit.A4765.Bands.lo, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel]
            exact hPb i.1 (Nat.lt_trans i.2 (Nat.lt_succ_self m))
          have ha' : P.a (i.1 + 1) = a i.succ := hPa (i.1 + 1) (Nat.succ_lt_succ i.2)
          rw [hlo, ha'] at h1
          exact h1 hin
        · have h1 := hnf 0 (Nat.zero_le m)
          have hlo : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
          rw [hlo, hPa 0 (Nat.zero_lt_succ m)] at h1
          exact h1
    have hres := h L P hPsemi hPready (Audit.A4765s33.semiOrdinalSum a b Ti f0 fi Ttop) hPrules
      (by rw [hPblast]; exact htop_eq)
    rw [← leftT_iff, hres]
    constructor
    · rintro ⟨hsub, hlast⟩
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := hsub i.1 i.2
        have hi' : i.1 < m + 1 := Nat.lt_trans i.2 (Nat.lt_succ_self m)
        rw [hPa i.1 hi', hPb i.1 hi'] at h1
        have hcl : Audit.A4765.closedOp (Set.Icc (a i.castSucc) (b i.castSucc)) (P.R i.1) := by
          have := (hPready.1 i.1 (Nat.le_of_lt i.2)).1
          rwa [hPa i.1 hi', hPb i.1 hi'] at this
        exact (onLeftSub_iff_icc (P.R i.1) (Ti i.castSucc) hcl (hP_R_eq i.1 hi')).mp h1
      · rw [hPalast, hPblast] at hlast
        have hcl : Audit.A4765.closedOp (Set.Icc (a (Fin.last m)) (b (Fin.last m))) (P.R m) := by
          have := (hPready.1 m le_rfl).1
          rwa [hPalast, hPblast] at this
        exact (onLeftT_iff_icc (hs.1 (Fin.last m)).le (P.R m) (Ti (Fin.last m)) hcl
          (hP_R_eq m (Nat.lt_succ_self m))).mp hlast
    · rintro ⟨hsub, hlast⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i < m + 1 := Nat.lt_trans hi (Nat.lt_succ_self m)
        rw [hPa i hi', hPb i hi']
        have hcl : Audit.A4765.closedOp (Set.Icc (a ⟨i, hi'⟩) (b ⟨i, hi'⟩)) (P.R i) := by
          have := (hPready.1 i (Nat.le_of_lt hi)).1
          rwa [hPa i hi', hPb i hi'] at this
        exact (onLeftSub_iff_icc (P.R i) (Ti ⟨i, hi'⟩) hcl (hP_R_eq i hi')).mpr (hsub ⟨i, hi⟩)
      · rw [hPalast, hPblast]
        have hcl : Audit.A4765.closedOp (Set.Icc (a (Fin.last m)) (b (Fin.last m))) (P.R m) := by
          have := (hPready.1 m le_rfl).1
          rwa [hPalast, hPblast] at this
        exact (onLeftT_iff_icc (hs.1 (Fin.last m)).le (P.R m) (Ti (Fin.last m)) hcl
          (hP_R_eq m (Nat.lt_succ_self m))).mpr hlast
  · intro h X _ P hsemi hready T hrules htop_eq
    let m : ℕ := P.n
    let aF : Fin (m + 1) → X := fun i => P.a i.1
    let bF : Fin (m + 1) → X := fun i => P.b i.1
    have hs : Audit.A4765s33.IsSemiLinearSum aF bF := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        obtain ⟨x, hx1, hx2⟩ := hsemi.1 i.1 (Nat.le_of_lt_succ i.2)
        exact hx1.trans_le hx2
      · intro i j hij
        exact hsemi.2.1 i.1 (Nat.le_of_lt_succ i.2) j.1 (Nat.le_of_lt_succ j.2) hij
      · intro i j hij
        exact hsemi.2.2.1 i.1 (Nat.le_of_lt_succ i.2) j.1 (Nat.le_of_lt_succ j.2)
          (fun heq => hij (Fin.ext heq))
      · intro x i
        exact ⟨((hsemi.2.2.2 i.1 (Nat.le_of_lt_succ i.2)).1 x).symm,
          ((hsemi.2.2.2 i.1 (Nat.le_of_lt_succ i.2)).2 x).symm⟩
    let Ti : ∀ i : Fin (m + 1), Set.Icc (aF i) (bF i) → Set.Icc (aF i) (bF i) →
        Set.Icc (aF i) (bF i) :=
      fun i x y => ⟨P.R i.1 x.1 y.1,
        (hready.1 i.1 (Nat.le_of_lt_succ i.2)).1 x.1 x.2 y.1 y.2⟩
    have hlo0 : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
    have hlo_succ : ∀ k : ℕ, P.lo (k + 1) = P.b k := by
      intro k
      simp [Audit.A4765.Bands.lo]
    have hw0 : Audit.A4765.weakOn (⊥ : X) (aF 0) (P.f 0) := by
      have := hready.2.1 0 (Nat.zero_le m)
      rwa [hlo0] at this
    let f0 : Set.Icc (⊥ : X) (aF 0) → Set.Icc (⊥ : X) (aF 0) :=
      fun x => ⟨P.f 0 x.1, (hw0.1 x.1 x.2).1⟩
    have hwk : ∀ i : Fin m, Audit.A4765.weakOn (bF i.castSucc) (aF i.succ) (P.f (i.1 + 1)) := by
      intro i
      have := hready.2.1 (i.1 + 1) (Nat.succ_le_of_lt i.2)
      rwa [hlo_succ i.1] at this
    let fi : ∀ i : Fin m, Set.Icc (bF i.castSucc) (aF i.succ) →
        Set.Icc (bF i.castSucc) (aF i.succ) :=
      fun i x => ⟨P.f (i.1 + 1) x.1, ((hwk i).1 x.1 x.2).1⟩
    let Ttop : Set.Icc (bF (Fin.last m)) ⊤ → Set.Icc (bF (Fin.last m)) ⊤ →
        Set.Icc (bF (Fin.last m)) ⊤ :=
      fun x y => ⟨P.U x.1 y.1, hready.2.2.1 x.1 x.2 y.1 y.2⟩
    have hTi_ann : ∀ i : Fin (m + 1), Audit.A4765s33.IsAnnihilatingIcc (hs.1 i).le (Ti i) :=
      fun i y => (hready.1 i.1 (Nat.le_of_lt_succ i.2)).2 y.1 y.2
    have hf0 : Audit.A4765s33.IsWeakFMapIcc f0 :=
      (weakOn_iff_icc (P.f 0) f0 (fun _ => rfl)).mp hw0
    have hfi : ∀ i : Fin m, Audit.A4765s33.IsWeakFMapIcc (fi i) :=
      fun i => (weakOn_iff_icc (P.f (i.1 + 1)) (fi i) (fun _ => rfl)).mp (hwk i)
    have hTtop_ann : Audit.A4765s33.IsAnnihilatingIcc (le_top : bF (Fin.last m) ≤ ⊤) Ttop :=
      fun y => hready.2.2.2 y.1 y.2
    have hTeq : T = Audit.A4765s33.semiOrdinalSum aF bF Ti f0 fi Ttop := by
      funext x y
      have hr := hrules x y
      by_cases htop : Audit.A4765.inside (bF (Fin.last m)) ⊤ x y
      · rw [hr.1 htop, semiOrdinalSum_top Ti f0 fi Ttop htop]
      · by_cases hT : ∃ i : Fin (m + 1), Audit.A4765.inside (aF i) (bF i) x y
        · obtain ⟨i, hi⟩ := hT
          rw [hr.2.1 i.1 (Nat.le_of_lt_succ i.2) hi, semiOrdinalSum_T hs Ti f0 fi Ttop hi]
        · by_cases hf : ∃ i : Fin m, Audit.A4765.inside (bF i.castSucc) (aF i.succ) x y
          · obtain ⟨i, hi⟩ := hf
            have h1 := hr.2.2.1 (i.1 + 1) (Nat.succ_le_of_lt i.2) (by rwa [hlo_succ i.1])
            rw [hlo_succ i.1] at h1
            change T x y = Audit.A4765.localInd (bF i.castSucc) (aF i.succ) (P.f (i.1 + 1)) x y at h1
            rw [h1, localInd_eq (hwk i) ⟨hi.1.1.le, hi.1.2⟩ ⟨hi.2.1.le, hi.2.2⟩]
            rw [semiOrdinalSum_fi hs Ti f0 fi Ttop hi]
          · by_cases h0 : Audit.A4765.inside ⊥ (aF 0) x y
            · have h1 := hr.2.2.1 0 (Nat.zero_le m) (by rwa [hlo0])
              rw [hlo0] at h1
              change T x y = Audit.A4765.localInd ⊥ (aF 0) (P.f 0) x y at h1
              rw [h1, localInd_eq hw0 ⟨h0.1.1.le, h0.1.2⟩ ⟨h0.2.1.le, h0.2.2⟩]
              rw [semiOrdinalSum_f0 hs Ti f0 fi Ttop h0]
            · push_neg at hT hf
              rw [semiOrdinalSum_else Ti f0 fi Ttop htop hT hf h0]
              apply hr.2.2.2 htop
              · intro i hi
                exact hT ⟨i, Nat.lt_succ_of_le hi⟩
              · intro i hi
                cases i with
                | zero =>
                  rw [hlo0]
                  exact h0
                | succ k =>
                  rw [hlo_succ k]
                  exact hf ⟨k, Nat.lt_of_succ_le hi⟩
    rw [hTeq, leftT_iff]
    have hres := h X m aF bF hs Ti f0 fi Ttop hTi_ann hf0 hfi hTtop_ann htop_eq
    rw [hres]
    constructor
    · rintro ⟨hsub, hlast⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · exact (onLeftSub_iff_icc (P.R i) (Ti (Fin.castSucc ⟨i, hi⟩))
          (hready.1 i (Nat.le_of_lt hi)).1 (fun _ _ => rfl)).mpr (hsub ⟨i, hi⟩)
      · exact (onLeftT_iff_icc (hs.1 (Fin.last m)).le (P.R m) (Ti (Fin.last m))
          (hready.1 m le_rfl).1 (fun _ _ => rfl)).mpr hlast
    · rintro ⟨hsub, hlast⟩
      refine ⟨fun i => ?_, ?_⟩
      · exact (onLeftSub_iff_icc (P.R i.1) (Ti i.castSucc)
          (hready.1 i.1 (Nat.le_of_lt i.2)).1 (fun _ _ => rfl)).mp (hsub i.1 i.2)
      · exact (onLeftT_iff_icc (hs.1 (Fin.last m)).le (P.R m) (Ti (Fin.last m))
          (hready.1 m le_rfl).1 (fun _ _ => rfl)).mp hlast

end Sub.S6812
