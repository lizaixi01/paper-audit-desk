import Audit.A4765
import Audit.A4765s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6814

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
    Audit.A4765.weakOn a b f ↔ Audit.A4765s34.IsWeakFMapIcc fi := by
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

private lemma fullOn_iff_icc {X : Type} [CompleteLattice X] {a b : X} (hab : a ≤ b)
    (f : X → X) (fi : Set.Icc a b → Set.Icc a b)
    (hfeq : ∀ x : Set.Icc a b, (fi x).1 = f x.1) :
    Audit.A4765.fullOn a b f ↔ Audit.A4765s34.IsFMapIcc hab fi := by
  simp only [Audit.A4765.fullOn, Audit.A4765s34.IsFMapIcc, weakOn_iff_icc f fi hfeq,
    hfeq ⟨b, hab, le_rfl⟩]

private lemma onLeftSub_iff_icc {X : Type} [CompleteLattice X] {a b : X}
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onLeftSub (Set.Icc a b) R ↔
      (Audit.A4765s34.IsTSubnormIcc T ∧ Audit.A4765s34.IsLeftContinuousIcc T) := by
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

private lemma onStrong_iff_icc {X : Type} [CompleteLattice X] {a b : X} (hab : a ≤ b)
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onStrong a b R ↔
      (Audit.A4765s34.IsStrongTSubnormIcc hab T ∧ Audit.A4765s34.IsLeftContinuousIcc T) := by
  simp only [Audit.A4765.onStrong, Audit.A4765s34.IsStrongTSubnormIcc,
    onLeftSub_iff_icc R T hclosed heq, heq ⟨b, hab, le_rfl⟩ ⟨b, hab, le_rfl⟩]
  tauto

private lemma leftT_iff {X : Type} [CompleteLattice X] (T : X → X → X) :
    Audit.A4765.leftT T ↔ (Audit.A4765s34.IsTNorm T ∧ Audit.A4765s34.IsLeftContinuous T) := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, hlc⟩
    exact ⟨⟨h1, fun x y z hyz => h2 x hyz, h3, h4⟩, hlc⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, hlc⟩
    exact ⟨⟨h1, fun x _ _ hyz => h2 x _ _ hyz, h3, h4⟩, hlc⟩

private lemma sls_b_le_b {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s34.IsSemiLinearSum a b) {i j : Fin (m + 1)} (hij : i ≤ j) :
    b i ≤ b j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hs.2.1 i j hlt).trans (hs.1 j).le

private lemma sls_a_le_a {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s34.IsSemiLinearSum a b) {i j : Fin (m + 1)} (hij : i ≤ j) :
    a i ≤ a j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (hs.1 i).le.trans (hs.2.1 i j hlt)

private lemma sls_T_unique {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s34.IsSemiLinearSum a b) {i j : Fin (m + 1)} {x : X}
    (hi : a i < x ∧ x ≤ b i) (hj : a j < x ∧ x ≤ b j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hj.1.not_ge (hi.2.trans (hs.2.1 i j hlt))
  · exact hi.1.not_ge (hj.2.trans (hs.2.1 j i hlt))

private lemma sls_f_unique {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s34.IsSemiLinearSum a b) {i j : Fin m} {x : X}
    (hi : b i.castSucc < x ∧ x ≤ a i.succ) (hj : b j.castSucc < x ∧ x ≤ a j.succ) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : i.succ ≤ j.castSucc := Nat.succ_le_of_lt hlt
    exact hj.1.not_ge (hi.2.trans ((hs.1 i.succ).le.trans (sls_b_le_b hs hle)))
  · have hle : j.succ ≤ i.castSucc := Nat.succ_le_of_lt hlt
    exact hi.1.not_ge (hj.2.trans ((hs.1 j.succ).le.trans (sls_b_le_b hs hle)))

private lemma sls_T_disj_f {X : Type} [CompleteLattice X] {m : ℕ} {a b : Fin (m + 1) → X}
    (hs : Audit.A4765s34.IsSemiLinearSum a b) {j : Fin (m + 1)} {i : Fin m} {x : X}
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
    Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (Ttop ⟨x, h.1.1.le, h.1.2⟩ ⟨y, h.2.1.le, h.2.2⟩).1 := by
  have hlt : b (Fin.last m) < ⊤ := h.1.1.trans_le h.1.2
  unfold Audit.A4765s34.semiOrdinalSum
  rw [dif_pos ⟨hlt, h.1, h.2⟩]

private lemma semiOrdinalSum_T {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X} (hs : Audit.A4765s34.IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {i : Fin (m + 1)} {x y : X} (h : Audit.A4765.inside (a i) (b i) x y) :
    Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (Ti i ⟨x, h.1.1.le, h.1.2⟩ ⟨y, h.2.1.le, h.2.2⟩).1 := by
  have hnot_top : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => ht.2.1.1.not_ge (h.1.2.trans (sls_b_le_b hs (Fin.le_last i)))
  have hT : ∃ j : Fin (m + 1), (a j < x ∧ x ≤ b j) ∧ (a j < y ∧ y ≤ b j) := ⟨i, h.1, h.2⟩
  unfold Audit.A4765s34.semiOrdinalSum
  rw [dif_neg hnot_top, dif_pos hT]
  exact Ti_congr Ti (sls_T_unique hs (Classical.choose_spec hT).1 h.1) _ _ _ _

private lemma semiOrdinalSum_fi {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X} (hs : Audit.A4765s34.IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {i : Fin m} {x y : X} (h : Audit.A4765.inside (b i.castSucc) (a i.succ) x y) :
    let fx := fi i ⟨x, h.1.1.le, h.1.2⟩
    let fy := fi i ⟨y, h.2.1.le, h.2.2⟩
    Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (fi i ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1 := by
  have hnot_top : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => ht.2.1.1.not_ge (h.1.2.trans ((hs.1 i.succ).le.trans (sls_b_le_b hs (Fin.le_last i.succ))))
  have hnot_T : ¬ ∃ j : Fin (m + 1), (a j < x ∧ x ≤ b j) ∧ (a j < y ∧ y ≤ b j) := by
    rintro ⟨j, hjx, _⟩
    exact sls_T_disj_f hs hjx h.1
  have hf : ∃ j : Fin m, (b j.castSucc < x ∧ x ≤ a j.succ) ∧ (b j.castSucc < y ∧ y ≤ a j.succ) :=
    ⟨i, h.1, h.2⟩
  unfold Audit.A4765s34.semiOrdinalSum
  rw [dif_neg hnot_top, dif_neg hnot_T, dif_pos hf]
  exact fi_congr fi (sls_f_unique hs (Classical.choose_spec hf).1 h.1) _ _ _ _

private lemma semiOrdinalSum_f0 {X : Type} [CompleteLattice X] {m : ℕ}
    {a b : Fin (m + 1) → X} (hs : Audit.A4765s34.IsSemiLinearSum a b)
    (Ti : ∀ i : Fin (m + 1), Set.Icc (a i) (b i) → Set.Icc (a i) (b i) → Set.Icc (a i) (b i))
    (f0 : Set.Icc (⊥ : X) (a 0) → Set.Icc (⊥ : X) (a 0))
    (fi : ∀ i : Fin m, Set.Icc (b i.castSucc) (a i.succ) → Set.Icc (b i.castSucc) (a i.succ))
    (Ttop : Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤ → Set.Icc (b (Fin.last m)) ⊤)
    {x y : X} (h : Audit.A4765.inside ⊥ (a 0) x y) :
    let fx := f0 ⟨x, h.1.1.le, h.1.2⟩
    let fy := f0 ⟨y, h.2.1.le, h.2.2⟩
    Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y =
      (f0 ⟨fx.1 ⊓ fy.1, ⟨le_inf fx.2.1 fy.2.1, inf_le_left.trans fx.2.2⟩⟩).1 := by
  have hnot_top : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => ht.2.1.1.not_ge (h.1.2.trans ((hs.1 0).le.trans (sls_b_le_b hs (Fin.le_last 0))))
  have hnot_T : ¬ ∃ j : Fin (m + 1), (a j < x ∧ x ≤ b j) ∧ (a j < y ∧ y ≤ b j) := by
    rintro ⟨j, hjx, _⟩
    exact hjx.1.not_ge (h.1.2.trans (sls_a_le_a hs (Fin.zero_le j)))
  have hnot_f : ¬ ∃ j : Fin m, (b j.castSucc < x ∧ x ≤ a j.succ) ∧ (b j.castSucc < y ∧ y ≤ a j.succ) := by
    rintro ⟨j, hjx, _⟩
    exact hjx.1.not_ge (h.1.2.trans ((hs.1 0).le.trans (sls_b_le_b hs (Fin.zero_le j.castSucc))))
  unfold Audit.A4765s34.semiOrdinalSum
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
    Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y = x ⊓ y := by
  have h1 : ¬ (b (Fin.last m) < ⊤ ∧ (b (Fin.last m) < x ∧ x ≤ ⊤) ∧ (b (Fin.last m) < y ∧ y ≤ ⊤)) :=
    fun ht => htop ⟨ht.2.1, ht.2.2⟩
  have h2 : ¬ ∃ i : Fin (m + 1), (a i < x ∧ x ≤ b i) ∧ (a i < y ∧ y ≤ b i) := by
    rintro ⟨i, hi⟩
    exact hT i hi
  have h3 : ¬ ∃ i : Fin m, (b i.castSucc < x ∧ x ≤ a i.succ) ∧ (b i.castSucc < y ∧ y ≤ a i.succ) := by
    rintro ⟨i, hi⟩
    exact hf i hi
  have h4 : ¬ ((⊥ < x ∧ x ≤ a 0) ∧ (⊥ < y ∧ y ≤ a 0)) := h0
  unfold Audit.A4765s34.semiOrdinalSum
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]

theorem solution : Audit.A4765.claim_34 ↔ Audit.A4765s34.claim_1 := by
  constructor
  · intro h L _ m a b hs Ti f0 fi Ttop hTi_ann hf0 hfi hTtop_ann htn hlc i
    let P : Audit.A4765.Bands L := {
      n := m
      a := fun j => if hj : j < m + 1 then a ⟨j, hj⟩ else ⊤
      b := fun j => if hj : j < m + 1 then b ⟨j, hj⟩ else ⊤
      R := fun j x y =>
        if hj : j < m + 1 then
          if hx : x ∈ Set.Icc (a ⟨j, hj⟩) (b ⟨j, hj⟩) then
            if hy : y ∈ Set.Icc (a ⟨j, hj⟩) (b ⟨j, hj⟩) then
              (Ti ⟨j, hj⟩ ⟨x, hx⟩ ⟨y, hy⟩).1
            else a ⟨j, hj⟩
          else a ⟨j, hj⟩
        else ⊥
      f := fun j x => match j with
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
    have hPa : ∀ (j : ℕ) (hj : j < m + 1), P.a j = a ⟨j, hj⟩ := fun j hj => dif_pos hj
    have hPb : ∀ (j : ℕ) (hj : j < m + 1), P.b j = b ⟨j, hj⟩ := fun j hj => dif_pos hj
    have hPblast : P.b P.n = b (Fin.last m) := hPb m (Nat.lt_succ_self m)
    have hPsemi : P.semi false := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj' : j < m + 1 := Nat.lt_succ_of_le hj
        rw [hPa j hj', hPb j hj']
        exact ⟨b ⟨j, hj'⟩, hs.1 ⟨j, hj'⟩, le_rfl⟩
      · intro j1 hj1 j2 hj2 hlt
        have hj1' : j1 < m + 1 := Nat.lt_succ_of_le hj1
        have hj2' : j2 < m + 1 := Nat.lt_succ_of_le hj2
        rw [hPb j1 hj1', hPa j2 hj2']
        exact hs.2.1 ⟨j1, hj1'⟩ ⟨j2, hj2'⟩ hlt
      · intro j1 hj1 j2 hj2 hne
        have hj1' : j1 < m + 1 := Nat.lt_succ_of_le hj1
        have hj2' : j2 < m + 1 := Nat.lt_succ_of_le hj2
        rw [hPa j1 hj1', hPb j1 hj1', hPa j2 hj2', hPb j2 hj2']
        exact hs.2.2.1 ⟨j1, hj1'⟩ ⟨j2, hj2'⟩ (fun heq => hne (congrArg Fin.val heq))
      · intro j hj
        have hj' : j < m + 1 := Nat.lt_succ_of_le hj
        rw [hPa j hj', hPb j hj']
        exact ⟨fun x => (hs.2.2.2 x ⟨j, hj'⟩).1.symm, fun x => (hs.2.2.2 x ⟨j, hj'⟩).2.symm⟩
    have hP_R_eq : ∀ (j : ℕ) (hj : j < m + 1) (x y : Set.Icc (a ⟨j, hj⟩) (b ⟨j, hj⟩)),
        (Ti ⟨j, hj⟩ x y).1 = P.R j x.1 y.1 := by
      intro j hj x y
      simp only [P, hj, x.2, y.2, ↓reduceDIte]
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
      · intro j hj
        have hj' : j < m + 1 := Nat.lt_succ_of_le hj
        rw [hPa j hj', hPb j hj']
        refine ⟨?_, ?_⟩
        · intro x hx y hy
          rw [← hP_R_eq j hj' ⟨x, hx⟩ ⟨y, hy⟩]
          exact (Ti ⟨j, hj'⟩ ⟨x, hx⟩ ⟨y, hy⟩).2
        · intro y hy
          rw [← hP_R_eq j hj' ⟨a ⟨j, hj'⟩, le_rfl, (hs.1 ⟨j, hj'⟩).le⟩ ⟨y, hy⟩]
          exact hTi_ann ⟨j, hj'⟩ ⟨y, hy⟩
      · intro j hj
        cases j with
        | zero =>
          have hlo : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
          rw [hlo, hPa 0 (Nat.zero_lt_succ m)]
          exact (weakOn_iff_icc (P.f 0) f0 hP_f0_eq).mpr hf0
        | succ k =>
          have hk : k < m := Nat.lt_of_succ_le hj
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
    have hPrules : P.rules (Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop) := by
      intro x y
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro htop
        rw [hPblast] at htop
        rw [semiOrdinalSum_top Ti f0 fi Ttop htop, hP_U_eq]
      · intro j hj hin
        have hj' : j < m + 1 := Nat.lt_succ_of_le hj
        rw [hPa j hj', hPb j hj'] at hin
        rw [semiOrdinalSum_T hs Ti f0 fi Ttop hin, hP_R_eq j hj']
      · intro j hj hin
        cases j with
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
          have hk : k < m := Nat.lt_of_succ_le hj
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
        · intro j hin
          have h1 := hnT j.1 (Nat.le_of_lt_succ j.2)
          rw [hPa j.1 j.2, hPb j.1 j.2] at h1
          exact h1 hin
        · intro j hin
          have h1 := hnf (j.1 + 1) (Nat.succ_le_of_lt j.2)
          have hlo : P.lo (j.1 + 1) = b j.castSucc := by
            simp only [Audit.A4765.Bands.lo, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel]
            exact hPb j.1 (Nat.lt_trans j.2 (Nat.lt_succ_self m))
          have ha' : P.a (j.1 + 1) = a j.succ := hPa (j.1 + 1) (Nat.succ_lt_succ j.2)
          rw [hlo, ha'] at h1
          exact h1 hin
        · have h1 := hnf 0 (Nat.zero_le m)
          have hlo : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
          rw [hlo, hPa 0 (Nat.zero_lt_succ m)] at h1
          exact h1
    have hres := h L P hPsemi hPready (Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop) hPrules
      ((leftT_iff _).mpr ⟨htn, hlc⟩) (i.1 + 1) (Nat.succ_le_of_lt i.2) (Nat.succ_pos i.1)
    have hicast : i.1 < m + 1 := Nat.lt_trans i.2 (Nat.lt_succ_self m)
    have hisucc : i.1 + 1 < m + 1 := Nat.succ_lt_succ i.2
    have hsub_add : (i.1 + 1) - 1 = i.1 := Nat.add_sub_cancel i.1 1
    simp only [hsub_add, Audit.A4765.Bands.agrees, hPa (i.1 + 1) hisucc, hPb (i.1 + 1) hisucc,
      hPa i.1 hicast, hPb i.1 hicast] at hres
    have hagrees_iff :
        (∀ x y : Set.Icc (a i.succ) (b i.succ),
          Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x.1 y.1 = (Ti i.succ x y).1) ↔
        (∀ x ∈ Set.Icc (a i.succ) (b i.succ), ∀ y ∈ Set.Icc (a i.succ) (b i.succ),
          Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y = P.R (i.1 + 1) x y) := by
      constructor
      · intro h1 x hx y hy
        exact (h1 ⟨x, hx⟩ ⟨y, hy⟩).trans (hP_R_eq (i.1 + 1) hisucc ⟨x, hx⟩ ⟨y, hy⟩)
      · intro h1 x y
        exact (h1 x.1 x.2 y.1 y.2).trans (hP_R_eq (i.1 + 1) hisucc x y).symm
    have hcl_cast : Audit.A4765.closedOp (Set.Icc (a i.castSucc) (b i.castSucc)) (P.R i.1) := by
      have := (hPready.1 i.1 (Nat.le_of_lt i.2)).1
      rwa [hPa i.1 hicast, hPb i.1 hicast] at this
    change (∀ x ∈ Set.Icc (a i.succ) (b i.succ), ∀ y ∈ Set.Icc (a i.succ) (b i.succ),
        Audit.A4765s34.semiOrdinalSum a b Ti f0 fi Ttop x y = P.R (i.1 + 1) x y) ↔
      ((b i.castSucc < a i.succ → Audit.A4765.fullOn (b i.castSucc) (a i.succ) (P.f (i.1 + 1))) ∧
       (b i.castSucc = a i.succ → Audit.A4765.onStrong (a i.castSucc) (b i.castSucc) (P.R i.1))) at hres
    rw [hagrees_iff, hres]
    rw [fullOn_iff_icc (hs.2.1 i.castSucc i.succ (Nat.lt_succ_self i.1))
      (P.f (i.1 + 1)) (fi i) (hP_fi_eq i.1 i.2)]
    rw [onStrong_iff_icc (hs.1 i.castSucc).le (P.R i.1) (Ti i.castSucc) hcl_cast
      (hP_R_eq i.1 hicast)]
  · intro h X _ P hsemi hready T hrules hLT i hi hi0
    let m : ℕ := P.n
    let aF : Fin (m + 1) → X := fun j => P.a j.1
    let bF : Fin (m + 1) → X := fun j => P.b j.1
    have hs : Audit.A4765s34.IsSemiLinearSum aF bF := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        obtain ⟨x, hx1, hx2⟩ := hsemi.1 j.1 (Nat.le_of_lt_succ j.2)
        exact hx1.trans_le hx2
      · intro j1 j2 hlt
        exact hsemi.2.1 j1.1 (Nat.le_of_lt_succ j1.2) j2.1 (Nat.le_of_lt_succ j2.2) hlt
      · intro j1 j2 hne
        exact hsemi.2.2.1 j1.1 (Nat.le_of_lt_succ j1.2) j2.1 (Nat.le_of_lt_succ j2.2)
          (fun heq => hne (Fin.ext heq))
      · intro x j
        exact ⟨((hsemi.2.2.2 j.1 (Nat.le_of_lt_succ j.2)).1 x).symm,
          ((hsemi.2.2.2 j.1 (Nat.le_of_lt_succ j.2)).2 x).symm⟩
    let Ti : ∀ j : Fin (m + 1), Set.Icc (aF j) (bF j) → Set.Icc (aF j) (bF j) →
        Set.Icc (aF j) (bF j) :=
      fun j x y => ⟨P.R j.1 x.1 y.1,
        (hready.1 j.1 (Nat.le_of_lt_succ j.2)).1 x.1 x.2 y.1 y.2⟩
    have hlo0 : P.lo 0 = ⊥ := by simp [Audit.A4765.Bands.lo]
    have hlo_succ : ∀ k : ℕ, P.lo (k + 1) = P.b k := by
      intro k
      simp [Audit.A4765.Bands.lo]
    have hw0 : Audit.A4765.weakOn (⊥ : X) (aF 0) (P.f 0) := by
      have := hready.2.1 0 (Nat.zero_le m)
      rwa [hlo0] at this
    let f0 : Set.Icc (⊥ : X) (aF 0) → Set.Icc (⊥ : X) (aF 0) :=
      fun x => ⟨P.f 0 x.1, (hw0.1 x.1 x.2).1⟩
    have hwk : ∀ j : Fin m, Audit.A4765.weakOn (bF j.castSucc) (aF j.succ) (P.f (j.1 + 1)) := by
      intro j
      have := hready.2.1 (j.1 + 1) (Nat.succ_le_of_lt j.2)
      rwa [hlo_succ j.1] at this
    let fi : ∀ j : Fin m, Set.Icc (bF j.castSucc) (aF j.succ) →
        Set.Icc (bF j.castSucc) (aF j.succ) :=
      fun j x => ⟨P.f (j.1 + 1) x.1, ((hwk j).1 x.1 x.2).1⟩
    let Ttop : Set.Icc (bF (Fin.last m)) ⊤ → Set.Icc (bF (Fin.last m)) ⊤ →
        Set.Icc (bF (Fin.last m)) ⊤ :=
      fun x y => ⟨P.U x.1 y.1, hready.2.2.1 x.1 x.2 y.1 y.2⟩
    have hTi_ann : ∀ j : Fin (m + 1), Audit.A4765s34.IsAnnihilatingIcc (hs.1 j).le (Ti j) :=
      fun j y => (hready.1 j.1 (Nat.le_of_lt_succ j.2)).2 y.1 y.2
    have hf0 : Audit.A4765s34.IsWeakFMapIcc f0 :=
      (weakOn_iff_icc (P.f 0) f0 (fun _ => rfl)).mp hw0
    have hfi : ∀ j : Fin m, Audit.A4765s34.IsWeakFMapIcc (fi j) :=
      fun j => (weakOn_iff_icc (P.f (j.1 + 1)) (fi j) (fun _ => rfl)).mp (hwk j)
    have hTtop_ann : Audit.A4765s34.IsAnnihilatingIcc (le_top : bF (Fin.last m) ≤ ⊤) Ttop :=
      fun y => hready.2.2.2 y.1 y.2
    have hTeq : T = Audit.A4765s34.semiOrdinalSum aF bF Ti f0 fi Ttop := by
      funext x y
      have hr := hrules x y
      by_cases htop : Audit.A4765.inside (bF (Fin.last m)) ⊤ x y
      · rw [hr.1 htop, semiOrdinalSum_top Ti f0 fi Ttop htop]
      · by_cases hT : ∃ j : Fin (m + 1), Audit.A4765.inside (aF j) (bF j) x y
        · obtain ⟨j, hj⟩ := hT
          rw [hr.2.1 j.1 (Nat.le_of_lt_succ j.2) hj, semiOrdinalSum_T hs Ti f0 fi Ttop hj]
        · by_cases hf : ∃ j : Fin m, Audit.A4765.inside (bF j.castSucc) (aF j.succ) x y
          · obtain ⟨j, hj⟩ := hf
            have h1 := hr.2.2.1 (j.1 + 1) (Nat.succ_le_of_lt j.2) (by rwa [hlo_succ j.1])
            rw [hlo_succ j.1] at h1
            change T x y = Audit.A4765.localInd (bF j.castSucc) (aF j.succ) (P.f (j.1 + 1)) x y at h1
            rw [h1, localInd_eq (hwk j) ⟨hj.1.1.le, hj.1.2⟩ ⟨hj.2.1.le, hj.2.2⟩]
            rw [semiOrdinalSum_fi hs Ti f0 fi Ttop hj]
          · by_cases h0 : Audit.A4765.inside ⊥ (aF 0) x y
            · have h1 := hr.2.2.1 0 (Nat.zero_le m) (by rwa [hlo0])
              rw [hlo0] at h1
              change T x y = Audit.A4765.localInd ⊥ (aF 0) (P.f 0) x y at h1
              rw [h1, localInd_eq hw0 ⟨h0.1.1.le, h0.1.2⟩ ⟨h0.2.1.le, h0.2.2⟩]
              rw [semiOrdinalSum_f0 hs Ti f0 fi Ttop h0]
            · push_neg at hT hf
              rw [semiOrdinalSum_else Ti f0 fi Ttop htop hT hf h0]
              apply hr.2.2.2 htop
              · intro j hj
                exact hT ⟨j, Nat.lt_succ_of_le hj⟩
              · intro j hj
                cases j with
                | zero =>
                  rw [hlo0]
                  exact h0
                | succ k =>
                  rw [hlo_succ k]
                  exact hf ⟨k, Nat.lt_of_succ_le hj⟩
    rw [hTeq] at hLT ⊢
    obtain ⟨htn, hlc⟩ := (leftT_iff _).mp hLT
    cases i with
    | zero => exact absurd hi0 (Nat.lt_irrefl 0)
    | succ k =>
      have hk : k < m := Nat.lt_of_succ_le hi
      let kf : Fin m := ⟨k, hk⟩
      have hres := h X m aF bF hs Ti f0 fi Ttop hTi_ann hf0 hfi hTtop_ann htn hlc kf
      have hsub_add : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
      simp only [hsub_add, Audit.A4765.Bands.agrees]
      have hagrees_iff :
          (∀ x ∈ Set.Icc (P.a (k + 1)) (P.b (k + 1)), ∀ y ∈ Set.Icc (P.a (k + 1)) (P.b (k + 1)),
            Audit.A4765s34.semiOrdinalSum aF bF Ti f0 fi Ttop x y = P.R (k + 1) x y) ↔
          (∀ x y : Set.Icc (aF kf.succ) (bF kf.succ),
            Audit.A4765s34.semiOrdinalSum aF bF Ti f0 fi Ttop x.1 y.1 = (Ti kf.succ x y).1) := by
        constructor
        · intro h1 x y
          exact h1 x.1 x.2 y.1 y.2
        · intro h1 x hx y hy
          exact h1 ⟨x, hx⟩ ⟨y, hy⟩
      rw [hagrees_iff, hres]
      change ((bF kf.castSucc < aF kf.succ →
          Audit.A4765s34.IsFMapIcc (hs.2.1 kf.castSucc kf.succ (Nat.lt_succ_self k)) (fi kf)) ∧
        (bF kf.castSucc = aF kf.succ →
          Audit.A4765s34.IsStrongTSubnormIcc (hs.1 kf.castSucc).le (Ti kf.castSucc) ∧
          Audit.A4765s34.IsLeftContinuousIcc (Ti kf.castSucc))) ↔
        ((bF kf.castSucc < aF kf.succ → Audit.A4765.fullOn (bF kf.castSucc) (aF kf.succ) (P.f (k + 1))) ∧
         (bF kf.castSucc = aF kf.succ → Audit.A4765.onStrong (aF kf.castSucc) (bF kf.castSucc) (P.R k)))
      rw [fullOn_iff_icc (hs.2.1 kf.castSucc kf.succ (Nat.lt_succ_self k))
        (P.f (k + 1)) (fi kf) (fun _ => rfl)]
      rw [onStrong_iff_icc (hs.1 kf.castSucc).le (P.R k) (Ti kf.castSucc)
        (hready.1 k (Nat.le_of_lt hk)).1 (fun _ _ => rfl)]

end Sub.S6814
