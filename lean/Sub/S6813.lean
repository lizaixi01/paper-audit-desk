import Audit.A4765
import Audit.A4765s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6813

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

private lemma weakOn_iff_icc {X : Type} [CompleteLattice X] {a b : X}
    (f : X → X) (fi : Set.Icc a b → Set.Icc a b)
    (hfeq : ∀ x : Set.Icc a b, (fi x).1 = f x.1) :
    Audit.A4765.weakOn a b f ↔ Audit.A4765s29.IsWeakFMapIcc fi := by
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

private lemma onLeftT_iff_icc {X : Type} [CompleteLattice X] {a b : X} (hab : a ≤ b)
    (R : Audit.A4765.Bin X)
    (T : Set.Icc a b → Set.Icc a b → Set.Icc a b)
    (hclosed : Audit.A4765.closedOp (Set.Icc a b) R)
    (heq : ∀ x y : Set.Icc a b, (T x y).1 = R x.1 y.1) :
    Audit.A4765.onLeftT (Set.Icc a b) b R ↔
      (Audit.A4765s29.IsTNormIcc hab T ∧ Audit.A4765s29.IsLeftContinuousIcc T) := by
  constructor
  · rintro ⟨⟨⟨_, hmono, hcomm, hassoc, _⟩, _, htop⟩, hlc⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x
      apply Subtype.ext
      rw [heq]
      exact htop x.1 x.2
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
    refine ⟨⟨⟨hclosed, ?_, ?_, ?_, ?_⟩, ⟨hab, le_rfl⟩, ?_⟩, ?_⟩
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
    · intro x hx
      rw [← heq ⟨b, hab, le_rfl⟩ ⟨x, hx⟩, htop]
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

private lemma fin_interval_unique {X : Type} [CompleteLattice X] {m : ℕ}
    {c : Fin (m + 2) → X} (hsm : StrictMono c) {i j : Fin (m + 1)} {x : X}
    (hi : c i.castSucc < x ∧ x ≤ c i.succ) (hj : c j.castSucc < x ∧ x ≤ c j.succ) :
    i = j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i.succ ≤ j.castSucc := hij
    exact absurd (hi.2.trans (hsm.monotone hle)) hj.1.not_ge
  · rfl
  · have hle : j.succ ≤ i.castSucc := hji
    exact absurd (hj.2.trans (hsm.monotone hle)) hi.1.not_ge

theorem solution : Audit.A4765.claim_29 ↔ Audit.A4765s29.claim_1 := by
  constructor
  · intro h L _ m c hc Tlast fi hAnn hWeak
    let cN : ℕ → L := fun j => if hj : j < m + 2 then c ⟨j, hj⟩ else ⊤
    have hcN_val : ∀ (j : ℕ) (hj : j < m + 2), cN j = c ⟨j, hj⟩ := fun j hj => dif_pos hj
    have hch : Audit.A4765.chainCuts (m + 1) cN := by
      refine ⟨Nat.succ_pos m, ?_, ?_, ?_⟩
      · exact (hcN_val 0 (Nat.zero_lt_succ _)).trans hc.2.1
      · exact (hcN_val (m + 1) (Nat.lt_succ_self _)).trans hc.2.2.1
      · intro a b hab hb
        have ha : a < m + 2 := by omega
        have hb' : b < m + 2 := by omega
        simp only [cN, ha, hb', ↓reduceDIte]
        exact hc.1 (show (⟨a, ha⟩ : Fin (m + 2)) < ⟨b, hb'⟩ from hab)
    have hlin : Audit.A4765.linearParts (m + 1) cN := by
      apply Audit.A4765.cut_linear hch
      intro j hj z
      have hj' : j < m + 2 := by omega
      simp only [cN, hj', ↓reduceDIte]
      exact (hc.2.2.2 z ⟨j, hj'⟩).symm
    let U : Audit.A4765.Bin L := fun x y =>
      if hx : x ∈ Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ) then
        if hy : y ∈ Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ) then
          (Tlast ⟨x, hx⟩ ⟨y, hy⟩).1
        else ⊥
      else ⊥
    have hU_eq : ∀ x y : Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ),
        (Tlast x y).1 = U x.1 y.1 := fun x y => by
      simp only [U, x.2, y.2, ↓reduceDIte]
    have hU_ann : Audit.A4765.onAnn (cN ((m + 1) - 1)) (cN (m + 1)) U := by
      simp only [Nat.add_sub_cancel]
      rw [hcN_val m (by omega), hcN_val (m + 1) (by omega)]
      refine ⟨?_, ?_⟩
      · intro x hx y hy
        rw [← hU_eq ⟨x, hx⟩ ⟨y, hy⟩]
        exact (Tlast ⟨x, hx⟩ ⟨y, hy⟩).2
      · intro y hy
        have hle : c (Fin.last m).castSucc ≤ c (Fin.last m).succ :=
          (hc.1 (show (Fin.last m).castSucc < (Fin.last m).succ from Nat.lt_succ_self m)).le
        change U (c (Fin.last m).castSucc) y = c (Fin.last m).castSucc
        rw [← hU_eq ⟨c (Fin.last m).castSucc, le_rfl, hle⟩ ⟨y, hy⟩]
        exact hAnn ⟨y, hy⟩
    let fN : ℕ → L → L := fun i x =>
      if hi : i < m then
        if hx : x ∈ Set.Icc (c ⟨i, by omega⟩) (c ⟨i + 1, by omega⟩) then
          (fi ⟨i, hi⟩ ⟨x, hx⟩).1
        else ⊥
      else ⊥
    have hfN_eq : ∀ (i : Fin m) (x : Set.Icc (c i.castSucc.castSucc) (c i.castSucc.succ)),
        (fi i x).1 = fN i.1 x.1 := fun i x => by
      simp only [fN, i.2, ↓reduceDIte]
      have hx : x.1 ∈ Set.Icc (c ⟨i.1, by omega⟩) (c ⟨i.1 + 1, by omega⟩) := x.2
      simp only [hx, ↓reduceDIte]
    have hfN_weak : ∀ i, i + 1 < m + 1 → Audit.A4765.weakOn (cN i) (cN (i + 1)) (fN i) := by
      intro i hi
      let ii : Fin m := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      rw [hcN_val i (by omega), hcN_val (i + 1) (by omega)]
      exact (weakOn_iff_icc (fN i) (fi ii) (hfN_eq ii)).mpr (hWeak ii)
    have hfol : Audit.A4765.follows (m + 1) cN (Audit.A4765.fromMaps (m + 1) cN fN U)
        (Audit.A4765s29.corOp c Tlast fi) := by
      intro x y
      constructor
      · intro i hi hins
        unfold Audit.A4765.fromMaps
        by_cases hlast : i + 1 = m + 1
        · have him : i = m := by omega
          subst i
          rw [if_pos rfl]
          rw [hcN_val m (by omega), hcN_val (m + 1) (by omega)] at hins
          have hins' : (c (Fin.last m).castSucc < x ∧ x ≤ c (Fin.last m).succ) ∧
              (c (Fin.last m).castSucc < y ∧ y ≤ c (Fin.last m).succ) := hins
          unfold Audit.A4765s29.corOp
          rw [dif_pos hins']
          exact hU_eq ⟨x, hins'.1.1.le, hins'.1.2⟩ ⟨y, hins'.2.1.le, hins'.2.2⟩
        · rw [if_neg hlast]
          have him : i < m := by omega
          let ii : Fin m := ⟨i, him⟩
          rw [hcN_val i (by omega), hcN_val (i + 1) (by omega)] at hins
          have hins' : (c ii.castSucc.castSucc < x ∧ x ≤ c ii.castSucc.succ) ∧
              (c ii.castSucc.castSucc < y ∧ y ≤ c ii.castSucc.succ) := hins
          have hntop : ¬ ((c (Fin.last m).castSucc < x ∧ x ≤ c (Fin.last m).succ) ∧
              (c (Fin.last m).castSucc < y ∧ y ≤ c (Fin.last m).succ)) := by
            intro htop
            have hEq := fin_interval_unique hc.1 (i := ii.castSucc) (j := Fin.last m) hins'.1 htop.1
            have : i = m := congrArg Fin.val hEq
            omega
          have hlow : ∃ j : Fin m,
              (c j.castSucc.castSucc < x ∧ x ≤ c j.castSucc.succ) ∧
              (c j.castSucc.castSucc < y ∧ y ≤ c j.castSucc.succ) := ⟨ii, hins'⟩
          unfold Audit.A4765s29.corOp
          rw [dif_neg hntop, dif_pos hlow]
          have hch_eq : Classical.choose hlow = ii := by
            have h1 := fin_interval_unique hc.1 (i := (Classical.choose hlow).castSucc)
              (j := ii.castSucc) (Classical.choose_spec hlow).1 hins'.1
            exact Fin.castSucc_inj.mp h1
          have hw := hfN_weak i (by omega)
          rw [hcN_val i (by omega), hcN_val (i + 1) (by omega)] at hw ⊢
          change Audit.A4765.weakOn (c ii.castSucc.castSucc) (c ii.castSucc.succ) (fN i) at hw
          have hmono : ∀ u ∈ Set.Icc (c ii.castSucc.castSucc) (c ii.castSucc.succ),
              ∀ v ∈ Set.Icc (c ii.castSucc.castSucc) (c ii.castSucc.succ),
              u ≤ v → fN i u ≤ fN i v :=
            fun _ hu _ hv huv => mono_of_join_Icc hw.2.1 hu hv huv
          have hx : x ∈ Set.Icc (c ii.castSucc.castSucc) (c ii.castSucc.succ) := ⟨hins'.1.1.le, hins'.1.2⟩
          have hy : y ∈ Set.Icc (c ii.castSucc.castSucc) (c ii.castSucc.succ) := ⟨hins'.2.1.le, hins'.2.2⟩
          have hlm : Audit.A4765.localInd (c ii.castSucc.castSucc) (c ii.castSucc.succ) (fN i) x y =
              fN i (fN i x ⊓ fN i y) :=
            localMeet_eq_f_inf hw.1 hmono ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          change _ = Audit.A4765.localInd (c ii.castSucc.castSucc) (c ii.castSucc.succ) (fN i) x y
          rw [hlm]
          have hsub : ∀ (j : Fin m)
              (hx' : x ∈ Set.Icc (c j.castSucc.castSucc) (c j.castSucc.succ))
              (hy' : y ∈ Set.Icc (c j.castSucc.castSucc) (c j.castSucc.succ)), j = ii →
              (fi j ⟨(fi j ⟨x, hx'⟩).1 ⊓ (fi j ⟨y, hy'⟩).1,
                ⟨le_inf (fi j ⟨x, hx'⟩).2.1 (fi j ⟨y, hy'⟩).2.1,
                 inf_le_left.trans (fi j ⟨x, hx'⟩).2.2⟩⟩).1 =
              (fi ii ⟨(fi ii ⟨x, hx⟩).1 ⊓ (fi ii ⟨y, hy⟩).1,
                ⟨le_inf (fi ii ⟨x, hx⟩).2.1 (fi ii ⟨y, hy⟩).2.1,
                 inf_le_left.trans (fi ii ⟨x, hx⟩).2.2⟩⟩).1 := by
            rintro _ _ _ rfl; rfl
          rw [hsub _ _ _ hch_eq, hfN_eq ii]
          simp only [hfN_eq ii]
          rfl
      · intro hno
        have hntop : ¬ ((c (Fin.last m).castSucc < x ∧ x ≤ c (Fin.last m).succ) ∧
            (c (Fin.last m).castSucc < y ∧ y ≤ c (Fin.last m).succ)) := by
          intro htop
          apply hno m (Nat.lt_succ_self m)
          rwa [hcN_val m (by omega), hcN_val (m + 1) (by omega)]
        have hnlow : ¬ ∃ j : Fin m,
            (c j.castSucc.castSucc < x ∧ x ≤ c j.castSucc.succ) ∧
            (c j.castSucc.castSucc < y ∧ y ≤ c j.castSucc.succ) := by
          rintro ⟨j, hj⟩
          apply hno j.1 (Nat.lt_succ_of_lt j.2)
          rwa [hcN_val j.1 (by omega), hcN_val (j.1 + 1) (by omega)]
        unfold Audit.A4765s29.corOp
        rw [dif_neg hntop, dif_neg hnlow]
    have hmain := h L (m + 1) cN hch hlin U hU_ann fN hfN_weak (Audit.A4765s29.corOp c Tlast fi) hfol
    have hLHS : Audit.A4765.leftT (Audit.A4765s29.corOp c Tlast fi) ↔
        (Audit.A4765s29.IsTNorm (Audit.A4765s29.corOp c Tlast fi) ∧
         Audit.A4765s29.IsLeftContinuous (Audit.A4765s29.corOp c Tlast fi)) := Iff.rfl
    rw [← hLHS, hmain]
    simp only [Nat.add_sub_cancel]
    have hcl : Audit.A4765.closedOp (Set.Icc (c (Fin.last m).castSucc) (c (Fin.last m).succ)) U := by
      have := hU_ann.1
      simp only [Nat.add_sub_cancel] at this
      rwa [hcN_val m (by omega), hcN_val (m + 1) (by omega)] at this
    rw [hcN_val m (by omega), hcN_val (m + 1) (by omega)]
    exact onLeftT_iff_icc _ U Tlast hcl hU_eq
  · intro h X _ n c hch hlin U hUAnn f hfWeak T hfol
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hch.1.ne'
    let cF : Fin (m + 2) → X := fun j => c j.1
    have hcF : Audit.A4765s29.IsLinearSumChain cF := by
      refine ⟨?_, hch.2.1, hch.2.2.1, ?_⟩
      · intro a b hab
        exact hch.2.2.2 a.1 b.1 hab (Nat.le_of_lt_succ b.2)
      · intro z j
        obtain ⟨k, hk, hkz1, hkz2⟩ := hlin.1 z
        rcases le_or_gt j.1 k with hjk | hkj
        · exact Or.inr ((Audit.A4765.cut_mono hch hjk hk.le).trans hkz1)
        · exact Or.inl (hkz2.trans (Audit.A4765.cut_mono hch hkj (Nat.le_of_lt_succ j.2)))
    change Audit.A4765.onAnn (c m) (c (m + 1)) U at hUAnn
    let Tlast : Set.Icc (cF (Fin.last m).castSucc) (cF (Fin.last m).succ) →
        Set.Icc (cF (Fin.last m).castSucc) (cF (Fin.last m).succ) →
        Set.Icc (cF (Fin.last m).castSucc) (cF (Fin.last m).succ) :=
      fun x y => ⟨U x.1 y.1, hUAnn.1 x.1 x.2 y.1 y.2⟩
    have hTlast_ann : Audit.A4765s29.IsAnnihilatingIcc
        (hcF.1 (show (Fin.last m).castSucc < (Fin.last m).succ from Nat.lt_succ_self m)).le Tlast :=
      fun y => hUAnn.2 y.1 y.2
    let fi : ∀ i : Fin m,
        Set.Icc (cF i.castSucc.castSucc) (cF i.castSucc.succ) →
        Set.Icc (cF i.castSucc.castSucc) (cF i.castSucc.succ) :=
      fun i x => ⟨f i.1 x.1, ((hfWeak i.1 (Nat.add_lt_add_right i.2 1)).1 x.1 x.2).1⟩
    have hfi_weak : ∀ i : Fin m, Audit.A4765s29.IsWeakFMapIcc (fi i) := fun i =>
      (weakOn_iff_icc (f i.1) (fi i) (fun _ => rfl)).mp (hfWeak i.1 (Nat.add_lt_add_right i.2 1))
    have hT_eq : T = Audit.A4765s29.corOp cF Tlast fi := by
      funext x y
      unfold Audit.A4765s29.corOp
      by_cases htop : (cF (Fin.last m).castSucc < x ∧ x ≤ cF (Fin.last m).succ) ∧
          (cF (Fin.last m).castSucc < y ∧ y ≤ cF (Fin.last m).succ)
      · rw [dif_pos htop]
        have h1 := (hfol x y).1 m (Nat.lt_succ_self m) htop
        rw [h1]
        simp [Audit.A4765.fromMaps, Tlast]
      · rw [dif_neg htop]
        by_cases hlow : ∃ i : Fin m,
            (cF i.castSucc.castSucc < x ∧ x ≤ cF i.castSucc.succ) ∧
            (cF i.castSucc.castSucc < y ∧ y ≤ cF i.castSucc.succ)
        · rw [dif_pos hlow]
          let i := Classical.choose hlow
          have hi := Classical.choose_spec hlow
          have h1 := (hfol x y).1 i.1 (Nat.lt_succ_of_lt i.2) hi
          rw [h1]
          have hne : i.1 + 1 ≠ m + 1 := by omega
          simp only [Audit.A4765.fromMaps, hne, ↓reduceIte]
          have hw := hfWeak i.1 (Nat.add_lt_add_right i.2 1)
          have hmono : ∀ u ∈ Set.Icc (c i.1) (c (i.1 + 1)),
              ∀ v ∈ Set.Icc (c i.1) (c (i.1 + 1)), u ≤ v → f i.1 u ≤ f i.1 v :=
            fun _ hu _ hv huv => mono_of_join_Icc hw.2.1 hu hv huv
          exact localMeet_eq_f_inf hw.1 hmono ⟨x, ⟨hi.1.1.le, hi.1.2⟩, rfl⟩ ⟨y, ⟨hi.2.1.le, hi.2.2⟩, rfl⟩
        · rw [dif_neg hlow]
          apply (hfol x y).2
          intro i hi hins
          by_cases him : i = m
          · subst him
            exact htop hins
          · exact hlow ⟨⟨i, by omega⟩, hins⟩
    rw [hT_eq]
    have hmain := h X m cF hcF Tlast fi hTlast_ann hfi_weak
    have hLHS : Audit.A4765.leftT (Audit.A4765s29.corOp cF Tlast fi) ↔
        (Audit.A4765s29.IsTNorm (Audit.A4765s29.corOp cF Tlast fi) ∧
         Audit.A4765s29.IsLeftContinuous (Audit.A4765s29.corOp cF Tlast fi)) := Iff.rfl
    rw [hLHS, hmain]
    exact (onLeftT_iff_icc _ U Tlast hUAnn.1 (fun _ _ => rfl)).symm

end Sub.S6813
