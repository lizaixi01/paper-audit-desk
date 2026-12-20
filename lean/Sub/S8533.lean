import Mathlib
import Audit.A3499

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8533

open Audit.A3499

theorem w50_lex_trichotomy {α : Type*} [LinearOrder α] (l₁ l₂ : List α) :
    List.Lex (· < ·) l₁ l₂ ∨ l₁ = l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b l₂ => exact Or.inl List.Lex.nil
  | cons a l₁ ih =>
    cases l₂ with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b l₂ =>
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (List.Lex.rel h)
      · subst h
        rcases ih l₂ with h | h | h
        · exact Or.inl (List.Lex.cons h)
        · exact Or.inr (Or.inl (by rw [h]))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel h))

theorem w50_lex_append_left_cancel {α : Type*} [LinearOrder α]
    (A x y : List α) (h : List.Lex (· < ·) (A ++ x) (A ++ y)) :
    List.Lex (· < ·) x y := by
  induction A with
  | nil => simpa using h
  | cons a A ih =>
    simp only [List.cons_append] at h
    cases h with
    | rel hlt => exact absurd hlt (lt_irrefl a)
    | cons h' => exact ih h'

theorem w50_suffix_drop_last {α : Type*} {s d : List α} {w : ℕ}
    (hs : List.IsSuffix s d) (hw : w ≤ s.length) :
    s.drop (s.length - w) = d.drop (d.length - w) := by
  obtain ⟨pre, hpre⟩ := hs
  rw [← hpre]
  simp only [List.length_append]
  have h1 : pre.length + s.length - w = pre.length + (s.length - w) := by omega
  rw [h1, List.drop_append]
  simp [List.drop_eq_nil_of_le]

theorem w50_phrase_length {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T) {d : List α} (hd : d ∈ D) :
    w < d.length := by
  obtain ⟨-, -, -, -, -, -, -, -, hD⟩ := hsetup
  obtain ⟨-, -, e₂, -, -, -, -, -, he₂len, hlt, -⟩ := (hD d).mp hd
  rw [← he₂len]; exact hlt

theorem w50_phrase_mem_suffixSet {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T) {d : List α} (hd : d ∈ D) :
    d ∈ SuffixSet D w :=
  ⟨d, hd, ⟨[], by simp⟩, w50_phrase_length hsetup hd⟩

theorem w50_claim7_aux {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T)
    (phr : List (List α)) (rk : List α → ℕ)
    (hphrD : ∀ d ∈ phr, d ∈ D)
    (hoverlap : ∀ (a : List (List α)) (b c : List α) (e : List (List α)),
      phr = a ++ b :: c :: e → List.IsPrefix (b.drop (b.length - w)) c)
    (hrk : ∀ d d', d ∈ D → d' ∈ D →
      (rk d < rk d' ↔ List.Lex (· < ·) d d')) :
    ∀ (post : List (List α)) (s : List α) (pre pre' : List (List α))
      (d d' : List α) (post' : List (List α)),
      phr = pre ++ d :: post → phr = pre' ++ d' :: post' →
      s ∈ SuffixSet D w → List.IsSuffix s d → List.IsSuffix s d' →
      List.IsSuffix (s ++ post.flatMap (fun x => x.drop w))
        (sharp :: (T ++ List.replicate w dollar)) →
      List.IsSuffix (s ++ post'.flatMap (fun x => x.drop w))
        (sharp :: (T ++ List.replicate w dollar)) →
      List.Lex (· < ·) (s ++ post.flatMap (fun x => x.drop w))
        (s ++ post'.flatMap (fun x => x.drop w)) →
      List.Lex (· < ·) (post.map rk) (post'.map rk) := by
  intro post
  induction post with
  | nil =>
    intro s pre pre' d d' post' _ _ _ _ _ _ _ hlex
    cases post' with
    | nil =>
      simp only [List.flatMap_nil, List.append_nil] at hlex
      exact absurd hlex (lex_irrefl s)
    | cons p' post₁' =>
      simp only [List.map_cons]
      exact List.Lex.nil
  | cons p post₁ ih =>
    intro s pre pre' d d' post' hpre hpre' hsS hsd hsd' hsuf hsuf' hlex
    obtain ⟨-, -, -, hslen⟩ := hsS
    have hp_mem : p ∈ phr := by
      rw [hpre]; simp
    have hpD : p ∈ D := hphrD p hp_mem
    cases post' with
    | nil =>
      simp only [List.flatMap_nil, List.append_nil] at hlex
      have htail : (p :: post₁).flatMap (fun x => x.drop w) =
          p.drop w ++ post₁.flatMap (fun x => x.drop w) := by simp
      rw [htail] at hlex
      by_cases hte : p.drop w ++ post₁.flatMap (fun x => x.drop w) = []
      · rw [hte, List.append_nil] at hlex
        exact absurd hlex (lex_irrefl s)
      · have hproper : ProperPrefix s
            (s ++ (p.drop w ++ post₁.flatMap (fun x => x.drop w))) := by
          constructor
          · exact ⟨_, rfl⟩
          · simp only [List.length_append]
            have hpos : 0 < (p.drop w ++ post₁.flatMap (fun x => x.drop w)).length :=
              List.length_pos_iff.mpr hte
            simp only [List.length_append] at hpos
            omega
        exact absurd (lex_of_properPrefix hproper)
          (List.lex_asymm (fun hlt => lt_asymm hlt) hlex)
    | cons p' post₁' =>
      have hp'_mem : p' ∈ phr := by
        rw [hpre']; simp
      have hp'D : p' ∈ D := hphrD p' hp'_mem
      set o := s.drop (s.length - w) with ho
      have ho_len : o.length = w := by
        rw [ho, List.length_drop]; omega
      have ho_pref_p : List.IsPrefix o p := by
        have h1 := hoverlap pre d p post₁ hpre
        have h2 : d.drop (d.length - w) = o := by
          rw [ho]; exact (w50_suffix_drop_last hsd (le_of_lt hslen)).symm
        rwa [h2] at h1
      have ho_pref_p' : List.IsPrefix o p' := by
        have h1 := hoverlap pre' d' p' post₁' hpre'
        have h2 : d'.drop (d'.length - w) = o := by
          rw [ho]; exact (w50_suffix_drop_last hsd' (le_of_lt hslen)).symm
        rwa [h2] at h1
      obtain ⟨t, ht⟩ := ho_pref_p
      obtain ⟨t', ht'⟩ := ho_pref_p'
      have ht_eq : t = p.drop w := by
        rw [← ht, ← ho_len]; exact (List.drop_left).symm
      have ht'_eq : t' = p'.drop w := by
        rw [← ht', ← ho_len]; exact (List.drop_left).symm
      have hp_eq : p = o ++ p.drop w := by rw [← ht_eq]; exact ht.symm
      have hp'_eq : p' = o ++ p'.drop w := by rw [← ht'_eq]; exact ht'.symm
      have hs_eq : s = s.take (s.length - w) ++ o := by
        rw [ho]; exact (List.take_append_drop _ _).symm
      have hx_eq : s ++ (p :: post₁).flatMap (fun x => x.drop w) =
          s.take (s.length - w) ++
            (p ++ post₁.flatMap (fun x => x.drop w)) := by
        have hflat : (p :: post₁).flatMap (fun x => x.drop w) =
            p.drop w ++ post₁.flatMap (fun x => x.drop w) := by simp
        rw [hflat]
        conv_lhs => rw [hs_eq]
        conv_rhs => rw [hp_eq]
        simp only [List.append_assoc]
      have hx'_eq : s ++ (p' :: post₁').flatMap (fun x => x.drop w) =
          s.take (s.length - w) ++
            (p' ++ post₁'.flatMap (fun x => x.drop w)) := by
        have hflat : (p' :: post₁').flatMap (fun x => x.drop w) =
            p'.drop w ++ post₁'.flatMap (fun x => x.drop w) := by simp
        rw [hflat]
        conv_lhs => rw [hs_eq]
        conv_rhs => rw [hp'_eq]
        simp only [List.append_assoc]
      have hlex₁ : List.Lex (· < ·)
          (p ++ post₁.flatMap (fun x => x.drop w))
          (p' ++ post₁'.flatMap (fun x => x.drop w)) := by
        apply w50_lex_append_left_cancel (s.take (s.length - w))
        rwa [← hx_eq, ← hx'_eq]
      by_cases hpp : p = p'
      · subst hpp
        have hsuf₁ : List.IsSuffix
            (p ++ post₁.flatMap (fun x => x.drop w))
            (sharp :: (T ++ List.replicate w dollar)) := by
          apply List.IsSuffix.trans _ hsuf
          exact ⟨s.take (s.length - w), hx_eq.symm⟩
        have hsuf₁' : List.IsSuffix
            (p ++ post₁'.flatMap (fun x => x.drop w))
            (sharp :: (T ++ List.replicate w dollar)) := by
          apply List.IsSuffix.trans _ hsuf'
          exact ⟨s.take (s.length - w), hx'_eq.symm⟩
        have hphr₁ : phr = (pre ++ [d]) ++ p :: post₁ := by
          rw [hpre]; simp [List.append_assoc]
        have hphr₁' : phr = (pre' ++ [d']) ++ p :: post₁' := by
          rw [hpre']; simp [List.append_assoc]
        have hih := ih p (pre ++ [d]) (pre' ++ [d']) p p post₁'
          hphr₁ hphr₁' (w50_phrase_mem_suffixSet hsetup hpD)
          ⟨[], by simp⟩ ⟨[], by simp⟩ hsuf₁ hsuf₁' hlex₁
        simp only [List.map_cons]
        exact List.Lex.cons hih
      · have hlex_pp : List.Lex (· < ·) p p' := by
          rcases w50_lex_trichotomy p p' with h | h | h
          · exact h
          · exact absurd h hpp
          · exfalso
            have hcomp := comparable_aux hsetup
              (w50_phrase_mem_suffixSet hsetup hp'D)
              (w50_phrase_mem_suffixSet hsetup hpD) h
              (post₁'.flatMap (fun x => x.drop w))
              (post₁.flatMap (fun x => x.drop w))
            exact List.lex_asymm (fun hlt => lt_asymm hlt) hlex₁ hcomp
        have hrk_lt : rk p < rk p' :=
          (hrk p p' hpD hp'D).mpr hlex_pp
        simp only [List.map_cons]
        exact List.Lex.rel hrk_lt

theorem prove_claim_7 : claim_7 := by
  intro α _ sharp dollar Sigma w E D T hsetup phr rk hphrD hoverlap _ hrk
    s pre pre' d d' post post' hpre hpre' hsS hsd hsd' hsuf hsuf' hlex
  exact w50_claim7_aux hsetup phr rk hphrD hoverlap hrk post s pre pre' d d'
    post' hpre hpre' hsS hsd hsd' hsuf hsuf' hlex

theorem w50_ep_length_bounds {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T) {e : List α}
    (he : e ∈ EpSet E sharp dollar w) : 1 ≤ e.length ∧ e.length ≤ w := by
  obtain ⟨hw, -, -, -, -, hE, -, -, -⟩ := hsetup
  simp only [EpSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he | rfl | rfl
  · have h := (hE e he).1
    omega
  · simp; omega
  · simp; omega

theorem w50_sharp_not_mem_drop {α : Type*} [LinearOrder α] {sharp dollar : α}
    {Sigma : Set α} {w : ℕ} {E D : Set (List α)} {T : List α}
    (hsetup : PfpSetup sharp dollar Sigma w E D T) {r : ℕ} (hr : 1 ≤ r) :
    sharp ∉ (sharp :: (T ++ List.replicate w dollar)).drop r := by
  obtain ⟨-, hsd, hsharpSigma, -, -, -, hT, -, -⟩ := hsetup
  intro hmem
  have hdrop : (sharp :: (T ++ List.replicate w dollar)).drop r =
      (T ++ List.replicate w dollar).drop (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp
  rw [hdrop] at hmem
  have hmem2 : sharp ∈ T ++ List.replicate w dollar :=
    List.mem_of_mem_drop hmem
  simp only [List.mem_append, List.mem_replicate] at hmem2
  rcases hmem2 with h | ⟨-, h⟩
  · exact hsharpSigma (hT sharp h)
  · exact hsd h

theorem w50_prefix_take_of_prefix {α : Type*} {e l : List α} {n : ℕ}
    (h : List.IsPrefix e l) (hlen : e.length ≤ n) :
    List.IsPrefix e (l.take n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t.take (n - e.length), ?_⟩
  rw [← ht, List.take_append, List.take_of_length_le hlen]

theorem w50_prefix_of_prefix_take {α : Type*} {e l : List α} {n : ℕ}
    (h : List.IsPrefix e (l.take n)) : List.IsPrefix e l :=
  h.trans ⟨l.drop n, List.take_append_drop n l⟩

theorem w50_eq_take_of_prefix {α : Type*} {a x : List α}
    (h : List.IsPrefix a x) : x.take a.length = a := by
  obtain ⟨t, ht⟩ := h
  rw [← ht]
  exact List.take_left' rfl

theorem w50_prefix_of_prefix_of_length_le {α : Type*} {a b x : List α}
    (ha : List.IsPrefix a x) (hb : List.IsPrefix b x)
    (hlen : a.length ≤ b.length) : List.IsPrefix a b := by
  refine ⟨b.drop a.length, ?_⟩
  have h1 : b.take a.length = a := by
    rw [← w50_eq_take_of_prefix hb, List.take_take, min_eq_left hlen]
    exact w50_eq_take_of_prefix ha
  calc a ++ b.drop a.length = b.take a.length ++ b.drop a.length := by rw [h1]
    _ = b := List.take_append_drop _ _

theorem prove_claim_3 : claim_3 := by
  intro α _ sharp dollar Sigma w E D T hsetup x hx hxlen
  classical
  obtain ⟨hw, hsd, hsharpSigma, hdollarSigma, hlt, hE, hT, hcover, hD⟩ := hsetup
  have hsetup0 : PfpSetup sharp dollar Sigma w E D T :=
    ⟨hw, hsd, hsharpSigma, hdollarSigma, hlt, hE, hT, hcover, hD⟩
  set U := sharp :: (T ++ List.replicate w dollar) with hU
  have hUlen : U.length = T.length + w + 1 := by
    simp [hU, List.length_append]
  set i := U.length - x.length with hi
  have hx_eq : x = U.drop i := eq_drop_of_isSuffix hx rfl
  have hi_le : i ≤ T.length := by
    rw [hi, hUlen]; omega

  set Occ : ℕ → Prop := fun r => ∃ e, e ∈ EpSet E sharp dollar w ∧
    List.IsPrefix e (U.drop r) with hOcc
  have h0occ : Occ 0 := by
    refine ⟨[sharp], ?_, ?_⟩
    · simp [EpSet]
    · exact ⟨T ++ List.replicate w dollar, rfl⟩
  have hNocc : Occ (T.length + 1) := by
    refine ⟨List.replicate w dollar, ?_, ?_⟩
    · simp [EpSet]
    · have hdrop : U.drop (T.length + 1) = List.replicate w dollar := by
        simp [hU, List.drop_append]
      rw [hdrop]
  set P : Finset ℕ := (Finset.range (T.length + 2)).filter (fun r => Occ r) with hP
  have hmemP : ∀ r, r ∈ P ↔ r ≤ T.length + 1 ∧ Occ r := by
    intro r
    simp [hP]
    omega
  set A : Finset ℕ := P.filter (fun r => r ≤ i) with hA
  set B : Finset ℕ := P.filter (fun r => i < r) with hB
  have hAne : A.Nonempty := ⟨0, by
    simp [hA, (hmemP 0).mpr ⟨by omega, h0occ⟩]⟩
  have hBne : B.Nonempty := ⟨T.length + 1, by
    simp [hB, (hmemP _).mpr ⟨le_rfl, hNocc⟩]
    omega⟩
  set p := A.max' hAne with hp
  set q := B.min' hBne with hq
  have hpA : p ∈ A := A.max'_mem hAne
  have hqB : q ∈ B := B.min'_mem hBne
  simp only [hA, Finset.mem_filter] at hpA
  simp only [hB, Finset.mem_filter] at hqB
  obtain ⟨hpP, hpi⟩ := hpA
  obtain ⟨hqP, hiq⟩ := hqB
  obtain ⟨hp_le, hpOcc⟩ := (hmemP p).mp hpP
  obtain ⟨hq_le, hqOcc⟩ := (hmemP q).mp hqP
  have hpq : p < q := lt_of_le_of_lt hpi hiq
  have hno : ∀ r, p < r → r < q → ¬ Occ r := by
    intro r hpr hrq hrOcc
    have hrP : r ∈ P := (hmemP r).mpr ⟨by omega, hrOcc⟩
    by_cases hri : r ≤ i
    · have hle : r ≤ p := Finset.le_max' A r (by simp [hA, hrP, hri])
      omega
    · have hle : q ≤ r := Finset.min'_le B r (by
        simp [hB, hrP]
        omega)
      omega
  obtain ⟨e₁, he₁E, he₁pref⟩ := hpOcc
  obtain ⟨e₂, he₂E, he₂pref⟩ := hqOcc
  have he₂len : e₂.length = w := by
    have h := he₂E
    simp only [EpSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | rfl | rfl
    · exact (hE e₂ h).1
    · exfalso
      obtain ⟨t, ht⟩ := he₂pref
      have hmem : sharp ∈ U.drop q := by
        rw [← ht]; simp
      exact w50_sharp_not_mem_drop hsetup0 (by omega) hmem
    · simp
  set d := (U.drop p).take (q - p + w) with hd
  have hd_len : d.length = q - p + w := by
    rw [hd, List.length_take, List.length_drop, hUlen]
    rw [min_eq_left (by omega)]
  have hseg : ∀ k, d.drop k = (U.drop (p + k)).take (q - p + w - k) := by
    intro k
    rw [hd, List.drop_take, List.drop_drop]
  have hdD : d ∈ D := by
    rw [hD d]
    refine ⟨?_, e₁, e₂, he₁E, he₂E, ?_, ?_, ?_, he₂len, ?_, ?_⟩
    ·
      refine ⟨U.take p, U.drop (q + w), ?_⟩
      have h1 : d ++ U.drop (q + w) = U.drop p := by
        rw [hd]
        have h2 : (U.drop p).drop (q - p + w) = U.drop (q + w) := by
          rw [List.drop_drop]
          congr 1
          omega
        rw [← h2]
        exact List.take_append_drop _ _
      rw [List.append_assoc, h1]
      exact List.take_append_drop _ _
    · exact w50_prefix_take_of_prefix he₁pref (by
        have h := (w50_ep_length_bounds hsetup0 he₁E).2
        omega)
    · have h := (w50_ep_length_bounds hsetup0 he₁E).2
      rw [hd_len]; omega
    ·
      have he₂eq : e₂ = (U.drop q).take w := by
        rw [← he₂len]
        exact (w50_eq_take_of_prefix he₂pref).symm
      refine ⟨d.take (q - p), ?_⟩
      have hdrop : d.drop (q - p) = e₂ := by
        rw [hseg (q - p), he₂eq]
        congr 2 <;> omega
      rw [← hdrop]
      exact List.take_append_drop _ _
    · rw [hd_len, he₂len]; omega
    · intro k e heE hpre
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      by_cases hkq : k = q - p
      · right
        rw [hd_len]
        omega
      exfalso
      obtain ⟨he_pos, he_le⟩ := w50_ep_length_bounds
        hsetup0 heE
      have hk_lt : k < q - p + w := by
        have h := hpre.length_le
        rw [List.length_drop, hd_len] at h
        omega
      by_cases hk_mid : k < q - p
      · apply hno (p + k) (by omega) (by omega)
        refine ⟨e, heE, ?_⟩
        rw [hseg k] at hpre
        exact w50_prefix_of_prefix_take hpre
      ·
        have he_lt_w : e.length < w := by
          have h := hpre.length_le
          rw [List.length_drop, hd_len] at h
          omega
        have he_eq : e = [sharp] := by
          have h := heE
          simp only [EpSet, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff] at h
          rcases h with h | h | h
          · have := (hE e h).1; omega
          · exact h
          · rw [h] at he_lt_w; simp at he_lt_w
        obtain ⟨t, ht⟩ := hpre
        have hmem : sharp ∈ d.drop k := by
          rw [← ht, he_eq]; simp
        rw [hseg k] at hmem
        have hmem2 : sharp ∈ U.drop (p + k) := List.mem_of_mem_take hmem
        exact w50_sharp_not_mem_drop hsetup0 (by omega) hmem2
  set s := (U.drop i).take (q + w - i) with hs
  have hs_len : s.length = q + w - i := by
    rw [hs, List.length_take, List.length_drop, hUlen]
    rw [min_eq_left (by omega)]
  have hsS : s ∈ SuffixSet D w := by
    refine ⟨d, hdD, ?_, by rw [hs_len]; omega⟩
    refine ⟨d.take (i - p), ?_⟩
    have hdrop : d.drop (i - p) = s := by
      rw [hseg (i - p), hs]
      have h1 : p + (i - p) = i := by omega
      have h2 : q - p + w - (i - p) = q + w - i := by omega
      rw [h1, h2]
    rw [← hdrop]
    exact List.take_append_drop _ _
  have hs_pref : List.IsPrefix s x := by
    rw [hx_eq, hs]
    exact ⟨(U.drop i).drop (q + w - i), List.take_append_drop _ _⟩
  refine ⟨s, ⟨hsS, hs_pref⟩, ?_⟩
  intro s' ⟨hs'S, hs'pref⟩
  rcases lt_trichotomy s'.length s.length with h | h | h
  · exfalso
    exact prove_claim_1 sharp dollar Sigma w E D T hsetup0 s' hs'S s hsS
      ⟨w50_prefix_of_prefix_of_length_le hs'pref hs_pref (le_of_lt h), h⟩
  · have h1 : x.take s'.length = s' := w50_eq_take_of_prefix hs'pref
    have h2 : x.take s.length = s := w50_eq_take_of_prefix hs_pref
    rw [h] at h1
    rw [h1] at h2
    exact h2
  · exfalso
    exact prove_claim_1 sharp dollar Sigma w E D T hsetup0 s hsS s' hs'S
      ⟨w50_prefix_of_prefix_of_length_le hs_pref hs'pref (le_of_lt h), h⟩

theorem w50_countP_map {α β : Type*} (p : β → Bool) (f : α → β) (l : List α) :
    List.countP p (l.map f) = List.countP (fun x => p (f x)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.countP_cons, ih]

theorem w50_map_pred_range (n : ℕ) :
    (List.range (n + 1)).map (fun j => if j = 0 then n else j - 1) =
      n :: List.range n := by
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  have hcomp : (fun j => if j = 0 then n else j - 1) ∘ Nat.succ = id := by
    funext j; simp
  rw [hcomp, List.map_id]
  simp

theorem w50_filter_or_length {α : Type*} (P Q : α → Bool)
    (hdis : ∀ x, ¬ (P x = true ∧ Q x = true)) (l : List α) :
    (l.filter (fun x => P x || Q x)).length =
      (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hP : P a <;> cases hQ : Q a
    · simp [hP, hQ, ih]
    · simp [hP, hQ, ih]
      omega
    · simp [hP, hQ, ih]
      omega
    · exact absurd ⟨hP, hQ⟩ (hdis a)

theorem w50_filter_add_le {α : Type*} (P Q : α → Bool)
    (hdis : ∀ x, ¬ (P x = true ∧ Q x = true)) (l : List α) :
    (l.filter P).length + (l.filter Q).length ≤ l.length := by
  have h := w50_filter_or_length P Q hdis l
  have hle : (l.filter (fun x => P x || Q x)).length ≤ l.length :=
    List.length_filter_le _ _
  omega

theorem prove_claim_6 : claim_6 := by
  intro α _ sharp dollar Sigma w E D T hsetup f g β bwt hf hg hg_dollar
    s r a k t hβ hβn hβa hk ht hbwt p htp hptk
  obtain ⟨hw, hsd, hsharpSigma, hdollarSigma, hlt, hE, hT, hcover, hD⟩ := hsetup
  have hsetup0 : PfpSetup sharp dollar Sigma w E D T :=
    ⟨hw, hsd, hsharpSigma, hdollarSigma, hlt, hE, hT, hcover, hD⟩
  set n := T.length with hn
  set U := sharp :: (T ++ List.replicate w dollar) with hU
  set S := T ++ [dollar] with hS
  have hSlen : S.length = n + 1 := by simp [hS, hn]
  have hEntA_eq : ∀ j, j < n →
      EntA sharp dollar w T j = T.drop j ++ List.replicate w dollar := by
    intro j hj
    simp [EntA, show j ≠ T.length by omega]
  have hEntA_suf : ∀ j, j ≤ n → List.IsSuffix (EntA sharp dollar w T j) U ∧
      w < (EntA sharp dollar w T j).length := by
    intro j hj
    by_cases hjn : j = n
    · subst hjn
      have h1 : EntA sharp dollar w T n = U := by simp [EntA, hn, hU]
      rw [h1]
      refine ⟨⟨[], by simp⟩, ?_⟩
      simp [hU, List.length_append, hn]
    · have hjlt : j < n := lt_of_le_of_ne hj hjn
      rw [hEntA_eq j hjlt]
      constructor
      · have hdrop : U.drop (j + 1) =
            T.drop j ++ List.replicate w dollar := by
          simp only [hU, List.drop_succ_cons]
          exact List.drop_append_of_le_length (by omega)
        rw [← hdrop]
        exact ⟨U.take (j + 1), List.take_append_drop _ _⟩
      · simp only [List.length_append, List.length_replicate, List.length_drop]
        have : j < T.length := by omega
        omega
  have hgEntA : ∀ j, j ≤ n → g (S.drop j) = EntA sharp dollar w T j := by
    intro j hj
    by_cases hjn : j = n
    · subst hjn
      have hdrop : S.drop n = [dollar] := by
        simp [hS, hn, List.drop_append]
      have h1 : EntA sharp dollar w T n = U := by simp [EntA, hn, hU]
      rw [hdrop, hg_dollar, h1]
    · have hjlt : j < n := lt_of_le_of_ne hj hjn
      have hy_eq : S.drop j = T.drop j ++ [dollar] := by
        simp only [hS]
        exact List.drop_append_of_le_length (by omega)
      have hylen : (S.drop j).length = n + 1 - j := by
        rw [List.length_drop, hSlen]
      have hy_ne1 : S.drop j ≠ [dollar] := by
        intro hcon
        have := congrArg List.length hcon
        simp [hylen] at this
        omega
      have hy_ne2 : S.drop j ≠ [] := by
        intro hcon
        have := congrArg List.length hcon
        simp [hylen] at this
        omega
      obtain ⟨-, -, -, huniq⟩ := hg (S.drop j)
        ⟨S.take j, List.take_append_drop _ _⟩ hy_ne1 hy_ne2
      have hpref_y : List.IsPrefix (S.drop j) (EntA sharp dollar w T j) := by
        rw [hy_eq, hEntA_eq j hjlt]
        refine ⟨List.replicate (w - 1) dollar, ?_⟩
        have hrep : [dollar] ++ List.replicate (w - 1) dollar =
            List.replicate w dollar := by
          obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
          simp [List.replicate_succ]
        rw [List.append_assoc, hrep]
      exact (huniq _ (hEntA_suf j hj).1 hpref_y).symm

  set ι : ℕ → ℕ := fun j => if j = 0 then n else j - 1 with hι
  set K : ℕ → List α := fun j => f (EntA sharp dollar w T j) with hK
  have hlink : ∀ j, j ≤ n →
      (β (ι j) = r ↔ K j = s) ∧ (β (ι j) < r ↔ List.Lex (· < ·) (K j) s) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      have hι0 : ι 0 = n := by simp [hι]
      rw [hι0]
      have hg0 : g S = EntA sharp dollar w T 0 := by
        have h := hgEntA 0 (by omega)
        simpa using h
      obtain ⟨h1, h2⟩ := hβn
      constructor
      · rw [h1]
        simp only [hK, ← hg0, hS]
      · rw [h2]
        simp only [hK, ← hg0, hS]
    · have hιj : ι j = j - 1 := by simp [hι, hj0]
      rw [hιj]
      have hj1 : j - 1 < n := by omega
      obtain ⟨h1, h2⟩ := hβ (j - 1) (by omega)
      have hdrop : (T ++ [dollar]).drop (j - 1 + 1) = S.drop j := by
        congr 2
        omega
      rw [hdrop, hgEntA j hj] at h1 h2
      exact ⟨h1, h2⟩
  have hlexK_s_of_G : ∀ j, j ≤ n → ¬ β (ι j) < r → β (ι j) ≠ r →
      List.Lex (· < ·) s (K j) := by
    intro j hj hlt hne
    obtain ⟨h1, h2⟩ := hlink j hj
    have hKne : K j ≠ s := fun h => hne (h1.mpr h)
    have hKnot : ¬ List.Lex (· < ·) (K j) s := fun h => hlt (h2.mpr h)
    rcases w50_lex_trichotomy (K j) s with h | h | h
    · exact absurd h hKnot
    · exact absurd h hKne
    · exact h
  have hblock : ∀ j₁ j₂, j₁ ≤ n → j₂ ≤ n →
      List.Lex (· < ·) (K j₁) (K j₂) →
      List.Lex (· < ·) (S.drop j₁) (S.drop j₂) := by
    intro j₁ j₂ hj₁ hj₂ hlex
    have hEntA_lex : List.Lex (· < ·) (EntA sharp dollar w T j₁)
        (EntA sharp dollar w T j₂) := by
      apply prove_claim_4 sharp dollar Sigma w E D T hsetup0 f hf
        (EntA sharp dollar w T j₁) (EntA sharp dollar w T j₂)
        (hEntA_suf j₁ hj₁).1 (hEntA_suf j₁ hj₁).2
        (hEntA_suf j₂ hj₂).1 (hEntA_suf j₂ hj₂).2
      exact hlex
    have hiff := prove_claim_5 sharp dollar Sigma w E D T hsetup0 j₁ j₂
      (by omega) (by omega)
    have h := hiff.mp hEntA_lex
    simpa [EntB, hS] using h
  have hP_block : ∀ j₁ j₂, j₁ ≤ n → j₂ ≤ n → β (ι j₁) < r →
      ¬ β (ι j₂) < r →
      List.Lex (· < ·) (S.drop j₁) (S.drop j₂) := by
    intro j₁ j₂ hj₁ hj₂ hP hnotP
    apply hblock j₁ j₂ hj₁ hj₂
    have h1 : List.Lex (· < ·) (K j₁) s := ((hlink j₁ hj₁).2).mp hP
    by_cases hQ : β (ι j₂) = r
    · have h2 : K j₂ = s := ((hlink j₂ hj₂).1).mp hQ
      rwa [h2]
    · exact List.lex_trans (fun x y => lt_trans x y) h1
        (hlexK_s_of_G j₂ hj₂ hnotP hQ)
  have hQ_block : ∀ j₁ j₂, j₁ ≤ n → j₂ ≤ n → β (ι j₁) = r →
      ¬ β (ι j₂) < r → β (ι j₂) ≠ r →
      List.Lex (· < ·) (S.drop j₁) (S.drop j₂) := by
    intro j₁ j₂ hj₁ hj₂ hQ hnotP hnotQ
    apply hblock j₁ j₂ hj₁ hj₂
    have h1 : K j₁ = s := ((hlink j₁ hj₁).1).mp hQ
    rw [h1]
    exact hlexK_s_of_G j₂ hj₂ hnotP hnotQ
  obtain ⟨idx, hperm, hpair, hbwtlen, hbwt⟩ := hbwt
  rw [hSlen] at hperm
  have hidxlen : idx.length = n + 1 := by
    have h := hperm.length_eq
    simp at h
    omega
  have hmem_idx : ∀ j, j ∈ idx → j ≤ n := by
    intro j hj
    have h : j ∈ List.range (n + 1) := hperm.subset hj
    simp at h
    omega

  set Pb : ℕ → Bool := fun j => decide (β (ι j) < r) with hPb
  set Qb : ℕ → Bool := fun j => decide (β (ι j) = r) with hQb
  have hdis : ∀ j, ¬ (Pb j = true ∧ Qb j = true) := by
    intro j ⟨h1, h2⟩
    simp [hPb, hQb] at h1 h2
    omega
  have hcount_reindex : ∀ q : ℕ → Bool,
      List.countP q (List.range (n + 1)) =
        List.countP (fun j => q (ι j)) (List.range (n + 1)) := by
    intro q
    have h1 : List.countP (fun j => q (ι j)) (List.range (n + 1)) =
        List.countP q (n :: List.range n) := by
      rw [← w50_countP_map q ι (List.range (n + 1))]
      congr 1
      exact w50_map_pred_range n
    rw [h1]
    rw [List.range_succ, List.countP_append]
    simp [List.countP_cons, Nat.add_comm]
  have ht_eq : t = (idx.filter Pb).length := by
    rw [ht, ← List.countP_eq_length_filter]
    have h1 : List.countP Pb idx = List.countP Pb (List.range (n + 1)) :=
      List.Perm.countP_eq Pb hperm
    rw [h1]
    have h2 := hcount_reindex (fun i => decide (β i < r))
    rw [h2]
  have hk_eq : k = (idx.filter Qb).length := by
    rw [hk, ← List.countP_eq_length_filter]
    have h1 : List.countP Qb idx = List.countP Qb (List.range (n + 1)) :=
      List.Perm.countP_eq Qb hperm
    rw [h1]
    have h2 := hcount_reindex (fun i => decide (β i = r))
    have h3 : List.countP
        (fun i => decide ((T ++ [dollar]).getD i dollar = a ∧ β i = r))
        (List.range (n + 1)) =
        List.countP (fun i => decide (β i = r)) (List.range (n + 1)) := by
      apply List.countP_congr
      intro i hi
      simp only [List.mem_range] at hi
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨hβa i (by omega) h, h⟩
    rw [h3, h2]
  have hp_len : p < idx.length := by
    have hle := w50_filter_add_le Pb Qb hdis idx
    rw [← ht_eq, ← hk_eq] at hle
    omega
  set j0 := idx[p]'hp_len with hj0
  have hj0_mem : j0 ∈ idx := List.getElem_mem hp_len
  have hj0_le : j0 ≤ n := hmem_idx j0 hj0_mem
  have hj0Q : β (ι j0) = r := by
    by_contra hnotQ
    by_cases hP : β (ι j0) < r
    ·
      have hall : ∀ b ∈ idx.take (p + 1), Pb b = true := by
        intro b hb
        rw [List.mem_take_iff_getElem] at hb
        obtain ⟨q, hq, hbq⟩ := hb
        have hq_len : q < idx.length := lt_of_lt_of_le hq (min_le_right _ _)
        have hq_le_p : q ≤ p := by
          have := lt_of_lt_of_le hq (min_le_left _ _)
          omega
        have hb_mem : b ∈ idx := by
          rw [← hbq]; exact List.getElem_mem hq_len
        have hb_le : b ≤ n := hmem_idx b hb_mem
        by_contra hbnot
        have hbnotP : ¬ β (ι b) < r := by
          simpa [hPb] using hbnot
        have hlex1 : List.Lex (· < ·) (S.drop j0) (S.drop b) :=
          hP_block j0 b hj0_le hb_le hP hbnotP
        rcases eq_or_lt_of_le hq_le_p with hqp | hqp
        · subst hqp
          have hbj0 : b = j0 := hbq.symm
          subst hbj0
          exact hbnotP hP
        · have hlex2 : List.Lex (· < ·) (S.drop b) (S.drop j0) := by
            have h := List.Pairwise.rel_getElem_of_lt hq_len hp_len hpair hqp
            rw [hbq] at h
            exact h
          exact List.lex_asymm (fun x => lt_asymm x) hlex1 hlex2
      have hfilter : (idx.take (p + 1)).filter Pb = idx.take (p + 1) :=
        List.filter_eq_self.mpr hall
      have hsub : ((idx.take (p + 1)).filter Pb).length ≤
          (idx.filter Pb).length :=
        ((List.take_sublist (p + 1) idx).filter Pb).length_le
      rw [hfilter, List.length_take, hidxlen] at hsub
      rw [← ht_eq] at hsub
      have hmin : min (p + 1) (n + 1) = p + 1 := by
        rw [min_eq_left]
        omega
      rw [hmin] at hsub
      omega
    ·
      have hall : ∀ b ∈ idx.drop p, ¬ (Pb b = true ∨ Qb b = true) := by
        intro b hb hbPQ
        rw [List.mem_drop_iff_getElem] at hb
        obtain ⟨q, hq, hbq⟩ := hb
        have hq_len : p + q < idx.length := by omega
        have hb_mem : b ∈ idx := by
          rw [← hbq]; exact List.getElem_mem hq_len
        have hb_le : b ≤ n := hmem_idx b hb_mem
        have hlex1 : List.Lex (· < ·) (S.drop b) (S.drop j0) := by
          rcases hbPQ with hbP | hbQ
          · have hbP' : β (ι b) < r := by simpa [hPb] using hbP
            exact hP_block b j0 hb_le hj0_le hbP' hP
          · have hbQ' : β (ι b) = r := by simpa [hQb] using hbQ
            exact hQ_block b j0 hb_le hj0_le hbQ' hP hnotQ
        rcases Nat.eq_zero_or_pos q with hq0 | hq0
        · subst hq0
          simp at hbq
          rw [← hbq] at hlex1
          exact lex_irrefl _ hlex1
        · have hlex2 : List.Lex (· < ·) (S.drop j0) (S.drop b) := by
            have h := List.Pairwise.rel_getElem_of_lt hp_len hq_len hpair
              (by omega)
            rw [hbq] at h
            exact h
          exact List.lex_asymm (fun x => lt_asymm x) hlex1 hlex2
      have hfilter_or : (idx.filter (fun j => Pb j || Qb j)).length =
          t + k := by
        rw [w50_filter_or_length Pb Qb hdis idx, ← ht_eq, ← hk_eq]
      have hsplit : idx.filter (fun j => Pb j || Qb j) =
          (idx.take p).filter (fun j => Pb j || Qb j) := by
        conv_lhs => rw [← List.take_append_drop p idx]
        rw [List.filter_append]
        have hempty : (idx.drop p).filter (fun j => Pb j || Qb j) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have h := hall b hb
          simp only [Bool.or_eq_true, not_or] at h ⊢
          exact h
        rw [hempty, List.append_nil]
      have hle : (idx.filter (fun j => Pb j || Qb j)).length ≤ p := by
        rw [hsplit]
        calc ((idx.take p).filter (fun j => Pb j || Qb j)).length
            ≤ (idx.take p).length := List.length_filter_le _ _
          _ ≤ p := List.length_take_le _ _
      omega
  have hprev : prevChar S dollar j0 = a := by
    have hβa' := hβa (ι j0) (by
      by_cases hj00 : j0 = 0
      · simp [hι, hj00]
      · simp [hι, hj00]; omega) hj0Q
    have hidx_eq : (j0 + S.length - 1) % S.length = ι j0 := by
      rw [hSlen]
      by_cases hj00 : j0 = 0
      · rw [hj00]
        simp [hι]
      · have h1 : j0 + (n + 1) - 1 = (n + 1) + (j0 - 1) := by omega
        rw [h1]
        simp [hι, hj00, Nat.add_mod_left, Nat.mod_eq_of_lt (show j0 - 1 < n + 1 by omega)]
    unfold prevChar
    rw [hidx_eq]
    exact hβa'
  have h := hbwt p hp_len
  rw [hprev] at h
  exact h

end Sub.S8533
