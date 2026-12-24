import Mathlib
import Audit.A9266

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9687

open Audit.A9266
open scoped List

/-! ## 成员刻画 -/

lemma mem_listsOfLen {q m : ℕ} {u : List (Fin q)} :
    u ∈ listsOfLen q m ↔ u.length = m := by
  induction m generalizing u with
  | zero =>
      cases u with
      | nil => simp [listsOfLen]
      | cons a us => simp [listsOfLen]
  | succ m ih =>
      cases u with
      | nil => simp [listsOfLen]
      | cons a us => simp [listsOfLen, ih]

lemma mem_delS {q s : ℕ} {y u : List (Fin q)} :
    u ∈ delS s y ↔ u.length = y.length - s ∧ u <+ y := by
  unfold delS
  simp [mem_listsOfLen, and_comm]

lemma mem_exactDelSet {q s : ℕ} {y u : List (Fin q)} :
    u ∈ exactDelSet s y ↔ s ≤ y.length ∧ u.length = y.length - s ∧ u <+ y := by
  unfold exactDelSet
  by_cases h : s ≤ y.length
  · simp [h, mem_delS]
  · simp [h]

/-! ## Sublist 小工具 -/

lemma sublist_cons_cons_cases {α : Type} {a b : α} {us L : List α}
    (h : b :: us <+ a :: L) : (a = b ∧ us <+ L) ∨ b :: us <+ L := by
  cases h with
  | cons _ h' => exact Or.inr h'
  | cons_cons _ h' => exact Or.inl ⟨rfl, h'⟩

lemma sublist_cons_tail {α : Type} {b : α} {us L : List α}
    (h : b :: us <+ L) : us <+ L :=
  (List.Sublist.cons b (List.Sublist.refl us)).trans h

lemma sublist_nil_of_nil {α : Type} {l : List α} (h : l <+ []) : l = [] := by
  cases h with
  | slnil => rfl

/-! ## leftSplit -/

def leftSplit {α : Type} [DecidableEq α] : List α → List α → List α × List α
  | [], u => ([], u)
  | _ :: _, [] => ([], [])
  | a :: xs, b :: us =>
      if a = b then
        let p := leftSplit xs us
        (b :: p.1, p.2)
      else
        leftSplit xs (b :: us)

lemma leftSplit_concat {α : Type} [DecidableEq α] (x u : List α) :
    (leftSplit x u).1 ++ (leftSplit x u).2 = u := by
  induction x generalizing u with
  | nil => simp [leftSplit]
  | cons a xs ih =>
      cases u with
      | nil => simp [leftSplit]
      | cons b us =>
          by_cases h : a = b
          · simp only [leftSplit, h, ↓reduceDIte]
            have := ih us
            simp [this]
          · simp only [leftSplit, h, ↓reduceDIte]
            exact ih (b :: us)

lemma leftSplit_fst_sublist {α : Type} [DecidableEq α] (x u : List α) :
    List.Sublist (leftSplit x u).1 x := by
  induction x generalizing u with
  | nil => simp [leftSplit]
  | cons a xs ih =>
      cases u with
      | nil => simp [leftSplit]
      | cons b us =>
          by_cases h : a = b
          · simp only [leftSplit, h, ↓reduceDIte]
            rw [← h]
            exact List.Sublist.cons_cons a (ih us)
          · simp only [leftSplit, h, ↓reduceDIte]
            exact List.Sublist.cons a (ih (b :: us))

lemma leftSplit_snd_sublist {α : Type} [DecidableEq α] (x u y : List α)
    (h : u <+ x ++ y) : (leftSplit x u).2 <+ y := by
  induction x generalizing u y with
  | nil =>
      simpa [leftSplit] using h
  | cons a xs ih =>
      cases u with
      | nil => simp [leftSplit]
      | cons b us =>
          rcases sublist_cons_cons_cases h with ⟨hab, hus⟩ | hskip
          · subst b
            simp only [leftSplit, ↓reduceDIte]
            exact ih us y hus
          · by_cases hab : a = b
            · subst b
              simp only [leftSplit, ↓reduceDIte]
              exact ih us y (sublist_cons_tail hskip)
            · simp only [leftSplit, hab, ↓reduceDIte]
              exact ih (b :: us) y hskip

lemma leftSplit_greedy_max {α : Type} [DecidableEq α] (x u : List α) (t : ℕ)
    (ht : t ≤ u.length) (h : u.take t <+ x) :
    t ≤ (leftSplit x u).1.length := by
  induction x generalizing u t with
  | nil =>
      have hnil : u.take t = [] := sublist_nil_of_nil h
      have htlen : (u.take t).length = t := List.length_take_of_le ht
      have ht0 : t = 0 := by simp [hnil] at htlen; exact htlen.symm
      simp [leftSplit, ht0]
  | cons a xs ih =>
      cases u with
      | nil =>
          simp [leftSplit] at ht ⊢
          exact ht
      | cons b us =>
          by_cases hab : a = b
          · subst b
            simp only [leftSplit, ↓reduceDIte]
            cases t with
            | zero => simp
            | succ t' =>
                have h' : a :: us.take t' <+ a :: xs := by simpa using h
                have hus : us.take t' <+ xs := by
                  rcases sublist_cons_cons_cases h' with ⟨_, hus⟩ | hskip
                  · exact hus
                  · exact sublist_cons_tail hskip
                have ht' : t' ≤ us.length := by simpa using ht
                simpa [leftSplit] using ih us t' ht' hus
          · simp only [leftSplit, hab, ↓reduceDIte]
            cases t with
            | zero => simp
            | succ t' =>
                have h' : b :: us.take t' <+ a :: xs := by simpa using h
                have hskip : b :: us.take t' <+ xs := by
                  rcases sublist_cons_cons_cases h' with ⟨heq, _⟩ | hs
                  · exact False.elim (hab heq)
                  · exact hs
                have ht' : t' + 1 ≤ (b :: us).length := by simpa using ht
                have htake : (b :: us).take (t' + 1) <+ xs := by simpa using hskip
                exact ih (b :: us) (t' + 1) ht' htake

/-! ## 注入 phi -/

noncomputable def phi {α : Type} [DecidableEq α] (x : List α) (σ : α) (u : List α) : List α :=
  let p := leftSplit x u
  p.1 ++ [σ] ++ p.2

lemma phi_mem {q s : ℕ} (x y : List (Fin q)) (σ : Fin q) {u : List (Fin q)}
    (hu : u ∈ exactDelSet s (x ++ y)) :
    phi x σ u ∈ exactDelSet s (x ++ [σ] ++ y) := by
  rcases (mem_exactDelSet.mp hu) with ⟨hs, hlen, hsub⟩
  rw [mem_exactDelSet]
  have hlenXY : (x ++ [σ] ++ y).length = (x ++ y).length + 1 := by
    simp [List.length_append]
    omega
  refine ⟨?_, ?_, ?_⟩
  · omega
  · simp only [phi, List.length_append, List.length_singleton]
    have hc : (leftSplit x u).1 ++ (leftSplit x u).2 = u := leftSplit_concat x u
    have hclen : (leftSplit x u).1.length + (leftSplit x u).2.length = u.length := by
      simpa using congrArg List.length hc
    simp only [List.length_append, List.length_singleton] at hlen hs ⊢
    omega
  · simp only [phi]
    have h1 : (leftSplit x u).1 <+ x := leftSplit_fst_sublist x u
    have h2 : (leftSplit x u).2 <+ y := leftSplit_snd_sublist x u y hsub
    have hsing : ([σ] : List (Fin q)) <+ [σ] := List.Sublist.refl _
    simpa [List.append_assoc] using h1.append (hsing.append h2)

/-! 单方向：|u₁| < |u₁'| 与贪心最长性矛盾 -/
lemma phi_k_not_lt {α : Type} [DecidableEq α] (x y : List α) (σ : α)
    {u u' : List α} (hu : u <+ x ++ y) (hu' : u' <+ x ++ y)
    (hlen : u.length = u'.length)
    (heq : phi x σ u = phi x σ u')
    (hlt : (leftSplit x u).1.length < (leftSplit x u').1.length) : False := by
  set u₁ := (leftSplit x u).1
  set u₂ := (leftSplit x u).2
  set u₁' := (leftSplit x u').1
  set u₂' := (leftSplit x u').2
  set k := u₁.length with hkdef
  have hcu : u₁ ++ u₂ = u := by simpa [u₁, u₂] using leftSplit_concat x u
  have hcu' : u₁' ++ u₂' = u' := by simpa [u₁', u₂'] using leftSplit_concat x u'
  have hsub1' : u₁' <+ x := by simpa [u₁'] using leftSplit_fst_sublist x u'
  have hphi : u₁ ++ [σ] ++ u₂ = u₁' ++ [σ] ++ u₂' := by
    simpa [phi, u₁, u₂, u₁', u₂'] using heq
  have hlt' : k < u₁'.length := by simpa [hkdef] using hlt
  -- 取前 k 项
  have htake_k : u₁ = u₁'.take k := by
    have hc := congrArg (List.take k) hphi
    have h1 : List.take k (u₁ ++ [σ] ++ u₂) = u₁ := by
      rw [hkdef]
      simp [List.take_left]
    have h2 : List.take k (u₁' ++ [σ] ++ u₂') = u₁'.take k := by
      rw [List.append_assoc]
      exact List.take_append_of_le_length (le_of_lt hlt')
    rw [h1, h2] at hc
    exact hc
  -- 取前 k+1 项
  have htake_k1 : u₁'.take (k + 1) = u₁ ++ [σ] := by
    have hc := congrArg (List.take (k + 1)) hphi
    have h1 : List.take (k + 1) (u₁ ++ [σ] ++ u₂) = u₁ ++ [σ] := by
      rw [hkdef]
      simp [List.take_append, List.take_left]
    have h2 : List.take (k + 1) (u₁' ++ [σ] ++ u₂') = u₁'.take (k + 1) := by
      rw [List.append_assoc]
      exact List.take_append_of_le_length hlt'
    rw [h1, h2] at hc
    exact hc.symm
  set δ := u₁'.drop (k + 1)
  have hu₁'_decomp : u₁' = (u₁ ++ [σ]) ++ δ := by
    have h := List.take_append_drop (k + 1) u₁'
    rw [htake_k1, ← show δ = u₁'.drop (k + 1) from rfl] at h
    simpa [List.append_assoc] using h.symm
  have hu₂_decomp : u₂ = δ ++ [σ] ++ u₂' := by
    rw [hu₁'_decomp] at hphi
    simp only [List.append_assoc] at hphi
    have h1 := List.append_cancel_left hphi
    have h2 := List.append_cancel_left h1
    simpa [List.append_assoc] using h2
  have hprefix_sub : u₁ ++ [σ] <+ x := by
    have hs : (u₁ ++ [σ]) <+ (u₁ ++ [σ]) ++ δ := by
      simpa using (List.Sublist.append_left (List.Sublist.slnil : ([] : List α) <+ δ) (u₁ ++ [σ]))
    exact hs.trans (by rw [← hu₁'_decomp]; exact hsub1')
  have hu₂_ne : u₂ ≠ [] := by rw [hu₂_decomp]; simp
  have hu₂_pos : 1 ≤ u₂.length := by
    have := List.length_pos_of_ne_nil hu₂_ne
    omega
  have hk1_le_len : k + 1 ≤ u.length := by
    rw [← hcu, hkdef]
    simp
    omega
  have htake_eq : u.take (k + 1) = u₁ ++ u₂.take 1 := by
    rw [← hcu, hkdef]
    simp [List.take_append]
  have htake_sub : u.take (k + 1) <+ x := by
    rw [htake_eq]
    cases hδ : δ with
    | nil =>
        have hu₂_eq : u₂ = [σ] ++ u₂' := by simpa [hδ] using hu₂_decomp
        rw [hu₂_eq]
        simpa using hprefix_sub
    | cons c cs =>
        have hu₂_eq : u₂ = c :: (cs ++ [σ] ++ u₂') := by
          have := hu₂_decomp
          simpa [hδ, List.append_assoc] using this
        rw [hu₂_eq]
        simp
        have hc_sub : u₁ ++ [c] <+ u₁ ++ [σ] ++ c :: cs := by
          have h_single : ([c] : List α) <+ [σ, c] := List.Sublist.cons σ (List.Sublist.refl [c])
          have h_two : ([σ, c] : List α) <+ [σ] ++ (c :: cs) := by
            simpa using (List.Sublist.cons_cons σ (List.Sublist.cons c (List.Sublist.slnil)) :
              (σ :: [c]) <+ (σ :: c :: cs))
          simpa [List.append_assoc] using (List.Sublist.append_left (h_single.trans h_two) u₁)
        have hto : u₁ ++ [σ] ++ c :: cs = u₁' := by rw [hu₁'_decomp, hδ]
        rw [hto] at hc_sub
        exact hc_sub.trans hsub1'
  have hgm := leftSplit_greedy_max x u (k + 1) hk1_le_len htake_sub
  rw [← hkdef] at hgm
  omega

lemma phi_k_eq {α : Type} [DecidableEq α] (x y : List α) (σ : α)
    {u u' : List α} (hu : u <+ x ++ y) (hu' : u' <+ x ++ y)
    (hlen : u.length = u'.length)
    (heq : phi x σ u = phi x σ u') :
    (leftSplit x u).1.length = (leftSplit x u').1.length := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact phi_k_not_lt x y σ hu hu' hlen heq hlt
  · exact phi_k_not_lt x y σ hu' hu hlen.symm heq.symm hgt

lemma phi_inj {q s : ℕ} (x y : List (Fin q)) (σ : Fin q)
    {u u' : List (Fin q)}
    (hu : u ∈ exactDelSet s (x ++ y)) (hu' : u' ∈ exactDelSet s (x ++ y))
    (heq : phi x σ u = phi x σ u') : u = u' := by
  rcases (mem_exactDelSet.mp hu) with ⟨_, _, hsub⟩
  rcases (mem_exactDelSet.mp hu') with ⟨_, _, hsub'⟩
  have hlen : u.length = u'.length := by
    have h1 : u.length = (x ++ y).length - s := (mem_exactDelSet.mp hu).2.1
    have h2 : u'.length = (x ++ y).length - s := (mem_exactDelSet.mp hu').2.1
    exact h1.trans h2.symm
  have hk := phi_k_eq x y σ hsub hsub' hlen heq
  set u₁ := (leftSplit x u).1
  set u₂ := (leftSplit x u).2
  set u₁' := (leftSplit x u').1
  set u₂' := (leftSplit x u').2
  have hcu : u₁ ++ u₂ = u := by simpa [u₁, u₂] using leftSplit_concat x u
  have hcu' : u₁' ++ u₂' = u' := by simpa [u₁', u₂'] using leftSplit_concat x u'
  have hlen1 : u₁.length = u₁'.length := hk
  have hphi : u₁ ++ [σ] ++ u₂ = u₁' ++ [σ] ++ u₂' := by
    simpa [phi, u₁, u₂, u₁', u₂'] using heq
  have hsame1 : u₁ = u₁' := by
    have hc := congrArg (List.take u₁.length) hphi
    have h1 : List.take u₁.length (u₁ ++ [σ] ++ u₂) = u₁ := by simp [List.take_left]
    have h2 : List.take u₁.length (u₁' ++ [σ] ++ u₂') = u₁' := by
      rw [hlen1]
      simp [List.take_left]
    rw [h1, h2] at hc
    exact hc
  have hsame2 : u₂ = u₂' := by
    have h := hphi
    rw [hsame1] at h
    simp only [List.append_assoc] at h
    have h1 := List.append_cancel_left h
    have h2 := List.append_cancel_left h1
    simpa using h2
  rw [← hcu, ← hcu', hsame1, hsame2]

theorem prove_claim_1 : Audit.A9266.claim_1 := by
  intro q s x y σ
  apply Finset.card_le_card_of_injOn (phi x σ)
  · intro u hu
    exact phi_mem x y σ hu
  · intro u hu u' hu' heq
    exact phi_inj x y σ hu hu' heq

end Sub.S9687
