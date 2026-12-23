import Mathlib
import Audit.A8019

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9489

open Audit.A8019

lemma runFalseZeros (i : ℕ) (w : Bits) :
    run false (zeros i ++ w) = i + run false w := by
  induction i with
  | zero => simp [zeros]
  | succ i ih =>
    have h : zeros (i + 1) ++ w = false :: (zeros i ++ w) := by
      simp [zeros, List.replicate_succ]
    rw [h]
    show run false (false :: (zeros i ++ w)) = i + 1 + run false w
    change run false (zeros i ++ w) + 1 = i + 1 + run false w
    omega

lemma runTrueOnes (j : ℕ) (w : Bits) :
    run true (ones j ++ w) = j + run true w := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
    have h : ones (j + 1) ++ w = true :: (ones j ++ w) := by
      simp [ones, List.replicate_succ]
    rw [h]
    show run true (true :: (ones j ++ w)) = j + 1 + run true w
    change run true (ones j ++ w) + 1 = j + 1 + run true w
    omega

lemma runFalseOnesAppend {j : ℕ} (hj : 1 ≤ j) (w : Bits) :
    run false (ones j ++ w) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h : ones (k + 1) ++ w = true :: (ones k ++ w) := by
    simp [ones, List.replicate_succ]
  rw [h]
  simp [run]

lemma runTrueOfHead {u : Bits} (h : u = [] ∨ u.head? = some false) :
    run true u = 0 := by
  rcases h with rfl | h
  · rfl
  · obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
    simp [run]

lemma cell_ij {n i j : ℕ} {w : Bits} (hj : 1 ≤ j)
    (h : w ∈ cellSet n i j) :
    run false w = i ∧ run true (w.drop i) = j := by
  obtain ⟨u, hu, rfl⟩ := h
  change run false (chunk i j ++ u) = i ∧
    run true ((chunk i j ++ u).drop i) = j
  obtain ⟨huW, huhead⟩ := hu
  have hulen : u.length = n - i - j := huW.1
  have hhead : u = [] ∨ u.head? = some false := by
    rcases huhead with hd | hd
    · left
      have hlen0 : u.length = 0 := by rw [hulen, hd]
      exact List.eq_nil_of_length_eq_zero hlen0
    · right
      exact hd
  constructor
  · have h1 : chunk i j ++ u = zeros i ++ (ones j ++ u) := by
      simp [chunk, List.append_assoc]
    rw [h1, runFalseZeros, runFalseOnesAppend hj]
    simp
  · have h2 : (chunk i j ++ u).drop i = ones j ++ u := by
      have h3 : chunk i j ++ u = zeros i ++ (ones j ++ u) := by
        simp [chunk, List.append_assoc]
      rw [h3]
      have hlen : (zeros i).length = i := by simp [zeros]
      have hdrop := List.drop_left (l₁ := zeros i) (l₂ := ones j ++ u)
      rwa [hlen] at hdrop
    rw [h2, runTrueOnes, runTrueOfHead hhead]
    simp

lemma cell_disjoint {n i j i' j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hne : (i, j) ≠ (i', j')) :
    Disjoint (cellSet n i j) (cellSet n i' j') := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  apply hne
  obtain ⟨h1, h2⟩ := cell_ij hj hw
  obtain ⟨h3, h4⟩ := cell_ij hj' hw'
  have hi : i = i' := by rw [← h1, ← h3]
  have hjj : j = j' := by
    rw [← h2, ← h4, hi]
  exact Prod.ext hi hjj

lemma cell_disjoint_auto {n i j i' j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (h : i + j ≠ i' + j' ∨ j ≠ j') :
    Disjoint (cellSet n i j) (cellSet n i' j') := by
  apply cell_disjoint hj hj'
  intro heq
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  simp only at hfst hsnd
  rcases h with h | h
  · exact h (by omega)
  · exact h hsnd

lemma disj_union_left {A B C : Set Bits} (hA : Disjoint A C)
    (hB : Disjoint B C) : Disjoint (A ∪ B) C := by
  apply Set.disjoint_left.mpr
  rintro w (hw | hw) hwC
  · exact Set.disjoint_left.mp hA hw hwC
  · exact Set.disjoint_left.mp hB hw hwC

lemma disj_union_right {A B C : Set Bits} (hB : Disjoint A B)
    (hC : Disjoint A C) : Disjoint A (B ∪ C) := by
  apply Set.disjoint_left.mpr
  rintro w hw (hwB | hwC)
  · exact Set.disjoint_left.mp hB hw hwB
  · exact Set.disjoint_left.mp hC hw hwC

def bandSet (n s a t : ℕ) : Set Bits :=
  {w | (∃ j, a ≤ j ∧ j < a + 2 * t - 1 ∧ w ∈ cellSet n (s - 1 - j) j) ∨
    (∃ j, a ≤ j ∧ j < a + 2 * t ∧ w ∈ cellSet n (s - j) j)}

lemma cell_disjoint_band {n s a t i j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hout : j < a ∨ a + 2 * t ≤ j) :
    Disjoint (cellSet n i j) (bandSet n s a t) := by
  apply Set.disjoint_left.mpr
  intro w hw hwband
  obtain ⟨h1, h2⟩ := cell_ij hj hw
  rcases hwband with ⟨j', hj'1, hj'2, hw'⟩ | ⟨j', hj'1, hj'2, hw'⟩
  · have hj'pos : 1 ≤ j' := by omega
    obtain ⟨h3, h4⟩ := cell_ij hj'pos hw'
    have hjeq : j = j' := by
      have hi : i = s - 1 - j' := by rw [← h1, ← h3]
      rw [← h2, ← h4, hi]
    omega
  · have hj'pos : 1 ≤ j' := by omega
    obtain ⟨h3, h4⟩ := cell_ij hj'pos hw'
    have hjeq : j = j' := by
      have hi : i = s - j' := by rw [← h1, ← h3]
      rw [← h2, ← h4, hi]
    omega

lemma band_disjoint_cell {n s a t i j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hout : j < a ∨ a + 2 * t ≤ j) :
    Disjoint (bandSet n s a t) (cellSet n i j) :=
  (cell_disjoint_band ha hj hout).symm

lemma eBlockRev {n s j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hjs : j < s) (hsn : s ≤ n) :
    ∃ L, withEnds (cellSet n (s - 1 - j) j) L
      (chunk (s - 1 - j) j ++ star001 (n - s + 1))
      (chunk (s - 1 - j) j ++ initial (n - s + 1)) := by
  have h := cellEnds (n := n) (i := s - 1 - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (s - 1 - j) - j = n - s + 1 by omega] at h
  exact ⟨_, reversed h⟩

lemma eBlockFwd {n s j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hjs : j < s) (hsn : s ≤ n) :
    ∃ L, withEnds (cellSet n (s - 1 - j) j) L
      (chunk (s - 1 - j) j ++ initial (n - s + 1))
      (chunk (s - 1 - j) j ++ star001 (n - s + 1)) := by
  have h := cellEnds (n := n) (i := s - 1 - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (s - 1 - j) - j = n - s + 1 by omega] at h
  exact ⟨_, h⟩

lemma dBlockRev {n s j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hjs : j < s) (hsn : s ≤ n) :
    ∃ L, withEnds (cellSet n (s - j) j) L
      (chunk (s - j) j ++ star001 (n - s))
      (chunk (s - j) j ++ initial (n - s)) := by
  have h := cellEnds (n := n) (i := s - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (s - j) - j = n - s by omega] at h
  exact ⟨_, reversed h⟩

lemma dBlockFwd {n s j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hjs : j < s) (hsn : s ≤ n) :
    ∃ L, withEnds (cellSet n (s - j) j) L
      (chunk (s - j) j ++ initial (n - s))
      (chunk (s - j) j ++ star001 (n - s)) := by
  have h := cellEnds (n := n) (i := s - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (s - j) - j = n - s by omega] at h
  exact ⟨_, h⟩

lemma lineE {s j : ℕ} (h : j + 1 < s) (w : Bits) :
    hdist (chunk (s - 1 - j) j ++ w)
      (chunk (s - 1 - (j + 1)) (j + 1) ++ w) = 1 := by
  have hstep := lineStep (s - 2 - j) j w
  rwa [show s - 2 - j + 1 = s - 1 - j by omega,
    show s - 2 - j = s - 1 - (j + 1) by omega] at hstep

lemma lineD {s j : ℕ} (h : j < s) (w : Bits) :
    hdist (chunk (s - (j + 1)) (j + 1) ++ w)
      (chunk (s - j) j ++ w) = 1 := by
  have hstep := lineStep (s - j - 1) j w
  rw [show s - j - 1 + 1 = s - j by omega,
    show s - j - 1 = s - (j + 1) by omega] at hstep
  rw [hsymm]
  exact hstep

lemma colED {n s j : ℕ} (h : j < s) :
    hdist (chunk (s - 1 - j) j ++ initial (n - s + 1))
      (chunk (s - (j + 1)) (j + 1) ++ star001 (n - s)) = 1 := by
  have hstep := columnStep (s - 1 - j) j (n - s)
  rw [show s - (j + 1) = s - 1 - j by omega, hsymm]
  exact hstep

lemma bandSet_one {n s a : ℕ} :
    bandSet n s a 1 =
      cellSet n (s - 1 - a) a ∪ cellSet n (s - (a + 1)) (a + 1) ∪
        cellSet n (s - a) a := by
  ext w
  constructor
  · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
    · have hja : j = a := by omega
      subst hja
      exact Or.inl (Or.inl hw)
    · by_cases hja : j = a
      · subst hja
        exact Or.inr hw
      · have hja1 : j = a + 1 := by omega
        subst hja1
        exact Or.inl (Or.inr hw)
  · rintro ((hw | hw) | hw)
    · exact Or.inl ⟨a, le_refl a, by omega, hw⟩
    · exact Or.inr ⟨a + 1, by omega, by omega, hw⟩
    · exact Or.inr ⟨a, le_refl a, by omega, hw⟩

lemma bandSet_succ {n s a t : ℕ} (ht : 1 ≤ t) :
    bandSet n s a (t + 1) =
      cellSet n (s - 1 - a) a ∪ cellSet n (s - 1 - (a + 1)) (a + 1) ∪
        bandSet n s (a + 2) t ∪ cellSet n (s - (a + 1)) (a + 1) ∪
        cellSet n (s - a) a := by
  ext w
  constructor
  · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
    · by_cases hja : j = a
      · subst hja
        exact Or.inl (Or.inl (Or.inl (Or.inl hw)))
      · by_cases hja1 : j = a + 1
        · subst hja1
          exact Or.inl (Or.inl (Or.inl (Or.inr hw)))
        · exact Or.inl (Or.inl (Or.inr
            (Or.inl ⟨j, by omega, by omega, hw⟩)))
    · by_cases hja : j = a
      · subst hja
        exact Or.inr hw
      · by_cases hja1 : j = a + 1
        · subst hja1
          exact Or.inl (Or.inr hw)
        · exact Or.inl (Or.inl (Or.inr
            (Or.inr ⟨j, by omega, by omega, hw⟩)))
  · rintro ((((hw | hw) | hw) | hw) | hw)
    · exact Or.inl ⟨a, le_refl a, by omega, hw⟩
    · exact Or.inl ⟨a + 1, by omega, by omega, hw⟩
    · rcases hw with ⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩
      · exact Or.inl ⟨j, by omega, by omega, hw⟩
      · exact Or.inr ⟨j, by omega, by omega, hw⟩
    · exact Or.inr ⟨a + 1, by omega, by omega, hw⟩
    · exact Or.inr ⟨a, le_refl a, by omega, hw⟩

lemma pair_ne_snd {i j i' j' : ℕ} (h : j ≠ j') : (i, j) ≠ (i', j') := by
  intro heq
  apply h
  exact congrArg Prod.snd heq

lemma band_spec {n s : ℕ} {Z : ℕ → Code} (prev : prevZ n Z) (hsn : s ≤ n) :
    ∀ t a : ℕ, 1 ≤ t → Odd a → 2 * (a + 2 * t - 1) < s →
      possible (bandSet n s a t)
        (chunk (s - 1 - a) a ++ star001 (n - s + 1))
        (chunk (s - a) a ++ star001 (n - s)) := by
  intro t
  induction t with
  | zero =>
    intro a ht
    omega
  | succ t ih =>
    intro a _ haodd hcond
    obtain ⟨k, hk⟩ := haodd
    have ha1 : 1 ≤ a := by omega
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      obtain ⟨L1, h1⟩ := eBlockRev prev ha1 (by omega) hsn
      obtain ⟨L2, h2⟩ := dBlockRev prev (by omega : 1 ≤ a + 1) (by omega) hsn
      obtain ⟨L3, h3⟩ := dBlockFwd prev ha1 (by omega) hsn
      refine ⟨L1 ++ L2 ++ L3, ?_⟩
      rw [bandSet_one]
      refine combineCodes (combineCodes h1 h2 ?_ ?_) h3 ?_ ?_
      · exact cell_disjoint ha1 (by omega) (pair_ne_snd (by omega))
      · exact colED (by omega)
      · apply disj_union_left
        · exact cell_disjoint ha1 ha1 (by
            intro heq
            have hfst := congrArg Prod.fst heq
            simp only at hfst
            omega)
        · exact cell_disjoint (by omega) ha1 (pair_ne_snd (by omega))
      · exact lineD (by omega) (initial (n - s))
    · obtain ⟨L1, h1⟩ := eBlockRev prev ha1 (by omega) hsn
      obtain ⟨L2, h2⟩ := eBlockFwd prev (by omega : 1 ≤ a + 1) (by omega) hsn
      obtain ⟨Lm, hm⟩ := ih (a + 2) htpos ⟨k + 1, by omega⟩ (by omega)
      obtain ⟨L4, h4⟩ := dBlockRev prev (by omega : 1 ≤ a + 1) (by omega) hsn
      obtain ⟨L5, h5⟩ := dBlockFwd prev ha1 (by omega) hsn
      refine ⟨L1 ++ L2 ++ Lm ++ L4 ++ L5, ?_⟩
      rw [bandSet_succ htpos]
      refine combineCodes
        (combineCodes
          (combineCodes
            (combineCodes h1 h2 ?_ ?_) hm ?_ ?_) h4 ?_ ?_) h5 ?_ ?_
      · exact cell_disjoint ha1 (by omega) (pair_ne_snd (by omega))
      · exact lineE (by omega) (initial (n - s + 1))
      · apply disj_union_left
        · exact cell_disjoint_band (by omega) ha1 (Or.inl (by omega))
        · exact cell_disjoint_band (by omega) (by omega) (Or.inl (by omega))
      · exact lineE (by omega) (star001 (n - s + 1))
      · apply disj_union_left
        · apply disj_union_left
          · exact cell_disjoint ha1 (by omega) (pair_ne_snd (by omega))
          · exact cell_disjoint (by omega) (by omega) (by
              intro heq
              have hfst := congrArg Prod.fst heq
              simp only at hfst
              omega)
        · exact band_disjoint_cell (by omega) (by omega) (Or.inl (by omega))
      · exact lineD (by omega) (star001 (n - s))
      · apply disj_union_left
        · apply disj_union_left
          · apply disj_union_left
            · exact cell_disjoint ha1 ha1 (by
                intro heq
                have hfst := congrArg Prod.fst heq
                simp only at hfst
                omega)
            · exact cell_disjoint (by omega) ha1 (pair_ne_snd (by omega))
          · exact band_disjoint_cell (by omega) ha1 (Or.inl (by omega))
        · exact cell_disjoint (by omega) ha1 (pair_ne_snd (by omega))
      · exact lineD (by omega) (initial (n - s))

def band3Set (n a t : ℕ) : Set Bits :=
  {w | (∃ j, a ≤ j ∧ j < a + 2 * t - 1 ∧ w ∈ cellSet n (n - 2 - j) j) ∨
    (∃ j, a ≤ j ∧ j < a + 2 * t ∧ w ∈ cellSet n (n - 1 - j) j) ∨
    (∃ j, a ≤ j ∧ j < a + 2 * t ∧ w ∈ cellSet n (n - j) j)}

lemma cell_disjoint_band3 {n a t i j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hout : j < a ∨ a + 2 * t ≤ j) :
    Disjoint (cellSet n i j) (band3Set n a t) := by
  apply Set.disjoint_left.mpr
  intro w hw hwband
  obtain ⟨h1, h2⟩ := cell_ij hj hw
  rcases hwband with ⟨j', hj'1, hj'2, hw'⟩ | ⟨j', hj'1, hj'2, hw'⟩ |
    ⟨j', hj'1, hj'2, hw'⟩
  · obtain ⟨h3, h4⟩ := cell_ij (by omega) hw'
    have hjeq : j = j' := by
      have hi : i = n - 2 - j' := by rw [← h1, ← h3]
      rw [← h2, ← h4, hi]
    omega
  · obtain ⟨h3, h4⟩ := cell_ij (by omega) hw'
    have hjeq : j = j' := by
      have hi : i = n - 1 - j' := by rw [← h1, ← h3]
      rw [← h2, ← h4, hi]
    omega
  · obtain ⟨h3, h4⟩ := cell_ij (by omega) hw'
    have hjeq : j = j' := by
      have hi : i = n - j' := by rw [← h1, ← h3]
      rw [← h2, ← h4, hi]
    omega

lemma band3_disjoint_cell {n a t i j : ℕ} (ha : 1 ≤ a) (hj : 1 ≤ j)
    (hout : j < a ∨ a + 2 * t ≤ j) :
    Disjoint (band3Set n a t) (cellSet n i j) :=
  (cell_disjoint_band3 ha hj hout).symm

lemma cBlock {n j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hj2 : j + 2 ≤ n) :
    ∃ L, withEnds (cellSet n (n - 2 - j) j) L
      (chunk (n - 2 - j) j ++ zeros 2) (chunk (n - 2 - j) j ++ zeros 2) := by
  have h := cellEnds (n := n) (i := n - 2 - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (n - 2 - j) - j = 2 by omega,
    show initial 2 = zeros 2 by decide,
    show star001 2 = zeros 2 by decide] at h
  exact ⟨_, h⟩

lemma bBlock {n j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hj2 : j + 1 ≤ n) :
    ∃ L, withEnds (cellSet n (n - 1 - j) j) L
      (chunk (n - 1 - j) j ++ [false]) (chunk (n - 1 - j) j ++ [false]) := by
  have h := cellEnds (n := n) (i := n - 1 - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (n - 1 - j) - j = 1 by omega,
    show initial 1 = [false] by decide,
    show star001 1 = [false] by decide] at h
  exact ⟨_, h⟩

lemma aBlock {n j : ℕ} {Z : ℕ → Code} (prev : prevZ n Z)
    (hj : 1 ≤ j) (hj2 : j ≤ n) :
    ∃ L, withEnds (cellSet n (n - j) j) L
      (chunk (n - j) j) (chunk (n - j) j) := by
  have h := cellEnds (n := n) (i := n - j) (j := j) (Z := Z) prev hj (by omega)
  rw [show n - (n - j) - j = 0 by omega,
    show initial 0 = [] from rfl, show star001 0 = [] from rfl] at h
  simp only [List.append_nil] at h
  exact ⟨_, h⟩

lemma lineC {n j : ℕ} (h : j + 3 ≤ n) :
    hdist (chunk (n - 2 - j) j ++ zeros 2)
      (chunk (n - 2 - (j + 1)) (j + 1) ++ zeros 2) = 1 := by
  have hstep := lineStep (n - 3 - j) j (zeros 2)
  rwa [show n - 3 - j + 1 = n - 2 - j by omega,
    show n - 3 - j = n - 2 - (j + 1) by omega] at hstep

lemma colAB {n j : ℕ} :
    hdist (chunk (n - (j + 1)) (j + 1))
      (chunk (n - 1 - j) j ++ [false]) = 1 := by
  have hstep := columnStep (n - 1 - j) j 0
  rw [show n - (j + 1) = n - 1 - j by omega]
  simpa [star001, initial] using hstep

lemma colCB {n j : ℕ} :
    hdist (chunk (n - 2 - j) j ++ zeros 2)
      (chunk (n - 1 - (j + 1)) (j + 1) ++ [false]) = 1 := by
  have hstep := columnStep (n - 2 - j) j 1
  rw [show n - 1 - (j + 1) = n - 2 - j by omega, hsymm]
  simpa [show star001 1 = [false] by decide,
    show initial 2 = zeros 2 by decide] using hstep

lemma band3Set_one {n a : ℕ} :
    band3Set n a 1 =
      cellSet n (n - 2 - a) a ∪ cellSet n (n - 1 - (a + 1)) (a + 1) ∪
        cellSet n (n - 1 - a) a ∪ cellSet n (n - (a + 1)) (a + 1) ∪
        cellSet n (n - a) a := by
  ext w
  constructor
  · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
    · have hja : j = a := by omega
      subst hja
      exact Or.inl (Or.inl (Or.inl (Or.inl hw)))
    · by_cases hja : j = a
      · subst hja
        exact Or.inl (Or.inl (Or.inr hw))
      · have hja1 : j = a + 1 := by omega
        subst hja1
        exact Or.inl (Or.inl (Or.inl (Or.inr hw)))
    · by_cases hja : j = a
      · subst hja
        exact Or.inr hw
      · have hja1 : j = a + 1 := by omega
        subst hja1
        exact Or.inl (Or.inr hw)
  · rintro ((((hw | hw) | hw) | hw) | hw)
    · exact Or.inl ⟨a, le_refl a, by omega, hw⟩
    · exact Or.inr (Or.inl ⟨a + 1, by omega, by omega, hw⟩)
    · exact Or.inr (Or.inl ⟨a, le_refl a, by omega, hw⟩)
    · exact Or.inr (Or.inr ⟨a + 1, by omega, by omega, hw⟩)
    · exact Or.inr (Or.inr ⟨a, le_refl a, by omega, hw⟩)

lemma band3Set_succ {n a t : ℕ} (ht : 1 ≤ t) :
    band3Set n a (t + 1) =
      cellSet n (n - 2 - a) a ∪ cellSet n (n - 2 - (a + 1)) (a + 1) ∪
        band3Set n (a + 2) t ∪ cellSet n (n - 1 - (a + 1)) (a + 1) ∪
        cellSet n (n - 1 - a) a ∪ cellSet n (n - (a + 1)) (a + 1) ∪
        cellSet n (n - a) a := by
  ext w
  constructor
  · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
    · by_cases hja : j = a
      · subst hja
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hw)))))
      · by_cases hja1 : j = a + 1
        · subst hja1
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hw)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Or.inl ⟨j, by omega, by omega, hw⟩)))))
    · by_cases hja : j = a
      · subst hja
        exact Or.inl (Or.inl (Or.inr hw))
      · by_cases hja1 : j = a + 1
        · subst hja1
          exact Or.inl (Or.inl (Or.inl (Or.inr hw)))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Or.inr (Or.inl ⟨j, by omega, by omega, hw⟩))))))
    · by_cases hja : j = a
      · subst hja
        exact Or.inr hw
      · by_cases hja1 : j = a + 1
        · subst hja1
          exact Or.inl (Or.inr hw)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Or.inr (Or.inr ⟨j, by omega, by omega, hw⟩))))))
  · rintro ((((((hw | hw) | hw) | hw) | hw) | hw) | hw)
    · exact Or.inl ⟨a, le_refl a, by omega, hw⟩
    · exact Or.inl ⟨a + 1, by omega, by omega, hw⟩
    · rcases hw with ⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩
      · exact Or.inl ⟨j, by omega, by omega, hw⟩
      · exact Or.inr (Or.inl ⟨j, by omega, by omega, hw⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, by omega, hw⟩)
    · exact Or.inr (Or.inl ⟨a + 1, by omega, by omega, hw⟩)
    · exact Or.inr (Or.inl ⟨a, le_refl a, by omega, hw⟩)
    · exact Or.inr (Or.inr ⟨a + 1, by omega, by omega, hw⟩)
    · exact Or.inr (Or.inr ⟨a, le_refl a, by omega, hw⟩)

lemma band3_spec {n : ℕ} {Z : ℕ → Code} (prev : prevZ n Z) :
    ∀ t a : ℕ, 1 ≤ t → Odd a → 2 * (a + 2 * t - 1) < n →
      possible (band3Set n a t)
        (chunk (n - 2 - a) a ++ zeros 2) (chunk (n - a) a) := by
  intro t
  induction t with
  | zero =>
    intro a ht
    omega
  | succ t ih =>
    intro a _ haodd hcond
    obtain ⟨k, hk⟩ := haodd
    have ha1 : 1 ≤ a := by omega
    have hdisj : ∀ {A B : Set Bits}, Disjoint A B → Disjoint A B := fun h => h
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · subst ht0
      obtain ⟨L1, h1⟩ := cBlock prev ha1 (by omega)
      obtain ⟨L2, h2⟩ := bBlock prev (by omega : 1 ≤ a + 1) (by omega)
      obtain ⟨L3, h3⟩ := bBlock prev ha1 (by omega)
      obtain ⟨L4, h4⟩ := aBlock prev (by omega : 1 ≤ a + 1) (by omega)
      obtain ⟨L5, h5⟩ := aBlock prev ha1 (by omega)
      refine ⟨L1 ++ L2 ++ L3 ++ L4 ++ L5, ?_⟩
      rw [band3Set_one]
      refine combineCodes
        (combineCodes
          (combineCodes
            (combineCodes h1 h2 ?_ ?_) h3 ?_ ?_) h4 ?_ ?_) h5 ?_ ?_
      · exact cell_disjoint ha1 (by omega) (pair_ne_snd (by omega))
      · exact colCB
      · exact (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega)))
      · exact lineD (s := n - 1) (by omega) [false]
      · exact (disj_union_left (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega))) (cell_disjoint_auto (by omega) (by omega) (by omega)))
      · rw [hsymm]
        exact colAB
      · exact (disj_union_left (disj_union_left (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega))) (cell_disjoint_auto (by omega) (by omega) (by omega))) (cell_disjoint_auto (by omega) (by omega) (by omega)))
      · simpa using lineD (s := n) (j := a) (by omega) ([] : Bits)
    · obtain ⟨L1, h1⟩ := cBlock prev ha1 (by omega)
      obtain ⟨L2, h2⟩ := cBlock prev (by omega : 1 ≤ a + 1) (by omega)
      obtain ⟨Lm, hm⟩ := ih (a + 2) htpos ⟨k + 1, by omega⟩ (by omega)
      obtain ⟨L4, h4⟩ := bBlock prev (by omega : 1 ≤ a + 1) (by omega)
      obtain ⟨L5, h5⟩ := bBlock prev ha1 (by omega)
      obtain ⟨L6, h6⟩ := aBlock prev (by omega : 1 ≤ a + 1) (by omega)
      obtain ⟨L7, h7⟩ := aBlock prev ha1 (by omega)
      refine ⟨L1 ++ L2 ++ Lm ++ L4 ++ L5 ++ L6 ++ L7, ?_⟩
      rw [band3Set_succ htpos]
      refine combineCodes
        (combineCodes
          (combineCodes
            (combineCodes
              (combineCodes
                (combineCodes h1 h2 ?_ ?_) hm ?_ ?_) h4 ?_ ?_) h5 ?_ ?_)
            h6 ?_ ?_) h7 ?_ ?_
      · exact cell_disjoint ha1 (by omega) (pair_ne_snd (by omega))
      · exact lineC (by omega)
      · exact (disj_union_left (cell_disjoint_band3 (by omega) (by omega) (Or.inl (by omega))) (cell_disjoint_band3 (by omega) (by omega) (Or.inl (by omega))))
      · convert lineC (n := n) (j := a + 1) (by omega) using 2 <;> omega
      · exact (disj_union_left (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega))) (band3_disjoint_cell (by omega) (by omega) (Or.inl (by omega))))
      · exact colAB
      · exact (disj_union_left (disj_union_left (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega))) (band3_disjoint_cell (by omega) (by omega) (Or.inl (by omega)))) (cell_disjoint_auto (by omega) (by omega) (by omega)))
      · exact lineD (s := n - 1) (by omega) [false]
      · exact (disj_union_left (disj_union_left (disj_union_left (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega))) (band3_disjoint_cell (by omega) (by omega) (Or.inl (by omega)))) (cell_disjoint_auto (by omega) (by omega) (by omega))) (cell_disjoint_auto (by omega) (by omega) (by omega)))
      · rw [hsymm]
        exact colAB
      · exact (disj_union_left (disj_union_left (disj_union_left (disj_union_left (disj_union_left (cell_disjoint_auto (by omega) (by omega) (by omega)) (cell_disjoint_auto (by omega) (by omega) (by omega))) (band3_disjoint_cell (by omega) (by omega) (Or.inl (by omega)))) (cell_disjoint_auto (by omega) (by omega) (by omega))) (cell_disjoint_auto (by omega) (by omega) (by omega))) (cell_disjoint_auto (by omega) (by omega) (by omega)))
      · simpa using lineD (s := n) (j := a) (by omega) ([] : Bits)


theorem prove_claim_14 : claim_14 := by
  intro n r hr4 hr3 hrn Z prev
  obtain ⟨k, hk⟩ : ∃ k, r = 4 * k + 1 := ⟨r / 4, by omega⟩
  have hk1 : 1 ≤ k := by omega
  constructor
  · intro _
    have hband := band_spec prev hrn k 1 hk1 ⟨0, rfl⟩ (by omega)
    have hset : bandSet n r 1 k = diagonal n r ∪ diagonal n (r - 1) := by
      ext w
      constructor
      · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
        · exact Or.inr ⟨j, h1, by omega, hw⟩
        · exact Or.inl ⟨j, h1, by omega, hw⟩
      · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
        · exact Or.inr ⟨j, h1, by omega, hw⟩
        · exact Or.inl ⟨j, h1, by omega, hw⟩
    rw [hset] at hband
    rwa [show r - 1 - 1 = r - 2 by omega] at hband
  · intro hr
    have hn : n = 4 * k + 2 := by omega
    have hband := band3_spec prev k 1 hk1 ⟨0, rfl⟩ (by omega)
    have hset : band3Set n 1 k =
        diagonal n n ∪ diagonal n (n - 1) ∪ diagonal n (n - 2) := by
      ext w
      constructor
      · rintro (⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩)
        · exact Or.inr ⟨j, h1, by omega, hw⟩
        · exact Or.inl (Or.inr ⟨j, h1, by omega, hw⟩)
        · exact Or.inl (Or.inl ⟨j, h1, by omega, hw⟩)
      · rintro ((⟨j, h1, h2, hw⟩ | ⟨j, h1, h2, hw⟩) | ⟨j, h1, h2, hw⟩)
        · exact Or.inr (Or.inr ⟨j, h1, by omega, hw⟩)
        · exact Or.inr (Or.inl ⟨j, h1, by omega, hw⟩)
        · exact Or.inl ⟨j, h1, by omega, hw⟩
    rw [hset] at hband
    rwa [show n - 2 - 1 = n - 3 by omega] at hband

end Sub.S9489
