import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Prod.Lex.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11447

variable {n m : ℕ}

-- A assigns each indivisible good to exactly one player.
def efxBundle (A : Fin m → Fin n) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun g => A g = i)

-- The same priority permutation breaks utility ties in both allocations.
def efxKey (tie : Fin n ≃ Fin n) (u : Fin n → ℝ) (i : Fin n) : ℝ ×ₗ Fin n :=
  toLex (u i, tie i)

-- Zero-based position in the increasing order of the keys.
noncomputable def efxRank (tie : Fin n ≃ Fin n) (u : Fin n → ℝ) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => efxKey tie u k < efxKey tie u i)).card

-- Compare utilities u,w and bundle sizes a,b at corresponding positions.
def efxImproves (tie : Fin n ≃ Fin n) (u w : Fin n → ℝ) (a b : Fin n → ℕ) : Prop :=
  ∃ i j, efxRank tie u i = efxRank tie w j ∧
    (∀ k l, efxRank tie u k < efxRank tie u i → efxRank tie u k = efxRank tie w l →
      u k = w l ∧ a k = b l) ∧
    (u i < w j ∨ (u i = w j ∧ a i < b j))

-- The shared normalized monotone valuation is nonnegative since ∅ ⊆ S for every S.
-- [REPAIR] SAFE_GENERALIZATION: Allow zero players or goods as well. The EFX conclusion is then vacuous.
def claim_1 : Prop :=
  ∀ (n m : ℕ) (v : Finset (Fin m) → ℝ) (tie : Fin n ≃ Fin n) (A : Fin m → Fin n),
    v ∅ = 0 → Monotone v →
    (∀ B : Fin m → Fin n,
      ¬ efxImproves tie (fun i => v (efxBundle A i)) (fun i => v (efxBundle B i))
        (fun i => (efxBundle A i).card) (fun i => (efxBundle B i).card)) →
    ∀ i j : Fin n, ∀ g ∈ efxBundle A j, v ((efxBundle A j).erase g) ≤ v (efxBundle A i)

theorem efxRank_lt {tie : Fin n ≃ Fin n} {u : Fin n → ℝ} {i j : Fin n} :
    efxRank tie u i < efxRank tie u j ↔ efxKey tie u i < efxKey tie u j := by
  unfold efxRank
  constructor
  · intro h
    by_contra hnot
    apply h.not_ge
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hk', hl⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk', hl.trans_le (le_of_not_gt hnot)⟩
  · intro h
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨hk', hl⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk', hl.trans h⟩
    · intro hs
      have hi := hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact (lt_irrefl _) (Finset.mem_filter.mp hi).2

theorem efxRank_injective (tie : Fin n ≃ Fin n) (u : Fin n → ℝ) :
    Function.Injective (efxRank tie u) := by
  intro i j h
  have he : efxKey tie u i = efxKey tie u j := by
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
    · exact fun hl => (efxRank_lt.mpr hl).ne h.symm
    · exact fun hl => (efxRank_lt.mpr hl).ne h
  exact tie.injective (congrArg (fun x : ℝ ×ₗ Fin n => (ofLex x).2) he)

-- Every rank is in [0,n), so injectivity also fills every position.
theorem efxRank_match (tie : Fin n ≃ Fin n) (u w : Fin n → ℝ) (i : Fin n) :
    ∃ j, efxRank tie u i = efxRank tie w j := by
  have bound (f : Fin n → ℝ) (k : Fin n) : efxRank tie f k < n := by
    have hk : k ∉ Finset.univ.filter (fun l => efxKey tie f l < efxKey tie f k) := by
      simp
    simpa only [efxRank, Fintype.card_fin] using Finset.card_lt_univ_of_notMem hk
  let r : Fin n → Fin n := fun k => ⟨efxRank tie w k, bound w k⟩
  have hr : Function.Injective r := by
    intro k l h
    exact efxRank_injective tie w (congrArg Fin.val h)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hr ⟨efxRank tie u i, bound u i⟩
  exact ⟨j, congrArg Fin.val hj.symm⟩

-- A witness p provides a player even when no positivity of n was assumed.
theorem efxLastMin (tie : Fin n ≃ Fin n) (u : Fin n → ℝ) (p : Fin n) :
    ∃ i, (∀ k, u i ≤ u k) ∧ (∀ k, u k = u i → efxRank tie u k ≤ efxRank tie u i) := by
  obtain ⟨q, _, hq⟩ :=
    Finset.exists_min_image Finset.univ u ⟨p, Finset.mem_univ p⟩
  let s := Finset.univ.filter (fun k => u k = u q)
  have hq' : q ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image s (efxRank tie u) ⟨q, hq'⟩
  have he : u i = u q := (Finset.mem_filter.mp hi).2
  refine ⟨i, fun k => he.trans_le (hq k (Finset.mem_univ k)), ?_⟩
  intro k hk
  exact hm k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.trans he⟩)

-- The other minimum players keep their positions, even if i gains utility.
theorem efxGain (tie : Fin n ≃ Fin n) (u w : Fin n → ℝ) (a b : Fin n → ℕ) (i : Fin n)
    (hmin : ∀ k, u i ≤ u k)
    (hlast : ∀ k, u k = u i → efxRank tie u k ≤ efxRank tie u i)
    (hi : u i ≤ w i) (hsize : a i < b i)
    (hkeep : ∀ k, k ≠ i → u k = u i → u k = w k ∧ a k = b k)
    (hhigh : ∀ k, u i < u k → u i < w k) :
    efxImproves tie u w a b := by
  have early (k : Fin n) (hk : efxRank tie u k < efxRank tie u i) :
      u k = u i ∧ u k = w k ∧ a k = b k := by
    have he : u k = u i := le_antisymm
      (Prod.Lex.monotone_fst _ _ (efxRank_lt.mp hk).le) (hmin k)
    exact ⟨he, hkeep k (fun h => hk.ne (congrArg (efxRank tie u) h)) he⟩
  have same (k : Fin n) (hk : efxRank tie u k < efxRank tie u i) :
      efxRank tie u k = efxRank tie w k := by
    obtain ⟨hkmin, hkw, _⟩ := early k hk
    have hkkey : efxKey tie u k = efxKey tie w k := by
      unfold efxKey
      rw [hkw]
    unfold efxRank
    apply congrArg Finset.card
    apply Finset.ext
    intro l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hkkey]
    by_cases hl : l = i
    · subst l
      have hki := (efxRank_lt.mp hk).le
      have hgain : efxKey tie u i ≤ efxKey tie w i :=
        Prod.Lex.toLex_le_toLex'.mpr ⟨hi, fun _ => le_rfl⟩
      exact iff_of_false (not_lt.mpr hki) (not_lt.mpr (hki.trans hgain))
    rcases (hmin l).eq_or_lt with he | hgt
    · have hlkey : efxKey tie u l = efxKey tie w l := by
        unfold efxKey
        rw [(hkeep l hl he.symm).1]
      rw [hlkey]
    · have hu : efxKey tie u k < efxKey tie u l :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hkmin.trans_lt hgt))
      have hw : efxKey tie u k < efxKey tie w l :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hkmin.trans_lt (hhigh l hgt)))
      exact iff_of_false hu.not_gt hw.not_gt
  obtain ⟨j, hj⟩ := efxRank_match tie u w i
  refine ⟨i, j, hj, ?_, ?_⟩
  · intro k l hk hkl
    have he := efxRank_injective tie w ((same k hk).symm.trans hkl)
    subst l
    exact (early k hk).2
  · by_cases hji : j = i
    · subst j
      exact hi.eq_or_lt.elim (fun h => Or.inr ⟨h, hsize⟩) Or.inl
    rcases (hmin j).eq_or_lt with he | hgt
    · have hlt := lt_of_le_of_ne (hlast j he.symm)
        (fun h => hji (efxRank_injective tie u h))
      exact False.elim (hlt.ne ((same j hlt).trans hj.symm))
    · exact Or.inl (hhigh j hgt)

theorem prove_claim_1 : claim_1 := by
  intro n m v tie A _ hmono hmax p j g hg
  by_contra hnot
  let u := fun k => v (efxBundle A k)
  obtain ⟨i, hmin, hlast⟩ := efxLastMin tie u p
  have hrem : u i < v ((efxBundle A j).erase g) :=
    (hmin p).trans_lt (lt_of_not_ge hnot)
  have hj : u i < u j := hrem.trans_le (hmono (Finset.erase_subset g _))
  have hij : i ≠ j := fun h => hj.ne (congrArg u h)
  have howner : A g = j := (Finset.mem_filter.mp hg).2
  let B := fun x => if x = g then i else A x
  have hBi : efxBundle B i = insert g (efxBundle A i) := by
    apply Finset.ext
    intro x
    by_cases hx : x = g
    · subst x
      simp [efxBundle, B]
    · simp [efxBundle, B, hx]
  have hBk (k : Fin n) (hk : k ≠ i) : efxBundle B k = (efxBundle A k).erase g := by
    apply Finset.ext
    intro x
    by_cases hx : x = g
    · subst x
      simp [efxBundle, B, hk.symm]
    · simp [efxBundle, B, hx]
  have hrest (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : efxBundle B k = efxBundle A k := by
    rw [hBk k hki, Finset.erase_eq_of_notMem]
    exact fun h => hkj ((Finset.mem_filter.mp h).2.symm.trans howner)
  apply hmax B
  refine efxGain tie u (fun k => v (efxBundle B k)) _ _ i hmin hlast ?_ ?_ ?_ ?_
  · rw [hBi]
    exact hmono (Finset.subset_insert g _)
  · have hn : g ∉ efxBundle A i :=
      fun h => hij ((Finset.mem_filter.mp h).2.symm.trans howner)
    rw [hBi, Finset.card_insert_of_notMem hn]
    exact Nat.lt_succ_self _
  · intro k hki he
    have hkj : k ≠ j := fun h => hj.ne (he.symm.trans (congrArg u h))
    rw [hrest k hki hkj]
    exact ⟨rfl, rfl⟩
  · intro k hgt
    by_cases hkj : k = j
    · subst k
      rw [hBk j hij.symm]
      exact hrem
    · have hki : k ≠ i := fun h => hgt.ne (congrArg u h.symm)
      rw [hrest k hki hkj]
      exact hgt

end Audit.A11447
