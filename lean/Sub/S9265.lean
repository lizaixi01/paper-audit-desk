import Audit.A2694

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9265

open Audit.A2694
variable {d : ℕ}

def slab39 (T : Set (VecR d)) (i : Fin d) : Set (VecR d) :=
  {u | ∃ t ∈ T, 0 ≤ t i ∧ t i < 2 ∧ ∃ z : ℤ, u = stepBy i (2 * z) t}

theorem tiles39 {T : Set (VecR d)} (ht : tiles T) (i : Fin d) :
    tiles (slab39 T i) := by
  apply fromGrid i
  intro x
  obtain ⟨a, ha, hu⟩ := gridAt ht i x
  refine ⟨a, ?_, ?_⟩
  · rintro _ ⟨⟨t, ht', _, _, z, rfl⟩, h⟩
    obtain ⟨n, hn⟩ := ha t ⟨ht', fun j hj => by simpa [stepBy, hj] using h j hj⟩
    refine ⟨n + 2*z, ?_⟩
    simp only [stepBy, ite_true, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [hn, add_assoc]
  intro n
  let z := ⌊(a + n) / 2⌋
  have hz : (z : ℝ) ≤ (a+n)/2 := Int.floor_le _
  have hz' : (a+n)/2 < (z : ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨t, ⟨hc, he⟩, uniq⟩ := hu (n-2*z)
  push_cast at he
  refine ⟨stepBy i (2*z) t, ⟨⟨⟨t, hc.1, by linarith, by linarith, z, rfl⟩, ?_⟩, ?_⟩, ?_⟩
  · intro j hj
    simpa [stepBy, hj] using hc.2 j hj
  · simp only [stepBy, ite_true]
    linarith
  · rintro _ ⟨⟨⟨s, hs, hl, hr, w, rfl⟩, h⟩, hw⟩
    simp only [stepBy, ite_true] at hw
    have eq : w = z := by
      symm
      apply Int.floor_eq_iff.mpr
      constructor <;> linarith
    subst w
    have st : s = t := by
      apply uniq
      refine ⟨⟨hs, fun j hj => by simpa [stepBy, hj] using h j hj⟩, ?_⟩
      push_cast
      linarith
    rw [st]

theorem free39 {T : Set (VecR d)} (hf : freeT T) (i : Fin d) :
    freeT (slab39 T i) := by
  rintro _ ⟨a, ha, al, au, z, rfl⟩ _ ⟨b, hb, bl, bu, w, rfl⟩ ⟨j, h, e⟩
  apply hf a ha b hb
  refine ⟨j, ?_, ?_⟩
  · by_cases ji : j = i
    · subst j
      simp [stepBy] at h
      have le : -2 < a i - b i := by linarith
      have lt : a i - b i < 2 := by linarith
      have aux (m : ℤ) (hm : a i - b i = 2 * (m : ℝ) + 1) : |a i - b i| = 1 := by
        have h₁ : (-2 : ℝ) < m := by linarith
        have h₂ : (m : ℝ) < 1 := by linarith
        have l : -2 < m := by exact_mod_cast h₁
        have u : m < 1 := by exact_mod_cast h₂
        rcases show m = -1 ∨ m = 0 by omega with rfl | rfl <;> norm_num [hm]
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with hp | hn
      · apply aux (w-z)
        push_cast
        linarith
      · apply aux (w-z-1)
        push_cast
        linarith
    · simpa [stepBy, ji] using h
  · intro k hk
    have he := e k hk
    by_cases ki : k = i
    · subst k
      simp [stepBy] at he
      have l : (z:ℝ) - w < 1 := by linarith
      have u : (w:ℝ) - z < 1 := by linarith
      have z₁ : z - w < 1 := by exact_mod_cast l
      have z₂ : w - z < 1 := by exact_mod_cast u
      have : z = w := by omega
      subst z
      linarith
    · simpa [stepBy, ki] using he

theorem prove_claim_5 : Audit.A2694.claim_5 := by
  intro n _ no
  rintro ⟨T, ht, hf⟩
  apply no
  have aux (S : Finset (Fin n)) : ∃ U : Set (VecR n), tiles U ∧ freeT U ∧
      ∀ a ∈ U, ∀ z : VecZ n, (∀ j, j ∉ S → z j = 0) → evenShift z a ∈ U := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨T, ht, hf, ?_⟩
      intro a ha z hz
      have he : evenShift z a = a := by
        funext j
        simp [evenShift, hz j (by simp)]
      rwa [he]
    | @insert i S _hi ih =>
      obtain ⟨U, hu, hfu, hp⟩ := ih
      refine ⟨slab39 U i, tiles39 hu i, free39 hfu i, ?_⟩
      rintro _ ⟨a, ha, al, au, m, rfl⟩ z hz
      let w : VecZ n := fun j => if j = i then 0 else z j
      have hw : evenShift w a ∈ U := by
        apply hp a ha
        intro j hj
        by_cases ji : j = i
        · simp [w, ji]
        · simp [w, ji, hz j (by simp [ji, hj])]
      refine ⟨evenShift w a, hw, ?_, ?_, m + z i, ?_⟩
      · simpa [evenShift, w] using al
      · simpa [evenShift, w] using au
      · funext j
        by_cases ji : j = i
        · subst j
          simp [evenShift, stepBy, w]
          ring
        · simp [evenShift, stepBy, w, ji]
  obtain ⟨U, hu, hfu, hp⟩ := aux Finset.univ
  exact ⟨U, hu, fun a ha z => hp a ha z (by simp), hfu⟩

end Sub.S9265
