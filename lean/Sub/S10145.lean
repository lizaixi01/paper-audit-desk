import Audit.A9809
import Audit.A9809s1
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10145

open Finset Audit.A9809
open scoped Classical

abbrev Fam51 (α : Type) := Finset (Finset α)
variable {n k : ℕ}

def lift51 (e : Fin n ↪ ℕ) (F : Fam51 (Fin n)) := F.image (Finset.map e)
def exact51 (e : Fin n ↪ ℕ) := (univ : Finset (Fin n)).map e = initialN n

def natural51 (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => i.val+1,fun _ _ h => Fin.ext (Nat.succ.inj h)⟩
def reversed51 (n : ℕ) : Fin n ↪ ℕ := ⟨revPt n,revPt_inj n⟩

theorem nat51 (n : ℕ) : exact51 (natural51 n) := by
  unfold exact51
  ext i
  simp only [mem_map,mem_univ,true_and, initialN,mem_Icc]
  constructor
  · rintro ⟨j,rfl⟩
    change 1 ≤ j.val+1 ∧ j.val+1 ≤ n
    omega
  · intro h
    refine ⟨⟨i-1,by omega⟩,?_⟩
    change i-1+1 = i
    omega

theorem rev51 (n : ℕ) : exact51 (reversed51 n) := by
  unfold exact51
  ext i
  simp only [mem_map,mem_univ,true_and, initialN,mem_Icc]
  constructor
  · rintro ⟨j,rfl⟩
    change 1 ≤ n-j.val ∧ n-j.val ≤ n
    omega
  · intro h
    refine ⟨⟨n-i,by omega⟩,?_⟩
    change n-(n-i) = i
    omega

theorem lifted51 {e : Fin n ↪ ℕ} (he : exact51 e) (x : Fin n) : e x ∈ initialN n := by
  rw [← (show univ.map e = initialN n from he)]
  exact (mem_map' e).mpr (mem_univ x)

theorem rep51 {e : Fin n ↪ ℕ} (he : exact51 e) {F : Fam51 ℕ} (hf : uniformFam n k F) :
    ∃ G, F = lift51 e G := by
  refine ⟨univ.filter (fun A => A.map e ∈ F),?_⟩
  ext A
  constructor
  · intro h
    have hA := (mem_powersetCard.mp (hf h)).1
    rw [← (show univ.map e = initialN n from he)] at hA
    obtain ⟨B,_,rfl⟩ := subset_map_iff.mp hA
    exact mem_image.mpr ⟨B,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  · intro h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hb).2

theorem liftCard51 (e : Fin n ↪ ℕ) (G : Fam51 (Fin n)) : (lift51 e G).card = G.card :=
  card_image_of_injective _ (Finset.map_injective e)

theorem uniform51 {e : Fin n ↪ ℕ} (he : exact51 e) (G : Fam51 (Fin n)) :
    uniformFam n k (lift51 e G) ↔ ∀ A ∈ G, A.card = k := by
  constructor
  · intro h A hA
    have hu := (mem_powersetCard.mp (h (mem_image_of_mem (map e) hA))).2
    rwa [card_map] at hu
  · intro h B hb
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hb
    refine mem_powersetCard.mpr ⟨?_,(card_map _).trans (h A hA)⟩
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_map.mp hy
    exact lifted51 he x


theorem cross46 (e : Fin n ↪ ℕ) (G H : Fam51 (Fin n)) :
    crossX (lift51 e G) (lift51 e H) ↔ ∀ A ∈ G, ∀ B ∈ H, ∃ i, i ∈ A ∧ i ∈ B := by
  constructor
  · intro h A ha B hb
    obtain ⟨i,hi⟩ := not_disjoint_iff_nonempty_inter.mp (fun hd =>
      h _ (mem_image_of_mem (map e) ha) _ (mem_image_of_mem (map e) hb) ((disjoint_map e).mpr hd))
    exact ⟨i,mem_inter.mp hi⟩
  · intro h A ha B hb
    obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨i,hi,hj⟩ := h U hu V hv
    exact fun hd => disjoint_left.mp ((disjoint_map e).mp hd) hi hj

theorem bin46 (x y : ℤ) : Audit.A9809s1.bin x y = (binX x y : ℤ) := by
  unfold Audit.A9809s1.bin binX
  split
  · rw [ite_eq_right (by omega),Int.natCast_zero]
  · split
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega)]

theorem top46 (n b : ℕ) (h : b ≤ n) : binX n b = Nat.choose n b := by
  simp [binX,h]

theorem solution : Audit.A9809.claim_1 ↔ Audit.A9809s1.claim_1 := by
  constructor
  · intro h n a b j hn hj F G hf hg hc
    let e := natural51 n
    have he : exact51 e := nat51 n
    have h0 := h n a b hn _ _ ((uniform51 he F).mpr hf) ((uniform51 he G).mpr hg)
      ((cross46 e _ _).mpr hc) j hj
    simp only [liftCard51] at h0
    simp only [bin46,top46 n b (by omega)]
    intro h1
    have h2 := h0 (by omega)
    omega
  · intro h n a b hn F G hf hg hc j hj
    let e := natural51 n
    have he : exact51 e := nat51 n
    obtain ⟨U,rfl⟩ := rep51 he hf
    obtain ⟨V,rfl⟩ := rep51 he hg
    have h0 := h n a b j hn hj U V ((uniform51 he U).mp hf) ((uniform51 he V).mp hg)
      ((cross46 e _ _).mp hc)
    simp only [bin46,top46 n b (by omega)] at h0
    simp only [liftCard51]
    intro h1
    have h2 := h0 (by omega)
    omega

end Sub.S10145
