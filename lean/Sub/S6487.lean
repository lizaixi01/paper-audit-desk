import Mathlib
import Audit.A6051
import Audit.A6051s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6487

theorem solution : Audit.A6051.claim_1 ↔ Audit.A6051s1.claim_1 := by
  constructor
  · intro h q n _ hn C ρ hρ hρ' hsep r x hx y hy hrx hry
    have hb := h (Fin q) n ρ C hn hρ hρ' hsep r
    apply Finset.card_le_one.mp hb x (Finset.mem_filter.mpr ⟨hx, ?_⟩) y
      (Finset.mem_filter.mpr ⟨hy, ?_⟩)
    · change (hammingDist x r : ℝ) ≤ _
      rwa [hammingDist_comm]
    · change (hammingDist y r : ℝ) ≤ _
      rwa [hammingDist_comm]
  · intro h α _ n ρ C hn hρ hρ' hsep r
    classical
    let S := (insert r C).biUnion (fun z => Finset.univ.image z)
    have memS : ∀ z ∈ insert r C, ∀ i, z i ∈ S := fun z hz i =>
      Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    let T := Option (Option {a // a ∈ S})
    let q := Fintype.card T
    let enc (a : α) : Fin q := Fintype.equivFin T
      (if ha : a ∈ S then some (some ⟨a,ha⟩) else none)
    have he {a b : α} (ha : a ∈ S) (hb : b ∈ S) : enc a = enc b ↔ a = b := by
      simp [enc, ha, hb]
      change (some (some (⟨a,ha⟩ : {x // x ∈ S})) : Option (Option {x // x ∈ S})) =
        some (some ⟨b,hb⟩) ↔ a = b
      simp
    let f (z : Fin n → α) := fun i => enc (z i)
    have hd {x y} (hx : x ∈ insert r C) (hy : y ∈ insert r C) :
        hammingDist (f x) (f y) = Audit.A6051.frsOrdinaryErrors x y := by
      unfold hammingDist Audit.A6051.frsOrdinaryErrors
      congr 1
      ext i
      simp [f, he (memS x hx i) (memS y hy i)]
    have hq : 2 ≤ q := by simp [q,T]
    have hs := h q n hq hn (C.image f) ρ hρ hρ' (by
      intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      rw [hd (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy)]
      exact hsep x hx y hy (fun e => hab (congrArg f e))) (f r)
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hrx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hry⟩ := Finset.mem_filter.mp hy
    have hdist (z) (hz : z ∈ C) : hammingDist (f r) (f z) = Audit.A6051.frsOrdinaryErrors z r := by
      rw [hammingDist_comm, hd (Finset.mem_insert_of_mem hz) (Finset.mem_insert_self ..)]
    have hxy := hs (f x) (Finset.mem_image_of_mem f hx) (f y) (Finset.mem_image_of_mem f hy)
      (by rwa [hdist x hx]) (by rwa [hdist y hy])
    funext i
    exact (he (memS x (Finset.mem_insert_of_mem hx) i)
      (memS y (Finset.mem_insert_of_mem hy) i)).mp (congrFun hxy i)

end Sub.S6487
