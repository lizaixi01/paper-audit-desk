import Mathlib
import Audit.A2925
import Audit.A2925s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2925s6

def enc2925C (b : Bool) : Audit.A2925s6.RBColor :=
  cond b Audit.A2925s6.RBColor.red Audit.A2925s6.RBColor.blue

def enc2925B (x : Audit.A2925s6.RBColor) : Bool :=
  match x with
  | Audit.A2925s6.RBColor.red => true
  | Audit.A2925s6.RBColor.blue => false

theorem enc2925B_true {x : Audit.A2925s6.RBColor} :
    enc2925B x = true ↔ x = Audit.A2925s6.RBColor.red := by
  cases x
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Bool.noConfusion h, fun h => Audit.A2925s6.RBColor.noConfusion h⟩

theorem enc2925B_false {x : Audit.A2925s6.RBColor} :
    enc2925B x = false ↔ x = Audit.A2925s6.RBColor.blue := by
  cases x
  · exact ⟨fun h => Bool.noConfusion h, fun h => Audit.A2925s6.RBColor.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem enc2925C_true {b : Bool} :
    enc2925C b = Audit.A2925s6.RBColor.red ↔ b = true := by
  cases b
  · exact ⟨fun h => Audit.A2925s6.RBColor.noConfusion h, fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem enc2925C_false {b : Bool} :
    enc2925C b = Audit.A2925s6.RBColor.blue ↔ b = false := by
  cases b
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun h => Audit.A2925s6.RBColor.noConfusion h, fun h => Bool.noConfusion h⟩

theorem ap2925Eq {n : ℕ} (p d : EuclideanSpace ℝ (Fin n)) :
    p + d + d = p + (2 : ℝ) • d := by
  rw [two_smul]; abel

theorem solution : Audit.A2925.claim_6 ↔ Audit.A2925s6.claim_1 := by
  constructor
  · intro h n c
    by_cases hn : n = 0
    · subst hn
      right
      intro a b hab
      exact (hab (Subsingleton.elim a b)).elim
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hC := h n hn1 (fun x => enc2925B (c x))
      rcases hC with ⟨p, d, hd, h1, h2, h3⟩ | hsecond
      · left
        refine ⟨{p, p + d, p + (2 : ℝ) • d}, ⟨p, d, hd, rfl⟩, ?_⟩
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact enc2925B_true.mp h1
        · exact enc2925B_true.mp h2
        · rw [← ap2925Eq]
          exact enc2925B_true.mp h3
      · right
        intro a b hab
        obtain ⟨t, h1, h2⟩ := hsecond a b hab
        exact ⟨t, enc2925B_false.mp h1, enc2925B_false.mp h2⟩
  · intro h n hn C
    rcases h n (fun x => enc2925C (C x)) with ⟨s, hc, hmem⟩ | hsecond
    · left
      obtain ⟨p, u, hu, hs⟩ := hc
      refine ⟨p, u, hu, ?_, ?_, ?_⟩
      · have hx : p ∈ s := by
          rw [hs]; exact Set.mem_insert p _
        exact enc2925C_true.mp (hmem p hx)
      · have hx : p + u ∈ s := by
          rw [hs]
          exact Set.mem_insert_of_mem p (Set.mem_insert (p + u) _)
        exact enc2925C_true.mp (hmem _ hx)
      · have hx : p + (2 : ℝ) • u ∈ s := by
          rw [hs]
          exact Set.mem_insert_of_mem p
            (Set.mem_insert_of_mem (p + u) (Set.mem_singleton _))
        rw [ap2925Eq]
        exact enc2925C_true.mp (hmem _ hx)
    · right
      intro a b hab
      obtain ⟨p, h1, h2⟩ := hsecond a b hab
      exact ⟨p, enc2925C_false.mp h1, enc2925C_false.mp h2⟩

end Sub.S2925s6
