import Mathlib
import Audit.A2789
import Audit.A2789s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2789s1

open Filter

set_option maxHeartbeats 100000 in
private theorem tendsto_on_set (S : Set ℕ) (f : ℕ → ENNReal) (a : ENNReal)
    (positive : ∀ s ∈ S, 1 ≤ s) (nonempty : S.Nonempty)
    (closed : ∀ p q, p ∈ S → q ∈ S → p + q ∈ S) :
    Tendsto f (atTop ⊓ principal S) (nhds a) ↔
      Tendsto (fun s : S => f s.val) atTop (nhds a) := by
  obtain ⟨s, hs⟩ := nonempty
  have multiples (n : ℕ) : (n+1)*s ∈ S := by
    induction n with
    | zero =>
      rw [Nat.zero_add, Nat.one_mul]
      exact hs
    | succ n ih =>
      rw [Nat.add_mul, Nat.one_mul]
      exact closed _ _ ih hs
  have cofinal (n : ℕ) : ∃ b : S, n ≤ b.val :=
    ⟨⟨(n+1)*s, multiples n⟩,
      (Nat.le_succ n).trans (calc
        n+1 = (n+1)*1 := (Nat.mul_one _).symm
        _ ≤ (n+1)*s := Nat.mul_le_mul_left _ (positive s hs))⟩
  have sameComap : comap (fun b : S => b.val) (atTop : Filter ℕ) = (atTop : Filter S) :=
    comap_embedding_atTop (fun _ _ => Iff.rfl) cofinal
  have sameMap : map (fun b : S => b.val) (atTop : Filter S) = atTop ⊓ principal S := by
    rw [← sameComap, subtype_coe_map_comap]
  rw [← sameMap, tendsto_map'_iff]
  rfl

set_option maxHeartbeats 100000 in
private theorem compare (α : ℕ → ENNReal) :
    (let S : Set ℕ := {n | 1 ≤ n ∧ α n ≠ ⊤}
     S.Nonempty → (∀ p q, p ∈ S → q ∈ S → p + q ∈ S) ∧
      Tendsto (fun n : ℕ => α n / (n : ENNReal)) (atTop ⊓ principal S)
        (nhds (⨅ (m : ℕ) (_ : 1 ≤ m), α m / (m : ENNReal)))) ↔
    (let S : Set ℕ := {n | 1 ≤ n ∧ α n < ⊤}
     S.Nonempty → (∀ p q, p ∈ S → q ∈ S → p + q ∈ S) ∧
      Tendsto (fun n : S => α n.val / (n.val : ENNReal)) atTop
        (nhds (⨅ m : {n : ℕ // 1 ≤ n}, α m.val / (m.val : ENNReal)))) := by
  let S : Set ℕ := {n | 1 ≤ n ∧ α n ≠ ⊤}
  let T : Set ℕ := {n | 1 ≤ n ∧ α n < ⊤}
  let f (n : ℕ) := α n / (n : ENNReal)
  let a := ⨅ (m : ℕ) (_ : 1 ≤ m), f m
  let b := ⨅ m : {n : ℕ // 1 ≤ n}, f m.val
  let closure (U : Set ℕ) := ∀ p q, p ∈ U → q ∈ U → p + q ∈ U
  change (S.Nonempty → closure S ∧ Tendsto f (atTop ⊓ principal S) (nhds a)) ↔
    (T.Nonempty → closure T ∧ Tendsto (fun n : T => f n.val) atTop (nhds b))
  have hset : T = S := Set.ext (fun _ => and_congr Iff.rfl lt_top_iff_ne_top)
  have hinf : b = a := iInf_subtype
  rw [hset, hinf]
  constructor
  · intro h nonempty
    have H := h nonempty
    exact ⟨H.1, (tendsto_on_set S f a (fun _ hm => hm.1) nonempty H.1).1 H.2⟩
  · intro h nonempty
    have H := h nonempty
    exact ⟨H.1, (tendsto_on_set S f a (fun _ hm => hm.1) nonempty H.1).2 H.2⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2789.claim_1 ↔ Audit.A2789s1.claim_1 := by
  unfold Audit.A2789.claim_1 Audit.A2789s1.claim_1
  constructor
  · intro h α subadd
    exact (compare α).1 (h α subadd)
  · intro h α subadd
    exact (compare α).2 (h α subadd)

end Sub.S2789s1
