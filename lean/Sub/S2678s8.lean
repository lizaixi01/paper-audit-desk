import Mathlib
import Audit.A2678
import Audit.A2678s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s8

open Audit.A2678 Finset

private abbrev EV (d : ℕ) := EuclideanSpace ℂ (Fin d)

private def serial {m : ℕ} : Fin m ↪ ℕ :=
  ⟨fun i => i.val + 1, by intro i j h; apply Fin.ext; exact Nat.add_right_cancel h⟩

private lemma indices (m : ℕ) :
    (univ : Finset (Fin m)).map serial = Icc (1 : ℕ) m := by
  ext k
  simp only [mem_map, mem_univ, true_and, mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Nat.succ_pos _, i.isLt⟩
  · rintro ⟨lo,hi⟩
    refine ⟨⟨k-1, by omega⟩, ?_⟩
    change k - 1 + 1 = k
    omega

private def group {m : ℕ} (c : Fin m → Fin 2) (j : Fin 2) : Finset ℕ :=
  (univ.filter fun i => c i = j).map serial

private lemma at_index {m : ℕ} (c : Fin m → Fin 2) (j : Fin 2) (i : Fin m) :
    serial i ∈ group c j ↔ c i = j := by
  simp [group]

private lemma partition_iff {m : ℕ} (S T : Finset ℕ) :
    Disjoint S T ∧ S ∪ T = Icc 1 m ↔
      ∃ c : Fin m → Fin 2, group c 0 = S ∧ group c 1 = T := by
  have cover (i : Fin m) : serial i ∈ Icc 1 m := by
    rw [← indices]; exact mem_map.mpr ⟨i, mem_univ _,rfl⟩
  constructor
  · rintro ⟨dis,full⟩
    let c : Fin m → Fin 2 := fun i => if serial i ∈ S then 0 else 1
    have eq (j : Fin 2) (U : Finset ℕ) (inc : U ⊆ Icc 1 m)
        (iff : ∀ i : Fin m, c i = j ↔ serial i ∈ U) : group c j = U := by
      ext k
      by_cases hk : k ∈ Icc 1 m
      · rw [← indices] at hk
        obtain ⟨i,_,rfl⟩ := mem_map.mp hk
        exact (at_index c j i).trans (iff i)
      · have miss : k ∉ group c j := by
          intro h
          obtain ⟨i,_,rfl⟩ := mem_map.mp h
          exact hk (cover i)
        exact iff_of_false miss (fun h => hk (inc h))
    refine ⟨c, eq 0 S ?_ ?_, eq 1 T ?_ ?_⟩
    · rw [← full]; exact subset_union_left
    · intro i; simp [c]
    · rw [← full]; exact subset_union_right
    · intro i
      by_cases hi : serial i ∈ S
      · simp [c, hi, disjoint_left.mp dis hi]
      · have ht := mem_union.mp (full.symm ▸ cover i : serial i ∈ S ∪ T)
        simp [c, hi, ht.resolve_left hi]
  · rintro ⟨c, rfl, rfl⟩
    constructor
    · rw [disjoint_left]
      intro k hk hk'
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
      have h := (mem_filter.mp hi).2
      have e := (at_index c 1 i).mp hk'
      exact (by decide : (0 : Fin 2) ≠ 1) (h.symm.trans e)
    · rw [group,group,← map_union,← indices]
      congr 1
      ext i
      simp only [mem_union,mem_filter,mem_univ,true_and,iff_true]
      omega

private lemma size_ev {d : ℕ} (x : EV d) : lengthV x.ofLp = ‖x‖ := by
  simp only [lengthV, EuclideanSpace.norm_eq, Complex.normSq_eq_norm_sq]

private lemma translate {d m : ℕ} (w : ℕ → EV d) (x : EV d) (s : Finset (Fin m)) :
    frame (fun i => (w (serial i)).ofLp) x.ofLp s =
      ∑ i ∈ s.map serial, ‖inner ℂ x (w i)‖ ^ 2 := by
  rw [sum_map]
  unfold frame
  apply sum_congr rfl
  intro i _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Complex.normSq_eq_norm_sq]

theorem solution : Audit.A2678.claim_8 ↔ Audit.A2678s8.claim_1 := by
  constructor
  · rintro ⟨η,θ,hη,hθ,h⟩
    refine ⟨η,θ,hη,hθ,?_⟩
    intro d m w hsmall heq
    let v : Fin m → Vec d := fun i => (w (serial i)).ofLp
    have small : ∀ i, lengthV (v i) ≤ 1 := by
      intro i
      change lengthV (w (serial i)).ofLp ≤ 1
      rw [size_ev]
      exact hsmall _ (by rw [← indices]; exact mem_map.mpr ⟨i,mem_univ i,rfl⟩)
    have total : ∀ x : Vec d, lengthV x = 1 → frame v x univ = η := by
      intro x hx
      let u : EV d := WithLp.toLp 2 x
      have hu : ‖u‖ = 1 := (size_ev u).symm.trans hx
      exact (translate w u (univ : Finset (Fin m))).trans (by rw [indices]; exact heq u hu)
    obtain ⟨c,hc⟩ := h d m v small total
    let S : ℕ → Finset ℕ := fun j => if j = 1 then group c 0 else group c 1
    have part := (partition_iff (m := m) (group c 0) (group c 1)).mpr ⟨c,rfl,rfl⟩
    refine ⟨S,part.1,part.2,?_⟩
    intro u hu j hj
    have hb (k : Fin 2) : ∑ i ∈ group c k, ‖inner ℂ u (w i)‖ ^ 2 ≤ η - θ := by
      rw [group, ← translate]
      exact hc _ ((size_ev u).trans hu) k
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hb 0
    · exact hb 1
  · rintro ⟨η,θ,hη,hθ,h⟩
    refine ⟨η,θ,hη,hθ,?_⟩
    intro d m v hsmall heq
    let w : ℕ → EV d := fun k =>
      if e : k-1 < m then WithLp.toLp 2 (v ⟨k-1,e⟩) else 0
    have back : (fun i : Fin m => (w (serial i)).ofLp) = v := by
      funext i
      change (w (i.val + 1)).ofLp = v i
      simp [w, i.isLt]
    have small : ∀ i ∈ Icc 1 m, ‖w i‖ ≤ 1 := by
      rw [← indices]
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_map.mp hi
      rw [← size_ev, show (w (serial k)).ofLp = v k from congrFun back k]
      exact hsmall k
    have total : ∀ u : EV d, ‖u‖ = 1 → ∑ i ∈ Icc 1 m, ‖inner ℂ u (w i)‖ ^ 2 = η := by
      intro u hu
      rw [← indices, ← translate, back]
      exact heq _ ((size_ev _).trans hu)
    obtain ⟨S,hd,hu,hb⟩ := h d m w small total
    obtain ⟨c,h0,h1⟩ := (partition_iff (S 1) (S 2)).mp ⟨hd,hu⟩
    refine ⟨c,?_⟩
    intro x hx j
    let u : EV d := WithLp.toLp 2 x
    have hu' : ‖u‖ = 1 := (size_ev u).symm.trans hx
    have e := translate w u (univ.filter fun i => c i = j)
    rw [back] at e
    change frame v u.ofLp _ = ∑ i ∈ group c j, ‖inner ℂ u (w i)‖ ^ 2 at e
    change frame v u.ofLp _ ≤ _
    rw [e]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · rw [h0]; exact hb u hu' 1 (by simp)
    · rw [h1]; exact hb u hu' 2 (by simp)

end Sub.S2678s8
