import Mathlib
import Audit.A3006
import Audit.A3006s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3006s15

open Audit.A3006 Audit.A3006s15 Finset

theorem card_initial (n k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter (fun i => i.val < k)).card = k := by
  refine Eq.trans ?_ (card_range k)
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ j _ h
    exact Fin.ext h
  · intro i hi
    have h := mem_range.mp hi
    exact ⟨⟨i, lt_of_lt_of_le h hk⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

theorem card_final (n k : ℕ) (hk : k ≤ n) :
    ((univ : Finset (Fin n)).filter (fun i => k ≤ i.val)).card = n-k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i.val < k)
  simp only [not_lt, card_initial n k hk, card_univ, Fintype.card_fin] at h
  omega

theorem card_even (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun i => i.val % 2 = 0)).card = (n+1)/2 := by
  refine Eq.trans ?_ (card_range ((n+1)/2))
  refine card_bij (fun i _ => i.val / 2) ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj h
    have h1 := (mem_filter.mp hi).2
    have h2 := (mem_filter.mp hj).2
    apply Fin.ext
    omega
  · intro i hi
    have h := mem_range.mp hi
    refine ⟨⟨2*i, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change 2*i % 2 = 0
      omega
    · change 2*i / 2 = i
      omega

theorem off_twice {α : Type} (s : Finset α) :
    s.offDiag.card = 2 * Nat.choose s.card 2 := by
  rw [offDiag_card, Nat.choose_two_right]
  have even : 2 ∣ s.card * (s.card-1) := by
    rcases Nat.even_or_odd s.card with he|ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (by rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.odd_iff] at ho; omega) _
  rw [Nat.mul_div_cancel' even, Nat.mul_sub, mul_one]

theorem edges_k (n : ℕ) : paperEK n = Nat.choose n 2 := by
  have h : (univ.filter fun u : Fin n × Fin n => paperKAdj n u.1 u.2 = true) =
      (univ : Finset (Fin n)).offDiag := by
    ext z
    simp [paperKAdj]
  unfold paperEK paperEdgeCount
  rw [h, off_twice, card_univ, Fintype.card_fin]
  omega

theorem edges_h (n k : ℕ) (hk : k ≤ n) : paperEH1 n k = h1val n k := by
  let t := (univ : Finset (Fin n)).filter (fun i => k ≤ i.val)
  have h : (univ.filter fun u : Fin n × Fin n => paperH1Adj n k u.1 u.2 = true) =
      (univ : Finset (Fin n)).offDiag \ t.offDiag := by
    ext z
    simp only [mem_filter, mem_univ, true_and, paperH1Adj, decide_eq_true_eq,
      mem_sdiff, mem_offDiag, t]
    omega
  have sub : t.offDiag ⊆ (univ : Finset (Fin n)).offDiag := by
    intro z hz
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hz).2.2⟩
  have ht : t.card = n-k := card_final n k hk
  have hsum : (univ : Finset (Fin n)).offDiag.card =
      t.offDiag.card + (univ : Finset (Fin k)).offDiag.card + 2 * (k * (n-k)) := by
    rw [offDiag_card, offDiag_card, offDiag_card, ht, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left]
    have e : (k+b) * (k+b) = b*b+k*k+2*(k*b) := by ring
    have le (x : ℕ) : x ≤ x*x := by nlinarith
    have h1 := le b
    have h2 := le k
    omega
  unfold paperEH1 paperEdgeCount
  rw [h, card_sdiff_of_subset sub, hsum, off_twice (univ : Finset (Fin k)), card_univ,
    Fintype.card_fin, h1val]
  omega

theorem edges_t (n : ℕ) : paperET n 2 = fl4 n := by
  let a := (univ : Finset (Fin n)).filter (fun i => i.val % 2 = 0)
  let b := (univ : Finset (Fin n)).filter (fun i => ¬ i.val % 2 = 0)
  have ha : a.card = (n+1)/2 := card_even n
  have hb : b.card = n/2 := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i.val % 2 = 0)
    rw [card_univ, Fintype.card_fin] at h
    change a.card + b.card = n at h
    omega
  have h : (univ.filter fun u : Fin n × Fin n => paperTAdj n 2 u.1 u.2 = true) =
      (a ×ˢ b) ∪ (b ×ˢ a) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, paperTAdj, decide_eq_true_eq,
      mem_union, mem_product, a, b]
    omega
  have hd : Disjoint (a ×ˢ b) (b ×ˢ a) := by
    apply disjoint_left.mpr
    intro z h1 h2
    exact (mem_filter.mp (mem_product.mp h2).1).2 (mem_filter.mp (mem_product.mp h1).1).2
  unfold paperET paperEdgeCount fl4
  rw [h, card_union_of_disjoint hd, card_product, card_product, ha, hb]
  let p := n / 2
  change ((n+1)/2 * p + p * ((n+1)/2)) / 2 = n*n/4
  have cases : (n = 2*p ∧ (n+1)/2 = p) ∨ (n = 2*p+1 ∧ (n+1)/2 = p+1) := by
    unfold p
    omega
  rcases cases with ⟨e,r⟩ | ⟨e,r⟩
  · rw [r, e]
    have eq : 2*p*(2*p) = 4*(p*p) := by ring
    omega
  · rw [r, e]
    have eq : (2*p+1)*(2*p+1) = 4*(p*p+p)+1 := by ring
    simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one] at *
    omega

theorem edges_b (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    paperEB2 a b = Nat.choose a 2 + Nat.choose b 2 := by
  let n := a+b-1
  have hn : a ≤ n := by unfold n; omega
  let zero : Fin n := ⟨0, by omega⟩
  let x := (univ : Finset (Fin n)).filter (fun i => i.val < a)
  let y := insert zero ((univ : Finset (Fin n)).filter (fun i => a ≤ i.val))
  have hx : x.card = a := card_initial n a hn
  have hy : y.card = b := by
    have nz : zero ∉ ((univ : Finset (Fin n)).filter (fun i => a ≤ i.val)) := by
      simp [zero]
      omega
    unfold y
    rw [card_insert_of_notMem nz, card_final n a hn]
    unfold n
    omega
  have hxy : ∀ i : Fin n, i ∈ x → i ∈ y → i = zero := by
    intro i hi hj
    exact (mem_insert.mp hj).resolve_right (fun hh =>
      not_le_of_gt (mem_filter.mp hi).2 (mem_filter.mp hh).2)
  have hd : Disjoint x.offDiag y.offDiag := by
    apply disjoint_left.mpr
    intro z hxz hyz
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.mp hxz
    obtain ⟨h4, h5, _⟩ := mem_offDiag.mp hyz
    exact h3 ((hxy _ h1 h4).trans (hxy _ h2 h5).symm)
  have h : (univ.filter fun u : Fin n × Fin n => paperCactusTwoAdj a b u.1 u.2 = true) =
      x.offDiag ∪ y.offDiag := by
    ext z
    simp only [mem_filter, mem_univ, true_and, paperCactusTwoAdj, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, mem_union, mem_offDiag, x, y, mem_insert]
    have e0 : ∀ i : Fin n, i = zero ↔ i.val = 0 := fun i => Fin.ext_iff
    simp only [e0]
    have h1 : z.1.val < a+b-1 := z.1.isLt
    have h2 : z.2.val < a+b-1 := z.2.isLt
    tauto
  unfold paperEB2 paperEdgeCount
  rw [h, card_union_of_disjoint hd, off_twice, off_twice, hx, hy]
  omega

theorem solution : Audit.A3006.claim_15 ↔ Audit.A3006s15.claim_1 := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩ k hk
    have h : 2 ≤ k := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b ha hb
      rw [edges_t, edges_h b k (by omega), edges_t]
      exact h1 k a b h ha hb
    · intro a b ha hmin hmax
      rw [edges_t, edges_k, edges_t]
      exact h2 k a b h ha hmin hmax
    · intro a b ha hb
      rw [edges_h a k (by omega), edges_h b k (by omega), edges_t]
      exact h3 k a b h ha hb
    · intro a b ha hmin hmax
      rw [edges_h a k (by omega), edges_k, edges_t]
      exact h4 k a b h ha hmin hmax
    · intro a b ha hmin hmax
      rw [edges_h a k (by omega), edges_k, edges_b _ _ (by omega) (by omega)]
      exact h5 k a b h ha hmin hmax
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k a b hk ha hb
      have key := (h k (by omega)).1 a b ha hb
      rw [edges_t, edges_h b k (by omega), edges_t] at key
      exact key
    · intro k a b hk ha hmin hmax
      have key := (h k (by omega)).2.1 a b ha hmin hmax
      rw [edges_t, edges_k, edges_t] at key
      exact key
    · intro k a b hk ha hb
      have key := (h k (by omega)).2.2.1 a b ha hb
      rw [edges_h a k (by omega), edges_h b k (by omega), edges_t] at key
      exact key
    · intro k a b hk ha hmin hmax
      have key := (h k (by omega)).2.2.2.1 a b ha hmin hmax
      rw [edges_h a k (by omega), edges_k, edges_t] at key
      exact key
    · intro k a b hk ha hmin hmax
      have key := (h k (by omega)).2.2.2.2 a b ha hmin hmax
      rw [edges_h a k (by omega), edges_k, edges_b _ _ (by omega) (by omega)] at key
      exact key

end Sub.S3006s15
