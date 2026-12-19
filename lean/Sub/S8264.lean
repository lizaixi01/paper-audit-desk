import Mathlib
import Audit.A7344

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8264

open Audit.A7344

open Finset Real
open scoped Classical

variable {n : ℕ}

private def seqD (L : Finset (Fin n)) (v : Fin n) := if v ∈ L then 1 else n-3

private def splitRealization (L : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (x ∈ L ↔ y ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable def neighbors (G : SimpleGraph (Fin n)) (v : Fin n) :=
  univ.filter (fun y => G.Adj v y)

private lemma in_neighbors {x y : Fin n} {G : SimpleGraph (Fin n)} :
    y ∈ neighbors G x ↔ G.Adj x y := by simp [neighbors]

private lemma neighbors_size (G : SimpleGraph (Fin n)) (v : Fin n) :
    (neighbors G v).card = vertexDegree G v := by
  unfold vertexDegree
  rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
  rfl

private lemma feasible {L : Finset (Fin n)} (hL : L.card = 2) :
    HasDegreeSequence (splitRealization L) (seqD L) := by
  intro x
  rw [←neighbors_size]
  by_cases hx : x ∈ L
  · have he : neighbors (splitRealization L) x = L.erase x := by
      ext v
      rw [in_neighbors,mem_erase]
      change (x ≠ v ∧ (x ∈ L ↔ v ∈ L)) ↔ _
      simp [hx,ne_comm]
    rw [he,card_erase_of_mem hx,hL,seqD,ite_eq_left hx]
  · have he : neighbors (splitRealization L) x = Lᶜ.erase x := by
      ext v
      rw [in_neighbors,mem_erase,mem_compl]
      change (x ≠ v ∧ (x ∈ L ↔ v ∈ L)) ↔ _
      simp [hx,ne_comm]
    rw [he,card_erase_of_mem (mem_compl.mpr hx),card_compl,Fintype.card_fin,hL,
      seqD,ite_eq_right hx]
    omega

private lemma parameters {L : Finset (Fin n)} (hL : L.card = 2) (hn : 6 ≤ n) :
    n ≤ numEdges (seqD L) ∧ degCount (seqD L) 1 = 2 ∧ degCount (seqD L) 2 = 0 := by
  have h1 : univ.filter (fun v => seqD L v = 1) = L := by
    ext v
    by_cases h : v ∈ L <;> simp [seqD,h,show n-3 ≠ 1 by omega]
  have h2 : univ.filter (fun v => seqD L v = 2) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro v _
    unfold seqD
    split <;> omega
  refine ⟨?_,by rw [degCount,h1,hL],by rw [degCount,h2,card_empty]⟩
  have hl : (n-2)*(n-3) ≤ ∑ i, seqD L i := by
    calc
      _ = ∑ _i ∈ Lᶜ, (n-3) := by rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin,hL]
      _ = ∑ i ∈ Lᶜ, seqD L i := sum_congr rfl fun i hi =>
        by rw [seqD,ite_eq_right (mem_compl.mp hi)]
      _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [numEdges,Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have := Nat.mul_le_mul_left (n-2) (show 3 ≤ n-3 by omega)
  omega

private lemma neighbor_unique {L : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    (h : HasDegreeSequence G (seqD L)) (x : Fin n) (hx : x ∈ L) :
    ∃ y, ∀ v, G.Adj x v ↔ v = y := by
  have hc : (neighbors G x).card = 1 := by rw [neighbors_size,h,seqD,ite_eq_left hx]
  obtain ⟨y,hy⟩ := card_eq_one.mp hc
  exact ⟨y,fun v => by rw [←in_neighbors,hy,mem_singleton]⟩

private lemma core_full {L : Finset (Fin n)} (hL : L.card = 2) {G : SimpleGraph (Fin n)}
    (h : HasDegreeSequence G (seqD L)) {x : Fin n} (hx : x ∉ L)
    (hfree : ∀ i ∈ L, ¬G.Adj i x) (v : Fin n) (hv : v ∉ L) :
    G.Adj x v ↔ x ≠ v := by
  have he : neighbors G x = Lᶜ.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      have e := in_neighbors.mp hy
      exact mem_erase.mpr ⟨e.ne.symm,mem_compl.mpr (fun hm => hfree y hm e.symm)⟩
    · rw [card_erase_of_mem (mem_compl.mpr hx),card_compl,Fintype.card_fin,hL,neighbors_size,h,
        seqD,ite_eq_right hx]
      omega
  rw [←in_neighbors,he,mem_erase,mem_compl]
  simp [hv,ne_comm]

-- The two leaf neighbours, plus one bit for the edge between those
-- neighbours, determine the entire realization. This rough polynomial
-- bound already suffices, without having to enumerate the cases exactly.
private lemma recovered {a b x y : Fin n} (hab : a ≠ b)
    {G H : SimpleGraph (Fin n)} (hg : HasDegreeSequence G (seqD {a,b}))
    (hh : HasDegreeSequence H (seqD {a,b}))
    (ha : ∀ v, G.Adj a v ↔ v=x) (hb : ∀ v, G.Adj b v ↔ v=y)
    (ha' : ∀ v, H.Adj a v ↔ v=x) (hb' : ∀ v, H.Adj b v ↔ v=y)
    (he : G.Adj x y ↔ H.Adj x y) : G = H := by
  let L : Finset (Fin n) := {a,b}
  have hl : L.card = 2 := by simp [L,hab]
  have hleaf (u : Fin n) (hu : u ∈ L) (v : Fin n) : G.Adj u v ↔ H.Adj u v := by
    simp only [L,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (ha v).trans (ha' v).symm
    · exact (hb v).trans (hb' v).symm
  have hcore (u v : Fin n) (hu : u ∉ L) (hv : v ∉ L) (h : ¬ (u=x ∨ u=y)) :
      G.Adj u v ↔ H.Adj u v := by
    have hf (i : Fin n) (hi : i ∈ L) : ¬ G.Adj i u := by
      simp only [L,mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact fun g => h (Or.inl ((ha u).mp g))
      · exact fun g => h (Or.inr ((hb u).mp g))
    exact (core_full hl hg hu hf v hv).trans
      (core_full hl hh hu (fun i hi e => hf i hi ((hleaf i hi u).mpr e)) v hv).symm
  ext u v
  by_cases hu : u ∈ L
  · exact hleaf u hu v
  by_cases hv : v ∈ L
  · exact ⟨fun e => ((hleaf v hv u).mp e.symm).symm,fun e => ((hleaf v hv u).mpr e.symm).symm⟩
  by_cases h1 : u=x ∨ u=y
  · by_cases h2 : v=x ∨ v=y
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · simp
      · exact he
      · exact ⟨fun e => (he.mp e.symm).symm,fun e => (he.mpr e.symm).symm⟩
      · simp
    exact ⟨fun e => ((hcore v u hv hu h2).mp e.symm).symm,
      fun e => ((hcore v u hv hu h2).mpr e.symm).symm⟩
  exact hcore u v hu hv h1

private lemma realizations {a b : Fin n} (hab : a ≠ b) :
    (graphsOf (seqD {a,b})).card ≤ 2*n^2 := by
  let L : Finset (Fin n) := {a,b}
  let T := graphsOf (seqD L)
  have ht (G : SimpleGraph (Fin n)) (hG : G ∈ T) :
      HasDegreeSequence G (seqD L) := (mem_filter.mp hG).2
  let _ : Nonempty (Fin n) := ⟨a⟩
  choose! x hx using fun G hG => neighbor_unique (ht G hG) a (by simp [L])
  choose! y hy using fun G hG => neighbor_unique (ht G hG) b (by simp [L])
  let f (G : SimpleGraph (Fin n)) := (x G,y G,decide (G.Adj (x G) (y G)))
  have hf : Set.InjOn f ↑T := by
    intro G hg H hh he
    simp only [f,Prod.mk.injEq] at he
    obtain ⟨h1,h2,h3⟩ := he
    have h4 := hx G hg
    have h5 := hy G hg
    rw [h1] at h4
    rw [h2] at h5
    rw [h1,h2] at h3
    exact recovered hab (ht G hg) (ht H hh) h4 h5 (hx H hh) (hy H hh)
      (by simpa using h3)
  change T.card ≤ _
  rw [←card_image_of_injOn hf]
  apply le_trans (card_le_univ _)
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

private lemma component_positive {G : SimpleGraph (Fin n)} {x y : Fin n} (he : G.Adj x y) :
    1 ≤ compEdgeCount G x := by
  let I := (univ : Finset (Fin n × Fin n)).filter
    (fun p => G.Adj p.1 p.2 ∧ G.Reachable x p.1)
  have h : ({(x,y),(y,x)} : Finset (Fin n × Fin n)) ⊆ I := by
    exact insert_subset (mem_filter.mpr ⟨mem_univ _,he,.refl _⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,he.symm,he.reachable⟩))
  have ht := card_le_card h
  have h2 : 2 ≤ I.card := by simpa [he.ne] using ht
  change 1 ≤ I.card / 2
  omega

private lemma split_event {L : Finset (Fin n)} (hL : L.card = 2) (hn : 6 ≤ n)
    {r : ℝ} (hr : r ≤ 1) :
    twoBigComponentsGE (splitRealization L) r := by
  let G := splitRealization L
  have him (v : Fin n) : ∃ u, G.Adj v u := by
    have hp : 0 < (neighbors G v).card := by
      rw [neighbors_size,feasible hL,seqD]
      split <;> omega
    obtain ⟨u,hu⟩ := card_pos.mp hp
    exact ⟨_,in_neighbors.mp hu⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y,hy',hy⟩ := exists_mem_notMem_of_card_lt_card (s := L) (t := univ)
    (by rw [card_univ,Fintype.card_fin]; omega)
  have he (v : Fin n) : r ≤ (compEdgeCount G v : ℝ) := by
    obtain ⟨u,h⟩ := him v
    exact hr.trans (by exact_mod_cast component_positive h)
  refine ⟨x,y,?_,he x,he y⟩
  intro h
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  apply hy
  clear hy hy'
  induction h with
  | refl => exact hx
  | tail _ e ih => exact e.2.mp ih

private lemma rare_bound {m : ℕ} (hm : 2000000 ≤ m) :
    (m:ℝ)^(-8*log (log (m:ℝ))) ≤ ((m:ℝ)^4)⁻¹ := by
  have h200 : (2000000:ℝ) ≤ m := by exact_mod_cast hm
  have h3 : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog : 3 ≤ log (m:ℝ) := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < (m:ℝ))).mpr
    rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le h3.le 3).trans (by norm_num; linarith)
  have hlog' : 1 ≤ log (log (m:ℝ)) :=
    (Real.le_log_iff_exp_le (by linarith : 0 < log (m:ℝ))).mpr (h3.le.trans hlog)
  calc
    _ ≤ (m:ℝ)^(-((4:ℕ):ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith
    _ = _ := by rw [Real.rpow_neg (by linarith : 0 ≤ (m:ℝ)),Real.rpow_natCast]

private lemma probability_gap {a b m : ℕ} (hn : 2000000 ≤ n) (hm : n ≤ m)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*n^2) :
    (m:ℝ)^(-8*log (log (m:ℝ))) < ((a:ℚ)/b : ℚ) := by
  have hu : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hl : (2000000:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h₂ : (1:ℝ) ≤ b := by exact_mod_cast ha.trans hab
  have h₃ : (b:ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast hb
  apply lt_of_le_of_lt (rare_bound (hn.trans hm))
  have hm' : 0 < (m:ℝ) := by linarith
  push_cast
  rw [←one_div]
  apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr
  have hs : (n:ℝ)^2 ≤ (m:ℝ)^2 := by gcongr
  have h4 : 2 < (m:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (m:ℝ)^4 by positivity),
    mul_lt_mul_of_pos_right h4 (show 0 < (m:ℝ)^2 by linarith)]

-- 这里只反驳先统一选 M、再对每个 m 取充分小 ε 的量词次序。
-- 若先固定 ε，再取依赖于 ε 的 m 下界，下面的取法并不适用。
theorem refute_claim_4 : ¬ Audit.A7344.claim_4 := by
  rintro ⟨M,_,h⟩
  obtain ⟨n,hn,hMn⟩ : ∃ n : ℕ, 2000000 ≤ n ∧ M ≤ n :=
    ⟨max M 2000000,le_max_right _ _,le_max_left _ _⟩
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hab : a ≠ b := fun he => (by have := congrArg Fin.val he; simp [a,b] at this)
  let L := ({a,b} : Finset (Fin n))
  have hL : L.card = 2 := by simp [L,hab]
  let D := seqD L
  let m := numEdges D
  have h6 : 6 ≤ n := by omega
  obtain ⟨hme,h1,h2⟩ := parameters hL h6
  have hm : n ≤ m := hme
  have hbase : (2000000:ℝ) ≤ m := by exact_mod_cast (hn.trans hm)
  have hp : 0 < (m:ℝ) := by linarith
  have hd : ∀ v, 0 < D v := by intro v; unfold D seqD; split <;> omega
  have hM : M ≤ m := hMn.trans hm
  have hl : (degCount D 1 : ℝ) ≤ (m:ℝ)/1000000 := by
    rw [show degCount D 1 = 2 from h1]
    push_cast
    linarith
  have hu : (degCount D 2 : ℝ) ≤ (m:ℝ)/1000000 := by
    rw [show degCount D 2 = 0 from h2]
    push_cast
    linarith
  obtain ⟨ε₀,hε₀,hε⟩ := h n D ⟨_,feasible hL⟩ hd hM hl hu
  let ε := min (ε₀/2) (1/(m:ℝ))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have he' : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have her : ε*m ≤ 1 := (le_div_iff₀ hp).mp (min_le_right _ _)
  let A := (graphsOf D).filter (fun G => twoBigComponentsGE G (ε*m))
  have hA : 1 ≤ A.card := card_pos.mpr ⟨splitRealization L,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,feasible hL⟩,split_event hL h6 her⟩⟩
  have hle : A.card ≤ (graphsOf D).card := card_le_card (filter_subset _ _)
  have hb : (graphsOf D).card ≤ 2*n^2 := realizations hab
  exact (probability_gap hn hm hA hle hb).not_ge (hε ε he he')

end Sub.S8264
