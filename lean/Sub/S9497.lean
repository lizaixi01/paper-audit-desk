import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9497

open Finset SimpleGraph Audit.A7603
open scoped Classical
lemma dle {n:ℕ} {G:Graph n} (u v:Fin n):G.dist u v≤ecc G u:=by
 unfold ecc
 exact le_sup (mem_univ v)
lemma elf {n:ℕ} {G:Graph n} {u:Fin n} {k:ℕ}
  (h:∀ v,G.dist u v≤k):ecc G u≤k:=by
 unfold ecc
 apply Finset.sup_le
 intro v _
 exact h v
lemma eeo {n:ℕ} {G:Graph n} {u v:Fin n} {k:ℕ}
  (h:∀ w,G.dist u w≤k) (hv:G.dist u v=k):ecc G u=k:=
 le_antisymm (elf h) (hv.ge.trans (dle u v))
lemma sdt {n:ℕ} {G:Graph n} (hG:G.IsTree) :
  ∑ x:Fin n,G.degree x=2*n - 2:=by
 have h1:G.edgeFinset.card+1=n:=by
  have h:=hG.card_edgeFinset
  rwa [Fintype.card_fin] at h
 have h2:=sum_degrees_eq_twice_card_edges G
 omega
lemma adn {n:ℕ} {G:Graph n} (hG:G.IsTree) (u:Fin n)
  {v w:Fin n} (h:G.Adj v w):G.dist u v≠G.dist u w:=by
 rcases hG.dist_eq_dist_add_one_of_adj u h with h1 | h1<;>omega
lemma dal {n:ℕ} {G:Graph n} {x y:Fin n} (h:G.Adj x y) :
  G.dist x y≤1:=by
 have:=dist_le (Walk.cons h Walk.nil)
 simpa using this
lemma d1 {n:ℕ} {G:Graph n} {x y:Fin n} (h:G.Adj x y) :
  G.dist x y=1:=
 dist_eq_one_iff_adj.mpr h
lemma dtl {n:ℕ} {G:Graph n} (hG:G.IsTree) (x y z:Fin n) :
  G.dist x z≤G.dist x y+G.dist y z:=
 hG.connected.dist_triangle
lemma ne1 {n:ℕ} {G:Graph n} {w a b:Fin n}
  (hdeg:G.degree w=1) (ha:G.Adj w a) (hb:G.Adj w b):a=b:=by
 have hcard:G.neighborFinset w={a}:=by
  apply eq_singleton_iff_unique_mem.mpr
  constructor
  ·exact (mem_neighborFinset G w _).mpr ha
  ·intro x hx
   have h1:G.neighborFinset w={a}∨True:=Or.inr trivial
   by_contra hne
   have hsub:({a,x}:Finset (Fin n)) ⊆ G.neighborFinset w:=by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    ·exact (mem_neighborFinset G w _).mpr ha
    ·exact hx
   have hc:=card_le_card hsub
   rw [card_pair (Ne.symm hne)] at hc
   unfold degree at hdeg
   omega
 have hbmem:b∈G.neighborFinset w:=(mem_neighborFinset G w b).mpr hb
 rw [hcard] at hbmem
 exact (mem_singleton.mp hbmem).symm
lemma d1s {n:ℕ} {G:Graph n} {w a:Fin n}
  (ha:G.Adj w a) (hsub:∀ v,G.Adj w v → v=a):G.degree w=1:=by
 unfold degree
 have hset:G.neighborFinset w={a}:=by
  ext v
  simp only [mem_neighborFinset,mem_singleton]
  exact ⟨hsub v,fun h=>h.symm ▸ ha⟩
 rw [hset,card_singleton]
lemma dl {n:ℕ} {G:Graph n} (hG:G.IsTree) {w u v:Fin n}
  (hdeg:G.degree w=1) (hu:G.Adj w u) (hv:v≠w) :
  G.dist w v=G.dist u v+1:=by
 obtain ⟨p,hp⟩:=hG.connected.exists_walk_length_eq_dist w v
 cases p with
 | nil=>exact absurd rfl hv
 | cons h p=>
  have hxu:_=u:=ne1 hdeg h hu
  have hle:G.dist u v≤p.length:=by
   rw [← hxu]
   exact dist_le p
  have hupper:G.dist w v≤G.dist u v+1:=by
   calc G.dist w v≤G.dist w u+G.dist u v:=dtl hG w u v
    _=G.dist u v+1:=by rw [d1 hu]; omega
  simp only [Walk.length_cons] at hp
  omega
lemma se1 {n:ℕ} {s:Finset (Fin n)} {f:Fin n → ℕ}
  (h1:∀ v∈s,1≤f v) (hsum:∑ v∈s,f v=s.card) :
  ∀ v∈s,f v=1:=by
 intro v hv
 have hconst:∑ _v∈s,1=s.card:=by simp
 have h:=(sum_eq_sum_iff_of_le h1).mp (by rw [hconst,hsum])
 exact (h v hv).symm
lemma spi {n d:ℕ} {G:Graph n} {p:Fin (d+1) → Fin n}
  (hgeo:geo G p):Function.Injective p:=by
 intro i j hij
 have h:=hgeo i j
 rw [hij] at h
 simp at h
 exact Fin.ext (by unfold Nat.dist at h; omega)
lemma ssc {n d:ℕ} {p:Fin (d+1) → Fin n}
  (hinj:Function.Injective p) (f:Fin n → ℕ) :
  ∑ x:Fin n,f x=(∑ i,f (p i))+∑ w∈(image p univ)ᶜ,f w:=by
 rw [← sum_add_sum_compl (image p univ) f]
 congr 1
 rw [sum_image]
 intro i _ j _ hij
 exact hinj hij
lemma cci {n d:ℕ} {p:Fin (d+1) → Fin n}
  (hinj:Function.Injective p):((image p univ)ᶜ).card=n - (d+1):=by
 rw [card_compl,card_image_of_injective _ hinj,card_univ,Fintype.card_fin,
  Fintype.card_fin]
lemma diam_spine {n d : ℕ} (hn : 0 < n) {G : Graph n}
    (hG : G.IsTree) (hd : diamG G = d) :
    ∃ p : ℕ → Fin n, (∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j) := by
  obtain ⟨a, -, ha⟩ := exists_max_image univ (ecc G)
    ⟨⟨0, hn⟩, mem_univ _⟩
  have hecca : ecc G a = d := by
    apply le_antisymm
    · rw [← hd]
      unfold diamG
      exact le_sup (mem_univ a)
    · rw [← hd]
      unfold diamG
      apply Finset.sup_le
      intro x _
      exact ha x (mem_univ x)
  obtain ⟨b, -, hb⟩ := exists_max_image univ (G.dist a)
    ⟨⟨0, hn⟩, mem_univ _⟩
  have hdist : G.dist a b = d := by
    have h1 : G.dist a b ≤ ecc G a := dle a b
    have h2 : ecc G a ≤ G.dist a b := by
      unfold ecc
      apply Finset.sup_le
      intro x _
      exact hb x (mem_univ x)
    omega
  obtain ⟨walk, hwalk⟩ := hG.connected.exists_walk_length_eq_dist a b
  rw [hdist] at hwalk
  refine ⟨walk.getVert, ?_⟩
  intro i hi j hj
  have hle : ∀ x y : ℕ, x ≤ d → y ≤ d → x ≤ y →
      G.dist (walk.getVert x) (walk.getVert y) ≤ y - x := by
    intro x y hx hy hxy
    obtain ⟨hwalk2, hlen⟩ : ∃ q : G.Walk (walk.getVert x) (walk.getVert y),
        q.length ≤ y - x := by
      refine ⟨((walk.drop x).take (y - x)).copy rfl ?_, ?_⟩
      · rw [Walk.drop_getVert, Nat.add_sub_cancel' hxy]
      · rw [Walk.length_copy, Walk.take_length]
        exact min_le_left _ _
    exact le_trans (dist_le hwalk2) hlen
  rcases le_total i j with hij | hij
  · apply le_antisymm
    · have h := hle i j hi hj hij
      unfold Nat.dist
      omega
    · have h1 : G.dist a (walk.getVert i) ≤ i := by
        have h := hle 0 i (by omega) hi (by omega)
        simpa using h
      have h2 : G.dist (walk.getVert j) b ≤ d - j := by
        have h := hle j d hj le_rfl hj
        have hbd : walk.getVert d = b := by
          rw [← hwalk]
          exact Walk.getVert_length walk
        rwa [hbd] at h
      have htri : G.dist a b ≤ G.dist a (walk.getVert i) +
          G.dist (walk.getVert i) (walk.getVert j) +
          G.dist (walk.getVert j) b := by
        calc G.dist a b ≤ G.dist a (walk.getVert i) +
              G.dist (walk.getVert i) b := dtl hG a _ b
          _ ≤ G.dist a (walk.getVert i) +
              (G.dist (walk.getVert i) (walk.getVert j) +
              G.dist (walk.getVert j) b) := by
            have := dtl hG (walk.getVert i) (walk.getVert j) b
            omega
          _ = _ := by ring
      unfold Nat.dist
      omega
  · have h := hle j i hj hi hij
    have hsymm : G.dist (walk.getVert i) (walk.getVert j) =
        G.dist (walk.getVert j) (walk.getVert i) := SimpleGraph.dist_comm
    have h1 : G.dist a (walk.getVert j) ≤ j := by
      have hh := hle 0 j (by omega) hj (by omega)
      simpa using hh
    have h2 : G.dist (walk.getVert i) b ≤ d - i := by
      have hh := hle i d hi le_rfl hi
      have hbd : walk.getVert d = b := by
        rw [← hwalk]
        exact Walk.getVert_length walk
      rwa [hbd] at hh
    have htri : G.dist a b ≤ G.dist a (walk.getVert j) +
        G.dist (walk.getVert j) (walk.getVert i) +
        G.dist (walk.getVert i) b := by
      calc G.dist a b ≤ G.dist a (walk.getVert j) +
            G.dist (walk.getVert j) b := dtl hG a _ b
        _ ≤ G.dist a (walk.getVert j) +
            (G.dist (walk.getVert j) (walk.getVert i) +
            G.dist (walk.getVert i) b) := by
          have := dtl hG (walk.getVert j) (walk.getVert i) b
          omega
        _ = _ := by ring
    unfold Nat.dist
    omega


lemma dist_getVert_le {n : ℕ} {G : Graph n} {u v : Fin n}
    (walk : G.Walk u v) (i : ℕ) : G.dist u (walk.getVert i) ≤ i := by
  have h := dist_le (walk.take i)
  rw [Walk.take_length] at h
  exact le_trans h (min_le_left _ _)

lemma dist_getVert_le' {n : ℕ} {G : Graph n} {u v : Fin n}
    (walk : G.Walk u v) (i : ℕ) :
    G.dist (walk.getVert i) v ≤ walk.length - i := by
  have h := dist_le (walk.drop i)
  rwa [Walk.drop_length] at h

lemma reachable_delete_of_not_mem {n : ℕ} {G : Graph n} {u v : Fin n}
    {e : Sym2 (Fin n)} (walk : G.Walk u v) (he : e ∉ walk.edges) :
    (G.deleteEdges {e}).Reachable u v := by
  by_contra h
  exact he (Walk.mem_edges_of_not_reachable_deleteEdges walk h)

lemma step_away_right {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    {w : Fin n} {j k : ℕ} (hj : j < d) (hk : k ≤ d) (hjk : j ≤ k)
    (hstep : G.dist w (p (j + 1)) = G.dist w (p j) + 1) :
    G.dist w (p k) = G.dist w (p j) + (k - j) := by
  rcases eq_or_lt_of_le hjk with rfl | hjk'
  · simp
  have hadj : G.Adj (p j) (p (j + 1)) := by
    apply dist_eq_one_iff_adj.mp
    rw [hp j (by omega) (j + 1) (by omega)]
    unfold Nat.dist
    omega
  set e : Sym2 (Fin n) := s(p j, p (j + 1)) with he
  have hbridge : G.IsBridge e :=
    isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj
  have hnotreach : ¬ (G.deleteEdges {e}).Reachable (p j) (p (j + 1)) :=
    hbridge
  have hupper : G.dist w (p k) ≤ G.dist w (p j) + (k - j) := by
    calc G.dist w (p k) ≤ G.dist w (p j) + G.dist (p j) (p k) :=
          dtl hG w (p j) (p k)
      _ = G.dist w (p j) + (k - j) := by
          rw [hp j (by omega) k hk]
          unfold Nat.dist
          omega
  apply le_antisymm hupper
  by_contra hlt
  push_neg at hlt
  -- w reaches p j in the deleted graph
  obtain ⟨walk1, hwalk1⟩ := hG.connected.exists_walk_length_eq_dist w (p j)
  have he1 : e ∉ walk1.edges := by
    intro he_mem
    obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists walk1).mp he_mem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hle := dist_getVert_le walk1 (i + 1)
      rw [h2] at hle
      omega
    · have hle := dist_getVert_le walk1 i
      rw [h1] at hle
      omega
  have hreach1 : (G.deleteEdges {e}).Reachable w (p j) :=
    reachable_delete_of_not_mem walk1 he1
  -- p (j+1) reaches p k in the deleted graph
  obtain ⟨walk2, hwalk2⟩ :=
    hG.connected.exists_walk_length_eq_dist (p (j + 1)) (p k)
  have hdist2 : G.dist (p (j + 1)) (p k) = k - j - 1 := by
    rw [hp (j + 1) (by omega) k hk]
    unfold Nat.dist
    omega
  rw [hdist2] at hwalk2
  have he2 : e ∉ walk2.edges := by
    intro he_mem
    obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists walk2).mp he_mem
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hle := dist_getVert_le' walk2 i
      rw [h1, hwalk2] at hle
      have hdistjk : G.dist (p j) (p k) = k - j := by
        rw [hp j (by omega) k hk]
        unfold Nat.dist
        omega
      omega
    · have hle := dist_getVert_le' walk2 (i + 1)
      rw [h2, hwalk2] at hle
      have hdistjk : G.dist (p j) (p k) = k - j := by
        rw [hp j (by omega) k hk]
        unfold Nat.dist
        omega
      omega
  have hreach2 : (G.deleteEdges {e}).Reachable (p (j + 1)) (p k) :=
    reachable_delete_of_not_mem walk2 he2
  -- shortest walk w to p k
  obtain ⟨walk3, hwalk3⟩ := hG.connected.exists_walk_length_eq_dist w (p k)
  have hdistjk : G.dist (p j) (p k) = k - j := by
    rw [hp j (by omega) k hk]
    unfold Nat.dist
    omega
  have hdistj1k : G.dist (p (j + 1)) (p k) = k - j - 1 := hdist2
  by_cases he3 : e ∈ walk3.edges
  · obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists walk3).mp he3
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hle1 := dist_getVert_le walk3 i
      rw [h1] at hle1
      have hle2 := dist_getVert_le' walk3 (i + 1)
      rw [h2, hwalk3] at hle2
      omega
    · have hle1 := dist_getVert_le walk3 i
      rw [h1] at hle1
      have hle2 := dist_getVert_le' walk3 (i + 1)
      rw [h2, hwalk3] at hle2
      omega
  · have hreach3 : (G.deleteEdges {e}).Reachable w (p k) :=
      reachable_delete_of_not_mem walk3 he3
    exact hnotreach ((hreach1.symm.trans hreach3).trans hreach2.symm)

lemma step_away_left {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    {w : Fin n} {j k : ℕ} (hj : j < d) (hk : k ≤ d) (hkj : k ≤ j + 1)
    (hstep : G.dist w (p j) = G.dist w (p (j + 1)) + 1) :
    G.dist w (p k) = G.dist w (p (j + 1)) + (j + 1 - k) := by
  -- apply right version to reversed spine
  have hp' : ∀ i ≤ d, ∀ j' ≤ d,
      G.dist (p (d - i)) (p (d - j')) = Nat.dist i j' := by
    intro i hi j' hj'
    rw [hp (d - i) (by omega) (d - j') (by omega)]
    unfold Nat.dist
    omega
  have h := step_away_right hG hp' (w := w) (j := d - (j + 1))
    (k := d - k) (by omega) (by omega) (by omega) (by
      show G.dist w (p (d - (d - (j + 1) + 1))) =
        G.dist w (p (d - (d - (j + 1)))) + 1
      have e1 : d - (d - (j + 1) + 1) = j := by omega
      have e2 : d - (d - (j + 1)) = j + 1 := by omega
      rw [e1, e2]
      exact hstep)
  have e1 : d - (d - k) = k := by omega
  have e2 : d - (d - (j + 1)) = j + 1 := by omega
  have e3 : (d - k) - (d - (j + 1)) = j + 1 - k := by omega
  rw [e1, e2, e3] at h
  exact h

lemma adj_spine {n d : ℕ} {G : Graph n} {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    {j : ℕ} (hj : j < d) : G.Adj (p j) (p (j + 1)) := by
  apply dist_eq_one_iff_adj.mp
  rw [hp j (by omega) (j + 1) (by omega)]
  unfold Nat.dist
  omega

lemma projection {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    (w : Fin n) :
    ∃ i ≤ d, G.dist w (p 0) = G.dist w (p i) + i ∧
      G.dist w (p d) = G.dist w (p i) + (d - i) ∧
      (∀ j < d, j < i → G.dist w (p j) = G.dist w (p (j + 1)) + 1) ∧
      (∀ j < d, i ≤ j → G.dist w (p (j + 1)) = G.dist w (p j) + 1) := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image (range (d + 1))
    (fun t => G.dist w (p t)) ⟨0, mem_range.mpr (by omega)⟩
  rw [mem_range] at hi
  have hi' : i ≤ d := by omega
  have hmin' : ∀ t ≤ d, G.dist w (p i) ≤ G.dist w (p t) := by
    intro t ht
    exact hmin t (mem_range.mpr (by omega))
  have hleft : ∀ j < d, j < i →
      G.dist w (p j) = G.dist w (p (j + 1)) + 1 := by
    intro j hj hji
    rcases hG.dist_eq_dist_add_one_of_adj w (adj_spine hp hj) with h | h
    · exact h
    · have haway := step_away_right hG hp hj hi' (le_of_lt hji) h
      have := hmin' j (by omega)
      omega
  have hright : ∀ j < d, i ≤ j →
      G.dist w (p (j + 1)) = G.dist w (p j) + 1 := by
    intro j hj hij
    rcases hG.dist_eq_dist_add_one_of_adj w (adj_spine hp hj) with h | h
    · have haway := step_away_left hG hp hj hi' (by omega) h
      have := hmin' (j + 1) (by omega)
      omega
    · exact h
  refine ⟨i, hi', ?_, ?_, hleft, hright⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp
    · have hstep := hleft (i - 1) (by omega) (by omega)
      have e : i - 1 + 1 = i := by omega
      have haway := step_away_left hG hp (j := i - 1) (k := 0)
        (by omega) (by omega) (by omega) hstep
      rw [e] at haway
      omega
  · rcases eq_or_lt_of_le hi' with rfl | hi_lt
    · simp
    · have hstep := hright i hi_lt le_rfl
      have haway := step_away_right hG hp (j := i) (k := d)
        hi_lt le_rfl hi' hstep
      omega

lemma dist_spine_formula {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    (w : Fin n) (i : ℕ) (hi : i ≤ d) :
    ∃ j ≤ d, G.dist w (p i) = G.dist w (p j) + Nat.dist i j ∧
      G.dist w (p 0) = G.dist w (p j) + j ∧
      G.dist w (p d) = G.dist w (p j) + (d - j) := by
  obtain ⟨j, hj, h0, hd, hleft, hright⟩ := projection hG hp w
  refine ⟨j, hj, ?_, h0, hd⟩
  rcases lt_trichotomy i j with h | h | h
  · have hstep := hleft (j - 1) (by omega) (by omega)
    have e : j - 1 + 1 = j := by omega
    have haway := step_away_left hG hp (j := j - 1) (k := i)
      (by omega) hi (by omega) hstep
    rw [e] at haway
    unfold Nat.dist
    omega
  · subst h
    simp
  · have hstep := hright j (by omega) le_rfl
    have haway := step_away_right hG hp (j := j) (k := i)
      (by omega) hi (le_of_lt h) hstep
    unfold Nat.dist
    omega


lemma dist_le_diamG {n : ℕ} {G : Graph n} (u v : Fin n) :
    G.dist u v ≤ diamG G := by
  calc G.dist u v ≤ ecc G u := dle u v
    _ ≤ diamG G := by
        unfold diamG
        exact le_sup (mem_univ u)

lemma ecc_le_diamG {n : ℕ} {G : Graph n} (u : Fin n) :
    ecc G u ≤ diamG G := by
  unfold diamG
  exact le_sup (mem_univ u)

lemma ecc_spine_eq {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    (hd : diamG G = d) {i : ℕ} (hi : i ≤ d) :
    ecc G (p i) = max i (d - i) := by
  apply le_antisymm
  · apply elf
    intro w
    obtain ⟨j, hj, hform, h0, hd'⟩ := dist_spine_formula hG hp w i hi
    have hle0 : G.dist w (p 0) ≤ d := by
      have := dist_le_diamG (G := G) w (p 0)
      omega
    have hled : G.dist w (p d) ≤ d := by
      have := dist_le_diamG (G := G) w (p d)
      omega
    have hcomm : G.dist (p i) w = G.dist w (p i) := SimpleGraph.dist_comm
    rw [hcomm, hform]
    unfold Nat.dist at *
    omega
  · apply max_le
    · have h : G.dist (p i) (p 0) = i := by
        rw [hp i hi 0 (by omega)]
        unfold Nat.dist
        omega
      calc i = G.dist (p i) (p 0) := h.symm
        _ ≤ ecc G (p i) := dle _ _
    · have h : G.dist (p i) (p d) = d - i := by
        rw [hp i hi d le_rfl]
        unfold Nat.dist
        omega
      calc d - i = G.dist (p i) (p d) := h.symm
        _ ≤ ecc G (p i) := dle _ _

def baseDeg (d i : ℕ) : ℕ := if i = 0 ∨ i = d then 1 else 2

lemma deg_pos_of_tree {n : ℕ} {G : Graph n} (hG : G.IsTree)
    (hn : 2 ≤ n) (w : Fin n) : 1 ≤ G.degree w := by
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ≠ w := by
    by_contra h
    push_neg at h
    have : n ≤ 1 := by
      have hcard : Fintype.card (Fin n) ≤ 1 := by
        apply Fintype.card_le_one_iff.mpr
        intro a b
        rw [h a, h b]
      rwa [Fintype.card_fin] at hcard
    omega
  obtain ⟨walk, -⟩ := hG.connected.exists_walk_length_eq_dist w v
  cases walk with
  | nil => exact absurd rfl hv
  | cons h walk =>
    unfold degree
    rw [Finset.one_le_card]
    exact ⟨_, (mem_neighborFinset G w _).mpr h⟩

lemma deg_spine_ge_base {n d : ℕ} {G : Graph n} {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    (hd : 2 ≤ d) {i : ℕ} (hi : i ≤ d) :
    baseDeg d i ≤ G.degree (p i) := by
  unfold baseDeg degree
  by_cases h : i = 0 ∨ i = d
  · rw [if_pos h]
    rw [Finset.one_le_card]
    rcases h with rfl | h
    · exact ⟨p 1, (mem_neighborFinset G (p 0) (p 1)).mpr
        (adj_spine hp (by omega))⟩
    · rw [h]
      have hadj : G.Adj (p (d - 1)) (p d) := by
        have h := adj_spine hp (j := d - 1) (by omega)
        have e : d - 1 + 1 = d := by omega
        rwa [e] at h
      exact ⟨p (d - 1), (mem_neighborFinset G (p d) (p (d - 1))).mpr
        hadj.symm⟩
  · rw [if_neg h]
    push_neg at h
    have hsub : ({p (i - 1), p (i + 1)} : Finset (Fin n)) ⊆
        G.neighborFinset (p i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · have hadj := adj_spine hp (j := i - 1) (by omega)
        have e : i - 1 + 1 = i := by omega
        rw [e] at hadj
        exact hadj.symm
      · exact adj_spine hp (by omega)
    have hcard := card_le_card hsub
    have hne : p (i - 1) ≠ p (i + 1) := by
      intro heq
      have hdist := hp (i - 1) (by omega) (i + 1) (by omega)
      rw [heq] at hdist
      simp at hdist
      unfold Nat.dist at hdist
      omega
    rw [card_pair hne] at hcard
    exact hcard


lemma sum_baseDeg {d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ range (d + 1), baseDeg d i = 2 * d := by
  have hterm : ∀ i : ℕ, baseDeg d i =
      1 + (if i = 0 ∨ i = d then 0 else 1) := by
    intro i
    unfold baseDeg
    by_cases h : i = 0 ∨ i = d <;> simp [h]
  rw [sum_congr rfl (fun i _ => hterm i), sum_add_distrib]
  have h1 : ∑ _i ∈ range (d + 1), (1 : ℕ) = d + 1 := by simp
  have h2 : ∑ i ∈ range (d + 1),
      (if i = 0 ∨ i = d then 0 else 1) = d - 1 := by
    have heq : ∀ i : ℕ, (if i = 0 ∨ i = d then 0 else 1) =
        if ¬ (i = 0 ∨ i = d) then 1 else 0 := by
      intro i
      by_cases h : i = 0 ∨ i = d <;> simp [h]
    rw [sum_congr rfl (fun i _ => heq i), sum_boole]
    have hfilter : (range (d + 1)).filter (fun i => ¬ (i = 0 ∨ i = d)) =
        range (d + 1) \ {0, d} := by
      ext i
      simp only [mem_filter, mem_range, mem_sdiff, mem_insert,
        mem_singleton]
    rw [hfilter, card_sdiff]
    have hsub : ({0, d} : Finset ℕ) ⊆ range (d + 1) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_range]
      rcases hx with rfl | rfl <;> omega
    rw [inter_eq_left.mpr hsub]
    have hcard : ({0, d} : Finset ℕ).card = 2 := by
      rw [card_pair]
      omega
    rw [hcard, card_range]
    simp only [Nat.cast_id]
    omega
  omega

lemma sum_base_indicator {d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ range d, baseDeg d i * (if 2 * i ≤ d then 1 else 0) =
      1 + 2 * (d / 2) := by
  have hterm : ∀ i : ℕ, baseDeg d i * (if 2 * i ≤ d then 1 else 0) =
      if 2 * i ≤ d then baseDeg d i else 0 := by
    intro i
    by_cases h : 2 * i ≤ d <;> simp [h]
  rw [sum_congr rfl (fun i _ => hterm i), ← sum_filter]
  have hfilter : (range d).filter (fun i => 2 * i ≤ d) =
      range (d / 2 + 1) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [hfilter, sum_range_succ']
  have hbase0 : baseDeg d 0 = 1 := by
    unfold baseDeg
    simp
  rw [hbase0]
  have hsum : ∑ i ∈ range (d / 2), baseDeg d (i + 1) = 2 * (d / 2) := by
    rw [sum_congr rfl (g := fun _ => 2) ?_]
    · simp [sum_const, card_range]
      ring
    · intro i hi
      rw [mem_range] at hi
      unfold baseDeg
      rw [if_neg]
      push_neg
      constructor
      · omega
      · omega
  omega

lemma sum_baseDeg_max (d : ℕ) :
    ∑ i ∈ range (d + 1), baseDeg d i * max i (d - i) = pathIndex d := by
  induction d with
  | zero => simp [baseDeg, pathIndex]
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [baseDeg, pathIndex, sum_range_succ]
    · have hdecomp : ∑ i ∈ range (d + 1 + 1),
          baseDeg (d + 1) i * max i (d + 1 - i) =
          (∑ i ∈ range (d + 1), baseDeg d i * max i (d - i)) +
            (2 * d + 2 + 2 * (d / 2)) := by
        have hleft : ∑ i ∈ range (d + 1 + 1),
            baseDeg (d + 1) i * max i (d + 1 - i) =
            (∑ i ∈ range d, baseDeg (d + 1) i * max i (d + 1 - i)) +
              baseDeg (d + 1) d * max d (d + 1 - d) +
              baseDeg (d + 1) (d + 1) * max (d + 1) (d + 1 - (d + 1)) := by
          rw [sum_range_succ, sum_range_succ]
        have hright : ∑ i ∈ range (d + 1),
            baseDeg d i * max i (d - i) =
            (∑ i ∈ range d, baseDeg d i * max i (d - i)) +
              baseDeg d d * max d (d - d) := by
          rw [sum_range_succ]
        have hpoint : ∀ i ∈ range d,
            baseDeg (d + 1) i * max i (d + 1 - i) =
            baseDeg d i * max i (d - i) +
              baseDeg d i * (if 2 * i ≤ d then 1 else 0) := by
          intro i hi
          rw [mem_range] at hi
          have hbase : baseDeg (d + 1) i = baseDeg d i := by
            unfold baseDeg
            by_cases h : i = 0
            · simp [h]
            · have h1 : ¬ (i = 0 ∨ i = d + 1) := by
                push_neg
                exact ⟨h, by omega⟩
              have h2 : ¬ (i = 0 ∨ i = d) := by
                push_neg
                exact ⟨h, by omega⟩
              rw [if_neg h1, if_neg h2]
          rw [hbase]
          by_cases h : 2 * i ≤ d
          · rw [if_pos h]
            have e1 : max i (d + 1 - i) = d + 1 - i := by
              apply max_eq_right
              omega
            have e2 : max i (d - i) = d - i := by
              apply max_eq_right
              omega
            rw [e1, e2]
            have : baseDeg d i * (d + 1 - i) =
                baseDeg d i * (d - i) + baseDeg d i := by
              rw [← Nat.mul_succ]
              congr 1
              omega
            omega
          · rw [if_neg h]
            have e1 : max i (d + 1 - i) = i := by
              apply max_eq_left
              omega
            have e2 : max i (d - i) = i := by
              apply max_eq_left
              omega
            rw [e1, e2]
            simp
        rw [hleft, hright, sum_congr rfl hpoint, sum_add_distrib,
          sum_base_indicator hd]
        have hb1 : baseDeg (d + 1) d = 2 := by
          unfold baseDeg
          rw [if_neg]
          push_neg
          omega
        have hb2 : baseDeg (d + 1) (d + 1) = 1 := by
          unfold baseDeg
          simp
        have hb3 : baseDeg d d = 1 := by
          unfold baseDeg
          simp
        rw [hb1, hb2, hb3]
        have e1 : max d (d + 1 - d) = d := by
          have : d + 1 - d = 1 := by omega
          rw [this]
          exact max_eq_left hd
        have e2 : max (d + 1) (d + 1 - (d + 1)) = d + 1 := by simp
        have e3 : max d (d - d) = d := by simp
        rw [e1, e2, e3]
        ring
      rw [hdecomp, ih]
      unfold pathIndex
      have hexp : 3 * (d + 1) ^ 2 + 1 = 3 * d ^ 2 + 6 * d + 4 := by ring
      rw [hexp]
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hd_eq : d = 2 * m := by omega
        rw [hd_eq]
        simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        ring_nf
        omega
      · have hd_eq : d = 2 * m + 1 := by omega
        rw [hd_eq]
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [hdiv]
        ring_nf
        omega


lemma deg_gt_base_of_off_neighbor {n d : ℕ} {G : Graph n} {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    (hd : 2 ≤ d) {i : ℕ} (hi : i ≤ d) {w : Fin n}
    (hadj : G.Adj (p i) w) (hw : ∀ j ≤ d, w ≠ p j) :
    baseDeg d i < G.degree (p i) := by
  unfold baseDeg degree
  by_cases h : i = 0 ∨ i = d
  · rw [if_pos h]
    rcases h with rfl | h
    · have hsub : ({p 1, w} : Finset (Fin n)) ⊆
          G.neighborFinset (p 0) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact adj_spine hp (by omega)
        · exact hadj
      have hcard := card_le_card hsub
      rw [card_pair (Ne.symm (hw 1 (by omega)))] at hcard
      omega
    · rw [h] at hadj ⊢
      have hadj' : G.Adj (p d) (p (d - 1)) := by
        have hh := adj_spine hp (j := d - 1) (by omega)
        have e : d - 1 + 1 = d := by omega
        rw [e] at hh
        exact hh.symm
      have hsub : ({p (d - 1), w} : Finset (Fin n)) ⊆
          G.neighborFinset (p d) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact hadj'
        · exact hadj
      have hcard := card_le_card hsub
      rw [card_pair (Ne.symm (hw (d - 1) (by omega)))] at hcard
      omega
  · rw [if_neg h]
    push_neg at h
    have hsub : ({p (i - 1), p (i + 1), w} : Finset (Fin n)) ⊆
        G.neighborFinset (p i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · have hh := adj_spine hp (j := i - 1) (by omega)
        have e : i - 1 + 1 = i := by omega
        rw [e] at hh
        exact hh.symm
      · exact adj_spine hp (by omega)
      · exact hadj
    have hcard := card_le_card hsub
    have hne1 : p (i - 1) ≠ p (i + 1) := by
      intro heq
      have hdist := hp (i - 1) (by omega) (i + 1) (by omega)
      rw [heq] at hdist
      simp at hdist
      unfold Nat.dist at hdist
      omega
    have hne2 : p (i - 1) ≠ w := Ne.symm (hw (i - 1) (by omega))
    have hne3 : p (i + 1) ≠ w := Ne.symm (hw (i + 1) (by omega))
    have hcard3 : ({p (i - 1), p (i + 1), w} : Finset (Fin n)).card = 3 := by
      rw [card_insert_of_notMem, card_pair hne3]
      simp only [mem_insert, mem_singleton]
      push_neg
      exact ⟨hne1, hne2⟩
    omega

lemma deg_eq_base_of_no_off_neighbor {n d : ℕ} {G : Graph n}
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    (hd : 2 ≤ d) {i : ℕ} (hi : i ≤ d)
    (hno : ∀ u, G.Adj (p i) u → ∃ j ≤ d, u = p j) :
    G.degree (p i) = baseDeg d i := by
  have hge := deg_spine_ge_base hp hd hi
  apply le_antisymm _ hge
  unfold baseDeg degree
  by_cases h : i = 0 ∨ i = d
  · rw [if_pos h]
    rcases h with rfl | h
    · have hsub : G.neighborFinset (p 0) ⊆ {p 1} := by
        intro x hx
        rw [mem_neighborFinset] at hx
        obtain ⟨j, hj, rfl⟩ := hno x hx
        have hdist : G.dist (p 0) (p j) = 1 := d1 hx
        rw [hp 0 (by omega) j hj] at hdist
        unfold Nat.dist at hdist
        have : j = 1 := by omega
        subst this
        exact mem_singleton_self _
      calc (G.neighborFinset (p 0)).card ≤ ({p 1} : Finset (Fin n)).card :=
            card_le_card hsub
        _ = 1 := card_singleton _
    · rw [h] at hno ⊢
      have hsub : G.neighborFinset (p d) ⊆ {p (d - 1)} := by
        intro x hx
        rw [mem_neighborFinset] at hx
        obtain ⟨j, hj, rfl⟩ := hno x hx
        have hdist : G.dist (p d) (p j) = 1 := d1 hx
        rw [hp d le_rfl j hj] at hdist
        unfold Nat.dist at hdist
        have : j = d - 1 := by omega
        subst this
        exact mem_singleton_self _
      calc (G.neighborFinset (p d)).card ≤
            ({p (d - 1)} : Finset (Fin n)).card := card_le_card hsub
        _ = 1 := card_singleton _
  · rw [if_neg h]
    push_neg at h
    have hsub : G.neighborFinset (p i) ⊆ {p (i - 1), p (i + 1)} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      obtain ⟨j, hj, rfl⟩ := hno x hx
      have hdist : G.dist (p i) (p j) = 1 := d1 hx
      rw [hp i hi j hj] at hdist
      unfold Nat.dist at hdist
      simp only [mem_insert, mem_singleton]
      have hjj : j = i - 1 ∨ j = i + 1 := by omega
      rcases hjj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    calc (G.neighborFinset (p i)).card ≤
          ({p (i - 1), p (i + 1)} : Finset (Fin n)).card :=
          card_le_card hsub
      _ ≤ 2 := by
          have := card_insert_le (p (i - 1)) ({p (i + 1)} : Finset (Fin n))
          simp at this ⊢
          omega


lemma deg_eq_one_of_ecc_eq_diam {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    (hd : 2 ≤ d) (hdiam : diamG G = d) (hn : 2 ≤ n) {w : Fin n}
    (hecc : ecc G w = d) : G.degree w = 1 := by
  obtain ⟨v, -, hv⟩ := exists_max_image univ (G.dist w)
    ⟨w, mem_univ w⟩
  have hdist : G.dist w v = d := by
    have h1 : G.dist w v ≤ ecc G w := dle w v
    have h2 : ecc G w ≤ G.dist w v := by
      unfold ecc
      apply Finset.sup_le
      intro x _
      exact hv x (mem_univ x)
    omega
  obtain ⟨walk, hwalk⟩ := hG.connected.exists_walk_length_eq_dist w v
  rw [hdist] at hwalk
  have hpath : walk.IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [hwalk, hdist]
  set x : Fin n := walk.getVert 1 with hx
  have hadj_wx : G.Adj w x := by
    have h := Walk.adj_getVert_succ walk (i := 0) (by omega)
    simpa [hx] using h
  have hdeg_pos : 1 ≤ G.degree w := deg_pos_of_tree hG hn w
  by_contra hdeg_ne
  have hdeg2 : 2 ≤ G.degree w := by omega
  obtain ⟨u, hu_adj, hu_ne⟩ : ∃ u, G.Adj w u ∧ u ≠ x := by
    by_contra hcon
    push_neg at hcon
    have hsub : G.neighborFinset w ⊆ {x} := by
      intro y hy
      rw [mem_neighborFinset] at hy
      have : y = x := hcon y hy
      simp [this]
    have hcard := card_le_card hsub
    simp only [card_singleton] at hcard
    unfold degree at hdeg2
    omega
  have hdist_uv : G.dist u v = d - 1 := by
    rcases hG.dist_eq_dist_add_one_of_adj v hu_adj with h | h
    · have hle : G.dist v u ≤ d := by
        have hle' := dist_le_diamG (G := G) v u
        rwa [hdiam] at hle'
      have hcomm1 : G.dist v u = G.dist u v := SimpleGraph.dist_comm
      have hcomm2 : G.dist v w = G.dist w v := SimpleGraph.dist_comm
      rw [hcomm1, hcomm2, hdist] at h
      omega
    · have hle : G.dist v u ≤ d := by
        have hle' := dist_le_diamG (G := G) v u
        rwa [hdiam] at hle'
      have hcomm1 : G.dist v u = G.dist u v := SimpleGraph.dist_comm
      have hcomm2 : G.dist v w = G.dist w v := SimpleGraph.dist_comm
      rw [hcomm1, hcomm2, hdist] at h
      rw [hcomm1] at hle
      omega
  obtain ⟨walk2, hwalk2⟩ := hG.connected.exists_walk_length_eq_dist u v
  rw [hdist_uv] at hwalk2
  have hpath2 : walk2.IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [hwalk2, hdist_uv]
  have hu_not_mem : u ∉ walk.support := by
    intro hu_mem
    obtain ⟨t, htu, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hu_mem
    have hle1 : G.dist w u ≤ t := by
      have h := dist_getVert_le walk t
      rwa [htu] at h
    have hle2 : G.dist u v ≤ d - t := by
      have h := dist_getVert_le' walk t
      rw [htu, hwalk] at h
      exact h
    have hdist_wu : G.dist w u = 1 := d1 hu_adj
    have ht1 : t = 1 := by omega
    apply hu_ne
    rw [← htu, ht1]
  have hpath3 : (Walk.cons hu_adj.symm walk).IsPath :=
    hpath.cons hu_not_mem
  have heq := hG.isAcyclic.path_unique ⟨walk2, hpath2⟩
    ⟨Walk.cons hu_adj.symm walk, hpath3⟩
  have hlen : walk2.length = (Walk.cons hu_adj.symm walk).length :=
    congrArg (fun P : G.Path u v => P.1.length) heq
  simp only [Walk.length_cons, hwalk, hwalk2] at hlen
  omega

lemma deg_end_eq_base {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    (hd : 2 ≤ d) (hdiam : diamG G = d) {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    {i : ℕ} (hi : i = 0 ∨ i = d) :
    G.degree (p i) = baseDeg d i := by
  apply deg_eq_base_of_no_off_neighbor hp hd (by omega)
  intro u hu
  by_contra hcon
  push_neg at hcon
  have hu_off : ∀ j ≤ d, u ≠ p j := fun j hj huj => hcon j hj huj
  obtain ⟨j, hj, h0, hd', -, -⟩ := projection hG hp u
  have hpos : 1 ≤ G.dist u (p j) := by
    rcases Nat.eq_zero_or_pos (G.dist u (p j)) with h | h
    · exfalso
      exact hu_off j hj (hG.connected.dist_eq_zero_iff.mp h)
    · exact h
  rcases hi with rfl | hi
  · have hdist : G.dist u (p 0) = 1 := by
      rw [SimpleGraph.dist_comm]
      exact d1 hu
    have hle : G.dist u (p d) ≤ d := by
      have := dist_le_diamG (G := G) u (p d)
      omega
    omega
  · rw [hi] at hu
    have hdist : G.dist u (p d) = 1 := by
      rw [SimpleGraph.dist_comm]
      exact d1 hu
    have hle : G.dist u (p 0) ≤ d := by
      have := dist_le_diamG (G := G) u (p 0)
      omega
    omega

lemma spine_upper_data {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    (hd : 2 ≤ d) (hdiam : diamG G = d) (hn : d + 1 ≤ n)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j) :
    xi G ≤ pathIndex d + (n - d - 1) * (2 * d - 1) ∧
    (xi G = pathIndex d + (n - d - 1) * (2 * d - 1) →
      (∀ i ≤ d, G.degree (p i) = baseDeg d i ∨ i = 1 ∨ i = d - 1) ∧
      ∀ w, (∀ i ≤ d, w ≠ p i) →
        G.degree w = 1 ∧ ecc G w = d) ∧
    ((∀ i ≤ d, G.degree (p i) = baseDeg d i ∨ i = 1 ∨ i = d - 1) →
      (∀ w, (∀ i ≤ d, w ≠ p i) →
        G.degree w = 1 ∧ ecc G w = d) →
      xi G = pathIndex d + (n - d - 1) * (2 * d - 1)) := by
  set q : Fin (d + 1) → Fin n := fun i => p i.val with hq
  have hgeo : geo G q := by
    intro i j
    exact hp i.val (by omega) j.val (by omega)
  have hinj : Function.Injective q := spi hgeo
  set S : Finset (Fin n) := (image q univ)ᶜ with hS
  have hcardS : S.card = n - (d + 1) := cci hinj
  have hS_iff : ∀ w : Fin n, w ∈ S ↔ ∀ i ≤ d, w ≠ p i := by
    intro w
    constructor
    · intro hw i hi hwi
      rw [hS, mem_compl, mem_image] at hw
      apply hw
      exact ⟨⟨i, by omega⟩, mem_univ _, hwi.symm⟩
    · intro hw
      rw [hS, mem_compl, mem_image]
      push_neg
      intro i _
      exact Ne.symm (hw i.val (by omega))
  have hdecomp : ∀ f : Fin n → ℕ, ∑ x : Fin n, f x =
      (∑ i ∈ range (d + 1), f (p i)) + ∑ w ∈ S, f w := by
    intro f
    rw [ssc hinj f]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => f (p i)) (d + 1)
  have hxi : xi G = (∑ i ∈ range (d + 1),
        G.degree (p i) * ecc G (p i)) +
      ∑ w ∈ S, G.degree w * ecc G w := hdecomp _
  have hdeg_total : (∑ i ∈ range (d + 1), G.degree (p i)) +
      (∑ w ∈ S, G.degree w) = 2 * n - 2 := by
    rw [← hdecomp (fun x => G.degree x)]
    exact sdt hG
  have hextra : (∑ i ∈ range (d + 1),
        (G.degree (p i) - baseDeg d i)) +
      (∑ w ∈ S, (G.degree w - 1)) = n - d - 1 := by
    have h1 : ∑ i ∈ range (d + 1), (G.degree (p i) - baseDeg d i) =
        (∑ i ∈ range (d + 1), G.degree (p i)) - 2 * d := by
      rw [sum_tsub_distrib]
      · rw [sum_baseDeg (by omega)]
      · intro i hi
        rw [mem_range] at hi
        exact deg_spine_ge_base hp hd (by omega)
    have h2 : ∑ w ∈ S, (G.degree w - 1) =
        (∑ w ∈ S, G.degree w) - S.card := by
      rw [sum_tsub_distrib]
      · simp
      · intro w _
        exact deg_pos_of_tree hG (by omega) w
    have hspine_deg_ge : 2 * d ≤
        ∑ i ∈ range (d + 1), G.degree (p i) := by
      rw [← sum_baseDeg (d := d) (by omega)]
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      exact deg_spine_ge_base hp hd (by omega)
    have hoff_deg_ge : S.card ≤ ∑ w ∈ S, G.degree w := by
      have h := sum_le_sum (s := S) (f := fun _ => 1)
        (g := fun w => G.degree w) (fun w _ =>
          deg_pos_of_tree hG (by omega) w)
      simpa using h
    rw [h1, h2, hcardS] at *
    omega
  have hspine_bound : ∀ i ∈ range (d + 1),
      G.degree (p i) * ecc G (p i) ≤
      baseDeg d i * max i (d - i) +
        (G.degree (p i) - baseDeg d i) * (d - 1) := by
    intro i hi
    rw [mem_range] at hi
    have hi' : i ≤ d := by omega
    have hecc : ecc G (p i) = max i (d - i) :=
      ecc_spine_eq hG hp hdiam hi'
    have hdeg := deg_spine_ge_base hp hd hi'
    obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
    rw [hecc, hdeg_eq]
    simp only [Nat.add_sub_cancel_left]
    by_cases hmax : max i (d - i) ≤ d - 1
    · have hmul : extra * max i (d - i) ≤ extra * (d - 1) :=
        Nat.mul_le_mul_left extra hmax
      nlinarith
    · have hi_end : i = 0 ∨ i = d := by omega
      have hdeg_end : G.degree (p i) = baseDeg d i :=
        deg_end_eq_base hG hd hdiam hp hi_end
      rw [hdeg_eq] at hdeg_end
      have hextra0 : extra = 0 := by omega
      subst hextra0
      simp
  have hoff_bound : ∀ w ∈ S,
      G.degree w * ecc G w ≤ d + (G.degree w - 1) * (d - 1) := by
    intro w hw
    have hecc_le : ecc G w ≤ d := by
      have h := ecc_le_diamG (G := G) w
      rwa [hdiam] at h
    have hdeg : 1 ≤ G.degree w := deg_pos_of_tree hG (by omega) w
    obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
    rw [hdeg_eq]
    simp only [Nat.add_sub_cancel_left]
    rcases Nat.eq_zero_or_pos extra with rfl | hpos
    · simp
      exact hecc_le
    · have hecc_lt : ecc G w ≤ d - 1 := by
        by_contra hcon
        push_neg at hcon
        have hecc_eq : ecc G w = d := by omega
        have hdeg1 : G.degree w = 1 :=
          deg_eq_one_of_ecc_eq_diam hG hd hdiam (by omega) hecc_eq
        omega
      have hmul : (1 + extra) * ecc G w ≤ (1 + extra) * (d - 1) :=
        Nat.mul_le_mul_left _ hecc_lt
      nlinarith
  have hLsum : (∑ i ∈ range (d + 1),
        (baseDeg d i * max i (d - i) +
          (G.degree (p i) - baseDeg d i) * (d - 1))) +
      (∑ w ∈ S, (d + (G.degree w - 1) * (d - 1))) =
      pathIndex d + (n - d - 1) * (2 * d - 1) := by
    rw [sum_add_distrib, sum_add_distrib, sum_baseDeg_max,
      ← sum_mul, ← sum_mul]
    have hconst : ∑ _w ∈ S, d = S.card * d := by
      rw [sum_const, smul_eq_mul]
    rw [hconst, hcardS]
    have hmul : (d - 1) * (∑ i ∈ range (d + 1),
          (G.degree (p i) - baseDeg d i)) +
        (d - 1) * (∑ w ∈ S, (G.degree w - 1)) =
        (d - 1) * (n - d - 1) := by
      rw [← mul_add, hextra]
    have hcard_eq : n - (d + 1) = n - d - 1 := by omega
    rw [hcard_eq]
    have hprod : (n - d - 1) * (2 * d - 1) =
        (n - d - 1) * d + (d - 1) * (n - d - 1) := by
      rw [mul_comm (d - 1) (n - d - 1), ← mul_add]
      congr 1
      omega
    rw [hprod]
    have hcomm1 : (∑ i ∈ range (d + 1),
          (G.degree (p i) - baseDeg d i)) * (d - 1) =
        (d - 1) * (∑ i ∈ range (d + 1),
          (G.degree (p i) - baseDeg d i)) := mul_comm _ _
    have hcomm2 : (∑ w ∈ S, (G.degree w - 1)) * (d - 1) =
        (d - 1) * (∑ w ∈ S, (G.degree w - 1)) := mul_comm _ _
    omega
  have hspine_sum_bound : ∑ i ∈ range (d + 1),
        G.degree (p i) * ecc G (p i) ≤
      ∑ i ∈ range (d + 1),
        (baseDeg d i * max i (d - i) +
          (G.degree (p i) - baseDeg d i) * (d - 1)) :=
    sum_le_sum hspine_bound
  have hoff_sum_bound : ∑ w ∈ S, G.degree w * ecc G w ≤
      ∑ w ∈ S, (d + (G.degree w - 1) * (d - 1)) :=
    sum_le_sum hoff_bound
  refine ⟨by omega, ?_, ?_⟩
  · intro heq
    have hspine_eq : ∑ i ∈ range (d + 1),
          G.degree (p i) * ecc G (p i) =
        ∑ i ∈ range (d + 1),
          (baseDeg d i * max i (d - i) +
            (G.degree (p i) - baseDeg d i) * (d - 1)) := by omega
    have hoff_eq : ∑ w ∈ S, G.degree w * ecc G w =
        ∑ w ∈ S, (d + (G.degree w - 1) * (d - 1)) := by omega
    have hspine_term := (sum_eq_sum_iff_of_le hspine_bound).mp hspine_eq
    have hoff_term := (sum_eq_sum_iff_of_le hoff_bound).mp hoff_eq
    constructor
    · intro i hi
      have hterm := hspine_term i (mem_range.mpr (by omega))
      have hecc : ecc G (p i) = max i (d - i) :=
        ecc_spine_eq hG hp hdiam hi
      rw [hecc] at hterm
      have hdeg := deg_spine_ge_base hp hd hi
      obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
      rw [hdeg_eq] at hterm
      simp only [Nat.add_sub_cancel_left] at hterm
      have hmul : extra * max i (d - i) = extra * (d - 1) := by
        nlinarith
      rcases Nat.eq_zero_or_pos extra with rfl | hpos
      · left
        omega
      · right
        have hmax : max i (d - i) = d - 1 :=
          Nat.mul_left_cancel hpos hmul
        omega
    · intro w hw
      have hterm := hoff_term w ((hS_iff w).mpr hw)
      have hecc_le : ecc G w ≤ d := by
        have h := ecc_le_diamG (G := G) w
        rwa [hdiam] at h
      have hdeg : 1 ≤ G.degree w := deg_pos_of_tree hG (by omega) w
      obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
      rw [hdeg_eq] at hterm
      simp only [Nat.add_sub_cancel_left] at hterm
      rcases Nat.eq_zero_or_pos extra with rfl | hpos
      · constructor <;> omega
      · exfalso
        have hecc_lt : ecc G w ≤ d - 1 := by
          by_contra hcon
          push_neg at hcon
          have hecc_eq : ecc G w = d := by omega
          have hdeg1 : G.degree w = 1 :=
            deg_eq_one_of_ecc_eq_diam hG hd hdiam (by omega) hecc_eq
          omega
        have hmul : (1 + extra) * ecc G w ≤ (1 + extra) * (d - 1) :=
          Nat.mul_le_mul_left _ hecc_lt
        have hexpand : (1 + extra) * (d - 1) =
            (d - 1) + extra * (d - 1) := by ring
        omega
  · intro hspine hoff
    have hspine_term_eq : ∀ i ∈ range (d + 1),
        G.degree (p i) * ecc G (p i) =
        baseDeg d i * max i (d - i) +
          (G.degree (p i) - baseDeg d i) * (d - 1) := by
      intro i hi
      rw [mem_range] at hi
      have hi' : i ≤ d := by omega
      have hecc : ecc G (p i) = max i (d - i) :=
        ecc_spine_eq hG hp hdiam hi'
      rw [hecc]
      rcases hspine i hi' with hdeg | h1 | h2
      · rw [hdeg]
        simp
      · have hmax : max i (d - i) = d - 1 := by omega
        rw [hmax]
        have hdeg := deg_spine_ge_base hp hd hi'
        obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
        rw [hdeg_eq]
        simp only [Nat.add_sub_cancel_left]
        ring
      · have hmax : max i (d - i) = d - 1 := by omega
        rw [hmax]
        have hdeg := deg_spine_ge_base hp hd hi'
        obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
        rw [hdeg_eq]
        simp only [Nat.add_sub_cancel_left]
        ring
    have hoff_term_eq : ∀ w ∈ S,
        G.degree w * ecc G w = d + (G.degree w - 1) * (d - 1) := by
      intro w hw
      obtain ⟨hdeg, hecc⟩ := hoff w ((hS_iff w).mp hw)
      rw [hdeg, hecc]
      simp
    rw [hxi, sum_congr rfl hspine_term_eq, sum_congr rfl hoff_term_eq]
    exact hLsum


def upperF (n d : ℕ) : ℕ := pathIndex d + (n - d - 1) * (2 * d - 1)

lemma upperF_step {d m : ℕ} (hd : 2 ≤ d) :
    upperF (d + m + 2) d < upperF (d + m + 2) (d + 1) := by
  unfold upperF pathIndex
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd_eq : d = 2 * k := by omega
    rw [hd_eq]
    have h1 : (3 * (2 * k) ^ 2 + 1) / 2 = 6 * k ^ 2 := by
      have : 3 * (2 * k) ^ 2 + 1 = 2 * (6 * k ^ 2) + 1 := by ring
      rw [this]
      omega
    have h2 : (3 * (2 * k + 1) ^ 2 + 1) / 2 = 6 * k ^ 2 + 6 * k + 2 := by
      have : 3 * (2 * k + 1) ^ 2 + 1 =
          2 * (6 * k ^ 2 + 6 * k + 2) := by ring
      rw [this]
      omega
    rw [h1, h2]
    have e1 : 2 * k + m + 2 - 2 * k - 1 = m + 1 := by omega
    have e2 : 2 * k + m + 2 - (2 * k + 1) - 1 = m := by omega
    rw [e1, e2]
    have e3 : 2 * (2 * k) - 1 = 4 * k - 1 := by omega
    have e4 : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
    rw [e3, e4]
    have hk1 : 1 ≤ 4 * k := by omega
    zify [hk1]
    nlinarith [sq_nonneg (k : ℤ)]
  · have hd_eq : d = 2 * k + 1 := by omega
    rw [hd_eq]
    have h1 : (3 * (2 * k + 1) ^ 2 + 1) / 2 = 6 * k ^ 2 + 6 * k + 2 := by
      have : 3 * (2 * k + 1) ^ 2 + 1 =
          2 * (6 * k ^ 2 + 6 * k + 2) := by ring
      rw [this]
      omega
    have h2 : (3 * (2 * k + 1 + 1) ^ 2 + 1) / 2 =
        6 * (k + 1) ^ 2 := by
      have : 3 * (2 * k + 1 + 1) ^ 2 + 1 =
          2 * (6 * (k + 1) ^ 2) + 1 := by ring
      rw [this]
      omega
    rw [h1, h2]
    have e1 : 2 * k + 1 + m + 2 - (2 * k + 1) - 1 = m + 1 := by omega
    have e2 : 2 * k + 1 + m + 2 - (2 * k + 1 + 1) - 1 = m := by omega
    rw [e1, e2]
    have e3 : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
    have e4 : 2 * (2 * k + 1 + 1) - 1 = 4 * k + 3 := by omega
    rw [e3, e4]
    have hk1 : 1 ≤ k := by omega
    zify [hk1]
    nlinarith [sq_nonneg (k : ℤ)]

lemma upperF_mono {n : ℕ} : ∀ k d : ℕ, 2 ≤ d → d + k ≤ n - 1 →
    upperF n d ≤ upperF n (d + k) ∧ (0 < k → upperF n d < upperF n (d + k)) := by
  intro k
  induction k with
  | zero =>
    intro d hd hn
    simp
  | succ k ih =>
    intro d hd hn
    obtain ⟨hle, hlt⟩ := ih d hd (by omega)
    have hstep : upperF n (d + k) < upperF n (d + k + 1) := by
      have h := upperF_step (d := d + k) (m := n - (d + k) - 2) (by omega)
      have e : d + k + (n - (d + k) - 2) + 2 = n := by omega
      rwa [e] at h
    have e : d + (k + 1) = d + k + 1 := by omega
    rw [e]
    constructor <;> omega



theorem prove_claim_13 : claim_13 := by
  intro n p G hp hp_le hG hleaves
  set d : ℕ := diamG G with hd_def
  set D : ℕ := n - p + 1 with hD_def
  have hn : 4 ≤ n := by omega
  have hD_ge : 3 ≤ D := by omega
  -- diameter at least 2
  have hd2 : 2 ≤ d := by
    by_contra hcon
    push_neg at hcon
    have hfilter_nonempty :
        (univ.filter (fun u => G.degree u = 1)).Nonempty := by
      rw [← Finset.card_pos]
      unfold leaves at hleaves
      omega
    obtain ⟨a, ha⟩ := hfilter_nonempty
    rw [mem_filter] at ha
    obtain ⟨u, hu⟩ : ∃ u, G.Adj a u := by
      have hcard : (G.neighborFinset a).card = 1 := ha.2
      rw [Finset.card_eq_one] at hcard
      obtain ⟨u, hu⟩ := hcard
      refine ⟨u, ?_⟩
      have : u ∈ G.neighborFinset a := by
        rw [hu]; exact mem_singleton_self u
      exact (mem_neighborFinset G a u).mp this
    have hsub : (univ : Finset (Fin n)) ⊆ {a, u} := by
      intro v _
      simp only [mem_insert, mem_singleton]
      by_cases hva : v = a
      · exact Or.inl hva
      · right
        have hdist : G.dist a v ≤ 1 := by
          calc G.dist a v ≤ ecc G a := dle a v
            _ ≤ d := by
                have h := ecc_le_diamG (G := G) a
                rwa [← hd_def] at h
            _ ≤ 1 := by omega
        have hadj : G.Adj a v := by
          rcases Nat.eq_zero_or_pos (G.dist a v) with h0 | hpos
          · exfalso
            exact hva (hG.connected.dist_eq_zero_iff.mp h0).symm
          · exact dist_eq_one_iff_adj.mp (by omega)
        exact ne1 ha.2 hadj hu
    have hcard := card_le_card hsub
    simp only [card_univ, Fintype.card_fin] at hcard
    have : ({a, u} : Finset (Fin n)).card ≤ 2 := by
      have h := card_insert_le a ({u} : Finset (Fin n))
      simp at h ⊢
      omega
    omega
  obtain ⟨pth, hpth⟩ := diam_spine (by omega) hG (G := G) rfl
  -- leaves bound: d ≤ D
  have hdD : d ≤ D := by
    set q : Fin (d + 1) → Fin n := fun i => pth i.val with hq
    have hgeo : geo G q := by
      intro i j
      exact hpth i.val (by omega) j.val (by omega)
    have hinj : Function.Injective q := spi hgeo
    set I : Finset (Fin n) := (univ.filter
      (fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ d - 1)).image q with hI
    have hcardI : I.card = d - 1 := by
      rw [hI, card_image_of_injOn hinj.injOn]
      have himage : (univ.filter
          (fun i : Fin (d + 1) => 1 ≤ i.val ∧ i.val ≤ d - 1)).image
          Fin.val = Finset.Icc 1 (d - 1) := by
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_Icc]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hx
          exact ⟨⟨x, by omega⟩, hx, rfl⟩
      have hcard := congrArg Finset.card himage
      rw [card_image_of_injective _ Fin.val_injective,
        Nat.card_Icc] at hcard
      omega
    have hI_sub : I ⊆ (univ.filter (fun u => G.degree u = 1))ᶜ := by
      intro x hx
      rw [hI, mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [mem_filter] at hi
      rw [mem_compl, mem_filter]
      push_neg
      intro _
      have hdeg := deg_spine_ge_base hpth hd2 (i := i.val) (by omega)
      have hbase : baseDeg d i.val = 2 := by
        unfold baseDeg
        rw [if_neg]
        push_neg
        omega
      have hdeg' : baseDeg d i.val ≤ G.degree (pth i.val) := hdeg
      show G.degree (pth i.val) ≠ 1
      omega
    have hcard_le := card_le_card hI_sub
    rw [card_compl, Fintype.card_fin] at hcard_le
    unfold leaves at hleaves
    omega
  have hdata := spine_upper_data hG hd2 (d := d) rfl (by omega) hpth
  have hmono := upperF_mono (n := n) (D - d) d hd2 (by omega)
  have hD_eq : d + (D - d) = D := by omega
  rw [hD_eq] at hmono
  have hupper_eq : upperF n D = upperTree n p := by
    unfold upperF upperTree
    have e1 : n - D - 1 = p - 2 := by omega
    have e2 : 2 * D - 1 = 2 * n - 2 * p + 1 := by omega
    rw [e1, e2]
  have hxi_le : xi G ≤ upperTree n p := by
    calc xi G ≤ upperF n d := hdata.1
      _ ≤ upperF n D := hmono.1
      _ = upperTree n p := hupper_eq
  refine ⟨hxi_le, ?_⟩
  constructor
  · intro heq
    have hd_eq_D : d = D := by
      by_contra hne
      have hlt : upperF n d < upperF n D := hmono.2 (by omega)
      have h1 : upperF n D ≤ upperF n d := by
        rw [hupper_eq, ← heq]
        exact hdata.1
      omega
    obtain ⟨hspine, hoff⟩ := hdata.2.1 (by
      apply le_antisymm hdata.1
      rw [heq, ← hupper_eq, ← hd_eq_D]
      exact le_refl _)
    refine ⟨fun i => pth i.val, ?_, ?_⟩
    · intro i j
      exact hpth i.val (by omega) j.val (by omega)
    · intro w hwrange
      have hw : ∀ i ≤ d, w ≠ pth i := by
        intro i hi hwi
        apply hwrange
        exact ⟨⟨i, by omega⟩, hwi.symm⟩
      obtain ⟨hdegw, -⟩ := hoff w hw
      obtain ⟨u, hu⟩ : ∃ u, G.Adj w u := by
        have hcard : (G.neighborFinset w).card = 1 := hdegw
        rw [Finset.card_eq_one] at hcard
        obtain ⟨u, hu⟩ := hcard
        refine ⟨u, ?_⟩
        have : u ∈ G.neighborFinset w := by
          rw [hu]; exact mem_singleton_self u
        exact (mem_neighborFinset G w u).mp this
      obtain ⟨j, hj, hu_eq⟩ : ∃ j ≤ d, u = pth j := by
        by_contra hcon
        push_neg at hcon
        have hu_off : ∀ i ≤ d, u ≠ pth i :=
          fun i hi hui => hcon i hi hui
        obtain ⟨hdegu, -⟩ := hoff u hu_off
        have h1 : G.dist w (pth 0) = G.dist u (pth 0) + 1 :=
          dl hG hdegw hu (Ne.symm (hw 0 (by omega)))
        have h2 : G.dist u (pth 0) = G.dist w (pth 0) + 1 :=
          dl hG hdegu hu.symm (Ne.symm (hu_off 0 (by omega)))
        omega
      subst hu_eq
      have hgt : baseDeg d j < G.degree (pth j) :=
        deg_gt_base_of_off_neighbor hpth hd2 hj hu.symm hw
      have hallow : j = 1 ∨ j = D - 1 := by
        rcases hspine j hj with hdeg | h1 | h2
        · omega
        · exact Or.inl h1
        · right
          omega
      exact ⟨hdegw, ⟨j, by omega⟩, hallow, hu⟩
  · intro hend
    obtain ⟨q, hgeo, hallow⟩ := hend
    set p' : ℕ → Fin n := fun i =>
      if h : i ≤ D then q ⟨i, by omega⟩ else q ⟨D, by omega⟩ with hp'def
    have hp'_eq : ∀ i (hi : i ≤ D), p' i = q ⟨i, by omega⟩ := by
      intro i hi
      simp [hp'def, hi]
    have hp' : ∀ i ≤ D, ∀ j ≤ D,
        G.dist (p' i) (p' j) = Nat.dist i j := by
      intro i hi j hj
      rw [hp'_eq i hi, hp'_eq j hj]
      exact hgeo ⟨i, by omega⟩ ⟨j, by omega⟩
    have hdiamD : diamG G = D := by
      apply le_antisymm
      · unfold diamG
        apply Finset.sup_le
        intro w _
        apply elf
        intro v
        by_cases hw : w ∈ Set.range q <;> by_cases hv : v ∈ Set.range q
        · obtain ⟨a, rfl⟩ := hw
          obtain ⟨b, rfl⟩ := hv
          rw [hgeo a b]
          unfold Nat.dist
          omega
        · obtain ⟨a, rfl⟩ := hw
          obtain ⟨hdegv, k, hk, hk_adj⟩ := hallow v hv
          have hne : q a ≠ v := by
            intro h
            apply hv
            exact ⟨a, h⟩
          have hdist : G.dist v (q a) = G.dist (q k) (q a) + 1 :=
            dl hG hdegv hk_adj hne
          have hcomm : G.dist (q a) v = G.dist v (q a) :=
            SimpleGraph.dist_comm
          rw [hcomm, hdist, hgeo k a]
          unfold Nat.dist
          omega
        · obtain ⟨hdegw, j, hj, hj_adj⟩ := hallow w hw
          obtain ⟨b, rfl⟩ := hv
          have hne : q b ≠ w := by
            intro h
            apply hw
            exact ⟨b, h⟩
          have hdist : G.dist w (q b) = G.dist (q j) (q b) + 1 :=
            dl hG hdegw hj_adj hne
          rw [hdist, hgeo j b]
          unfold Nat.dist
          omega
        · obtain ⟨hdegw, j, hj, hj_adj⟩ := hallow w hw
          obtain ⟨hdegv, k, hk, hk_adj⟩ := hallow v hv
          by_cases hvw : v = w
          · subst hvw
            simp
          · have hdist1 : G.dist w v = G.dist (q j) v + 1 :=
              dl hG hdegw hj_adj hvw
            have hne : q j ≠ v := by
              intro h
              apply hv
              exact ⟨j, h⟩
            have hdist2 : G.dist v (q j) = G.dist (q k) (q j) + 1 :=
              dl hG hdegv hk_adj hne
            have hcomm : G.dist (q j) v = G.dist v (q j) :=
              SimpleGraph.dist_comm
            rw [hdist1, hcomm, hdist2, hgeo k j]
            unfold Nat.dist
            omega
      · have hdist : G.dist (q ⟨0, by omega⟩) (q ⟨D, by omega⟩) = D := by
          rw [hgeo]
          show Nat.dist 0 D = D
          unfold Nat.dist
          omega
        calc D = G.dist (q ⟨0, by omega⟩) (q ⟨D, by omega⟩) := hdist.symm
          _ ≤ diamG G := dist_le_diamG _ _
    have hdata' := spine_upper_data hG (by omega) hdiamD (by omega)
      (p := p') hp'
    have hxi_eq : xi G = upperF n D := by
      apply hdata'.2.2
      · intro i hi
        by_cases hallow_i : i = 1 ∨ i = D - 1
        · rcases hallow_i with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · left
          apply deg_eq_base_of_no_off_neighbor hp' (by omega) hi
          intro u hu
          by_contra hcon
          push_neg at hcon
          have hu_range : u ∉ Set.range q := by
            rintro ⟨k, hk⟩
            exact hcon k.val (by omega)
              (by rw [hp'_eq k.val (by omega), ← hk])
          obtain ⟨hdegu, k, hk_allow, hk_adj⟩ := hallow u hu_range
          have hEq : q k = p' i := ne1 hdegu hk_adj hu.symm
          rw [hp'_eq i hi] at hEq
          have hinj : Function.Injective q := spi hgeo
          have hki : k = ⟨i, by omega⟩ := hinj hEq
          apply hallow_i
          have : k.val = i := by rw [hki]
          omega
      · intro w hw
        have hw_range : w ∉ Set.range q := by
          rintro ⟨k, hk⟩
          exact hw k.val (by omega) (by rw [hp'_eq k.val (by omega), ← hk])
        obtain ⟨hdegw, j, hj, hj_adj⟩ := hallow w hw_range
        refine ⟨hdegw, ?_⟩
        apply le_antisymm
        · have h := ecc_le_diamG (G := G) w
          rwa [hdiamD] at h
        · rcases hj with hj | hj
          · have hdist : G.dist w (q ⟨D, by omega⟩) = D := by
              have hne : q ⟨D, by omega⟩ ≠ w := by
                intro h
                apply hw_range
                exact ⟨⟨D, by omega⟩, h⟩
              have h1 : G.dist w (q ⟨D, by omega⟩) =
                  G.dist (q j) (q ⟨D, by omega⟩) + 1 :=
                dl hG hdegw hj_adj hne
              rw [h1, hgeo j ⟨D, by omega⟩]
              show Nat.dist j.val D + 1 = D
              unfold Nat.dist
              omega
            rw [← hdist]
            exact dle w _
          · have hdist : G.dist w (q ⟨0, by omega⟩) = D := by
              have hne : q ⟨0, by omega⟩ ≠ w := by
                intro h
                apply hw_range
                exact ⟨⟨0, by omega⟩, h⟩
              have h1 : G.dist w (q ⟨0, by omega⟩) =
                  G.dist (q j) (q ⟨0, by omega⟩) + 1 :=
                dl hG hdegw hj_adj hne
              rw [h1, hgeo j ⟨0, by omega⟩]
              show Nat.dist j.val 0 + 1 = D
              unfold Nat.dist
              omega
            rw [← hdist]
            exact dle w _
    rw [hxi_eq, hupper_eq]

end Sub.S9497
