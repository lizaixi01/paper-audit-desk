import Mathlib
import Audit.A7603

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9495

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

lemma ecc_off_ge {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j)
    {w : Fin n} (hw : ∀ i ≤ d, w ≠ p i) :
    (d + 1) / 2 + 1 ≤ ecc G w := by
  obtain ⟨j, hj, h0, hd, -, -⟩ := projection hG hp w
  have hpos : 1 ≤ G.dist w (p j) := by
    rcases Nat.eq_zero_or_pos (G.dist w (p j)) with h | h
    · exfalso
      exact hw j hj (hG.connected.dist_eq_zero_iff.mp h)
    · exact h
  have h1 : G.dist w (p 0) ≤ ecc G w := dle w (p 0)
  have h2 : G.dist w (p d) ≤ ecc G w := dle w (p d)
  omega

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


lemma spine_lower_data {n d : ℕ} {G : Graph n} (hG : G.IsTree)
    (hd : 2 ≤ d) (hdiam : diamG G = d) (hn : d + 2 ≤ n)
    {p : ℕ → Fin n}
    (hp : ∀ i ≤ d, ∀ j ≤ d, G.dist (p i) (p j) = Nat.dist i j) :
    lowerTree n d ≤ xi G ∧
    (xi G = lowerTree n d →
      (∀ i ≤ d, G.degree (p i) = baseDeg d i ∨
        max i (d - i) = (d + 1) / 2) ∧
      ∀ w, (∀ i ≤ d, w ≠ p i) →
        G.degree w = 1 ∧ ecc G w = (d + 1) / 2 + 1) ∧
    ((∀ i ≤ d, G.degree (p i) = baseDeg d i ∨
        max i (d - i) = (d + 1) / 2) →
      (∀ w, (∀ i ≤ d, w ≠ p i) →
        G.degree w = 1 ∧ ecc G w = (d + 1) / 2 + 1) →
      xi G = lowerTree n d) := by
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
  set c : ℕ := (d + 1) / 2 with hc
  have hspine_bound : ∀ i ∈ range (d + 1),
      baseDeg d i * max i (d - i) +
        (G.degree (p i) - baseDeg d i) * c ≤
      G.degree (p i) * ecc G (p i) := by
    intro i hi
    rw [mem_range] at hi
    have hi' : i ≤ d := by omega
    have hecc : ecc G (p i) = max i (d - i) :=
      ecc_spine_eq hG hp hdiam hi'
    have hdeg := deg_spine_ge_base hp hd hi'
    obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
    rw [hecc, hdeg_eq]
    have hmax : c ≤ max i (d - i) := by omega
    have hmul : extra * c ≤ extra * max i (d - i) :=
      Nat.mul_le_mul_left extra hmax
    simp only [Nat.add_sub_cancel_left]
    nlinarith
  have hoff_bound : ∀ w ∈ S,
      (c + 1) + (G.degree w - 1) * c ≤ G.degree w * ecc G w := by
    intro w hw
    have hw' := (hS_iff w).mp hw
    have hecc : c + 1 ≤ ecc G w := ecc_off_ge hG hp hw'
    have hdeg : 1 ≤ G.degree w := deg_pos_of_tree hG (by omega) w
    obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
    rw [hdeg_eq]
    have hmul : extra * c ≤ extra * ecc G w := by
      apply Nat.mul_le_mul_left
      omega
    simp only [Nat.add_sub_cancel_left]
    nlinarith
  have hLsum : (∑ i ∈ range (d + 1),
        (baseDeg d i * max i (d - i) +
          (G.degree (p i) - baseDeg d i) * c)) +
      (∑ w ∈ S, ((c + 1) + (G.degree w - 1) * c)) =
      lowerTree n d := by
    rw [sum_add_distrib, sum_add_distrib, sum_baseDeg_max,
      ← sum_mul, ← sum_mul]
    have hconst : ∑ _w ∈ S, (c + 1) = S.card * (c + 1) := by
      rw [sum_const, smul_eq_mul]
    rw [hconst, hcardS]
    unfold lowerTree
    have hmul : c * (∑ i ∈ range (d + 1),
          (G.degree (p i) - baseDeg d i)) +
        c * (∑ w ∈ S, (G.degree w - 1)) = c * (n - d - 1) := by
      rw [← mul_add, hextra]
    have hcard_eq : n - (d + 1) = n - d - 1 := by omega
    rw [hcard_eq]
    nlinarith [hmul]
  have hspine_sum_bound : ∑ i ∈ range (d + 1),
        (baseDeg d i * max i (d - i) +
          (G.degree (p i) - baseDeg d i) * c) ≤
      ∑ i ∈ range (d + 1), G.degree (p i) * ecc G (p i) :=
    sum_le_sum hspine_bound
  have hoff_sum_bound : ∑ w ∈ S, ((c + 1) + (G.degree w - 1) * c) ≤
      ∑ w ∈ S, G.degree w * ecc G w :=
    sum_le_sum hoff_bound
  refine ⟨by omega, ?_, ?_⟩
  · intro heq
    have hspine_eq : ∑ i ∈ range (d + 1),
          (baseDeg d i * max i (d - i) +
            (G.degree (p i) - baseDeg d i) * c) =
        ∑ i ∈ range (d + 1), G.degree (p i) * ecc G (p i) := by omega
    have hoff_eq : ∑ w ∈ S, ((c + 1) + (G.degree w - 1) * c) =
        ∑ w ∈ S, G.degree w * ecc G w := by omega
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
      have hmul : extra * max i (d - i) = extra * c := by
        nlinarith
      rcases Nat.eq_zero_or_pos extra with rfl | hpos
      · left
        omega
      · right
        exact Nat.mul_left_cancel hpos hmul
    · intro w hw
      have hterm := hoff_term w ((hS_iff w).mpr hw)
      have hecc : c + 1 ≤ ecc G w := ecc_off_ge hG hp hw
      have hdeg : 1 ≤ G.degree w := deg_pos_of_tree hG (by omega) w
      obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
      rw [hdeg_eq] at hterm
      simp only [Nat.add_sub_cancel_left] at hterm
      have hmul : extra * (c + 1) ≤ extra * ecc G w :=
        Nat.mul_le_mul_left extra hecc
      have hextra0 : extra = 0 := by nlinarith
      subst hextra0
      constructor <;> omega
  · intro hspine hoff
    have hspine_term_eq : ∀ i ∈ range (d + 1),
        G.degree (p i) * ecc G (p i) =
        baseDeg d i * max i (d - i) +
          (G.degree (p i) - baseDeg d i) * c := by
      intro i hi
      rw [mem_range] at hi
      have hi' : i ≤ d := by omega
      have hecc : ecc G (p i) = max i (d - i) :=
        ecc_spine_eq hG hp hdiam hi'
      rw [hecc]
      rcases hspine i hi' with hdeg | hmax
      · rw [hdeg]
        simp
      · rw [hmax]
        have hdeg := deg_spine_ge_base hp hd hi'
        obtain ⟨extra, hdeg_eq⟩ := Nat.exists_eq_add_of_le hdeg
        rw [hdeg_eq]
        simp only [Nat.add_sub_cancel_left]
        ring
    have hoff_term_eq : ∀ w ∈ S,
        G.degree w * ecc G w = (c + 1) + (G.degree w - 1) * c := by
      intro w hw
      obtain ⟨hdeg, hecc⟩ := hoff w ((hS_iff w).mp hw)
      rw [hdeg, hecc]
      simp
    rw [hxi, sum_congr rfl hspine_term_eq, sum_congr rfl hoff_term_eq]
    exact hLsum



theorem prove_claim_10 : claim_10 := by
  intro n d G hd hdle hG hdiam
  obtain ⟨p, hp⟩ := diam_spine (by omega) hG hdiam
  have hdata := spine_lower_data hG hd hdiam (by omega) hp
  refine ⟨hdata.1, ?_⟩
  constructor
  · intro heq
    obtain ⟨hspine, hoff⟩ := hdata.2.1 heq
    refine ⟨fun i => p i.val, ?_, ?_⟩
    · intro i j
      exact hp i.val (by omega) j.val (by omega)
    · intro w hwrange
      have hw : ∀ i ≤ d, w ≠ p i := by
        intro i hi hwi
        apply hwrange
        exact ⟨⟨i, by omega⟩, hwi.symm⟩
      obtain ⟨hdegw, -⟩ := hoff w hw
      obtain ⟨u, hu⟩ : ∃ u, G.Adj w u := by
        have hcard : (G.neighborFinset w).card = 1 := hdegw
        rw [Finset.card_eq_one] at hcard
        obtain ⟨u, hu⟩ := hcard
        refine ⟨u, ?_⟩
        have : u ∈ G.neighborFinset w := by rw [hu]; exact mem_singleton_self u
        exact (mem_neighborFinset G w u).mp this
      obtain ⟨j, hj, hu_eq⟩ : ∃ j ≤ d, u = p j := by
        by_contra hcon
        push_neg at hcon
        have hu_off : ∀ i ≤ d, u ≠ p i := by
          intro i hi hui
          exact hcon i hi hui
        obtain ⟨hdegu, -⟩ := hoff u hu_off
        have h1 : G.dist w (p 0) = G.dist u (p 0) + 1 :=
          dl hG hdegw hu (Ne.symm (hw 0 (by omega)))
        have h2 : G.dist u (p 0) = G.dist w (p 0) + 1 :=
          dl hG hdegu hu.symm (Ne.symm (hu_off 0 (by omega)))
        omega
      subst hu_eq
      have hgt : baseDeg d j < G.degree (p j) :=
        deg_gt_base_of_off_neighbor hp hd hj hu.symm hw
      have hmax : max j (d - j) = (d + 1) / 2 := by
        rcases hspine j hj with hdeg | hmax
        · omega
        · exact hmax
      have hmid : j = d / 2 ∨ j = (d + 1) / 2 := by omega
      exact ⟨hdegw, ⟨j, by omega⟩, hmid, hu⟩
  · intro hmid
    obtain ⟨q, hgeo, hallow⟩ := hmid
    set p' : ℕ → Fin n := fun i =>
      if h : i ≤ d then q ⟨i, by omega⟩ else q ⟨d, by omega⟩ with hp'def
    have hp'_eq : ∀ i (hi : i ≤ d), p' i = q ⟨i, by omega⟩ := by
      intro i hi
      simp [hp'def, hi]
    have hp' : ∀ i ≤ d, ∀ j ≤ d,
        G.dist (p' i) (p' j) = Nat.dist i j := by
      intro i hi j hj
      rw [hp'_eq i hi, hp'_eq j hj]
      exact hgeo ⟨i, by omega⟩ ⟨j, by omega⟩
    have hdata' := spine_lower_data hG hd hdiam (by omega) (p := p') hp'
    apply hdata'.2.2
    · intro i hi
      by_cases hmid_i : i = d / 2 ∨ i = (d + 1) / 2
      · right
        omega
      · left
        apply deg_eq_base_of_no_off_neighbor hp' hd hi
        intro u hu
        by_contra hcon
        push_neg at hcon
        have hu_range : u ∉ Set.range q := by
          rintro ⟨k, hk⟩
          exact hcon k.val (by omega) (by rw [hp'_eq k.val (by omega), ← hk])
        obtain ⟨hdegu, k, hk_mid, hk_adj⟩ := hallow u hu_range
        have hEq : q k = p' i := by
          have h1 : G.Adj u (q k) := hk_adj
          have h2 : G.Adj u (p' i) := hu.symm
          exact ne1 hdegu h1 h2
        rw [hp'_eq i hi] at hEq
        have hinj : Function.Injective q := spi hgeo
        have : k = ⟨i, by omega⟩ := hinj hEq
        apply hmid_i
        have : k.val = i := by rw [this]
        omega
    · intro w hw
      have hw_range : w ∉ Set.range q := by
        rintro ⟨k, hk⟩
        exact hw k.val (by omega) (by rw [hp'_eq k.val (by omega), ← hk])
      obtain ⟨hdegw, j, hj_mid, hj_adj⟩ := hallow w hw_range
      refine ⟨hdegw, ?_⟩
      apply le_antisymm _ (ecc_off_ge hG hp' hw)
      apply elf
      intro v
      by_cases hv : v ∈ Set.range q
      · obtain ⟨i, rfl⟩ := hv
        have hne : q i ≠ w := by
          intro h
          apply hw_range
          exact ⟨i, h⟩
        have hdist : G.dist w (q i) = G.dist (q j) (q i) + 1 :=
          dl hG hdegw hj_adj hne
        rw [hdist, hgeo j i]
        unfold Nat.dist
        omega
      · obtain ⟨hdegv, k, hk_mid, hk_adj⟩ := hallow v hv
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

end Sub.S9495
