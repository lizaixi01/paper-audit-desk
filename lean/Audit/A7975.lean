import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7975

open Finset Filter
open scoped Classical

-- Relabel the finite vertex set by distinct natural numbers. Relations
-- and total colour maps are tested only on the relevant vertices / arcs.
abbrev Vert := Finset ℕ
abbrev Dig := ℕ → ℕ → Prop
abbrev Paint (q : ℕ) := ℕ → ℕ → Fin q

def loopsFree (V : Vert) (G : Dig) := ∀ x ∈ V, ¬ G x x
def oriented (V : Vert) (G : Dig) := ∀ x ∈ V, ∀ y ∈ V, G x y → ¬ G y x
def tourney (V : Vert) (G : Dig) := oriented V G ∧
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → G x y ∨ G y x
noncomputable def arcs (V : Vert) (G : Dig) :=
  (V ×ˢ V).filter (fun e => G e.1 e.2)

-- p 0,...,p d are pairwise different, and d counts edges.
def pathOn (V : Vert) (G : Dig) (d : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i ≤ d, p i ∈ V) ∧ (∀ i j, i < j → j ≤ d → p i ≠ p j) ∧
  ∀ i < d, G (p i) (p (i+1))
def reaches (V : Vert) (G : Dig) (t : ℕ) :=
  ∃ d ≥ t, ∃ p, pathOn V G d p
def cap (V : Vert) (G : Dig) (t : ℕ) :=
  ∀ d p, pathOn V G d p → d ≤ t
def hue {q : ℕ} (G : Dig) (c : Paint q) (b : Fin q) : Dig :=
  fun x y => G x y ∧ c x y = b
def colourCap {q : ℕ} (V : Vert) (G : Dig) (c : Paint q) (t : ℕ) :=
  ∀ b, cap V (hue G c b) t
def arrow (V : Vert) (G : Dig) (q n : ℕ) :=
  ∀ c : Paint q, ∃ b, reaches V (hue G c b) n

-- A lower bound quantifies over all forcing graphs. An upper bound
-- exhibits one. This avoids arbitrary values for minima of empty sets.
def ramLower (P : Vert → Dig → Prop) (q d : ℕ) (b : ℝ) :=
  ∀ V G, P V G → arrow V G q d → b ≤ ((arcs V G).card:ℝ)
def ramUpper (P : Vert → Dig → Prop) (q d : ℕ) (b : ℝ) :=
  ∃ V G, P V G ∧ arrow V G q d ∧ ((arcs V G).card:ℝ) ≤ b
noncomputable def lg (x : ℝ) := Real.logb 2 x

-- Theorems 1-2 use n edges as in §4. Fixed q, n sufficiently large.
def claim_1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ramLower oriented (q+1) n
      (c * (n:ℝ)^(2*q) * lg n ^ (1/(q:ℝ)) / lg (lg n) ^ (((q:ℝ)+2)/q))

def relOf (E : Finset (ℕ × ℕ)) : Dig := fun x y => (x,y) ∈ E
-- Uniform on all labelled tournaments. Each orientation of the
-- unordered pairs is counted exactly once.
noncomputable def probArrow (N q d : ℕ) : ℝ :=
  let ts := ((range N ×ˢ range N).powerset).filter fun E => tourney (range N) (relOf E)
  ((ts.filter fun E => arrow (range N) (relOf E) q d).card:ℝ) / ts.card
def randomBound (q : ℕ) :=
  ∃ (N : ℕ → ℕ) (a b : ℝ), 0 < a ∧ 0 < b ∧
    (∀ᶠ n : ℕ in atTop, a*(n:ℝ)^q*lg n ≤ N n ∧ (N n:ℝ) ≤ b*(n:ℝ)^q*lg n) ∧
    Tendsto (fun n => probArrow (N n) (q+1) n) atTop (nhds 1)

def claim_2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q →
    (∀ᶠ n : ℕ in atTop, ramUpper oriented (q+1) n (c*(n:ℝ)^(2*q)*(lg n)^2)) ∧
    randomBound q

def claim_3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ V G, oriented V G ∧
    ((arcs V G).card:ℝ) ≤ c*(n:ℝ)^2*(lg n)^2 ∧
    ∀ C : Paint 2, reaches V (hue G C 0) n ∨ reaches V (hue G C 1) ⌈(n:ℝ)*lg n⌉₊

-- Propositions 4 and 5 explicitly use n vertices and allow opposite arcs.
def claim_4 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ramLower loopsFree (q+1) (n-1) (c*(n:ℝ)^(2*q))

def claim_5 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ramUpper loopsFree (q+1) (n-1) (c*(n:ℝ)^(2*q))

def completeDig : Dig := fun x y => x ≠ y
def listing (V : Vert) (L : List ℕ) := L.toFinset = V ∧ L.length = V.card
-- First run goes from x through A to y. Second goes through B back to x.
-- The two colours may agree, as in a monochromatic Hamilton cycle.
def twoRuns (V : Vert) (C : Paint 2) : Prop :=
  ∃ (x y : ℕ) (A B : List ℕ) (b₁ b₂ : Fin 2),
    listing V ((x::A) ++ (y::B)) ∧
    ((x::A) ++ [y]).IsChain (fun u v => C u v = b₁) ∧
    ((y::B) ++ [x]).IsChain (fun u v => C u v = b₂)

def claim_6 : Prop :=
  ∀ V : Vert, 2 ≤ V.card → ∀ C : Paint 2, twoRuns V C ∧
    ∃ b, reaches V (hue completeDig C b) ((V.card+1)/2)

def proper (V : Vert) (G : Dig) (k : ℕ) :=
  ∃ h : ℕ → Fin k, ∀ x ∈ V, ∀ y ∈ V, G x y → h x ≠ h y

def claim_7 : Prop :=
  ∀ V G t, loopsFree V G → cap V G t → proper V G (t+1)

-- Acyclicity via a strict topological numbering of the induced graph.
def acyclic (V : Vert) (G : Dig) : Prop :=
  ∃ h : ℕ → ℕ, ∀ x ∈ V, ∀ y ∈ V, G x y → h x < h y
def acSize (V : Vert) (G : Dig) (d : ℕ) :=
  ∃ U ⊆ V, d ≤ U.card ∧ acyclic U G

def claim_8 : Prop :=
  ∀ V G, V.Nonempty → tourney V G → acSize V G (Nat.log 2 V.card+1)

def claim_9 : Prop :=
  ∀ V G, V.Nonempty → oriented V G →
    ∃ U ⊆ V, lg V.card ≤ (U.card:ℝ) ∧ acyclic U G

-- The printed bound uses an upper density parameter, varying with the
-- graph as on p. 7. No truncation at n or lower cut-off for ε is printed.
def claim_10 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ V G, V.card = n → oriented V G → ((arcs V G).card:ℝ) ≤ ε*(n:ℝ)^2 →
    ∃ U ⊆ V, acyclic U G ∧ c*lg n/(ε*lg (1/ε)) ≤ (U.card:ℝ)

-- Least integral upper q-th root for q >= 1.
noncomputable def ceilRoot (q k : ℕ) := sInf {s : ℕ | k ≤ s^q}
def apart {k : ℕ} (A : Fin k → Vert) :=
  ∀ i j, i ≠ j → Disjoint (A i) (A j)
def together {k : ℕ} (A : Fin k → Vert) := univ.biUnion A

def claim_11 : Prop :=
  ∀ (k q r : ℕ), 1 ≤ k → 1 ≤ q → ∀ (A : Fin k → Vert) (G : Dig),
    apart A → loopsFree (together A) G → ∀ C : Paint (q+1),
    (∀ i, colourCap (A i) G C r) →
    ∃ D : Paint (q+1),
      (∀ i, ∀ x ∈ A i, ∀ y ∈ A i, G x y → D x y = C x y) ∧
      colourCap (together A) G D (q*(r+1)*ceilRoot q k)

def claim_12 : Prop :=
  ∀ (k q : ℕ), 1 ≤ k → 1 ≤ q → ∀ V G, proper V G k →
    ∃ C : Paint (q+1), colourCap V G C (q*ceilRoot q k)

def claim_13 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ V G t, acyclic V G → cap V G t → reaches V G t →
    ∃ C : Paint q, colourCap V G C (ceilRoot q (t+1))

def pseudo (V : Vert) (G : Dig) (k : ℕ) :=
  ∀ A ⊆ V, ∀ B ⊆ V, Disjoint A B → k ≤ A.card → k ≤ B.card →
    ∃ x ∈ A, ∃ y ∈ B, G x y

def claim_14 : Prop :=
  ∀ V G k, V.Nonempty → 1 ≤ k → oriented V G → pseudo V G k →
    reaches V G (V.card+1-2*k)

def claim_15 : Prop :=
  ∀ V G k, V.Nonempty → 1 ≤ k → loopsFree V G → pseudo V G k →
    ∀ C : Paint 2, reaches V (hue G C 0) (V.card/(28*k)) ∨
      reaches V (hue G C 1) (V.card/28)

variable {V W : Vert} {G H : Dig} {q d t k n : ℕ} {p : ℕ → ℕ}

theorem orientedSub (ori : oriented V G) (sub : W ⊆ V) : oriented W G :=
  fun _ a _ b e => ori _ (sub a) _ (sub b) e

theorem noLoop (ori : oriented V G) : loopsFree V G :=
  fun x hx e => ori x hx x hx e e

theorem adjoining {a : ℕ} (acy : acyclic W G) (out : a ∉ W) (loop : ¬ G a a)
    (oneWay : (∀ x ∈ W, ¬ G x a) ∨ (∀ x ∈ W, ¬ G a x)) :
    acyclic (insert a W) G := by
  obtain ⟨h,topo⟩ := acy
  rcases oneWay with dir|dir
  · refine ⟨fun x => if x = a then 0 else h x+1,?_⟩
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl|u
    · have ne : y ≠ x := fun w => loop (w ▸ e)
      simp [ne]
    have ne : x ≠ a := ne_of_mem_of_not_mem u out
    have ny : y ≠ a := fun w => dir x u (w ▸ e)
    simpa [ne,ny] using topo x u y ((mem_insert.mp hy).resolve_left ny) e
  refine ⟨fun x => if x = a then W.sup h+1 else h x,?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hy with rfl|u
  · have ne : x ≠ y := fun w => loop (w ▸ e)
    simpa [ne] using (Nat.lt_succ_of_le (le_sup (f:=h) ((mem_insert.mp hx).resolve_left ne)))
  have ne : y ≠ a := ne_of_mem_of_not_mem u out
  have nx : x ≠ a := fun w => dir y u (w ▸ e)
  simpa [ne,nx] using topo x ((mem_insert.mp hx).resolve_left nx) y u e

theorem powersOfTwo (d : ℕ) (ori : oriented V G) (bound : 2^d ≤ V.card) :
    acSize V G (d+1) := by
  induction d generalizing V with
  | zero =>
    obtain ⟨v,hv⟩ := card_pos.mp (by simpa using bound : 0 < V.card)
    exact ⟨{v},singleton_subset_iff.mpr hv,by simp,fun _ => 0,by
      simpa using noLoop ori v hv⟩
  | succ d ih =>
    have pos : 0 < 2^d := by positivity
    rw [pow_succ] at bound
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < V.card)
    let U := V.erase a
    have sum := card_filter_add_card_filter_not (s:=U) (G a)
    have cu : U.card = V.card-1 := card_erase_of_mem ha
    have lift (T : Vert) (sub : T ⊆ U) (b : 2^d ≤ T.card)
        (dir : (∀ x ∈ T, ¬G x a) ∨ (∀ x ∈ T, ¬G a x)) : acSize V G (d+1+1) := by
      have sv := sub.trans (erase_subset _ _)
      obtain ⟨S,ss,big,ac⟩ := ih (orientedSub ori sv) b
      have out : a ∉ S := fun h => notMem_erase _ _ (sub (ss h))
      refine ⟨insert a S,insert_subset ha (ss.trans sv),?_,adjoining ac out (noLoop ori _ ha) ?_⟩
      · rw [card_insert_of_notMem out]
        omega
      exact dir.imp (fun h x hx => h x (ss hx)) (fun h x hx => h x (ss hx))
    by_cases b : 2^d ≤ (U.filter (G a)).card
    · apply lift _ (filter_subset _ _) b
      exact Or.inl fun x hx => ori a ha x (mem_erase.mp (mem_filter.mp hx).1).2
        (mem_filter.mp hx).2
    apply lift (U.filter (fun x => ¬ G a x)) (filter_subset _ _) (by omega)
    exact Or.inr fun _ hx => (mem_filter.mp hx).2

theorem prove_claim_8 : claim_8 := by
  intro V G h ori
  exact powersOfTwo _ ori.1 (Nat.pow_log_le_self _ (card_pos.mpr h).ne')

theorem prove_claim_9 : claim_9 := by
  intro V G h ori
  have pos := card_pos.mpr h
  obtain ⟨W,sub,large,ac⟩ := powersOfTwo _ ori (Nat.pow_log_le_self 2 pos.ne')
  refine ⟨W,sub,?_,ac⟩
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
  rw [Real.rpow_natCast]
  have hi := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) V.card).le.trans
    (Nat.pow_le_pow_right (by decide) large)
  exact_mod_cast hi

theorem extendLast (hp : pathOn V G d p) {z : ℕ} (hz : z ∈ V)
    (new : ∀ i ≤ d, p i ≠ z) (next : G (p d) z) :
    ∃ p', pathOn V G (d+1) p' ∧ p' (d+1) = z := by
  let p' (i) := if i ≤ d then p i else z
  have old (i) (hi : i ≤ d) : p' i = p i := ite_eq_left hi
  have last : p' (d+1) = z := ite_eq_right (by omega)
  refine ⟨p',⟨?_,?_,?_⟩,last⟩
  · intro i hi
    rcases eq_or_lt_of_le hi with rfl|lt
    · exact last ▸ hz
    rw [old _ (by omega)]
    exact hp.1 _ (by omega)
  · intro i j ij hj
    rw [old i (by omega)]
    by_cases h : j ≤ d
    · rw [old _ h];exact hp.2.1 _ _ ij h
    rw [show j = d+1 by omega,last]
    exact new _ (by omega)
  intro i hi
  rw [old i (by omega)]
  by_cases lt : i < d
  · rw [old _ lt];exact hp.2.2 _ lt
  rw [show i = d by omega,last]
  exact next

theorem traceMono {h : ℕ → ℕ} (hp : pathOn V G d p)
    (rise : ∀ x ∈ V, ∀ y ∈ V, G x y → h x ≤ h y)
    {i j : ℕ} (ij : i ≤ j) (jd : j ≤ d) : h (p i) ≤ h (p j) := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (rise _ (hp.1 _ (by omega)) _ (hp.1 _ jd) (hp.2.2 _ jd))

-- Heights of endpoints in a DAG. They will serve both in Gallai--Roy
-- and in the q-colour construction of Lemma 3.6.
theorem heights (ac : acyclic V G) (short : cap V G t) :
    ∃ h : ℕ → Fin (t+1), ∀ x ∈ V, ∀ y ∈ V, G x y → h x < h y := by
  obtain ⟨r,rise⟩ := ac
  let L (x : ℕ) := (range (t+1)).filter fun d => ∃ p, pathOn V G d p ∧ p d = x
  let h (x) := (L x).sup id
  have bound (x) : h x ≤ t := Finset.sup_le (s:=L x) (f:=id) fun i hi =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have existsPath (x) (hx : x ∈ V) : ∃ p, pathOn V G (h x) p ∧ p (h x) = x := by
    have start : 0 ∈ L x := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),fun _ => x,⟨fun _ _ => hx,?_,?_⟩,rfl⟩
      · intros;omega
      intros;omega
    obtain ⟨i,hi,e⟩ := exists_mem_eq_sup (L x) ⟨0,start⟩ id
    rw [show h x = i from e]
    exact (mem_filter.mp hi).2
  refine ⟨fun x => ⟨h x,Nat.lt_succ_of_le (bound x)⟩,?_⟩
  intro x hx y hy e
  obtain ⟨p,hp,hx'⟩ := existsPath x hx
  have new (i) (hi : i ≤ h x) : p i ≠ y := by
    have le := traceMono (h:=r) hp (fun a ha b hb f => (rise _ ha _ hb f).le) hi le_rfl
    rw [hx'] at le
    exact fun w => (lt_irrefl _) ((le.trans_lt (rise x hx y hy e)).trans_eq (congrArg r w.symm))
  obtain ⟨p',hp',endp⟩ := extendLast hp hy new (by rwa [hx'])
  have mem : h x+1 ∈ L y := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (short _ _ hp')),p',hp',endp⟩
  exact show h x+1 ≤ h y from le_sup (f:=id) mem

def forward (G : Dig) (r : ℕ → ℕ) : Dig := fun x y => G x y ∧ r x < r y

theorem forwardMax (V : Vert) (G : Dig) :
    ∃ r, ∀ u, (arcs V (forward G u)).card ≤ (arcs V (forward G r)).card := by
  let S := (arcs V G).powerset.filter fun E => ∃ r, E = arcs V (forward G r)
  have mem (r) : arcs V (forward G r) ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,r,rfl⟩
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  obtain ⟨E,hE,top⟩ := exists_max_image S card ⟨_,mem (fun _ => 0)⟩
  obtain ⟨r,eq⟩ := (mem_filter.mp hE).2
  exact ⟨r,fun u => eq ▸ top _ (mem u)⟩

-- Keep as many forward edges as possible. Any missed edge with tied
-- heights could be added by increasing just its target's tie-break bit.
theorem prove_claim_7 : claim_7 := by
  intro V G t free short
  obtain ⟨r,maximal⟩ := forwardMax V G
  have DAG : acyclic V (forward G r) := ⟨r,fun _ _ _ _ h => h.2⟩
  have same : cap V (forward G r) t := fun d p hp =>
    short d p ⟨hp.1,hp.2.1,fun i hi => (hp.2.2 i hi).1⟩
  obtain ⟨h,rise⟩ := heights DAG same
  refine ⟨h,?_⟩
  intro x hx y hy edge tie
  have ne : x ≠ y := by rintro rfl;exact free _ hx edge
  let u (z : ℕ) := 2*(h z).val + if z = y then 1 else 0
  have sub : arcs V (forward G r) ⊆ arcs V (forward G u) := by
    intro p hp
    obtain ⟨mem,e⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp mem
    have lt : (h p.1).val < (h p.2).val := rise _ a _ b e
    refine mem_filter.mpr ⟨mem,e.1,?_⟩
    unfold u
    split_ifs <;> omega
  apply (maximal u).not_gt
  apply card_lt_card
  refine (ssubset_iff_of_subset sub).mpr ⟨(x,y),?_,?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,edge,by simp [u,ne,tie]⟩
  intro hxy
  exact (rise _ hx _ hy (mem_filter.mp hxy).2).ne tie

variable {s i j r : ℕ}

theorem rootBounds (hk : 1 ≤ k) (hq : 1 ≤ q) :
    0 < ceilRoot q k ∧ k ≤ (ceilRoot q k)^q := by
  have hi : k ≤ (ceilRoot q k)^q := Nat.sInf_mem (s:={s : ℕ | k ≤ s^q}) ⟨k,Nat.le_pow hq⟩
  refine ⟨?_,hi⟩
  by_contra! no
  rw [show ceilRoot q k = 0 by omega,zero_pow (by omega)] at hi
  omega

-- q base-s digits. Every strict increase raises some digit.
theorem digitsOf (q : ℕ) (hs : 0 < s) :
    ∃ f : ℕ → Fin q → Fin s, ∀ i j : ℕ, i < j → j < s^q → ∃ a, f i a < f j a := by
  induction q with
  | zero =>
    refine ⟨fun _ => Fin.elim0,?_⟩
    intro i j ij hi
    rw [pow_zero] at hi
    omega
  | succ q ih =>
    obtain ⟨f,lift⟩ := ih
    let g (i : ℕ) : Fin (q+1) → Fin s :=
      Fin.cons (α:=fun _ => Fin s) ⟨i%s,Nat.mod_lt i hs⟩ (f (i/s))
    refine ⟨g,?_⟩
    intro i j ij hi
    rw [pow_succ] at hi
    rcases (Nat.div_le_div_right (c:=s) ij.le).eq_or_lt with e|lt
    · refine ⟨0,?_⟩
      simp only [g,Fin.cons_zero]
      change i%s < j%s
      have a := Nat.div_add_mod i s
      have b := Nat.div_add_mod j s
      rw [e] at a
      omega
    obtain ⟨l,hl⟩ := lift _ _ lt ((Nat.div_lt_iff_lt_mul hs).mpr hi)
    exact ⟨l.succ,by simpa [g] using hl⟩

-- The extra colour tracks the reverse sum of all digits.
theorem potentials (hk : 1 ≤ k) (hq : 1 ≤ q) :
    ∃ F : Fin k → Fin (q+1) → ℕ,
      (∀ i b, F i b < q*ceilRoot q k) ∧ (∀ i j, i ≠ j → ∃ b, F i b < F j b) := by
  let s := ceilRoot q k
  obtain ⟨hs,large⟩ := rootBounds hk hq
  obtain ⟨f,lift⟩ := digitsOf q hs
  let a (i : Fin k) (b : Fin q) := (f i.val b).val
  let total (i) := ∑ b, a i b
  let F (i) : Fin (q+1) → ℕ :=
    Fin.cons (α:=fun _ => ℕ) (q*s-1-total i) (a i)
  have small (i) : total i < q*s := by
    have l : total i < ∑ _b : Fin q, s := sum_lt_sum
      (fun b _ => (f i.val b).isLt.le) ⟨⟨0,hq⟩,mem_univ _,(f i.val _).isLt⟩
    simpa using l
  refine ⟨F,?_,?_⟩
  · intro i b
    change F i b < q*s
    have pos := small i
    cases b using Fin.cases with
    | zero => simp only [F,Fin.cons_zero];omega
    | succ b =>
      simp only [F,Fin.cons_succ]
      exact lt_of_lt_of_le (f i.val b).isLt (Nat.le_mul_of_pos_left _ hq)
  intro i j ne
  by_cases yes : ∃ b, a i b < a j b
  · obtain ⟨b,hb⟩ := yes
    exact ⟨b.succ,by simpa [F] using hb⟩
  push Not at yes
  have ji : j.val < i.val := by
    rcases lt_or_gt_of_ne (fun e => ne (Fin.ext e) : i.val ≠ j.val) with l|g
    · obtain ⟨b,hb⟩ := lift _ _ l (j.isLt.trans_le large)
      exact False.elim ((yes b).not_gt hb)
    exact g
  obtain ⟨b,hb⟩ := lift _ _ ji (i.isLt.trans_le large)
  have lt : total j < total i := sum_lt_sum (fun c _ => yes c) ⟨b,mem_univ _,hb⟩
  refine ⟨0,?_⟩
  simp only [F,Fin.cons_zero]
  have := small i
  omega

theorem pathPiece (hp : pathOn V G d p) (ij : i+j ≤ d) :
    pathOn V G j (fun l => p (i+l)) := by
  refine ⟨fun l hl => hp.1 _ (by omega),?_,?_⟩
  · exact fun a b ab hb => hp.2.1 _ _ (by omega) (by omega)
  exact fun l hl => hp.2.2 _ (by omega)

-- A strict increase every r+1 edges bounds the length even when
-- individual edges can preserve the potential.
theorem everyBlock {B : ℕ} (h : ℕ → ℕ) (small : ∀ x ∈ V, h x < B)
    (rise : ∀ p, pathOn V G (r+1) p → h (p 0) < h (p (r+1))) :
    cap V G (B*(r+1)) := by
  intro d p hp
  have step (m) (fit : m*(r+1) ≤ d) : m ≤ h (p (m*(r+1))) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [Nat.succ_mul] at fit ⊢
      have e := rise _ (pathPiece hp fit)
      rw [add_zero] at e
      exact (ih (by omega)).trans_lt e
  by_contra! big
  exact (small _ (hp.1 _ big.le)).not_ge (step _ big.le)

theorem liftClasses (hk : 1 ≤ k) (hq : 1 ≤ q) (label : ℕ → Fin k) (C : Paint (q+1))
    (localBound : ∀ b d p, pathOn V (hue G C b) d p →
      (∀ j ≤ d, label (p j) = label (p 0)) → d ≤ r) :
    ∃ D : Paint (q+1), (∀ x y, label x = label y → D x y = C x y) ∧
      colourCap V G D (q*(r+1)*ceilRoot q k) := by
  obtain ⟨F,small,up⟩ := potentials hk hq
  let D (x y : ℕ) := if h : label x = label y then C x y else
    (up _ _ h).choose
  have stay (x y) (e : label x = label y) : D x y = C x y := by simp [D,e]
  refine ⟨D,stay,?_⟩
  intro b
  let score (x) := F (label x) b
  have jump (x y) (e : hue G D b x y) (ne : label x ≠ label y) : score x < score y := by
    unfold score
    rw [← e.2]
    simp only [D,dite_eq_right ne]
    exact (up _ _ ne).choose_spec
  have mono : ∀ x ∈ V, ∀ y ∈ V, hue G D b x y → score x ≤ score y := by
    intro x _ y _ e
    by_cases same : label x = label y
    · simp [score,same]
    exact (jump _ _ e same).le
  rw [mul_right_comm]
  apply everyBlock score (fun x _ => small (label x) b)
  intro p hp
  by_contra! down
  have matchLab (j) (hj : j ≤ r+1) : label (p j) = label (p 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      by_contra! ne
      have one := jump _ _ (hp.2.2 _ hj) (Ne.symm ne)
      have two := traceMono hp mono (Nat.zero_le j) (by omega)
      have three := traceMono hp mono hj le_rfl
      omega
  have same : pathOn V (hue G C b) (r+1) p := by
    refine ⟨hp.1,hp.2.1,?_⟩
    intro i hi
    obtain ⟨edge,col⟩ := hp.2.2 i hi
    exact ⟨edge,(stay _ _ ((matchLab i hi.le).trans (matchLab _ hi).symm)).symm.trans col⟩
  exact (Nat.lt_succ_self r).not_ge (localBound b _ _ same matchLab)

theorem prove_claim_11 : claim_11 := by
  intro k q r hk hq A G dis _ C short
  have memb (x : ℕ) : x ∈ together A → ∃ i, x ∈ A i := by simp [together]
  let label (x) := if h : x ∈ together A then (memb x h).choose else (⟨0,hk⟩ : Fin k)
  have chosen (x) (hx : x ∈ together A) : x ∈ A (label x) := by
    simp only [label,dite_eq_left hx]
    exact (memb x hx).choose_spec
  have which (i) (x) (hx : x ∈ A i) : label x = i := by
    by_contra! wrong
    exact disjoint_left.mp (dis _ _ wrong)
      (chosen x (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)) hx
  have one (b d p) (hp : pathOn (together A) (hue G C b) d p)
      (eq : ∀ j ≤ d, label (p j) = label (p 0)) : d ≤ r := by
    apply short (label (p 0)) b d p
    refine ⟨fun j hj => ?_,hp.2⟩
    rw [← eq j hj]
    exact chosen _ (hp.1 _ hj)
  obtain ⟨D,same,small⟩ := liftClasses hk hq label C one
  exact ⟨D,fun i x hx y hy _ => same x y ((which _ _ hx).trans (which _ _ hy).symm),small⟩

theorem prove_claim_12 : claim_12 := by
  rintro k q hk hq V G ⟨label,properG⟩
  let C : Paint (q+1) := fun _ _ => 0
  have one (b d p) (hp : pathOn V (hue G C b) d p)
      (eq : ∀ j ≤ d, label (p j) = label (p 0)) : d ≤ 0 := by
    by_contra! pos
    exact properG _ (hp.1 _ (Nat.zero_le d)) _ (hp.1 _ pos) (hp.2.2 0 pos).1 (eq 1 pos).symm
  obtain ⟨D,_,small⟩ := liftClasses hk hq label C one
  exact ⟨D,by simpa using small⟩

theorem prove_claim_13 : claim_13 := by
  intro q hq V G t ac bound _
  obtain ⟨spos,fit⟩ := rootBounds (k:=t+1) (by omega) hq
  obtain ⟨f,lift⟩ := digitsOf q spos
  obtain ⟨h,rise⟩ := heights ac bound
  let C : Paint q := fun x y => if e : h x < h y then
    (lift _ _ e ((h y).isLt.trans_le fit)).choose else ⟨0,hq⟩
  refine ⟨C,?_⟩
  intro b
  let a (x) := (f (h x).val b).val
  rw [← mul_one (ceilRoot q (t+1))]
  apply everyBlock (r:=0) a (fun _ _ => (f _ _).isLt)
  intro p hp
  have e := hp.2.2 0 (by decide)
  have r := rise _ (hp.1 _ (by decide)) _ (hp.1 _ le_rfl) e.1
  unfold a
  rw [← e.2]
  simp only [C,dite_eq_left r]
  exact (lift _ _ r ((h (p 1)).isLt.trans_le fit)).choose_spec

-- State of the directed depth-first search. The stack has m vertices.
structure SearchState (V : Vert) (G : Dig) (S T : Vert) (m : ℕ) (p : ℕ → ℕ) : Prop where
  finished : S ⊆ V
  waiting : T ⊆ V
  sep : Disjoint S T
  blocked : ∀ x ∈ S, ∀ y ∈ T, ¬G x y
  count : S.card + T.card + m = V.card
  inside : ∀ i < m, p i ∈ V ∧ p i ∉ S ∧ p i ∉ T
  fresh : ∀ i j, i < j → j < m → p i ≠ p j
  link : ∀ i, i+1 < m → G (p i) (p (i+1))

theorem searchCut (δ : ℕ) {S T : Vert} {m : ℕ}
    (state : SearchState V G S T m p) (diff : T.card = S.card+δ) :
    ∃ (A B : Vert) (l : ℕ) (u : ℕ → ℕ), SearchState V G A B l u ∧ A.card = B.card := by
  induction δ generalizing S T m p with
  | zero => exact ⟨S,T,m,p,state,diff.symm⟩
  | succ δ ih =>
    by_cases next : ∃ x ∈ T, ∀ i, i+1 = m → G (p i) x
    · obtain ⟨x,hx,arc⟩ := next
      let u (j : ℕ) := if j < m then p j else x
      have here := state.waiting hx
      have out := disjoint_right.mp state.sep hx
      have cnt := card_erase_of_mem hx
      have size := state.count
      have old (i) (hi : i < m) : u i = p i := ite_eq_left hi
      have last : u m = x := ite_eq_right (by omega)
      apply ih (S:=S) (T:=T.erase x) (m:=m+1) (p:=u) _ (by omega)
      refine ⟨state.finished,(erase_subset _ _).trans state.waiting,
        state.sep.mono_right (erase_subset _ _),?_,by omega,?_,?_,?_⟩
      · exact fun a ha b hb => state.blocked a ha b (mem_erase.mp hb).2
      · intro i hi
        by_cases lt : i < m
        · rw [old i lt]
          obtain ⟨a,b,c⟩ := state.inside i lt
          exact ⟨a,b,fun h => c (mem_erase.mp h).2⟩
        rw [show i = m by omega,last]
        exact ⟨here,out,notMem_erase _ _⟩
      · intro i j ij jm
        rw [old i (by omega)]
        by_cases lt : j < m
        · rw [old j lt]
          exact state.fresh _ _ ij lt
        rw [show j = m by omega,last]
        exact ne_of_mem_of_not_mem hx (state.inside i (by omega)).2.2 |>.symm
      · intro i hi
        rw [old i (by omega)]
        by_cases lt : i+1 < m
        · rw [old _ lt];exact state.link _ lt
        rw [show i+1=m by omega,last]
        exact arc _ (by omega)
    have mp : 0 < m := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
      by_contra! bad
      exact next ⟨x,hx,fun i hi => by omega⟩
    let x := p (m-1)
    obtain ⟨here,out,fresh⟩ := state.inside (m-1) (by omega)
    have cnt : (insert x S).card = S.card+1 := card_insert_of_notMem out
    have size := state.count
    apply ih (S:=insert x S) (T:=T) (m:=m-1) (p:=p) _ (by omega)
    refine ⟨insert_subset here state.finished,state.waiting,?_,?_,by omega,?_,?_,?_⟩
    · exact disjoint_insert_left.mpr ⟨fresh,state.sep⟩
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl|h
      · intro e
        apply next
        refine ⟨b,hb,?_⟩
        intro i hi
        rw [show i=m-1 by omega]
        exact e
      exact state.blocked _ h _ hb
    · intro i hi
      obtain ⟨a,b,c⟩ := state.inside i (by omega)
      exact ⟨a,fun h => b ((mem_insert.mp h).resolve_left (state.fresh _ (m-1) hi (by omega))),c⟩
    · exact fun i j ij jm => state.fresh _ _ ij (by omega)
    exact fun i hi => state.link _ (by omega)

theorem longPath (h : V.Nonempty) (_hk : 1 ≤ k) (ps : pseudo V G k) :
    reaches V G (V.card+1-2*k) := by
  have init : SearchState V G ∅ V 0 (fun _ => 0) := by
    constructor <;> simp
  obtain ⟨A,B,l,u,hf,same⟩ := searchCut V.card init (by simp)
  have small : A.card < k := by
    by_contra! big
    obtain ⟨x,hx,y,hy,e⟩ := ps A hf.finished B hf.waiting hf.sep big (by omega)
    exact hf.blocked x hx y hy e
  have count := hf.count
  by_cases pos : 0 < l
  · exact ⟨l-1,by omega,u,fun i hi => (hf.inside i (by omega)).1,
      fun i j ij jl => hf.fresh i j ij (by omega),fun i hi => hf.link i (by omega)⟩
  obtain ⟨v,hv⟩ := h
  exact ⟨0,by omega,fun _ => v,fun _ _ => hv,by intros;omega,by intros;omega⟩

theorem prove_claim_14 : claim_14 := by
  intro V G k h hk _ ps
  exact longPath h hk ps

-- Compress a vertex colouring. In an optimal colouring, every two
-- classes are joined in at least one direction.
def validMap (V : Vert) (G : Dig) (h : ℕ → ℕ) :=
  ∀ x ∈ V, ∀ y ∈ V, G x y → h x ≠ h y

theorem economical (free : loopsFree V G) :
    ∃ m : ℕ, 1 ≤ m ∧ proper V G m ∧ m*(m-1) ≤ 2*(arcs V G).card := by
  rcases V.eq_empty_or_nonempty with rfl|non
  · exact ⟨1,le_rfl,⟨fun _ => 0,by simp⟩,by simp⟩
  let P (m) := ∃ h, validMap V G h ∧ (V.image h).card = m
  have ok : ∃ m, P m := by
    refine ⟨_,id,?_,rfl⟩
    intro x hx y _ e eq
    exact free x hx (by rwa [← show x = y from eq] at e)
  obtain ⟨h,good,eq⟩ := Nat.find_spec ok
  let J := V.image h
  have pos : 0 < J.card := card_pos.mpr (non.image _)
  have minimal (u) (g : validMap V G u) : J.card ≤ (V.image u).card :=
    eq.le.trans (Nat.find_min' ok ⟨u,g,rfl⟩)
  let col (x) : Fin J.card :=
    if e : h x ∈ J then J.equivFin ⟨h x,e⟩ else ⟨0,pos⟩
  refine ⟨J.card,pos,⟨col,?_⟩,?_⟩
  · intro x hx y hy e bad
    simp only [col,dite_eq_left (show h x ∈ J from mem_image_of_mem h hx),
      dite_eq_left (show h y ∈ J from mem_image_of_mem h hy)] at bad
    exact good _ hx _ hy e (congrArg Subtype.val (J.equivFin.injective bad))
  let L (p : ℕ × ℕ) := (h p.1,h p.2)
  let R (p : ℕ × ℕ) := (h p.2,h p.1)
  let E := arcs V G
  have pairs : J.offDiag ⊆ E.image L ∪ E.image R := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    by_contra missing
    let u (x : ℕ) := if h x = a then b else h x
    have g : validMap V G u := by
      intro x hx y hy e tie
      have mem : (x,y) ∈ E := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,e⟩
      apply missing
      unfold u at tie
      split_ifs at tie with xa ya ya
      · exact False.elim (good _ hx _ hy e (xa.trans ya.symm))
      · exact mem_union_left _ (mem_image.mpr ⟨_,mem,Prod.ext xa tie.symm⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨_,mem,Prod.ext ya tie⟩)
      exact False.elim (good _ hx _ hy e tie)
    have sub : V.image u ⊆ J.erase a := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      unfold u
      split_ifs with w
      · exact mem_erase.mpr ⟨Ne.symm ne,hb⟩
      exact mem_erase.mpr ⟨w,mem_image_of_mem h hx⟩
    exact (card_erase_lt_of_mem ha).not_ge ((minimal u g).trans (card_le_card sub))
  rw [Nat.mul_sub, mul_one,← offDiag_card,two_mul]
  exact (card_le_card pairs).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

theorem lowerNat (hq : 1 ≤ q) (hn : 2*(q+1) ≤ n)
    (free : loopsFree V G) (forced : arrow V G (q+1) (n-1)) :
    n^(2*q) ≤ (2*q)^(2*q) * (2*(arcs V G).card) := by
  obtain ⟨m,hm,gcol,pairs⟩ := economical free
  obtain ⟨C,short⟩ := prove_claim_12 m q hm hq V G gcol
  obtain ⟨b,d,lb,p,path⟩ := forced C
  have lo : n-1 ≤ q*ceilRoot q m := lb.trans (short b d p path)
  let a := ceilRoot q m-1
  have s : ceilRoot q m = a+1 := by
    have := (rootBounds hm hq).1
    unfold a
    omega
  have small : a^q < m := by
    by_contra! no
    have z : ceilRoot q m ≤ a := Nat.sInf_le (s:={u : ℕ | m ≤ u^q}) no
    omega
  have square : (a^q)^2 ≤ 2*(arcs V G).card := by
    rw [sq]
    exact (Nat.mul_le_mul small.le (by omega : a^q ≤ m-1)).trans pairs
  have size : n ≤ 2*q*a := by
    rw [s,mul_add,mul_one] at lo
    rw [mul_assoc]
    omega
  apply (Nat.pow_le_pow_left size (2*q)).trans
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  rwa [mul_comm 2 q,pow_mul]

theorem prove_claim_4 : claim_4 := by
  intro q hq
  refine ⟨1/((2*(q:ℝ))^(2*q)*2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*(q+1))] with n hn
  intro V G free forced
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  have large := lowerNat hq hn free forced
  rw [mul_assoc]
  exact_mod_cast large

-- Raynaud's loop argument, following A. Gyárfás (1983), Theorem 3,
-- doi:10.1002/jgt.3190070116. We use a longest path of mixed arcs and
-- cut it at the first out-neighbour of its last vertex.
variable {x y : ℕ} {L R B : List ℕ} {C : Paint 2}

def mixed (C : Paint 2) : Dig := fun a b => C a b = 0 ∧ C b a = 1

theorem finalLoop (nd : (L++[x]).Nodup) (ar : (L++[x]).IsChain G) :
    ∃ T : List ℕ, (x::T).Nodup ∧ (∀ y ∈ T, y ∈ L) ∧
      (∀ y ∈ L, G x y → y ∈ T) ∧ (x::T).IsChain G ∧ (T++[x]).IsChain G := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons y L ih =>
    have tail : (y::L).IsChain G := (List.isChain_append.mp ar).1
    by_cases xy : G x y
    · exact ⟨y::L,List.nodup_append_comm.mp nd,fun _ h => h,fun _ h _ => h,
        List.isChain_cons_cons.mpr ⟨xy,tail⟩,ar⟩
    obtain ⟨T,nod,sub,all,enter,leave⟩ := ih (List.nodup_cons.mp nd).2 ar.tail
    refine ⟨T,nod,fun u h => List.mem_cons_of_mem _ (sub u h),?_,enter,leave⟩
    intro u hu e
    exact all _ ((List.mem_cons.mp hu).resolve_left (by rintro rfl;contradiction)) e

theorem terminalBlock (G : Dig) (h : V.Nonempty) :
    ∃ (x : ℕ) (T : List ℕ),
      (x::T).Nodup ∧ (x::T).toFinset ⊆ V ∧
      (∀ y ∈ V, y ∉ (x::T).toFinset → ¬ G x y) ∧
      (x::T).IsChain G ∧ (T++[x]).IsChain G := by
  let P (l : ℕ) := ∃ (x : ℕ) (L : List ℕ), (L++[x]).Nodup ∧
    (L++[x]).toFinset ⊆ V ∧ (L++[x]).IsChain G ∧ (L++[x]).length = l
  let sizes := (range (V.card+1)).filter P
  have mem (l : ℕ) (hl : P l) : l ∈ sizes := by
    refine mem_filter.mpr ⟨?_,hl⟩
    obtain ⟨x,A,nd,sub,_,rfl⟩ := hl
    rw [mem_range,← List.toFinset_card_of_nodup nd]
    exact Nat.lt_succ_of_le (card_le_card sub)
  obtain ⟨a,ha⟩ := h
  have base : P 1 := ⟨a,[],by simp [ha]⟩
  obtain ⟨l,hl,top⟩ := exists_max_image sizes id ⟨1,mem _ base⟩
  obtain ⟨x,A,nd,sub,ar,eq⟩ := (mem_filter.mp hl).2
  obtain ⟨T,nd',part,all,one,two⟩ := finalLoop nd ar
  refine ⟨x,T,nd',?_,?_,one,two⟩
  · intro y hy
    apply sub
    simp only [List.mem_toFinset,List.mem_cons] at hy
    exact List.mem_toFinset.mpr (List.mem_append.mpr
      (hy.symm.imp (part y) (fun e => List.mem_singleton.mpr e)))
  intro y hy out e
  have fresh : y ∉ A++[x] := by
    intro bad
    apply out
    rcases List.mem_append.mp bad with mem|mem
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (all y mem e))
    exact List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp mem)))
  have longer : P (l+1) := by
    refine ⟨y,A++[x],List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩),
      ?_,ar.append (by simp) (by simpa using e),by simp [← eq]⟩
    rw [List.toFinset_append]
    exact union_subset sub (by simpa using hy)
  exact Nat.not_succ_le_self l (top _ (mem _ longer))

-- At a pivot, the first arm is listed backwards and the second forwards.
def arms (V : Vert) (P Q : Dig) : Prop :=
  ∃ (y : ℕ) (A B : List ℕ), listing V (y :: (A++B)) ∧
    (y::A).IsChain P ∧ (y::B).IsChain Q

theorem relist {M : List ℕ} (hv : listing V L)
    (members : ∀ x, x ∈ M ↔ x ∈ L) (len : M.length = L.length) : listing V M := by
  refine ⟨?_,len.trans hv.2⟩
  rw [← hv.1]
  ext x
  simpa using members x

theorem swapArms (h : arms V G H) : arms V H G := by
  obtain ⟨z,A,D,hv,ha,hd⟩ := h
  exact ⟨z,D,A,relist hv (fun x => by simp;tauto) (by simp [add_comm]),hd,ha⟩

theorem extendArm
    (total : ∀ u v, H u v ∨ G v u)
    (a : (y::R).IsChain G) (b : (y::B).IsChain H)
    (link : G x y) (left : (x::L).reverse.IsChain G)
    (all : listing V ((x::L).reverse ++ (y :: (R++B)))) : arms V G H := by
  obtain ⟨z,T,eq⟩ : ∃ z T, (x::L).reverse = z::T := by
    cases he : (x::L).reverse with
    | nil => simp at he
    | cons z T => exact ⟨z,T,rfl⟩
  have h := left.append a (by simpa only [List.getLast?_reverse,List.head?_cons,
    Option.mem_def,Option.some.injEq,forall_eq'] using link)
  rw [eq] at all h
  cases B with
  | nil =>
    exact ⟨z,T++(y::R),[],by simpa using all,h,by simp⟩
  | cons w D =>
    rcases total z w with out|inc
    · refine ⟨z,T++(y::R),w::D,by simpa using all,h,?_⟩
      exact List.isChain_cons_cons.mpr ⟨out,(List.isChain_cons_cons.mp b).2⟩
    refine ⟨w,z::(T++(y::R)),D,relist all ?_ ?_,List.isChain_cons_cons.mpr ⟨inc,h⟩,
      (List.isChain_cons_cons.mp b).2⟩
    · intro i;simp;tauto
    simp;omega

theorem addLoop {A : List ℕ} (nd : (x::L).Nodup) (sub : (x::L).toFinset ⊆ V)
    (hv : listing (V \ (x::L).toFinset) A) : listing V ((x::L).reverse ++ A) := by
  constructor
  · rw [List.toFinset_append,List.toFinset_reverse,hv.1,union_sdiff_of_subset sub]
  rw [List.length_append,List.length_reverse,hv.2,← List.toFinset_card_of_nodup nd,add_comm]
  exact card_sdiff_add_card_eq_card sub

def backRed (C : Paint 2) : Dig := fun x y => C y x = 0
def blueArc (C : Paint 2) : Dig := fun x y => C x y = 1

theorem raynaudArms (h : V.Nonempty) (C : Paint 2) :
    arms V (backRed C) (blueArc C) := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    obtain ⟨x,L,nd,sub,stop,one,two⟩ := terminalBlock (mixed C) h
    let W := V \ (x::L).toFinset
    have enter : (x::L).reverse.IsChain (backRed C) :=
      List.isChain_reverse.mpr (one.imp (fun _ _ e => e.1))
    have leave : (x::L).reverse.IsChain (blueArc C) :=
      List.isChain_reverse.mpr (one.imp (fun _ _ e => e.2))
    rcases W.eq_empty_or_nonempty with empty|non
    · have full : (x::L).toFinset = V := Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp empty)
      have a : (x::L.reverse).IsChain (backRed C) := by
        have z := List.isChain_reverse.mpr (two.imp (S:=fun a b => backRed C b a) (fun _ _ e => e.1))
        simpa using z
      refine ⟨x,L.reverse,[],⟨?_,?_⟩,a,by simp⟩
      · simpa using full
      simpa using (List.toFinset_card_of_nodup nd).symm.trans (congrArg card full)
    have smaller : W ⊂ V :=
      (ssubset_iff_of_subset sdiff_subset).mpr ⟨x,sub (by simp),by simp⟩
    obtain ⟨y,A,D,hv,ha,hd⟩ := ih W smaller non
    have mem : y ∈ W := by rw [← hv.1];simp
    have blocked := stop y (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2
    have dich (u v : ℕ) : blueArc C u v ∨ backRed C v u := by
      unfold blueArc backRed
      omega
    rcases dich y x with xy|yx
    · apply swapArms
      apply extendArm (fun u v => (dich v u).symm) hd ha _ leave
      · exact addLoop nd sub (relist hv (by intro;simp;tauto) (by simp [add_comm]))
      exact (dich x y).resolve_right (fun e => blocked ⟨e,xy⟩)
    exact extendArm dich ha hd yx enter (addLoop nd sub hv)

theorem splitEnd (B : List ℕ) (pos : B ≠ []) : ∃ T z, B = T ++ [z] := by
  induction B using List.reverseRecOn with
  | nil => contradiction
  | append_singleton S a _ => exact ⟨S,a,rfl⟩

theorem armsCycle (hv : listing V (R ++ (y::B))) (size : 2 ≤ V.card)
    (red : (R++[y]).IsChain (fun a b => C a b = 0))
    (blue : (y::B).IsChain (fun a b => C a b = 1)) : twoRuns V C := by
  by_cases empty : B = []
  · subst B
    cases R with
    | nil =>
      have := hv.2
      simp at this
      omega
    | cons x A =>
      exact ⟨x,y,A,[],0,C y x,hv,red,by simp⟩
  obtain ⟨T,z,rfl⟩ := splitEnd B empty
  cases R with
  | nil =>
    refine ⟨y,z,T,[],1,C z y,?_,blue,by simp⟩
    simpa using hv
  | cons x A =>
    by_cases col : C z x = 0
    · refine ⟨z,y,x::A,T,0,1,relist hv ?_ ?_,List.isChain_cons_cons.mpr ⟨col,red⟩,blue⟩
      · intro i;simp;tauto
      simp;omega
    have yes : C z x = 1 := by omega
    refine ⟨x,y,A,T++[z],0,1,hv,red,?_⟩
    have last : (y::(T++[z])).getLast? = some z := by
      rw [← List.cons_append,List.getLast?_append]
      rfl
    exact blue.append (by simp) (by rw [last];simpa using yes)

theorem raynaud (size : 2 ≤ V.card) (C : Paint 2) : twoRuns V C := by
  obtain ⟨y,A,B,hv,ha,hb⟩ := raynaudArms (V:=V) (card_pos.mp (by omega)) C
  have red : (A.reverse++[y]).IsChain (fun a b => C a b = 0) := by
    rw [← List.reverse_cons,List.isChain_reverse]
    exact ha
  exact armsCycle (relist hv (fun i => by simp;tauto) (by simp;omega)) size red hb

theorem distinctListing (hv : listing V L) : L.Nodup := by
  apply List.dedup_eq_self.mp
  apply (List.dedup_sublist L).eq_of_length
  rw [← List.card_toFinset,hv.1,hv.2]

theorem listedRun {A : List ℕ} {c : Fin 2}
    (hv : listing V (A ++ (y::B))) (h : (A++[y]).IsChain (fun u v => C u v = c)) :
    reaches V (hue completeDig C c) A.length := by
  let l := A++[y]
  have len : l.length = A.length+1 := by simp [l]
  have nd : l.Nodup := by
    have u := distinctListing hv
    rw [List.append_cons] at u
    exact (List.nodup_append.mp u).1
  let p (i) := if h : i < l.length then l[i] else 0
  have eq (i) (hi : i < l.length) : p i = l[i] := dite_eq_left hi
  have neq (i j) (ij : i < j) (hj : j ≤ A.length) : p i ≠ p j := by
    have il : i < l.length := by omega
    have jl : j < l.length := by omega
    rw [eq _ il,eq _ jl]
    intro e
    apply (List.nodup_iff_getElem?_ne_getElem?.mp nd) i j ij jl
    rw [List.getElem?_eq_getElem il,List.getElem?_eq_getElem jl,e]
  refine ⟨A.length,le_rfl,p,?_,neq,?_⟩
  · intro i hi
    rw [eq _ (by omega),← hv.1,List.mem_toFinset,List.append_cons]
    exact List.mem_append.mpr (Or.inl (List.getElem_mem _))
  intro i hi
  refine ⟨neq i (i+1) (by omega) hi,?_⟩
  rw [eq _ (by omega),eq _ (by omega)]
  exact h.getElem i (by simpa [l] using hi)

theorem prove_claim_6 : claim_6 := by
  intro V size C
  have hc := raynaud size C
  refine ⟨hc,?_⟩
  obtain ⟨x,y,A,B,r,b,hv,a,d⟩ := hc
  have len := hv.2
  rw [List.length_append] at len
  rcases le_or_gt ((V.card+1)/2) (x::A).length with good|other
  · obtain ⟨n,ge,p,path⟩ := listedRun hv a
    exact ⟨r,n,good.trans ge,p,path⟩
  have swapped : listing V ((y::B)++(x::A)) :=
    relist hv (by intro;simp;tauto) (by rw [List.length_append,List.length_append,add_comm])
  obtain ⟨n,ge,p,path⟩ := listedRun swapped d
  exact ⟨b,n,by omega,p,path⟩

-- A common induction for the symmetric and pseudorandom cases.
theorem liftTwo (hn : 0 < n) {B : ℕ} (free : loopsFree V G)
    (base : ∀ U ⊆ V, B*n ≤ U.card → arrow U G 2 n)
    (q : ℕ) (hq : 1 ≤ q) (large : B*n^q ≤ V.card) :
    arrow V G (q+1) n := by
  induction q,hq using Nat.le_induction generalizing V with
  | base => exact base V Subset.rfl (by simpa using large)
  | succ q hq ih =>
    intro c
    by_cases yes : reaches V (hue G c 0) n
    · exact ⟨0,yes⟩
    have short : cap V (hue G c 0) (n-1) := by
      intro d p path
      have lt : d < n := lt_of_not_ge (fun ge => yes ⟨_,ge,p,path⟩)
      omega
    have lab := prove_claim_7 _ _ _ (fun x hx e => free x hx e.1) short
    rw [Nat.sub_add_cancel hn] at lab
    obtain ⟨h,sep⟩ := lab
    have : NeZero n := ⟨hn.ne'⟩
    have count : (univ : Finset (Fin n)).card • (B*n^q) ≤ (V.card:ℕ) := by
      rw [pow_succ,← mul_assoc,mul_comm] at large
      simpa using large
    obtain ⟨a,_,big⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s:=V) (t:=univ) (b:=B*n^q) (f:=h) (fun _ _ => mem_univ _) univ_nonempty
      (by simpa using count)
    let U := V.filter (fun x => h x = a)
    have sub : U ⊆ V := filter_subset _ _
    have avoid (x) (hx : x ∈ U) (y) (hy : y ∈ U) (e : G x y) : c x y ≠ 0 :=
      fun bad => sep _ (sub hx) _ (sub hy) ⟨e,bad⟩
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    let D : Paint (q+1) := fun x y => if z : c x y = 0 then 0 else (c x y).pred z
    have hf : loopsFree U G := fun x hx => free x (sub hx)
    obtain ⟨b,d,ge,p,hp⟩ := ih hf (fun W s => base W (s.trans sub)) (by simpa using big) D
    refine ⟨b.succ,d,ge,p,fun i hi => sub (hp.1 i hi),hp.2.1,?_⟩
    intro i hi
    have e := hp.2.2 _ hi
    have ne := avoid _ (hp.1 _ hi.le) _ (hp.1 _ hi) e.1
    refine ⟨e.1,?_⟩
    rw [← e.2]
    simp [D,ne]

theorem prove_claim_5 : claim_5 := by
  intro q hq
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let V := range (2*n^q)
  have free : loopsFree V completeDig := fun _ _ neq => neq rfl
  have base (U : Vert) (_ : U ⊆ V) (large : 2*n ≤ U.card) : arrow U completeDig 2 n := by
    intro c
    obtain ⟨b,d,ge,p,path⟩ := (prove_claim_6 U (by omega) c).2
    exact ⟨b,d,by omega,p,path⟩
  have forces := liftTwo hn free base q hq (by simp [V])
  refine ⟨V,completeDig,free,?_,?_⟩
  · intro c
    obtain ⟨b,d,ge,p,path⟩ := forces c
    exact ⟨b,d,by omega,p,path⟩
  have size : (arcs V completeDig).card ≤ V.card*V.card := by
    rw [← card_product]
    exact card_filter_le _ _
  have e : V.card * V.card = 4*n^(2*q) := by
    unfold V
    rw [card_range,mul_comm 2 q,pow_mul]
    ring
  exact_mod_cast size.trans_eq e

-- For arXiv:1005.5171v1, Lemma 3.3 only. The 2012 journal version,
-- Lemma 3.3, adds ε ≥ 1/n, excluding the graphs used below.
-- The parameter is the actual density, with one edge on n vertices.
theorem refute_claim_10 : ¬ claim_10 := by
  rintro ⟨c,hc,event⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 event
  obtain ⟨m,hm⟩ := exists_nat_gt (4/c)
  let n := N+m+2
  have hn : 2 ≤ n := by unfold n;omega
  have a : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have b : 4 < (n:ℝ)*c := (div_lt_iff₀ hc).mp
    (hm.trans_le (by exact_mod_cast (show m ≤ n by unfold n;omega)))
  let G : Dig := fun x y => x = 0 ∧ y = 1
  have ori : oriented (range n) G := by
    rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨impossible,_⟩
    contradiction
  have cardE : (arcs (range n) G).card = 1 := by
    have e : arcs (range n) G = {(0,1)} := by
      ext ⟨i,j⟩
      simp only [arcs,G,mem_filter,mem_product,mem_range,mem_singleton,Prod.mk.injEq]
      omega
    rw [e,card_singleton]
  have pos : 0 < (n:ℝ) := by linarith
  have nz := pos.ne'
  have eps : 1/(n:ℝ)^2 < 1 := by rw [div_lt_iff₀ (by positivity)];nlinarith
  obtain ⟨U,sub,_,bound⟩ := hN n (by unfold n;omega) (1/(n:ℝ)^2) (by positivity) eps
    (range n) G (card_range _) ori (by rw [cardE];push_cast;field_simp;norm_num)
  have logpos : 0 < lg n := Real.logb_pos (by norm_num) a
  have logeq : lg (1/(1/(n:ℝ)^2)) = 2*lg n := by
    simp [lg,Real.logb_pow]
  rw [logeq] at bound
  have small : (U.card:ℝ) ≤ n := by exact_mod_cast (card_le_card sub).trans_eq (card_range n)
  have z := bound.trans small
  field_simp at z
  nlinarith

end Audit.A7975
