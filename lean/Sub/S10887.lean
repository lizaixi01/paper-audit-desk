import Mathlib
import Audit.A8428

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10887

open Audit.A8428 Finset Filter SimpleGraph
open scoped Classical Topology

variable {n r h C : ℕ} {F : Graph h} {G : Graph n}

noncomputable def tuples12 (G : Graph n) (k : ℕ) :=
  (univ : Finset (Fin k → Fin n)).filter (fun f => ∀ i j, i ≠ j → G.Adj (f i) (f j))

noncomputable def common12 (G : Graph n) (f : Fin r → Fin n) :=
  univ.filter fun x => ∀ i, G.Adj x (f i)

noncomputable def link12 (G : Graph n) (f : Fin r → Fin n) (i : Fin r) :=
  univ.filter fun x => ∀ j, j ≠ i → G.Adj x (f j)

noncomputable def pair12 (G : Graph n) (S : Finset (Fin n)) :=
  (S ×ˢ S).filter fun e => G.Adj e.1 e.2

noncomputable def cost12 (G : Graph n) (f : Fin r → Fin n) : ℝ :=
  n * ((common12 G f).card:ℝ) + ∑ i, ((pair12 G (link12 G f i)).card:ℝ)

theorem consTuple12 {f : Fin r → Fin n} {x : Fin n} (hf : f ∈ tuples12 G r)
    (hx : x ∈ common12 G f) : Fin.cons x f ∈ tuples12 G (r+1) := by
  have old := (mem_filter.mp hf).2
  have adj := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · simpa only [Fin.cons_zero, Fin.cons_succ] using adj _
  · simpa only [Fin.cons_zero, Fin.cons_succ] using (adj _).symm
  · simp only [Fin.cons_succ]
    exact old _ _ (fun e ↦ ne (congrArg Fin.succ e))

theorem countCommon12 (G : Graph n) (r : ℕ) :
    (∑ f ∈ tuples12 G r, (common12 G f).card) ≤ (tuples12 G (r+1)).card := by
  let enc : (Σ _ : Fin r → Fin n, Fin n) → Fin (r+1) → Fin n := fun z ↦ Fin.cons z.2 z.1
  have inj : Function.Injective enc := by
    rintro ⟨f,x⟩ ⟨g,y⟩ e
    obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp e
    rfl
  rw [← Finset.card_sigma (σ := fun _ ↦ Fin n) (tuples12 G r) (common12 G)]
  apply card_le_card_of_injOn enc _ inj.injOn
  intro z hz
  exact consTuple12 (mem_sigma.mp hz).1 (mem_sigma.mp hz).2

theorem updateTuple12 {f : Fin r → Fin n} {i : Fin r} {x y : Fin n}
    (hf : f ∈ tuples12 G r) (he : (x,y) ∈ pair12 G (link12 G f i)) :
    Fin.cons y (Function.update f i x) ∈ tuples12 G (r+1) := by
  obtain ⟨mem, xy⟩ := mem_filter.mp he
  obtain ⟨hx, hy⟩ := mem_product.mp mem
  have ax := (mem_filter.mp hx).2
  have ay := (mem_filter.mp hy).2
  apply consTuple12
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j k jk
    by_cases u : j = i
    · subst j
      rw [Function.update_self, Function.update_of_ne (Ne.symm jk)]
      exact ax k (Ne.symm jk)
    by_cases v : k = i
    · subst k
      rw [Function.update_self, Function.update_of_ne u]
      exact (ax j u).symm
    rw [Function.update_of_ne u, Function.update_of_ne v]
    exact (mem_filter.mp hf).2 j k jk
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j
    by_cases u : j = i
    · rw [u, Function.update_self]
      exact xy.symm
    rw [Function.update_of_ne u]
    exact ay j u

theorem countPair12 (G : Graph n) (i : Fin r) :
    (∑ f ∈ tuples12 G r, (pair12 G (link12 G f i)).card) ≤ n * (tuples12 G (r+1)).card := by
  let enc : (Σ _ : Fin r → Fin n, Fin n × Fin n) → Fin n × (Fin (r+1) → Fin n) :=
    fun z ↦ (z.1 i, Fin.cons z.2.2 (Function.update z.1 i z.2.1))
  have inj : Function.Injective enc := by
    rintro ⟨f,x,y⟩ ⟨g,u,v⟩ e
    obtain ⟨fi, ce⟩ := Prod.mk.inj e
    obtain ⟨yv, fe⟩ := Fin.cons_inj.mp ce
    have xu : x = u := by simpa only [Function.update_self] using congrFun fe i
    have fg : f = g := by
      funext j
      by_cases h : j = i
      · rw [h]; exact fi
      simpa only [Function.update_of_ne h] using congrFun fe j
    rw [fg, xu, show y = v from yv]
  have size : ((univ : Finset (Fin n)) ×ˢ tuples12 G (r+1)).card =
      n * (tuples12 G (r+1)).card := by rw [card_product, card_univ, Fintype.card_fin]
  rw [← Finset.card_sigma (σ := fun _ ↦ Fin n × Fin n) (tuples12 G r)
    (fun f ↦ pair12 G (link12 G f i)), ← size]
  apply card_le_card_of_injOn enc _ inj.injOn
  rintro ⟨f,x,y⟩ hz
  obtain ⟨hf, he⟩ := mem_sigma.mp hz
  exact mem_product.mpr ⟨mem_univ _, updateTuple12 hf he⟩

theorem totalCost12 (G : Graph n) (r : ℕ) :
    (∑ f ∈ tuples12 G r, cost12 G f) ≤ ((r:ℝ)+1)*n*((tuples12 G (r+1)).card:ℝ) := by
  have c : (∑ f ∈ tuples12 G r, ((common12 G f).card:ℝ)) ≤ (tuples12 G (r+1)).card := by
    exact_mod_cast countCommon12 G r
  have p (i : Fin r) : (∑ f ∈ tuples12 G r, ((pair12 G (link12 G f i)).card:ℝ)) ≤
      (n:ℝ) * (tuples12 G (r+1)).card := by
    exact_mod_cast countPair12 G i
  unfold cost12
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  refine (add_le_add (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg n))
    (sum_le_sum fun i _ ↦ p i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

open Audit.A8428 Finset Filter SimpleGraph
open scoped Classical Topology

noncomputable def missing12 {n r : ℕ} (G : Graph n) (f : Fin r → Fin n) (x : Fin n) :=
  univ.filter fun i ↦ ¬ G.Adj x (f i)

noncomputable def exception12 {n r : ℕ} (G : Graph n) (f : Fin r → Fin n) :=
  univ.filter fun x ↦ 1 < (missing12 G f x).card

theorem sumMissing12 {n r : ℕ} (G : Graph n) (hr : 2 ≤ r) (δ : ℝ) (f : Fin r → Fin n)
    (deg : ∀ i, (1-1/(r:ℝ)-δ)*n ≤ (G.degree (f i):ℝ)) :
    (∑ x, ((missing12 G f x).card:ℝ)) ≤ (1 + r*δ)*n := by
  have row (i : Fin r) :
      (∑ x, if ¬G.Adj x (f i) then (1:ℝ) else 0) ≤ (1/(r:ℝ)+δ)*n := by
    have nb : (univ.filter fun x ↦ G.Adj x (f i)) = G.neighborFinset (f i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_neighborFinset, G.adj_comm x (f i)]
    have z := card_filter_add_card_filter_not (s := univ) (fun x ↦ G.Adj x (f i))
    rw [nb, card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at z
    have z' : (G.degree (f i):ℝ) + ((univ.filter fun x ↦ ¬G.Adj x (f i)).card:ℝ) = n := by
      exact_mod_cast z
    rw [sum_boole]
    linarith [deg i]
  simp only [missing12, natCast_card_filter]
  rw [sum_comm]
  refine (sum_le_sum (fun i _ ↦ row i)).trans_eq ?_
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_add,
    mul_one_div_cancel rp.ne']

theorem countException12 {n r : ℕ} (G : Graph n) (hr : 2 ≤ r) (hn : 0 < n)
    (δ : ℝ) (f : Fin r → Fin n) (deg : ∀ i, (1-1/(r:ℝ)-δ)*n ≤ (G.degree (f i):ℝ))
    (cost : cost12 G f ≤ δ*n^2) : ((exception12 G f).card:ℝ) ≤ ((r:ℝ)+1)*δ*n := by
  have lim : ((common12 G f).card:ℝ) ≤ δ*n := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast hn)
    unfold cost12 at cost
    have pos : 0 ≤ ∑ i, ((pair12 G (link12 G f i)).card:ℝ) :=
      sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have point (x : Fin n) : 1 + (if x ∈ exception12 G f then 1 else 0) ≤
      (missing12 G f x).card + (if x ∈ common12 G f then 1 else 0) := by
    simp only [exception12, mem_filter, mem_univ, true_and]
    by_cases hx : x ∈ common12 G f
    · rw [ite_eq_left hx]
      split <;> omega
    have pos : 0 < (missing12 G f x).card := by
      simp only [common12, mem_filter, mem_univ, true_and, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    rw [ite_eq_right hx]
    split <;> omega
  have total := sum_le_sum (s := univ) (fun x _ ↦ point x)
  rw [sum_add_distrib, sum_add_distrib, ← card_eq_sum_ite (subset_univ _),
    ← card_eq_sum_ite (subset_univ _), sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at total
  have total' : (n:ℝ) + (exception12 G f).card ≤
      (∑ x, ((missing12 G f x).card:ℝ)) + (common12 G f).card := by exact_mod_cast total
  linarith [sumMissing12 G hr δ f deg]

theorem internal12 {n r : ℕ} (G : Graph n) (f : Fin r → Fin n) (g : Division n r)
    (good : ∀ x ∉ exception12 G f, x ∈ link12 G f (g x)) :
    edges G - crossing G g ≤ 2 * (exception12 G f).card * n +
      ∑ i, (pair12 G (link12 G f i)).card := by
  let E := exception12 G f
  let L := fun i ↦ pair12 G (link12 G f i)
  let U : Finset (Fin n) := univ
  let D := (E ×ˢ U ∪ U ×ˢ E) ∪ univ.biUnion L
  have sub : G.edgeFinset \ (G ⊓ skeleton g).edgeFinset ⊆ D.image (fun p ↦ s(p.1,p.2)) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
    intro he
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    have a : G.Adj x y := mem_edgeFinset.mp ha
    have eq : g x = g y := by
      by_contra ne
      exact hb (mem_edgeFinset.mpr ⟨a,ne⟩)
    refine mem_image.mpr ⟨(x,y), ?_, rfl⟩
    by_cases ex : x ∈ E
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨ex,mem_univ _⟩))
    by_cases ey : y ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,ey⟩))
    refine mem_union_right _ (mem_biUnion.mpr ⟨g x,mem_univ _,?_⟩)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨good x ex, by rw [eq]; exact good y ey⟩, a⟩
  have sizes : (E ×ˢ U ∪ U ×ˢ E).card ≤ 2 * E.card * n := by
    refine (card_union_le _ _).trans_eq ?_
    simp only [card_product, U, card_univ, Fintype.card_fin]
    ring
  have incl : (G ⊓ skeleton g).edgeFinset ⊆ G.edgeFinset := edgeFinset_mono inf_le_left
  rw [crossing, edgeCount G, edgeCount (G ⊓ skeleton g), ← card_sdiff_of_subset incl]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  exact (card_union_le _ _).trans (Nat.add_le_add sizes card_biUnion_le)

open Audit.A8428 Finset Filter SimpleGraph
open scoped Classical Topology

variable {n r h C a : ℕ} {F : Graph h} {G : Graph n} {x : Vec (Fin n)}
  {eps d : ℝ}

theorem totalAdj12E (G : Graph n) : (∑ i, ∑ j, adjM G i j) = 2*edges G := by
  simp_rw [degRow]
  exact handshake G


theorem upper12E (hr : 2 ≤ r) (n : ℕ) :
    2*(edges (turanGraph n r):ℝ) ≤ (1-1/(r:ℝ))*n^2 := by
  have k := mul_turanNumber_le (n:=n) (r:=r)
  have v : (2:ℝ)*r*turanNumber n r ≤ ((r-1:ℕ):ℝ)*n^2 := by exact_mod_cast k
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at v
  rw [edgeCount (turanGraph n r)]
  change 2*(turanNumber n r:ℝ) ≤ _
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  field_simp
  linarith only [v]

theorem restricted12E (G : Graph n) (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, adjM G i j) = ((G.neighborFinset i ∩ S).card : ℝ) := by
  have e : S.filter (G.Adj i) = G.neighborFinset i ∩ S := by
    ext; simp [and_comm]
  simp [adjM,e]

theorem boolEnergy12E (G : Graph n) (S : Finset (Fin n)) :
    energy (adjM G) (fun i => if i ∈ S then 1 else 0) =
      ∑ i ∈ S, ((G.neighborFinset i ∩ S).card : ℝ) := by
  simp only [energy,act,ite_mul,mul_ite,mul_one,one_mul,zero_mul,mul_zero,
    sum_ite_mem,univ_inter,restricted12E]

theorem norm12E (p : x ∈ box (Fin n)) (l : lower (adjM G) (rad G) x)
    (hn : 0 < n) (k : (n:ℝ)/4 ≤ rad G) : (n:ℝ) ≤ 16*mass x := by
  obtain ⟨z,hz⟩ := p.2
  have b : (n:ℝ)/4 ≤ ∑ i, x i := by
    apply k.trans
    have e := l z
    rw [hz,mul_one] at e
    exact e.trans (sum_le_sum fun i _ => mul_le_of_le_one_left (p.1 i).1
      (by unfold adjM; split <;> norm_num))
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  unfold mass
  linarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n/4) b 2]

theorem compare12E (p : x ∈ box (Fin n)) (l : lower (adjM G) (rad G) x) :
    2*n*mass x*(rad G*mass x) ≤ (n:ℝ)^2 * energy (adjM G) (fun i => x i^2)
      + mass x^2*(2*edges G) := by
  have norm : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _
  have spec : rad G*mass x ≤ energy (adjM G) x := by
    rw [mass,mul_sum]
    apply sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (l i) (p.1 i).1]
  apply le_trans (mul_le_mul_of_nonneg_left spec (by positivity : 0 ≤ 2*n*mass x))
  rw [←totalAdj12E]
  simp only [energy,act,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases E : G.Adj i j
  · simp [adjM,E]
    linarith only [sq_nonneg ((n:ℝ)*x i*x j - mass x)]
  simp [adjM,E]

theorem erase12E {n : ℕ} (G : Graph n) (T : Finset (Fin n)) :
    2*(edges G:ℝ) ≤
      (∑ i ∈ univ \ T, ((G.neighborFinset i ∩ (univ \ T)).card:ℝ)) +
      2*(∑ j ∈ T, (G.degree j:ℝ)) := by
  let S := univ \ T
  have split (i) : (∑ j ∈ S, adjM G i j) + (∑ j ∈ T, adjM G i j) = G.degree i :=
    (sum_sdiff (subset_univ T)).trans (degRow G i)
  have cross : (∑ i ∈ S, ∑ j ∈ T, adjM G i j) ≤ ∑ j ∈ T, (G.degree j:ℝ) := by
    rw [sum_comm]
    refine sum_le_sum fun j _ => ?_
    simp_rw [graphSym G _ j]
    rw [←degRow G j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => graphNN G _ _)
  have eq := sum_congr (s₁:=S) rfl (fun i _ => split i)
  rw [sum_add_distrib] at eq
  have all : (∑ i ∈ S, (G.degree i:ℝ)) + ∑ i ∈ T, (G.degree i:ℝ) = 2*edges G :=
    (sum_sdiff (subset_univ T)).trans (handshake G)
  simp_rw [←restricted12E]
  linarith only [eq,cross,all]

theorem deleteLow12E {D B u t m A : ℝ} (Du : D ≤ 1) (up : 0 < u)
    (lo : u ≤ 2*m) (hi : m ≤ u) (small : B ≤ u^2/8)
    (lower : D*t^2 - u^2/8 ≤ A)
    (upper : A ≤ D*(t-m)^2 + B + 2*(m*(D*t-u))) : False := by
  have mp : 0 ≤ m := by linarith
  linarith only [lower,upper,small,sq_pos_of_pos up,mul_le_mul_of_nonneg_right Du (sq_nonneg m),
    mul_le_mul_of_nonneg_left lo up.le,mul_le_mul_of_nonneg_left hi mp]

noncomputable def good12S (G : Graph n) (r : ℕ) (δ : ℝ) (k : ℕ) :=
  (tuples12 G k).filter fun f => ∀ i, (1-1/(r:ℝ)-δ)*n ≤ (G.degree (f i):ℝ)

noncomputable def low12S (G : Graph n) (r : ℕ) (δ : ℝ) :=
  univ.filter fun x => (G.degree x:ℝ) < (1-1/(r:ℝ)-δ)*n

noncomputable def next12S (G : Graph n) (r : ℕ) (δ : ℝ) {k : ℕ} (f : Fin k → Fin n) :=
  (low12S G r δ ∪ univ.biUnion (fun i => (G.neighborFinset (f i))ᶜ))ᶜ

variable {G : Graph n}

theorem choices12S (hr : 2 ≤ r) {δ : ℝ} (dp : 0 < δ)
    (sm : ((r:ℝ)+1)*δ ≤ 1/(2*r)) (low : ((low12S G r δ).card:ℝ) ≤ δ*n)
    {k : ℕ} (kr : k < r) (f : Fin k → Fin n) (hf : f ∈ good12S G r δ k) :
    1/(2*(r:ℝ))*n ≤ ((next12S G r δ f).card:ℝ) := by
  have hR : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let S := fun i => (G.neighborFinset (f i))ᶜ
  have d (i) : ((S i).card:ℝ) ≤ (1/(r:ℝ)+δ)*n := by
    have e := (mem_filter.mp hf).2 i
    have z : ((S i).card:ℝ) + G.degree (f i) = n := by
      norm_cast
      simpa only [S, card_neighborFinset_eq_degree,Fintype.card_fin] using
        card_compl_add_card (G.neighborFinset (f i))
    linarith
  have both : ((low12S G r δ ∪ univ.biUnion S).card:ℝ) ≤ δ*n + k*((1/(r:ℝ)+δ)*n) := by
    have p := card_union_le (low12S G r δ) (univ.biUnion S)
    have q := p.trans (Nat.add_le_add_left (card_biUnion_le (s:=univ) (t:=S)) _)
    refine le_trans (by exact_mod_cast q :
      ((low12S G r δ ∪ univ.biUnion S).card:ℝ) ≤ ((low12S G r δ).card:ℝ) + ∑ i, ((S i).card:ℝ)) ?_
    refine add_le_add low ?_
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ => d i)
  have c : ((next12S G r δ f).card:ℝ) + (low12S G r δ ∪ univ.biUnion S).card = n := by
    norm_cast
    simpa only [next12S,S,Fintype.card_fin] using
      card_compl_add_card (low12S G r δ ∪ univ.biUnion S)
  have le : (k:ℝ)+1 ≤ r := by exact_mod_cast kr
  have x : 1/(2*(r:ℝ))+δ+k*(1/(r:ℝ)+δ) ≤ 1 := by
    have y := mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ 1/(r:ℝ)+δ)
    have a : (r:ℝ)*(1/r) = 1 := by field_simp
    have b : 1/(r:ℝ) = 2*(1/(2*r)) := by field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (α:=ℝ) n)]


theorem many12S (hr : 2 ≤ r) {δ : ℝ} (dp : 0 < δ)
    (sm : ((r:ℝ)+1)*δ ≤ 1/(2*r)) (low : ((low12S G r δ).card:ℝ) ≤ δ*n)
    (k : ℕ) (kr : k ≤ r) :
    (1/(2*(r:ℝ))*n)^k ≤ ((good12S G r δ k).card:ℝ) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have p : (good12S G r δ 0).Nonempty := by
      refine ⟨Fin.elim0,mem_filter.mpr ⟨?_,fun i => Fin.elim0 i⟩⟩
      exact mem_filter.mpr ⟨mem_univ _,fun i => Fin.elim0 i⟩
    exact_mod_cast card_pos.mpr p
  | succ k ih =>
    let A := good12S G r δ k
    let B := fun f : Fin k → Fin n => next12S G r δ f
    let enc : (Σ _ : Fin k → Fin n, Fin n) → Fin (k+1) → Fin n := fun z => Fin.cons z.2 z.1
    have inj : Function.Injective enc := by
      rintro ⟨f,x⟩ ⟨g,y⟩ e
      obtain ⟨rfl,rfl⟩ := Fin.cons_inj.mp e
      rfl
    have grow : (∑ f ∈ A, (B f).card) ≤ (good12S G r δ (k+1)).card := by
      rw [← card_sigma (σ := fun _ => Fin n) A B]
      apply card_le_card_of_injOn enc _ inj.injOn
      rintro ⟨f,x⟩ mem
      obtain ⟨hf,hx⟩ := mem_sigma.mp mem
      have a := mem_filter.mp hf
      have b := mem_compl.mp hx
      have big : (1-1/(r:ℝ)-δ)*n ≤ (G.degree x:ℝ) := by
        exact le_of_not_gt fun h => b (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
      have nbr : x ∈ common12 G f := by
        refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
        by_contra miss
        apply b
        exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_compl.mpr fun e =>
          miss ((mem_neighborFinset G _ _).mp e).symm⟩)
      refine mem_filter.mpr ⟨consTuple12 a.1 nbr,?_⟩
      change ∀ i, (1-1/(r:ℝ)-δ)*n ≤ (G.degree ((Fin.cons x f : Fin (k+1) → Fin n) i):ℝ)
      intro i
      cases i using Fin.cases with
      | zero => erw [Fin.cons_zero]; exact big
      | succ j => erw [Fin.cons_succ]; exact a.2 j
    rw [pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)) ?_
    have gt := sum_le_sum (s:=A) fun f hf => choices12S hr dp sm low kr f hf
    rw [sum_const,nsmul_eq_mul] at gt
    refine gt.trans ?_
    exact_mod_cast grow


theorem pick12S (hr : 2 ≤ r) {δ : ℝ} (dp : 0 < δ)
    (sm : ((r:ℝ)+1)*δ ≤ 1/(2*r)) (low : ((low12S G r δ).card:ℝ) ≤ δ*n)
    (hn : 0 < n) (few : ((tuples12 G (r+1)).card:ℝ) ≤
      (δ*(1/(2*(r:ℝ)))^r/(r+1)) * (n:ℝ)^(r+1)) :
    ∃ f ∈ good12S G r δ r, cost12 G f ≤ δ*n^2 := by
  have rp : 0 < r := by omega
  have u := many12S hr dp sm low r le_rfl
  let X := good12S G r δ r
  have non : X.Nonempty := by
    apply card_pos.mp
    have t : 0 < (X.card:ℝ) := lt_of_lt_of_le (by positivity) u
    exact_mod_cast t
  by_contra! fail
  have less : (X.card:ℝ)*(δ*n^2) < ∑ f ∈ X, cost12 G f := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_lt_sum_of_nonempty non (fun f hf => fail f hf))
  have bound : (∑ f ∈ X, cost12 G f) ≤ ∑ f ∈ tuples12 G r, cost12 G f := by
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro f _ _
    unfold cost12
    positivity
  have he := less.trans_le (bound.trans (totalCost12 G r))
  apply he.not_ge
  calc
    _ ≤ ((r:ℝ)+1)*n*((δ*(1/(2*(r:ℝ)))^r/(r+1)) * (n:ℝ)^(r+1)) :=
      mul_le_mul_of_nonneg_left few (by positivity)
    _ = (1/(2*(r:ℝ))*n)^r * (δ*n^2) := by
      rw [mul_pow, pow_succ]
      have cp : 0 < (r:ℝ)+1 := by positivity
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right u (by positivity)

open Audit.A8428 Finset SimpleGraph
open scoped Classical

-- Sum a threshold bound with a uniform allowance for exceptional indices.
theorem allowanceS6 {α : Type} (A : Finset α) (f : α → ℕ) (M R : ℕ)
    (good : Finset α) (bound : ∀ x ∈ A, f x ≤ M)
    (other : ∀ x ∈ A, x ∉ good → f x ≤ R) (sub : good ⊆ A) :
    ∑ x ∈ A, f x ≤ A.card*R+good.card*M := by
  have k : (∑ x ∈ A, if x ∈ good then M else 0) = good.card*M := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,smul_eq_mul]
  rw [← k,← smul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  split
  · exact (bound x hx).trans (Nat.le_add_left _ _)
  · exact (other x hx (by assumption)).trans (Nat.le_add_right _ _)

theorem goodS6 {α : Type} {D n b : ℕ} (T : Finset α) (P : α → Fin n → Prop) [∀ a x, Decidable (P a x)]
    (pd : 0 < D) (pb : 0 < b) (ht : T.card=D*b)
    (edges : ∀ f ∈ T, 4*n ≤ D*(univ.filter (P f)).card) :
    2*n ≤ D*(univ.filter fun x => 2*b ≤ (T.filter fun f => P f x).card).card := by
  let A := fun x => T.filter fun f => P f x
  let H := univ.filter fun x => 2*b ≤ (A x).card
  have eq : (∑ f ∈ T, (univ.filter (P f)).card) = ∑ x, (A x).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow P
  have s : T.card*(4*n) ≤ D*∑ x, (A x).card := by
    rw [← eq,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum edges
  have u := allowanceS6 univ (fun x => (A x).card) (D*b) (2*b) H
    (fun x _ => (card_filter_le _ _).trans_eq ht)
    (fun x _ h => le_of_not_ge (fun e => h (mem_filter.mpr ⟨mem_univ _, e⟩))) (subset_univ _)
  rw [card_univ,Fintype.card_fin] at u
  rw [ht] at s
  change 2*n ≤ D*H.card
  apply le_of_mul_le_mul_left _ (show 0 < D*b by positivity)
  linarith only [s.trans (Nat.mul_le_mul_left D u)]

theorem ratioS6 {b D a : ℕ} (big : 2*b ≤ a) :
    (D*b).choose b ≤ D^b * a.choose b := by
  apply le_of_mul_le_mul_left _ (Nat.factorial_pos b)
  rw [← Nat.descFactorial_eq_factorial_mul_choose,mul_left_comm b.factorial,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow _ _).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_sub_le_descFactorial a b)))

-- Keep b out of D b rows, gaining a large set of common extensions.
theorem rowsS6 {α : Type} {D n b : ℕ} (T : Finset α) (P : α → Fin n → Prop) [∀ a x, Decidable (P a x)]
    (hd : 4 ≤ D) (pb : 0 < b) (ht : T.card=D*b)
    (edges : ∀ f ∈ T, 4*n ≤ D*(univ.filter (P f)).card) :
    ∃ U ⊆ T, U.card=b ∧ ∃ Y : Finset (Fin n), 2*n ≤ D^(b+1)*Y.card ∧
      ∀ f ∈ U, ∀ x ∈ Y, P f x := by
  let A := fun x => T.filter fun f => P f x
  let H := univ.filter fun x => 2*b ≤ (A x).card
  have hh : 2*n ≤ D*H.card := goodS6 T P (by omega) pb ht edges
  let V := powersetCard b T
  let R := fun x (U : Finset α) => U ⊆ A x
  let Y := fun U => H.filter fun x => R x U
  have le : b ≤ T.card := ht ▸ Nat.le_mul_of_pos_left b (by omega : 0 < D)
  obtain ⟨U,hu,top⟩ := exists_max_image V (fun U => (Y U).card)
    (powersetCard_nonempty.mpr le)
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hu
  refine ⟨U,sub,card,Y U,?_,fun f hf x hx => (mem_filter.mp ((mem_filter.mp hx).2 hf)).2⟩
  have ex (x) (hx : x ∈ H) :
      (D*b).choose b ≤ D^b * (V.filter (R x)).card := by
    have sub' : powersetCard b (A x) ⊆ V.filter (R x) := by
      intro Z hz
      exact mem_filter.mpr ⟨powersetCard_mono (filter_subset _ _) hz,(mem_powersetCard.mp hz).1⟩
    have h := card_le_card sub'
    rw [card_powersetCard] at h
    exact (ratioS6 (mem_filter.mp hx).2).trans (Nat.mul_le_mul_left _ h)
  have eq : (∑ x ∈ H, (V.filter (R x)).card) = ∑ Z ∈ V, (Y Z).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have e : H.card*(D*b).choose b ≤ D^b*∑ Z ∈ V, (Y Z).card := by
    rw [← eq,mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum ex
  have l : (∑ Z ∈ V, (Y Z).card) ≤ V.card*(Y U).card := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum top
  have k : V.card=(D*b).choose b := by unfold V; rw [card_powersetCard,ht]
  rw [k] at l
  have p : 0 < (D*b).choose b := Nat.choose_pos (le.trans_eq ht)
  apply le_of_mul_le_mul_right _ p
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_right ((D*b).choose b) hh,
    Nat.mul_le_mul_left D (e.trans (Nat.mul_le_mul_left _ l))]


theorem tailsS6 {n k D : ℕ} {G : Graph n} (hn : 1 < n) (hd : 4 ≤ D)
    {W : Finset (Fin (k+1) → Fin n)} (sub : W ⊆ tuples12 G (k+1))
    (many : 4*(k+1)*n^(k+1) ≤ D*W.card) :
    ∃ F ⊆ tuples12 G k, 4*k*n^k ≤ D*F.card ∧
      ∀ f ∈ F, 4*n ≤ D*(univ.filter fun x => Fin.cons x f ∈ W).card := by
  let A := (univ : Finset (Fin k → Fin n))
  let P := fun (f : Fin k → Fin n) => univ.filter fun x => Fin.cons x f ∈ W
  let F := A.filter fun f => 4*n ≤ D*(P f).card
  refine ⟨F,?_,?_,fun f hf => (mem_filter.mp hf).2⟩
  · intro f hf
    have l := (mem_filter.mp hf).2
    have ne : 0 < (P f).card := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z,mul_zero] at l
      omega
    obtain ⟨x,hx⟩ := card_pos.mp ne
    have ok := (mem_filter.mp (sub (mem_filter.mp hx).2)).2
    refine mem_filter.mpr ⟨mem_univ _,fun i j e => ?_⟩
    simpa only [Fin.cons_succ] using ok i.succ j.succ (fun d => e (Fin.succ_injective _ d))
  have count : W.card ≤ ∑ f ∈ A, (P f).card := by
    rw [← card_sigma (σ := fun _ => Fin n) A P]
    let map : (Fin (k+1) → Fin n) → (Σ _ : Fin k → Fin n, Fin n) :=
      fun h => ⟨Fin.tail h,h 0⟩
    have inj : Function.Injective map := by
      intro u v he
      have h := congrArg (fun p : (Σ _ : Fin k → Fin n, Fin n) =>
        (Fin.cons p.2 p.1 : Fin (k+1) → Fin n)) he
      simpa only [map,Fin.cons_self_tail] using h
    refine card_le_card_of_injOn map ?_ inj.injOn
    intro h hh
    apply mem_sigma.mpr
    refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp only [map,Fin.cons_self_tail]
    exact hh
  have lim (f) : D*(P f).card ≤ D*n :=
    Nat.mul_le_mul_left _ ((card_filter_le _ _).trans_eq (by simp))
  have upper := allowanceS6 A (fun f => D*(P f).card) (D*n) (4*n) F
    (fun f _ => lim f)
    (fun f hf h => le_of_not_ge (fun e => h (mem_filter.mpr ⟨hf,e⟩))) (filter_subset _ _)
  have eq : A.card = n^k := by simp [A]
  rw [← mul_sum,eq] at upper
  rw [pow_succ] at many
  apply le_of_mul_le_mul_right _ (by omega : 0 < n)
  linarith only [many.trans ((Nat.mul_le_mul_left D count).trans upper)]

def alignedS6 {n k : ℕ} (G : Graph n) (T : Finset (Fin k → Fin n)) :=
  (∀ i, Set.InjOn (fun f : Fin k → Fin n => f i) ↑T) ∧
    ∀ f ∈ T, ∀ g ∈ T, ∀ i j, i ≠ j → G.Adj (f i) (g j)

theorem alignSubS6 {n k : ℕ} {G : Graph n} {T U : Finset (Fin k → Fin n)}
    (ok : alignedS6 G T) (sub : U ⊆ T) : alignedS6 G U :=
  ⟨fun i => (ok.1 i).mono sub,
    fun f hf g hg => ok.2 f (sub hf) g (sub hg)⟩

theorem alignedNextS6 {n k : ℕ} {G : Graph n}
    {W : Finset (Fin (k+1) → Fin n)} (sub : W ⊆ tuples12 G (k+1))
    {U : Finset (Fin k → Fin n)} (ok : alignedS6 G U)
    {Y : Finset (Fin n)} (card : U.card ≤ Y.card)
    (all : ∀ f ∈ U, ∀ x ∈ Y, Fin.cons x f ∈ W) :
    ∃ T ⊆ W, T.card=U.card ∧ alignedS6 G T := by
  obtain ⟨u⟩ : Nonempty (↥U ↪ ↥Y) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card)
  let m : ↥U → Fin (k+1) → Fin n := fun f => Fin.cons (u f).val f.val
  have inj : Function.Injective m := fun f g h => Subtype.ext (Fin.cons_inj.mp h).2
  refine ⟨U.attach.image m,?_,by rw [card_image_of_injective _ inj,card_attach],?_,?_⟩
  · intro z hz
    obtain ⟨f,_,rfl⟩ := mem_image.mp hz
    exact all _ f.property _ (u f).property
  · intro i a ha b hb he
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    obtain ⟨g,_,rfl⟩ := mem_image.mp hb
    apply congrArg m
    cases i using Fin.cases with
    | zero =>
      apply u.injective
      apply Subtype.ext
      simpa only [m,Fin.cons_zero] using he
    | succ j =>
      apply Subtype.ext
      apply ok.1 j f.property g.property
      simpa only [m,Fin.cons_succ] using he
  intro a ha b hb i j ne
  obtain ⟨f,_,rfl⟩ := mem_image.mp ha
  obtain ⟨g,_,rfl⟩ := mem_image.mp hb
  have row (p q : ↥U) (l : Fin k) : G.Adj (m p 0) (m q l.succ) := by
    have e := (mem_filter.mp (sub (all _ q.property _ (u p).property))).2
    simpa only [m,Fin.cons_zero,Fin.cons_succ] using e 0 l.succ (Fin.succ_ne_zero _).symm
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · exact row f g _
  · exact (row g f _).symm
  · simp only [m,Fin.cons_succ]
    exact ok.2 _ f.property _ g.property _ _ (fun e => ne (congrArg Fin.succ e))


theorem rowSizeS6 {n b D y : ℕ} (hn : 1 < n) (hd : 4 ≤ D) (hb : 0 < b)
    (budget : (D:ℝ)^2*b ≤ Real.log n) (big : 2*n ≤ D^(b+1)*y) :
    b ≤ y := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pd : (4:ℝ) ≤ D := by exact_mod_cast hd
  have db : (1:ℝ) ≤ b := by exact_mod_cast hb
  have pd0 : (0:ℝ) < D := by linarith
  have pb : (0:ℝ) ≤ b := by positivity
  have ld := Real.log_le_sub_one_of_pos pd0
  have aux : ((b:ℝ)+1)*Real.log D ≤ Real.log n / 2 := by
    linarith only [budget,mul_le_mul_of_nonneg_left ld (show 0 ≤ (b:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left db pd0.le,
      mul_le_mul_of_nonneg_right pd (show (0:ℝ) ≤ D*b by positivity),pb]
  have ps : 0 < Real.sqrt n := Real.sqrt_pos.mpr pn
  have p : (D:ℝ)^(b+1) ≤ Real.sqrt n := by
    apply (Real.log_le_log_iff (by positivity) ps).mp
    rw [Real.log_pow,Real.log_sqrt pn.le]
    push_cast
    exact aux
  have bd : (b:ℝ) ≤ 2*Real.sqrt n := by
    have step : (1:ℝ) ≤ (D:ℝ)^2 := one_le_pow₀ (by linarith)
    have lim := Real.log_le_sub_one_of_pos ps
    rw [Real.log_sqrt pn.le] at lim
    linarith only [lim,mul_le_mul_of_nonneg_right step pb,budget]
  have h : 2*(n:ℝ) ≤ (D:ℝ)^(b+1)*y := by exact_mod_cast big
  have j : (b:ℝ) ≤ y := by
    apply le_of_mul_le_mul_left _ ps
    linarith only [mul_le_mul_of_nonneg_left bd ps.le,Real.sq_sqrt pn.le,
      h.trans (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg y))]
  exact_mod_cast j

-- The total budget D^k b stays fixed under the recursive step k+1,b to k,Db.
theorem gridS6 {n D : ℕ} {G : Graph n} (hn : 1 < n) (hd : 4 ≤ D)
    (k : ℕ) (hk : 1 ≤ k) (b : ℕ) (pb : 0 < b) (budget : (D:ℝ)^k*b ≤ Real.log n)
    (W : Finset (Fin k → Fin n)) (sub : W ⊆ tuples12 G k)
    (many : 4*k*n^k ≤ D*W.card) :
    ∃ T ⊆ W, T.card=b ∧ alignedS6 G T := by
  have pd : 0 < D := by omega
  induction k, hk using Nat.le_induction generalizing b with
  | base =>
    have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [pow_one] at budget
    have e : D*b ≤ n := by
      have u : (D:ℝ)*b ≤ n := by linarith only [budget,Real.log_le_sub_one_of_pos pn]
      exact_mod_cast u
    rw [pow_one] at many
    have le : b ≤ W.card := by
      apply le_of_mul_le_mul_left _ pd
      linarith only [e,many,Nat.zero_le n]
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq le
    refine ⟨T,st,ct,?_,?_⟩
    · intro i f _ g _ eq
      funext j
      rw [Subsingleton.elim j i]
      exact eq
    exact fun _ _ _ _ _ _ ne => (ne (Subsingleton.elim _ _)).elim
  | succ k hk ih =>
    obtain ⟨F,sf,big,steps⟩ := tailsS6 hn hd sub many
    have u : (D:ℝ)^k*(↑(D*b):ℝ) ≤ Real.log n := by
      rw [Nat.cast_mul,← mul_assoc,← pow_succ]
      exact budget
    obtain ⟨T,subT,ct,g⟩ := ih _ (Nat.mul_pos pd pb) u F sf big
    obtain ⟨U,su,cu,Y,cy,cross⟩ := rowsS6 T (fun f x => Fin.cons x f ∈ W)
      hd pb ct (fun f hf => steps f (subT hf))
    have l : (D:ℝ)^2*b ≤ Real.log n := by
      apply le_trans _ budget
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by exact_mod_cast (show 1 ≤ D by omega)) (by omega)) (Nat.cast_nonneg _)
    obtain ⟨Z,sz,cz,ok⟩ := alignedNextS6 sub (alignSubS6 g su)
      (cu.le.trans (rowSizeS6 hn hd pb l cy)) cross
    exact ⟨Z,sz,cz.trans cu,ok⟩

theorem shapeS6 {n r b y : ℕ} {G : Graph n}
    {U : Finset (Fin r → Fin n)} (cu : U.card=b) (ok : alignedS6 G U)
    {Y : Finset (Fin n)} (cy : y ≤ Y.card)
    (cross : ∀ f ∈ U, ∀ x ∈ Y, Fin.cons x f ∈ tuples12 G (r+1)) :
    largePiece G r b y := by
  obtain ⟨Z,sz,cz⟩ := exists_subset_card_eq cy
  let V := fun i : Fin (r+1) => if h : i.val<r then
    U.image (fun f => f ⟨i.val,h⟩) else Z
  have row (i : Fin r) (f) (hf : f ∈ U) (x) (hx : x ∈ Z) : G.Adj x (f i) := by
    have e := (mem_filter.mp (cross f hf x (sz hx))).2
    simpa only [Fin.cons_zero,Fin.cons_succ] using e 0 i.succ (Fin.succ_ne_zero _).symm
  have all (i j : Fin (r+1)) (ne : i ≠ j) (x) (hx : x ∈ V i) (y) (hy : y ∈ V j) :
      G.Adj x y := by
    unfold V at hx hy
    split at hx <;> split at hy
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      apply ok.2 f hf g hg
      intro h
      exact ne (Fin.ext (congrArg (@Fin.val r) h))
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact (row _ f hf _ hy).symm
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact row _ g hg _ hx
    · omega
  refine ⟨V,fun i j e => disjoint_left.mpr (fun {x} hx hy => G.irrefl (all i j e x hx x hy)),
    ?_,all⟩
  intro i
  unfold V
  split
  · rename_i h
    rw [ite_eq_right (by omega : i.val ≠ r),card_image_of_injOn (ok.1 _),cu]
  rw [ite_eq_left (by omega : i.val = r),cz]

theorem largeS6 {n r D : ℕ} {c : ℝ} {G : Graph n} (hn : 1 < n) (hr : 2 ≤ r)
    (hd : 4 ≤ D) (hc : 1 < c*Real.log n) (hdc : (D:ℝ)^(r+1)*c ≤ 1)
    (hs : 2*(D:ℝ)*Real.sqrt c ≤ 1)
    (many : 4*((r:ℝ)+1)*(n:ℝ)^(r+1)/(D:ℝ) ≤ ((tuples12 G (r+1)).card:ℝ)) :
    largePiece G r ⌊c*Real.log n⌋₊ ⌈(n:ℝ)^(1-Real.sqrt c)⌉₊ := by
  let b := ⌊c*Real.log n⌋₊
  have pb : 0 < b := Nat.floor_pos.mpr hc.le
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have pd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have ln := Real.log_natCast_nonneg n
  have pc : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*Real.log n) ln
  have h : 4*(r+1)*n^(r+1) ≤ D*(tuples12 G (r+1)).card := by
    have e := (div_le_iff₀' pd).mp many
    exact_mod_cast e
  obtain ⟨F,sf,big,steps⟩ := tailsS6 hn hd (G := G) (Subset.refl _) h
  have fb : (b:ℝ) ≤ c*Real.log n := Nat.floor_le (by linarith)
  have u : (D:ℝ)^r*(↑(D*b):ℝ) ≤ Real.log n := by
    rw [Nat.cast_mul,← mul_assoc,← pow_succ]
    linarith only [mul_le_mul_of_nonneg_left fb (show 0 ≤ (D:ℝ)^(r+1) by positivity),
      mul_le_mul_of_nonneg_right hdc ln]
  obtain ⟨T,st,ct,g⟩ := gridS6 hn hd r (by omega) _ (Nat.mul_pos (by omega) pb) u F sf big
  obtain ⟨U,su,cu,Y,cy,cross⟩ := rowsS6 T (fun f x => Fin.cons x f ∈ tuples12 G (r+1))
    hd pb ct (fun f hf => steps f (st hf))
  apply shapeS6 cu (alignSubS6 g su) _ cross
  apply Nat.ceil_le.mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (D:ℝ)^(b+1))
  have m : 2*(n:ℝ) ≤ (D:ℝ)^(b+1)*Y.card := by exact_mod_cast cy
  apply le_trans _ ((show (n:ℝ) ≤ 2*n by linarith).trans m)
  apply (Real.log_le_log_iff (by positivity) pn).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow pn]
  push_cast
  have a : 2*(D:ℝ)*c ≤ Real.sqrt c := by
    have e := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg c)
    rw [mul_assoc,← sq,Real.sq_sqrt pc.le] at e
    simpa only [one_mul] using e
  linarith only [mul_le_mul_of_nonneg_right a ln,
    mul_le_mul_of_nonneg_right (show (b:ℝ)+1 ≤ 2*(c*Real.log n) by linarith)
      (Real.log_natCast_nonneg D),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos pd)
      (show 0 ≤ 2*(c*Real.log n) by positivity),hc]

open Audit.A8428 Finset SimpleGraph
open scoped Classical
variable {n k r : ℕ} {G : Graph n}

-- Count ordered cliques with a product of vertex weights.
noncomputable def wtW6 (w : Vec (Fin n)) (f : Fin k → Fin n) : ℝ :=
  ∏ i, w (f i)

noncomputable def sumW6 (G : Graph n) (w : Vec (Fin n)) (k : ℕ) : ℝ :=
  ∑ f ∈ tuples12 G k, wtW6 w f

noncomputable def degW6 (G : Graph n) (w : Vec (Fin n)) (f : Fin k → Fin n) : ℝ :=
  ∑ x ∈ common12 G f, w x

theorem consW6 (G : Graph n) (w : Vec (Fin n)) (k : ℕ) (F : (Fin (k+1) → Fin n) → ℝ) :
    (∑ g ∈ tuples12 G (k+1), wtW6 w g * F g) =
    ∑ f ∈ tuples12 G k, ∑ x ∈ common12 G f, wtW6 w f * w x * F (Fin.cons x f) := by
  symm
  rw [Finset.sum_sigma' (σ:=fun _ => Fin n) (tuples12 G k) (common12 G)]
  refine sum_bij' (fun z _ => Fin.cons z.2 z.1)
    (fun g _ => ⟨fun j => g j.succ, g 0⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    exact consTuple12 (mem_sigma.mp hz).1 (mem_sigma.mp hz).2
  · intro g hg
    have h := (mem_filter.mp hg).2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · exact fun i j ne => h i.succ j.succ (fun e => ne (Fin.succ_injective _ e))
    · exact fun j => h 0 j.succ (Fin.succ_ne_zero j).symm
  · rintro ⟨f,x⟩ _
    simp only [Fin.cons_succ,Fin.cons_zero]
  · intro g _
    funext i
    cases i using Fin.cases <;> simp
  · rintro ⟨f,x⟩ _
    simp only [wtW6, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

theorem extendW6 (G : Graph n) (w : Vec (Fin n)) (k : ℕ) :
    sumW6 G w (k+1) = ∑ f ∈ tuples12 G k, wtW6 w f * degW6 G w f := by
  simpa only [sumW6,degW6,mul_one,mul_sum] using consW6 G w k (fun _ => 1)

theorem oneSumW6 (G : Graph n) (w : Vec (Fin n)) (F : (Fin 1 → Fin n) → ℝ) :
    (∑ g ∈ tuples12 G 1, wtW6 w g * F g) = ∑ x, w x * F (fun _ => x) := by
  refine sum_bij' (fun g _ => g 0) (fun x _ _ => x) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  · intro g _
    funext i
    exact congrArg g (Subsingleton.elim _ _)
  · intro x _
    rfl
  · intro g _
    have e : (fun _ : Fin 1 => g 0) = g := funext fun _ => congrArg g (Subsingleton.elim _ _)
    rw [e]
    simp [wtW6]

theorem singletonW6 (G : Graph n) (w : Vec (Fin n)) :
    sumW6 G w 1 = ∑ x, w x := by
  simpa only [sumW6,mul_one] using oneSumW6 G w (fun _ => 1)

theorem pairW6 (G : Graph n) (w : Vec (Fin n)) : sumW6 G w 2 = energy (adjM G) w := by
  rw [show 2=1+1 from rfl,extendW6,oneSumW6,energy]
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  have eq : common12 G (fun _ : Fin 1 => i) = univ.filter (G.Adj i) := by
    ext j
    simp [common12,adj_comm]
  rw [degW6,eq,sum_filter]
  simp [act,adjM,ite_mul]

theorem wtNonnegW6 {w : Vec (Fin n)} (hw : ∀ i, 0 ≤ w i) (f : Fin k → Fin n) :
    0 ≤ wtW6 w f := prod_nonneg (fun i _ => hw (f i))

theorem sumNonnegW6 (G : Graph n) {w : Vec (Fin n)} (hw : ∀ i, 0 ≤ w i) (k : ℕ) :
    0 ≤ sumW6 G w k := sum_nonneg fun _ _ => wtNonnegW6 hw _

-- Deleting any one coordinate gives the same weighted sum as deleting the first.
theorem omitW6 (G : Graph n) (w : Vec (Fin n)) (i : Fin (k+1)) :
    (∑ g ∈ tuples12 G (k+1), wtW6 w g * ∑ x ∈ link12 G g i, w x) =
    ∑ f ∈ tuples12 G k, wtW6 w f * degW6 G w f ^ 2 := by
  let e : Equiv.Perm (Fin (k+1)) := Equiv.swap 0 i
  have maps (g : Fin (k+1) → Fin n) (hg : g ∈ tuples12 G (k+1)) :
      g ∘ e ∈ tuples12 G (k+1) := by
    exact mem_filter.mpr ⟨mem_univ _, fun j l ne =>
      (mem_filter.mp hg).2 _ _ (fun h => ne (e.injective h))⟩
  have inv (g : Fin (k+1) → Fin n) : (g ∘ e) ∘ e = g := by
    funext j
    simp [e]
  have lk (g : Fin (k+1) → Fin n) : link12 G (g ∘ e) 0 = link12 G g i := by
    ext x
    simp only [link12,mem_filter,mem_univ,true_and,Function.comp_apply]
    constructor
    · intro h j hj
      have u : e j ≠ 0 := by
        rw [show (0 : Fin (k+1)) = e i by simp [e]]
        exact fun he => hj (e.injective he)
      simpa [e] using h (e j) u
    · intro h j hj
      exact h (e j) (by rw [show i = e 0 by simp [e]]; exact fun he => hj (e.injective he))
  have first (f : Fin k → Fin n) (x : Fin n) :
      link12 G (Fin.cons x f) 0 = common12 G f := by
    ext y
    simp only [link12,common12,mem_filter,mem_univ,true_and]
    constructor
    · intro h j
      simpa only [Fin.cons_succ] using h j.succ (Fin.succ_ne_zero j)
    · intro h j hj
      cases j using Fin.cases
      · exact (hj rfl).elim
      · simpa only [Fin.cons_succ] using h _
  calc
    _ = ∑ g ∈ tuples12 G (k+1), wtW6 w g * ∑ x ∈ link12 G g 0, w x := by
      refine sum_bij' (fun g _ => g ∘ e) (fun g _ => g ∘ e) maps maps
        (fun g _ => inv g) (fun g _ => inv g) ?_
      intro g _
      have p : wtW6 w (g ∘ e) = wtW6 w g := Equiv.prod_comp e (fun j => w (g j))
      rw [p,lk]
    _ = _ := by
      rw [consW6]
      refine sum_congr rfl fun f _ => ?_
      simp_rw [first]
      rw [←sum_mul,←mul_sum,degW6,sq,mul_assoc]

-- A vertex outside the common neighbourhood survives at most one deletion.
theorem linksW6 (G : Graph n) {w : Vec (Fin n)} (hw : ∀ i, 0 ≤ w i)
    (f : Fin (k+1) → Fin n) :
    (∑ i, ∑ x ∈ link12 G f i, w x) ≤ k * degW6 G w f + ∑ x, w x := by
  have e (S : Finset (Fin n)) : (∑ x ∈ S, w x) = ∑ x, if x ∈ S then w x else 0 := by
    rw [←sum_filter]
    simp
  unfold degW6
  simp_rw [e (common12 G f), show ∀ i, (∑ x ∈ link12 G f i, w x) =
    ∑ x, if x ∈ link12 G f i then w x else 0 from fun i => e (link12 G f i)]
  rw [sum_comm, mul_sum, ←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases h : x ∈ common12 G f
  · rw [ite_eq_left h]
    calc
      _ ≤ ∑ _ : Fin (k+1), w x := sum_le_sum fun i _ => by split <;> first | exact le_rfl | exact hw x
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast;ring
  · have missed : ∃ j, ¬ G.Adj x (f j) := by
      simpa [common12] using h
    obtain ⟨j,hj⟩ := missed
    rw [ite_eq_right h,mul_zero,zero_add,sum_eq_single j]
    · split <;> first | exact le_rfl | exact hw x
    · intro i _ ne
      exact ite_eq_right (fun m : x ∈ link12 G f i => hj ((mem_filter.mp m).2 j ne.symm))
    · simp

theorem nextW6 (G : Graph n) {w : Vec (Fin n)} (hw : ∀ i, 0 ≤ w i)
    {b : ℝ} (hb : 0 ≤ b) (prev : b * sumW6 G w k ≤ sumW6 G w (k+1)) :
    ((k:ℝ)+1) * (b * sumW6 G w (k+1)) ≤
      k * sumW6 G w (k+1+1) + (∑ i, w i) * sumW6 G w (k+1) := by
  have quad : b * sumW6 G w (k+1) ≤ ∑ f ∈ tuples12 G k, wtW6 w f * degW6 G w f ^ 2 := by
    have line : b * sumW6 G w (k+1) ≤ 2*b*sumW6 G w (k+1) - b^2*sumW6 G w k := by
      linarith only [mul_le_mul_of_nonneg_left prev hb]
    refine line.trans ?_
    rw [extendW6, sumW6, mul_sum, mul_sum, ←sum_sub_distrib]
    refine sum_le_sum fun f _ => ?_
    linarith only [mul_nonneg (wtNonnegW6 hw f) (sq_nonneg (degW6 G w f - b))]
  calc
    _ = ∑ _ : Fin (k+1), b * sumW6 G w (k+1) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ ∑ i : Fin (k+1), ∑ f ∈ tuples12 G (k+1), wtW6 w f * ∑ x ∈ link12 G f i, w x := by
      exact sum_le_sum fun i _ => quad.trans_eq (omitW6 G w i).symm
    _ = ∑ f ∈ tuples12 G (k+1), wtW6 w f * (∑ i, ∑ x ∈ link12 G f i, w x) := by
      rw [sum_comm]
      simp_rw [mul_sum]
    _ ≤ ∑ f ∈ tuples12 G (k+1), wtW6 w f * (k * degW6 G w f + ∑ x, w x) :=
      sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (linksW6 G hw f) (wtNonnegW6 hw f)
    _ = _ := by
      rw [extendW6 G w (k+1),sumW6,mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring

theorem growthW6 (G : Graph n) {w : Vec (Fin n)} (hw : ∀ i, 0 ≤ w i)
    {a : ℝ} (ha : 0 < a) (hr : 2 ≤ r)
    (dense : (1-1/(r:ℝ)+a)*(∑ i, w i)^2 ≤ energy (adjM G) w)
    (k : ℕ) (kp : 1 ≤ k) (kr : k ≤ r) :
    (1-(k:ℝ)/r+k*a)*(∑ i, w i)*sumW6 G w k ≤ sumW6 G w (k+1) := by
  induction k, kp using Nat.le_induction with
  | base =>
    rw [singletonW6,show 1+1=2 from rfl,pairW6,Nat.cast_one,one_mul]
    linarith only [dense]
  | succ k hk ih =>
    have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have pos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have le : (k:ℝ)/r ≤ 1 := (div_le_one rp).mpr (by exact_mod_cast (by omega : k ≤ r))
    have nn : 0 ≤ (1-(k:ℝ)/r+k*a)*(∑ i, w i) :=
      mul_nonneg (by linarith [mul_nonneg pos.le ha.le]) (sum_nonneg fun i _ => hw i)
    have recu := nextW6 G hw nn (ih (by omega))
    apply le_of_mul_le_mul_left _ pos
    rw [Nat.cast_add,Nat.cast_one]
    simp only [div_eq_mul_inv] at recu ⊢
    linarith only [recu]

theorem fewW6 {n r : ℕ} {G : Graph n} {a : ℝ} (hn : 0 < n) (hr : 2 ≤ r) (ha : 0 < a)
    (few : ((tuples12 G (r+1)).card:ℝ) < a*((n:ℝ)/(16*r))^(r+1))
    (w : Vec (Fin n)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (big : (n:ℝ)/16 ≤ ∑ i, w i) :
    energy (adjM G) w ≤ (1-1/(r:ℝ)+a)*(∑ i, w i)^2 := by
  by_contra! dense
  let t := (n:ℝ)/(16*r)
  have non : ∀ i, 0 ≤ w i := fun i => (hw i).1
  have sp : 0 ≤ ∑ i, w i := sum_nonneg fun _ _ => non _
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have rl : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have tp : 0 ≤ t := by unfold t; positivity
  have ts : t ≤ (1/(r:ℝ))*(∑ i, w i) := by
    unfold t
    rw [div_mul_eq_div_div, one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right big rp.le
  have small : t ≤ ∑ i, w i :=
    ts.trans (mul_le_of_le_one_left sp ((div_le_one rp).mpr rl))
  have count (k : ℕ) (hk : 1 ≤ k) (kr : k ≤ r) : t^k ≤ sumW6 G w k := by
    induction k, hk using Nat.le_induction with
    | base => rw [pow_one,singletonW6]; exact small
    | succ k hk ih =>
      have v : (1:ℝ)/r ≤ 1-(k:ℝ)/r+k*a := by
        have m : (1:ℝ)/r + k/r ≤ 1 := by
          rw [←add_div, div_le_one rp]
          exact_mod_cast (by omega : 1+k ≤ r)
        linarith [show 0 ≤ (k:ℝ)*a by positivity]
      rw [pow_succ']
      exact (mul_le_mul (ts.trans (mul_le_mul_of_nonneg_right v sp))
        (ih (by omega)) (pow_nonneg tp k) (tp.trans (ts.trans (mul_le_mul_of_nonneg_right v sp)))).trans
          (growthW6 G non ha hr dense.le k hk (by omega))
  have last : a*t ≤ (1-(r:ℝ)/r+r*a)*(∑ i, w i) := by
    rw [div_self rp.ne',sub_self,zero_add]
    exact mul_le_mul (le_mul_of_one_le_left ha.le rl) small tp (by positivity)
  have lower : a*t^(r+1) ≤ sumW6 G w (r+1) := by
    rw [pow_succ',←mul_assoc]
    exact (mul_le_mul last (count r (by omega) le_rfl) (pow_nonneg tp r)
      ((mul_nonneg ha.le tp).trans last)).trans (growthW6 G non ha hr dense.le r (by omega) le_rfl)
  apply (not_le.mpr few)
  refine lower.trans ?_
  have upper (f : Fin (r+1) → Fin n) : wtW6 w f ≤ 1 :=
    prod_le_one₀ (fun i _ => (hw (f i)).1) (fun i _ => (hw (f i)).2)
  simpa only [sumW6,sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := tuples12 G (r+1)) (fun f _ => upper f)

theorem deficitW6 {n r : ℕ} {G : Graph n} {a eps : ℝ} (hn : 0 < n) (hr : 2 ≤ r)
    (ha : 0 < a) (few : ((tuples12 G (r+1)).card:ℝ) < a*((n:ℝ)/(16*r))^(r+1))
    (sm : eps ≤ 1/4) (radlb : (1-1/(r:ℝ)-eps)*n < rad G) :
    (1-1/(r:ℝ))*n^2 - (2*eps+a)*n^2 ≤ 2*(edges G:ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,p,l,_⟩ := boxSet (graphNN G)
  have pos : (0:ℝ) < n := by positivity
  have ra : (n:ℝ)/4 ≤ rad G := by
    have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
    have q : (1:ℝ)/4 ≤ 1-1/(r:ℝ)-eps := by
      linarith only [sm,one_div_le_one_div_of_le (by norm_num) rr]
    linarith only [radlb,mul_le_mul_of_nonneg_right q pos.le]
  have m := norm12E p l hn ra
  have pm : 0 < mass x := by linarith only [m,pos]
  have size (i) : 0 ≤ x i^2 ∧ x i^2 ≤ 1 :=
    ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (p.1 i).1 (p.1 i).2 2⟩
  have bi : energy (adjM G) (fun i => x i^2) ≤ (1-1/(r:ℝ)+a)*(mass x)^2 :=
    fewW6 hn hr ha few (fun i => x i^2) size (show (n:ℝ)/16 ≤ mass x by linarith only [m])
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pm)
  linarith only [compare12E p l,mul_le_mul_of_nonneg_left bi (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left radlb.le (show 0 ≤ 2*n*(mass x)^2 by positivity)]

theorem lowW6 {n r : ℕ} {G : Graph n} {a δ : ℝ} (hn : 0 < n) (hr : 2 ≤ r)
    (ha : 0 < a) (few : ((tuples12 G (r+1)).card:ℝ) < a*((n:ℝ)/(16*r))^(r+1))
    (dp : 0 < δ) (sm : δ ≤ 1/2) (large : 2 ≤ δ*n) (tiny : a ≤ δ^2/8)
    (lb : (1-1/(r:ℝ))*n^2 - (δ^2/8)*n^2 ≤ 2*(edges G:ℝ)) :
    ((low12S G r δ).card:ℝ) ≤ δ*n := by
  by_contra! bad
  have pos : 0 < δ*n := by positivity
  have many : ⌊δ*n⌋₊ < (low12S G r δ).card := (Nat.floor_lt pos.le).mpr bad
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq many.le
  have lo : δ*n ≤ 2*(T.card:ℝ) := by
    rw [count]
    linarith only [large,Nat.lt_floor_add_one (δ*n)]
  have hi : (T.card:ℝ) ≤ δ*n := by rw [count]; exact Nat.floor_le pos.le
  let D := 1-1/(r:ℝ)
  have du : D ≤ 1 := sub_le_self _ (by positivity)
  have deg : (∑ i ∈ T, (G.degree i:ℝ)) ≤ T.card*(D*n-δ*n) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun i m => ?_
    rw [←sub_mul]
    exact (mem_filter.mp (sub m)).2.le
  let S := univ \ T
  have sz : (S.card:ℝ) = n-(T.card:ℝ) := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by simpa using card_le_univ T)]
  have big : (n:ℝ)/16 ≤ S.card := by
    linarith only [sz,hi,mul_le_mul_of_nonneg_right sm (Nat.cast_nonneg (α:=ℝ) n),
      Nat.cast_nonneg (α:=ℝ) n]
  have eq : (∑ i : Fin n, if i ∈ S then (1:ℝ) else 0) = (S.card:ℝ) := by simp
  have ub := fewW6 hn hr ha few (fun i => if i ∈ S then 1 else 0)
    (fun i => by split <;> norm_num) (big.trans_eq eq.symm)
  rw [boolEnergy12E, eq] at ub
  have small : a*(S.card:ℝ)^2 ≤ (δ*n)^2/8 := by
    have h : (S.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans (by simp)
    have u := mul_le_mul tiny (pow_le_pow_left₀ (by positivity) h 2) (by positivity) (by positivity)
    linarith only [u]
  refine deleteLow12E (t:=(n:ℝ)) (A:=2*(edges G:ℝ)) du pos lo hi small ?_ ?_
  · unfold D; linarith only [lb]
  · refine (erase12E G T).trans (add_le_add (ub.trans ?_)
      (mul_le_mul_of_nonneg_left deg (by norm_num)))
    change (D+a)*(S.card:ℝ)^2 ≤ _
    rw [add_mul,sz]

open scoped symmDiff Classical
open Audit.A8428 Finset SimpleGraph

def placeB6 {n r : ℕ} (hr : 0 < r) (e : Equiv.Perm (Fin n)) (x : Fin n) : Fin r :=
  ⟨(e x).val % r, Nat.mod_lt _ hr⟩

-- Maximize the number of unchanged assignments. An overflowing part
-- must fill all the positions with its own residue.
theorem alignB6 {n r : ℕ} (hr : 0 < r) (f : Division n r) :
    ∃ e : Equiv.Perm (Fin n), ∀ x y, f x ≠ placeB6 hr e x →
      f x = placeB6 hr e y → f y = placeB6 hr e y := by
  let fit := fun e : Equiv.Perm (Fin n) => univ.filter (fun x => f x = placeB6 hr e x)
  obtain ⟨e,_,best⟩ := exists_max_image univ (fun e => (fit e).card) univ_nonempty
  refine ⟨e,?_⟩
  intro x y bad pos
  by_contra no
  let g := (Equiv.swap x y).trans e
  have sub : fit e ⊆ fit g := by
    intro z hz
    have eq := (mem_filter.mp hz).2
    have nx : z ≠ x := by rintro rfl; exact bad eq
    have ny : z ≠ y := by rintro rfl; exact no eq
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa only [placeB6,g,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne nx ny] using eq
  have gain : x ∈ fit g := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa only [placeB6,g,Equiv.trans_apply,Equiv.swap_apply_left] using pos
  have lt : (fit e).card < (fit g).card :=
    card_lt_card ⟨sub,fun s => bad (mem_filter.mp (s gain)).2⟩
  exact lt.not_ge (best g (mem_univ _))

theorem capacityB6 {n r : ℕ} (hr : 0 < r) (e : Equiv.Perm (Fin n)) (i : Fin r) :
    n / r ≤ (groupAt (placeB6 hr e) i).card := by
  let a : Fin (n/r) → Fin n := fun k => ⟨i.val + k.val*r,by
    calc
      _ < (k.val+1)*r := by rw [add_mul,one_mul,add_comm i.val]; exact Nat.add_lt_add_left i.isLt _
      _ ≤ n/r*r := Nat.mul_le_mul_right _ k.isLt
      _ ≤ n := Nat.div_mul_le_self _ _⟩
  let h := fun k => e.symm (a k)
  have inj : Function.Injective h := by
    intro j k eq
    have eq' : i.val+j.val*r = i.val+k.val*r := congrArg Fin.val (e.symm.injective eq)
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel eq'))
  rw [← Fintype.card_fin (n/r), ← card_univ]
  refine card_le_card_of_injOn h ?_ inj.injOn
  intro k _
  refine mem_filter.mpr ⟨mem_univ _,Fin.ext ?_⟩
  simp [placeB6,h,a,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]

theorem nearB6 {n r : ℕ} {δ : ℝ} (hr : 0 < r) (large : 1 ≤ δ*n)
    (f : Division n r) (sizes : ∀ i, ((groupAt f i).card:ℝ) ≤ (n:ℝ)/r+2*δ*n) :
    ∃ g : Division n r, turan r (skeleton g) ∧
      ((univ.filter fun x => f x ≠ g x).card:ℝ) ≤ 3*r*δ*n := by
  obtain ⟨e,stable⟩ := alignB6 hr f
  let g : Division n r := placeB6 hr e
  have iso : skeleton g ≃g turanGraph n r := by
    refine ⟨e,?_⟩
    intro x y
    change (turanGraph n r).Adj (e x) (e y) ↔ g x ≠ g y
    rw [turanGraph_adj]
    change (g x).val ≠ (g y).val ↔ g x ≠ g y
    exact not_congr Fin.ext_iff.symm
  refine ⟨g,⟨iso⟩,?_⟩
  let D := univ.filter fun x => f x ≠ g x
  let P := fun i => groupAt f i ∩ D
  have ratio : (n:ℝ)/r ≤ ((n/r:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have b : n ≤ (n/r+1)*r := by
      rw [add_mul,one_mul,mul_comm (n/r) r]
      have m := Nat.mod_lt n hr
      have u := Nat.mod_add_div n r
      omega
    exact_mod_cast b
  have counts (i : Fin r) : ((P i).card:ℝ) ≤ 3*δ*n := by
    by_cases non : (P i).Nonempty
    · obtain ⟨x,mx⟩ := non
      obtain ⟨w,d⟩ := mem_inter.mp mx
      have wx := (mem_filter.mp w).2
      have bad := (mem_filter.mp d).2
      have sub : groupAt g i ⊆ groupAt f i \ D := by
        intro y h
        have hy : g y = i := (mem_filter.mp h).2
        have eq : f y = g y := stable x y bad (wx.trans hy.symm)
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.trans hy⟩,
          fun hy' => (mem_filter.mp hy').2 eq⟩
      have bound : n/r + (P i).card ≤ (groupAt f i).card := by
        rw [← card_sdiff_add_card_inter (groupAt f i) D]
        exact Nat.add_le_add_right ((capacityB6 hr e i).trans (card_le_card sub)) _
      have cast : ((n/r:ℕ):ℝ)+((P i).card:ℝ) ≤ (groupAt f i).card := by exact_mod_cast bound
      linarith only [ratio,cast,sizes i,large]
    · rw [not_nonempty_iff_eq_empty.mp non,card_empty,Nat.cast_zero]
      linarith only [large]
  have sub : D ⊆ univ.biUnion P := by
    intro x hx
    exact mem_biUnion.mpr ⟨f x,mem_univ _,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hx⟩⟩
  calc
    (D.card:ℝ) ≤ ∑ i, ((P i).card:ℝ) := by
      exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _ : Fin r, 3*δ*n := sum_le_sum fun i _ => counts i
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem changedB6 {n r : ℕ} (G : Graph n) (f g : Division n r) :
    (G.edgeFinset \ (skeleton g).edgeFinset).card ≤
      edges G-crossing G f+(univ.filter fun x => f x ≠ g x).card*n := by
  let D := univ.filter fun x => f x ≠ g x
  let C := (D ×ˢ (univ : Finset (Fin n))).image fun p => s(p.1,p.2)
  have sub : G.edgeFinset \ (skeleton g).edgeFinset ⊆
      (G.edgeFinset \ (G ⊓ skeleton f).edgeFinset) ∪ C := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
    intro he
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    by_cases hx : f x ≠ g x
    · exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,mem_univ _⟩,rfl⟩)
    by_cases hy : f y ≠ g y
    · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,mem_univ _⟩,Sym2.eq_swap⟩)
    refine mem_union_left _ (mem_sdiff.mpr ⟨ha,?_⟩)
    intro old
    have ne : f x ≠ f y := (mem_edgeFinset.mp old).2
    apply hb
    exact mem_edgeFinset.mpr (show g x ≠ g y by rwa [← not_not.mp hx,← not_not.mp hy])
  have side : C.card ≤ D.card*n := by
    refine card_image_le.trans_eq ?_
    rw [card_product,card_univ,Fintype.card_fin]
  have incl : (G ⊓ skeleton f).edgeFinset ⊆ G.edgeFinset := edgeFinset_mono inf_le_left
  rw [crossing,edgeCount G,edgeCount (G ⊓ skeleton f),← card_sdiff_of_subset incl]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left side _))

theorem diffB6 {n : ℕ} (G T : Graph n) :
    (G.edgeFinset ∆ T.edgeFinset).card + edges G ≤
      2*(G.edgeFinset \ T.edgeFinset).card+edges T := by
  rw [Finset.symmDiff_def,edgeCount G,edgeCount T]
  have h := card_union_le (G.edgeFinset \ T.edgeFinset) (T.edgeFinset \ G.edgeFinset)
  have a := card_sdiff_add_card_inter G.edgeFinset T.edgeFinset
  have b := card_sdiff_add_card_inter T.edgeFinset G.edgeFinset
  rw [inter_comm] at b
  omega

theorem balanceB6 {n r : ℕ} {G : Graph n} {δ : ℝ}
    (hn : 0 < n) (hr : 2 ≤ r) (dp : 0 < δ) (large : 1 ≤ δ*n) (f : Division n r)
    (sizes : ∀ i, ((groupAt f i).card:ℝ) ≤ (n:ℝ)/r+2*δ*n)
    (cost : ((edges G-crossing G f:ℕ):ℝ) ≤ (2*(r:ℝ)+5)*δ*n^2)
    (lb : (1-1/(r:ℝ))*n^2 - δ*n^2 ≤ 2*(edges G:ℝ)) :
    ∃ T : Graph n, turan r T ∧ ((G.edgeFinset ∆ T.edgeFinset).card:ℝ) ≤
      (10*(r:ℝ)+11)*δ*n^2 := by
  obtain ⟨g,u,near⟩ := nearB6 (by omega : 0 < r) large f sizes
  let T := skeleton g
  refine ⟨T,u,?_⟩
  have top : 2*(edges T:ℝ) ≤ (1-1/(r:ℝ))*n^2 := by
    have same : edges T = edges (turanGraph n r) := by
      rw [edgeCount (turanGraph n r)]
      exact edgeTuran u
    rw [same]
    exact upper12E hr n
  have missing : ((G.edgeFinset \ T.edgeFinset).card:ℝ) ≤
      ((edges G-crossing G f:ℕ):ℝ)+((univ.filter fun x => f x ≠ g x).card:ℝ)*n := by
    exact_mod_cast changedB6 G f g
  have err : ((G.edgeFinset ∆ T.edgeFinset).card:ℝ) + (edges G:ℝ) ≤
      2*((G.edgeFinset \ T.edgeFinset).card:ℝ) + (edges T:ℝ) := by exact_mod_cast diffB6 G T
  linarith only [top,lb,cost,missing,err,
    mul_le_mul_of_nonneg_right near (Nat.cast_nonneg n), mul_nonneg dp.le (sq_nonneg (n:ℝ))]

theorem divideR6 {n r : ℕ} (G : Graph n) (hr : 2 ≤ r) (f : Fin r → Fin n)
    (t : f ∈ tuples12 G r) :
    ∃ g : Division n r, Function.Surjective g ∧
      (∀ x ∉ exception12 G f, x ∈ link12 G f (g x)) ∧
      ∀ i, groupAt g i ⊆ (univ.filter fun x ↦ ¬G.Adj x (f i)) ∪ common12 G f := by
  let g : Division n r := fun x ↦
    if h : (missing12 G f x).Nonempty then h.choose else ⟨0, by omega⟩
  have chosen (x) (h : (missing12 G f x).Nonempty) : g x ∈ missing12 G f x := by
    rw [show g x = h.choose by simp [g, h]]
    exact h.choose_spec
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i
    refine ⟨f i, ?_⟩
    have hi : i ∈ missing12 G f (f i) := mem_filter.mpr ⟨mem_univ _, G.irrefl⟩
    have h := (mem_filter.mp (chosen (f i) ⟨i, hi⟩)).2
    by_contra ne
    exact h ((mem_filter.mp t).2 _ _ (Ne.symm ne))
  · intro x hx
    have one : (missing12 G f x).card ≤ 1 := by simpa [exception12] using hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro j hj
    by_contra no
    have mem : j ∈ missing12 G f x := mem_filter.mpr ⟨mem_univ _, no⟩
    exact hj (card_le_one_iff.mp one mem (chosen x ⟨j,mem⟩))
  · intro i x hx
    have eq : g x = i := (mem_filter.mp hx).2
    by_cases m : (missing12 G f x).Nonempty
    · have u := (mem_filter.mp (chosen x m)).2
      rw [eq] at u
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
    by_contra no
    exact m ⟨j,mem_filter.mpr ⟨mem_univ _,no⟩⟩

theorem partitionR6 {n r : ℕ} (G : Graph n) (hr : 2 ≤ r) (hn : 0 < n)
    (δ : ℝ) (dp : 0 < δ) (f : Fin r → Fin n) (t : f ∈ tuples12 G r)
    (deg : ∀ i, (1-1/(r:ℝ)-δ)*n ≤ (G.degree (f i):ℝ)) (cost : cost12 G f ≤ δ*n^2) :
    ∃ g : Division n r, (∀ i, ((groupAt g i).card:ℝ) ≤ (n:ℝ)/r+2*δ*n) ∧
      ((edges G-crossing G g:ℕ):ℝ) ≤ (2*(r:ℝ)+5)*δ*n^2 := by
  obtain ⟨g, _, good, subset⟩ := divideR6 G hr f t
  have p : (0:ℝ) < n := by positivity
  have common : ((common12 G f).card:ℝ) ≤ δ*n := by
    apply le_of_mul_le_mul_left _ p
    have k : (n:ℝ)*(common12 G f).card ≤ δ*n^2 :=
      le_trans (le_add_of_nonneg_right (by positivity)) cost
    linarith only [k]
  refine ⟨g,?_,?_⟩
  · intro i
    have nb : (univ.filter fun x ↦ G.Adj x (f i)) = G.neighborFinset (f i) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_neighborFinset, G.adj_comm x (f i)]
    have k := card_filter_add_card_filter_not (s := univ) (fun x ↦ G.Adj x (f i))
    rw [nb, card_neighborFinset_eq_degree, card_univ, Fintype.card_fin] at k
    have z : (G.degree (f i):ℝ) + ((univ.filter fun x ↦ ¬G.Adj x (f i)).card:ℝ) = n := by
      exact_mod_cast k
    have ub : ((groupAt g i).card:ℝ) ≤ ((univ.filter fun x ↦ ¬G.Adj x (f i)).card:ℝ)
        + (common12 G f).card := by
      exact_mod_cast (card_le_card (subset i)).trans (card_union_le _ _)
    rw [div_eq_mul_one_div]
    linarith only [ub,common,z,deg i]
  have bd : ((edges G-crossing G g:ℕ):ℝ) ≤
      2 * ((exception12 G f).card:ℝ) * n + ∑ i, ((pair12 G (link12 G f i)).card:ℝ) := by
    exact_mod_cast internal12 G f g good
  have exc := mul_le_mul_of_nonneg_right (countException12 G hr hn δ f deg cost)
    (Nat.cast_nonneg n)
  have c : (∑ i, ((pair12 G (link12 G f i)).card:ℝ)) ≤ δ*n^2 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ) * (common12 G f).card)).trans cost
  linarith only [bd, exc, c, mul_nonneg dp.le (sq_nonneg (n:ℝ))]

-- Numerical parameters for the two cases.
theorem powerR6 {r : ℕ} (hr : 2 ≤ r) :
    8*((r:ℝ)+1)*(16*(r:ℝ))^(r+1) ≤ (r:ℝ)^((r+21)*4) := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have one : 1 ≤ (r:ℝ) := by linarith
  have small : 8*((r:ℝ)+1) ≤ (r:ℝ)^5 := by
    have v : (2:ℝ)^4 ≤ (r:ℝ)^4 := pow_le_pow_left₀ (by norm_num) h _
    rw [pow_succ]
    nlinarith only [h,mul_le_mul_of_nonneg_right v (show 0 ≤ (r:ℝ) by positivity)]
  have step : 16*(r:ℝ) ≤ (r:ℝ)^5 := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (by simpa only [show (2:ℝ)^4 = 16 by norm_num] using pow_le_pow_left₀ (by norm_num) h 4) (by positivity)
  by_cases big : 16 ≤ r
  · have u : 16*(r:ℝ) ≤ (r:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast big) (by positivity)
    apply (mul_le_mul small (pow_le_pow_left₀ (by positivity) u (r+1)) (by positivity) (by positivity)).trans
    rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ one (by omega)
  apply (mul_le_mul small (pow_le_pow_left₀ (by positivity) step (r+1)) (by positivity) (by positivity)).trans
  rw [←pow_mul,←pow_add]
  exact pow_le_pow_right₀ one (by omega)

theorem scaleR6 {r : ℕ} (hr : 2 ≤ r) {u c : ℝ} (up : 0 < u) (cp : 0 < c)
    (uc : u^(8*(r+1)) = c) (us : u < ((r:ℝ)^(r+21))⁻¹) :
    ∃ D : ℕ, 4 ≤ D ∧ (D:ℝ)^(r+1)*c ≤ 1 ∧ 2*(D:ℝ)*Real.sqrt c ≤ 1 ∧
      4*((r:ℝ)+1)*(16*(r:ℝ))^(r+1) ≤ (D:ℝ)*u^4 := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  let a := u^4
  have ap : 0 < a := by unfold a; positivity
  have B : 8*((r:ℝ)+1)*(16*(r:ℝ))^(r+1)*a ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right (powerR6 hr) ap.le).trans
    rw [pow_mul,show a=u^4 from rfl,←mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [mul_comm]
    rw [←one_div] at us
    exact (le_div_iff₀ (by positivity)).mp us.le
  have sm : 8*a ≤ 1 := by
    have v : 1 ≤ (16*(r:ℝ))^(r+1) := one_le_pow₀ (by linarith)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ap.le) B
    exact (show 8 ≤ 8*((r:ℝ)+1) by linarith).trans (le_mul_of_one_le_right (by positivity) v)
  let D := ⌊1/a^2⌋₊
  have dp : 0 < 1/a^2 := by positivity
  have dh : (D:ℝ)*a^2 ≤ 1 := (le_div_iff₀ (by positivity)).mp (Nat.floor_le dp.le)
  have dl : 1 < ((D:ℝ)+1)*a^2 := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have tiny : a^2 ≤ 1/8 := by nlinarith
  have four : 4 ≤ (D:ℝ) := by
    by_contra! bad
    nlinarith only [dl,tiny,mul_lt_mul_of_pos_right bad (sq_pos_of_pos ap)]
  have dcp : (D:ℝ)^(r+1)*c ≤ 1 := by
    have t := pow_le_one₀ (n:=r+1) (by positivity) dh
    rw [mul_pow,show a=u^4 from rfl, ←pow_mul,←pow_mul,show 4*(2*(r+1))=8*(r+1) by ring,uc] at t
    exact t
  refine ⟨D,by exact_mod_cast four,dcp,?_,?_⟩
  · have p : 4*(D:ℝ)^2 ≤ (D:ℝ)^(r+1) := by
      apply (mul_le_mul_of_nonneg_right four (sq_nonneg _)).trans
      rw [←pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have q : (2*(D:ℝ)*Real.sqrt c)^2 ≤ 1 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt cp.le]
      norm_num
      exact (mul_le_mul_of_nonneg_right p cp.le).trans dcp
    nlinarith
  apply le_of_mul_le_mul_right _ ap
  change 4*((r:ℝ)+1)*(16*(r:ℝ))^(r+1)*a ≤ (D:ℝ)*a*a
  linarith only [B,dl,tiny]

theorem productR6 {r : ℕ} {e u : ℝ} (rr : (2:ℝ) ≤ r)
    (ep : 0 < e) (up : 0 < u)
    (es : e < ((2:ℝ)^9)⁻¹*((r:ℝ)^6)⁻¹)
    (us : u < ((r:ℝ)^(r+21))⁻¹) : (e+u)*(r:ℝ)^2 ≤ 1/256 := by
  have rp : 0 < (r:ℝ) := by linarith
  have pw : (512:ℝ)*r^2 ≤ (r:ℝ)^(r+21) := by
    have v : (512:ℝ) ≤ (r:ℝ)^9 := by
      convert pow_le_pow_left₀ (by norm_num) rr 9 using 1
      norm_num
    apply (mul_le_mul_of_nonneg_right v (sq_nonneg _)).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have su : u * (512*(r:ℝ)^2) ≤ 1 := by
    rw [←one_div] at us
    exact (mul_le_mul_of_nonneg_left pw up.le).trans ((le_div_iff₀ (by positivity)).mp us.le)
  have se : e * (512*(r:ℝ)^2) ≤ 1 := by
    have v : (r:ℝ)^2 ≤ (r:ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
    rw [←mul_inv,←one_div] at es
    have b := (le_div_iff₀ (by positivity)).mp es.le
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 512)) ep.le).trans (by norm_num at b;exact b)
  linarith only [su,se]

theorem rootUR6 {r : ℕ} {c u : ℝ} (rp : 0 < (r:ℝ))
    {m : ℕ} (hm : m=8*(r+21)*(r+1)) (c0 : c < ((r:ℝ)^m)⁻¹) (uq : u^(8*(r+1)) = c) :
    u < ((r:ℝ)^(r+21))⁻¹ := by
    by_contra! h
    have b := pow_le_pow_left₀ (by positivity) h (8*(r+1))
    rw [uq,inv_pow,←pow_mul,show (r+21)*(8*(r+1))=m by rw [hm]; ring] at b
    exact c0.not_ge b

theorem rootER6 {r : ℕ} {eps e : ℝ} (rp : 0 < (r:ℝ))
    (e0 : eps < ((2:ℝ)^36)⁻¹*((r:ℝ)^24)⁻¹) (eq : e^4 = eps) :
    e < ((2:ℝ)^9)⁻¹*((r:ℝ)^6)⁻¹ := by
    by_contra! h
    have b := pow_le_pow_left₀ (by positivity) h 4
    rw [eq,mul_pow,inv_pow,inv_pow,←pow_mul,←pow_mul] at b
    rw [show 9*4=36 by decide,show 6*4=24 by decide] at b
    exact e0.not_ge b

theorem rootsR6 {r : ℕ} {c eps : ℝ} (hr : 2 ≤ r) (ec : 0 < eps) (cp : 0 < c)
    (e0 : eps < ((2:ℝ)^36)⁻¹*((r:ℝ)^24)⁻¹)
    {m : ℕ} (hm : m=8*(r+21)*(r+1)) (c0 : c < ((r:ℝ)^m)⁻¹) :
    ∃ e u : ℝ, 0 < e ∧ 0 < u ∧ e^4=eps ∧ u^(8*(r+1))=c ∧
      u < ((r:ℝ)^(r+21))⁻¹ ∧
      (e+u)*(r:ℝ)^2 ≤ 1/256 ∧
      e+u = eps^((1:ℝ)/4)+c^((1:ℝ)/(8*r+8)) := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  let e := eps^((1:ℝ)/4)
  let u := c^((1:ℝ)/(8*r+8))
  have ep : 0 < e := by unfold e; positivity
  have up : 0 < u := by unfold u; positivity
  have eq : e^4 = eps := by
    simpa [e,one_div] using Real.rpow_inv_natCast_pow ec.le (n:=4) (by decide)
  have uq : u^(8*(r+1)) = c := by
    have v : 8*(r:ℝ)+8 = ((8*(r+1):ℕ):ℝ) := by push_cast;ring
    unfold u
    rw [one_div, v]
    exact Real.rpow_inv_natCast_pow cp.le (by omega)
  have us := rootUR6 (u:=u) (c:=c) (r:=r) rp hm c0 uq
  have es := rootER6 rp e0 eq
  refine ⟨e,u,ep,up,eq,uq,us,?_,rfl⟩
  exact productR6 rr ep up es us

theorem smallR6 {r n : ℕ} {e u c : ℝ} (hr : 2 ≤ r) (hn : 1 < n)
    (ep : 0 < e) (up : 0 < u) (uc : u^(8*(r+1))=c)
    (small : (e+u)*(r:ℝ)^2 ≤ 1/256) (high : 1 < c*Real.log n) :
    let δ := 4*(e+u)^2
    e^4 ≤ 1/4 ∧ 2*e^4+u^4 ≤ δ^2/8 ∧ u^4 ≤ δ ∧
    2 ≤ δ*n ∧ δ ≤ 1/2 ∧ ((r:ℝ)+1)*δ ≤ 1/(2*r) ∧
    (10*(r:ℝ)+11)*δ < e+u := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : 0 < (r:ℝ) := by linarith
  let z := e+u
  have zp : 0 < z := by unfold z; positivity
  have ez : e ≤ z := le_add_of_nonneg_right up.le
  have uz : u ≤ z := le_add_of_nonneg_left ep.le
  have rs : z*r ≤ 1/256 := by
    exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith : (r:ℝ) ≤ (r:ℝ)^2) zp.le) small
  have zs : z ≤ 1/256 := le_trans (le_mul_of_one_le_right zp.le (by linarith : (1:ℝ) ≤ r)) rs
  have zsq : z^2 ≤ z := by nlinarith
  have e2 : e^2 ≤ z^2 := pow_le_pow_left₀ ep.le ez _
  have u2 : u^2 ≤ z^2 := pow_le_pow_left₀ up.le uz _
  have u4 : u^4 ≤ z^2 := (pow_le_pow_of_le_one up.le (by linarith) (by decide : 2 ≤ 4)).trans u2
  have e4 : e^4 ≤ z^2 := (pow_le_pow_of_le_one ep.le (by linarith) (by decide : 2 ≤ 4)).trans e2
  have cn : 1 < c*n := by
    have cp : 0 < c := uc ▸ pow_pos up _
    exact high.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) cp.le)
  have cz : c ≤ z^2 := by
    rw [←uc]
    exact (pow_le_pow_of_le_one up.le (by linarith) (by omega : 4 ≤ 8*(r+1))).trans u4
  refine ⟨by linarith,?_,by linarith only [u4,sq_nonneg z],?_,by linarith,?_,?_⟩
  · have s : e^2+u^2 ≤ z^2 := by unfold z; nlinarith
    change _ ≤ (4*z^2)^2/8
    linarith only [pow_le_pow_left₀ (by positivity) s 2,sq_nonneg (e*u),sq_nonneg (u^2)]
  · change 2 ≤ 4*z^2*n
    linarith only [cn,mul_le_mul_of_nonneg_right cz (Nat.cast_nonneg n)]
  · rw [le_div_iff₀ (by positivity)]
    change ((r:ℝ)+1)*(4*z^2)*(2*r) ≤ 1
    linarith only [mul_le_mul_of_nonneg_right small zp.le,mul_le_mul_of_nonneg_right rs zp.le,zs]
  · change (10*(r:ℝ)+11)*(4*z^2) < z
    have s : (10*(r:ℝ)+11)*4*z < 1 := by linarith only [zs,rs]
    linarith only [mul_lt_mul_of_pos_right s zp]

theorem fewR6 {r n : ℕ} {a δ : ℝ} (hr : 2 ≤ r) (ha : 0 < a) (le : a ≤ δ) :
    a*((n:ℝ)/(16*r))^(r+1) ≤ (δ*(1/(2*(r:ℝ)))^r/(r+1)) * (n:ℝ)^(r+1) := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  rw [div_pow,←mul_div_assoc,mul_div_right_comm,div_pow,one_pow,mul_one_div,div_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply div_le_div₀ (ha.trans_le le).le le (by positivity)
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (by linarith)
    (by positivity) (by positivity)

theorem manyR6 {r n D : ℕ} {a x : ℝ} (hr : 2 ≤ r) (hd : 4 ≤ D)
    (k : 4*((r:ℝ)+1)*(16*(r:ℝ))^(r+1) ≤ (D:ℝ)*a)
    (big : a*((n:ℝ)/(16*r))^(r+1) ≤ x) :
    4*((r:ℝ)+1)*(n:ℝ)^(r+1)/(D:ℝ) ≤ x := by
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  apply le_trans _ big
  rw [div_pow,←mul_div_assoc, div_le_div_iff₀ dp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right k (pow_nonneg (Nat.cast_nonneg n) (r+1))]

open scoped symmDiff

theorem outcomeR6 (n r : ℕ) (hn : 1 < n) (hr : 2 ≤ r) (c eps : ℝ)
    (lo : 1/Real.log n < c) (m : ℕ) (hm : m=8*(r+21)*(r+1))
    (hi : c < ((r:ℝ)^m)⁻¹) (ep : 0 < eps) (es : eps < ((2:ℝ)^36)⁻¹*((r:ℝ)^24)⁻¹)
    (G : Graph n) (radlb : (1-1/(r:ℝ)-eps)*n < rad G) :
    largePiece G r ⌊c*Real.log n⌋₊ ⌈(n:ℝ)^(1-Real.sqrt c)⌉₊ ∨
    ∃ T : Graph n, turan r T ∧ ((G.edgeFinset ∆ T.edgeFinset).card:ℝ) <
      (eps^((1:ℝ)/4)+c^((1:ℝ)/(8*r+8)))*n^2 := by
  have np : 0 < n := by omega
  have lp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have cp : 0 < c := lt_trans (by positivity) lo
  have high : 1 < c * Real.log n := (div_lt_iff₀ lp).mp lo
  obtain ⟨e,u,pe,pu,eqe,uc,us,sm,eq⟩ := rootsR6 hr ep cp es hm hi
  let δ := 4*(e+u)^2
  have dp : 0 < δ := by unfold δ; positivity
  have ap : 0 < u^4 := by positivity
  obtain ⟨εs,err,ad,two,half,ok,strict⟩ := smallR6 hr hn pe pu uc sm high
  by_cases few : ((tuples12 G (r+1)).card:ℝ) < u^4*((n:ℝ)/(16*r))^(r+1)
  · right
    rw [eqe] at εs err
    have edge := deficitW6 np hr ap few εs radlb
    have lowb : (1-1/(r:ℝ))*n^2 - (δ^2/8)*n^2 ≤ 2*(edges G:ℝ) :=
      le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right err (sq_nonneg (n:ℝ))) _) edge
    have low := lowW6 np hr ap few dp half two (by linarith only [err,ep]) lowb
    obtain ⟨f,mem,cost⟩ := pick12S hr dp ok low np (few.le.trans (fewR6 hr ap ad))
    obtain ⟨t,deg⟩ := mem_filter.mp mem
    obtain ⟨g,sizes,internal⟩ := partitionR6 G hr np δ dp f t deg cost
    have de : δ^2/8 ≤ δ := by nlinarith only [dp,half]
    have lb := le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right de (sq_nonneg (n:ℝ))) _) lowb
    obtain ⟨T,tu,dist⟩ := balanceB6 np hr dp (le_trans (by norm_num) two) g sizes internal lb
    refine ⟨T,tu,dist.trans_lt ?_⟩
    rw [←eq]
    exact mul_lt_mul_of_pos_right strict (by positivity)
  left
  obtain ⟨D,hd,dc,ds,k⟩ := scaleR6 hr pu cp uc us
  exact largeS6 hn hr hd high dc ds (manyR6 hr hd k (le_of_not_gt few))

-- [REPAIR] DOMAIN_CLARIFICATION L130: n is the graph order. We require n > 1 because 1 / ln n must be defined, and n is a natural number.
-- [REPAIR] PROOF_COMPLETION L129-133: we prove the cited spectral stability result
-- directly by a weighted clique recurrence and a selection of common neighbors.
theorem prove_claim_6 : Audit.A8428.claim_6 :=
  fun n r hn hr c eps lo => outcomeR6 n r hn hr c eps lo (8*(r+21)*(r+1)) rfl

end Sub.S10887
