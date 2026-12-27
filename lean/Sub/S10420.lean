import Mathlib
import Audit.A8428

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10420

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

theorem divide12 {n r : ℕ} (G : Graph n) (hr : 2 ≤ r) (f : Fin r → Fin n)
    (t : f ∈ tuples12 G r) :
    ∃ g : Division n r, Function.Surjective g ∧
      ∀ x ∉ exception12 G f, x ∈ link12 G f (g x) := by
  let g : Division n r := fun x ↦
    if h : (missing12 G f x).Nonempty then h.choose else ⟨0, by omega⟩
  have chosen (x) (h : (missing12 G f x).Nonempty) : g x ∈ missing12 G f x := by
    rw [show g x = h.choose by simp [g, h]]
    exact h.choose_spec
  refine ⟨g, ?_, ?_⟩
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

theorem partition12S {n r : ℕ} (G : Graph n) (hr : 2 ≤ r) (hn : 0 < n)
    (δ : ℝ) (dp : 0 < δ) (f : Fin r → Fin n) (t : f ∈ tuples12 G r)
    (deg : ∀ i, (1-1/(r:ℝ)-δ)*n ≤ (G.degree (f i):ℝ)) (cost : cost12 G f ≤ δ*n^2) :
    ∃ g : Division n r, Function.Surjective g ∧
      ((edges G-crossing G g:ℕ):ℝ) ≤ (2*(r:ℝ)+5)*δ*n^2 := by
  obtain ⟨g, surj, good⟩ := divide12 G hr f t
  refine ⟨g, surj, ?_⟩
  have bd : ((edges G-crossing G g:ℕ):ℝ) ≤
      2 * ((exception12 G f).card:ℝ) * n + ∑ i, ((pair12 G (link12 G f i)).card:ℝ) := by
    exact_mod_cast internal12 G f g good
  have exc := mul_le_mul_of_nonneg_right (countException12 G hr hn δ f deg cost)
    (Nat.cast_nonneg n)
  have c : (∑ i, ((pair12 G (link12 G f i)).card:ℝ)) ≤ δ*n^2 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ) * (common12 G f).card)).trans cost
  linarith only [bd, exc, c, mul_nonneg dp.le (sq_nonneg (n:ℝ))]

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

theorem uniform12E (hr : 2 ≤ r) (reg : regime F r C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (G : Graph n), F.Free G →
      2*(edges G:ℝ) ≤ (1-1/(r:ℝ))*n^2 + B := by
  obtain ⟨N,lim⟩ := eventually_atTop.mp reg
  refine ⟨2*(C:ℝ)+(N:ℝ)^2,by positivity,?_⟩
  intro n G free
  by_cases t : N ≤ n
  · obtain ⟨a,ac,b⟩ := lim n t
    obtain ⟨H,m⟩ := b.1
    obtain ⟨T,z,_,e⟩ := b.2 H m
    rw [edgeTuran z] at e
    have k : (edges G:ℝ) ≤ (edges (turanGraph n r):ℝ) + C := by
      have le := m.2 G free
      rw [e] at le
      rw [edgeCount (turanGraph n r)]
      change (edges G:ℝ) ≤ (turanNumber n r:ℝ) + C
      exact_mod_cast le.trans (Nat.add_le_add_left ac _)
    linarith only [k,upper12E hr n,sq_nonneg (N:ℝ)]
  have small : 2*(edges G:ℝ) ≤ (n:ℝ)^2 := by
    rw [←totalAdj12E]
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1:ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by unfold adjM; split <;> norm_num
      _ = _ := by simp [sq]
  have d : 0 ≤ 1-1/(r:ℝ) := by
    have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith [one_div_le_one_div_of_le (by norm_num) rr]
  have v : (n:ℝ)^2 ≤ (N:ℝ)^2 := by
    gcongr
    exact le_of_not_ge t
  linarith only [v,small,mul_nonneg d (sq_nonneg (n:ℝ)),Nat.cast_nonneg (α:=ℝ) C]

theorem induced12E (free : F.Free G) (S : Finset (Fin n)) :
    ∃ H : Graph S.card, F.Free H ∧ (∑ i ∈ S, ∑ j ∈ S, adjM G i j) = 2*edges H := by
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let f (i) := (e i).val
  let H := G.comap f
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  have hf : F.Free H := by
    rintro ⟨c⟩
    exact free ⟨⟨⟨f ∘ c,fun {_ _} h => c.toHom.map_rel h⟩,inj.comp c.injective'⟩⟩
  refine ⟨H,hf,?_⟩
  have conv (g : Fin n → ℝ) : (∑ i ∈ S, g i) = ∑ i, g (f i) := by
    rw [sum_subtype S (p:=fun i => i ∈ S) (fun _ => Iff.rfl)]
    exact (Equiv.sum_comp e (fun i => g i.val)).symm
  rw [←totalAdj12E,conv]
  refine sum_congr rfl fun i _ => ?_
  rw [conv]
  exact sum_congr rfl fun j _ => by simp only [H,adjM,comap_adj]

theorem restricted12E (G : Graph n) (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, adjM G i j) = ((G.neighborFinset i ∩ S).card : ℝ) := by
  have e : S.filter (G.Adj i) = G.neighborFinset i ∩ S := by
    ext; simp [and_comm]
  simp [adjM,e]

theorem total12E (hr : 2 ≤ r) (reg : regime F r C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (G : Graph n), F.Free G → ∀ S : Finset (Fin n),
    (∑ i ∈ S, ((G.neighborFinset i ∩ S).card : ℝ)) ≤ (1-1/(r:ℝ))*(S.card:ℝ)^2 + B := by
  obtain ⟨B,nn,ub⟩ := uniform12E hr reg
  refine ⟨B,nn,?_⟩
  intro n G free S
  obtain ⟨H,hf,e⟩ := induced12E free S
  simp_rw [←restricted12E]
  rw [e]
  exact ub _ H hf


noncomputable def mask12E (G : Graph n) (d : ℝ) : Mat (Fin n) :=
  fun i j => adjM G i j - d + if i=j then d else 0

theorem maskValue12E (G : Graph n) (d : ℝ) (x : Vec (Fin n)) :
    energy (mask12E G d) x = energy (adjM G) x - d*(∑ i, x i)^2 + d*mass x := by
  have row (i) : act (mask12E G d) x i =
      act (adjM G) x i - d*(∑ j, x j) + d*x i := by
    simp [act,mask12E,add_mul,sub_mul,ite_mul,sum_add_distrib,sum_sub_distrib,mul_sum]
  unfold energy
  simp_rw [row,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [←sum_mul]
  have eq : (∑ i, x i*(d*x i)) = d*mass x := by
    unfold mass
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq]
  ring

theorem boolEnergy12E (G : Graph n) (S : Finset (Fin n)) :
    energy (adjM G) (fun i => if i ∈ S then 1 else 0) =
      ∑ i ∈ S, ((G.neighborFinset i ∩ S).card : ℝ) := by
  simp only [energy,act,ite_mul,mul_ite,mul_one,one_mul,zero_mul,mul_zero,
    sum_ite_mem,univ_inter,restricted12E]

theorem ends12E (G : Graph n) (d : ℝ) (x : Vec (Fin n)) (i : Fin n) :
    energy (mask12E G d) x =
      (1-x i)*energy (mask12E G d) (fun j => if j=i then 0 else x j) +
      x i*energy (mask12E G d) (fun j => if j=i then 1 else x j) := by
  simp only [energy,act,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases hu : u=i
  · subst u
    by_cases hv : v=i
    · subst v
      simp [mask12E,adjM]
    simp only [ite_true,ite_eq_right hv]
    ring
  by_cases hv : v=i
  · subst v
    simp only [ite_true,ite_eq_right hu]
    ring
  simp only [ite_eq_right hu,ite_eq_right hv]
  ring


theorem interpolate12E (G : Graph n) (d L : ℝ)
    (corners : ∀ S : Finset (Fin n),
      energy (mask12E G d) (fun i => if i ∈ S then 1 else 0) ≤ L)
    (x : Vec (Fin n)) (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    energy (mask12E G d) x ≤ L := by
  suffices step : ∀ T : Finset (Fin n), ∀ v : Vec (Fin n),
      (∀ j, 0 ≤ v j ∧ v j ≤ 1) → (∀ j ∉ T, v j = 0 ∨ v j = 1) →
      energy (mask12E G d) v ≤ L from step univ x bounds (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro v _ ok
    let S := univ.filter fun i => v i = 1
    have eq : v = (fun i => if i ∈ S then 1 else 0) := by
      funext i
      rcases ok i (notMem_empty i) with e|e <;> simp [S,e]
    rw [eq]
    exact corners S
  | @insert i T _ ih =>
    intro v len ok
    have inst (a : ℝ) (e : a=0 ∨ a=1) :
        energy (mask12E G d) (fun j => if j=i then a else v j) ≤ L := by
      apply ih
      · intro j
        by_cases hj : j=i
        · subst j; rcases e with rfl|rfl <;> norm_num
        rw [ite_eq_right hj]
        exact len j
      intro j nj
      by_cases hj : j=i
      · simpa [hj] using e
      rw [ite_eq_right hj]
      exact ok j (by simp [hj,nj])
    rw [ends12E G d v i]
    linarith only [mul_le_mul_of_nonneg_left (inst 0 (.inl rfl)) (sub_nonneg.mpr (len i).2),
      mul_le_mul_of_nonneg_left (inst 1 (.inr rfl)) (len i).1]

theorem weighted12E (G : Graph n) (hd : 0 ≤ d) (ud : d ≤ 1)
    {B : ℝ} (bound : ∀ S : Finset (Fin n),
      (∑ i ∈ S, ((G.neighborFinset i ∩ S).card : ℝ)) ≤ d*(S.card:ℝ)^2 + B)
    (x : Vec (Fin n)) (bounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    energy (adjM G) x ≤ d*(∑ i, x i)^2 + B + n := by
  have corners (S : Finset (Fin n)) :
      energy (mask12E G d) (fun i => if i ∈ S then 1 else 0) ≤ B + n := by
    rw [maskValue12E,boolEnergy12E]
    have card : (S.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ S).trans (by simp)
    simp [mass,ite_pow]
    linarith only [bound S,card,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) S.card) ud]
  have k := interpolate12E G d _ corners x bounds
  rw [maskValue12E] at k
  have nn : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [k,mul_nonneg hd nn]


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

theorem deficit12E (np : 0 < n) (dhalf : (1:ℝ)/2 ≤ d) (du : d ≤ 1)
    (rl : d*n - 1 ≤ rad G) (large : (4:ℝ) ≤ n)
    {B : ℝ} (nn : 0 ≤ B) (bound : ∀ S : Finset (Fin n),
      (∑ i ∈ S, ((G.neighborFinset i ∩ S).card : ℝ)) ≤ d*(S.card:ℝ)^2 + B) :
    d*n^2 - 258*n - 256*B ≤ 2*(edges G:ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  obtain ⟨x,p,l,_⟩ := boxSet (graphNN G)
  have pos : (0:ℝ) < n := by positivity
  have ra : (n:ℝ)/4 ≤ rad G := by
    linarith only [rl,large,mul_le_mul_of_nonneg_right dhalf pos.le]
  have m := norm12E p l np ra
  have pm : 0 < mass x := by linarith
  have size (i) : 0 ≤ x i^2 ∧ x i^2 ≤ 1 :=
    ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (p.1 i).1 (p.1 i).2 2⟩
  have bi : energy (adjM G) (fun i => x i^2) ≤ d*(mass x)^2 + B + n :=
    weighted12E G (by linarith : 0 ≤ d) du bound _ size
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pm)
  linarith only [compare12E p l,mul_le_mul_of_nonneg_left bi (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_left rl (show 0 ≤ 2*n*(mass x)^2 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le m 2)
      (show 0 ≤ B+n by positivity)]


theorem edgeDeficit12E (eps : ℝ) (ep : 0 < eps) :
    extremalCase fun n r _ G => (1-1/(r:ℝ))*n^2 - eps*n^2 ≤ 2*(edges G:ℝ) := by
  intro r h hr F C reg _
  obtain ⟨B,nn,ub⟩ := total12E hr reg
  obtain ⟨N,high⟩ := exists_nat_gt ((258+256*B)/eps)
  filter_upwards [eventually_ge_atTop (r+4),eventually_ge_atTop N] with n large big
  intro a _ b G m
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have nr : (r:ℝ)+4 ≤ n := by exact_mod_cast large
  have pn : 0 < n := by omega
  have pr : (0:ℝ) < r := by linarith
  have rl : (1-1/(r:ℝ))*n - 1 ≤ rad G := by
    apply le_trans _ (lowerBound hr pn b m)
    have v : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith only [v,show 0 ≤ 2*(a:ℝ)/n by positivity]
  have dhalf : (1:ℝ)/2 ≤ 1-1/(r:ℝ) :=
    by linarith only [one_div_le_one_div_of_le (by norm_num) rr]
  have du : 1-1/(r:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  apply le_trans _ (deficit12E pn dhalf du rl (by linarith) nn (ub n G m.1))
  have v : 258+256*B < (n:ℝ)*eps :=
    (div_lt_iff₀ ep).mp (high.trans_le (by exact_mod_cast big))
  linarith only [mul_lt_mul_of_pos_right v (by positivity : (0:ℝ) < n),
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith) nn]

theorem nearEdges12 (eps : ℝ) (ep : 0 < eps) :
    extremalCase fun n r _ G => (edges (turanGraph n r):ℝ) - eps*n^2 ≤ edges G := by
  intro r h hr F C reg c
  filter_upwards [edgeDeficit12E eps ep r h hr F C reg c] with n lower
  intro a ac b G m
  linarith only [lower a ac b G m,upper12E hr n,mul_nonneg ep.le (sq_nonneg (n:ℝ))]


theorem byGroups12E (f : Division n r) (v : Vec (Fin n)) :
    ∑ i, ∑ j ∈ groupAt f i, v j = ∑ j, v j := by
  simp only [groupAt,sum_filter]
  rw [sum_comm]
  simp

theorem parts12E (f : Division n r) :
    (2:ℝ)*edges (skeleton f) = (n:ℝ)^2 - ∑ i, ((groupAt f i).card:ℝ)^2 := by
  let m (i) := ((groupAt f i).card:ℝ)
  have row (u) : ∑ v, adjM (skeleton f) u v = (n:ℝ)-m (f u) := by
    have e (v) : adjM (skeleton f) u v = 1 - if f v=f u then (1:ℝ) else 0 := by
      by_cases h : f v=f u
      · simp [adjM,skeleton,h]
      simp [adjM,skeleton,h,Ne.symm h]
    simp_rw [e]
    rw [sum_sub_distrib,←sum_filter]
    simp [m,groupAt]
  rw [←totalAdj12E]
  simp_rw [row]
  rw [sum_sub_distrib,←byGroups12E f (fun j => m (f j))]
  congr 1
  · simp [sq]
  refine sum_congr rfl fun i _ => ?_
  have e : (∑ j ∈ groupAt f i, m (f j)) = ∑ _ ∈ groupAt f i, m i :=
    sum_congr rfl fun j mj => by rw [(mem_filter.mp mj).2]
  rw [e,sum_const,nsmul_eq_mul]
  exact (sq _).symm

theorem variance12E (f : Division n r) (hr : 2 ≤ r) :
    (∑ i, (((groupAt f i).card:ℝ) - n/(r:ℝ))^2) =
      (1-1/(r:ℝ))*n^2 - 2*(edges (skeleton f):ℝ) := by
  have total : ∑ i, ((groupAt f i).card:ℝ) = n := by
    simpa using byGroups12E f (fun _ => 1)
  simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib]
  rw [←sum_mul,←mul_sum,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    parts12E]
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  field_simp
  ring

theorem sizesMono12E {H : Graph n} (s : H ≤ G) : edges H ≤ edges G :=
  card_le_card (edgeFinset_mono s)

theorem best12E (G : Graph n) (hr : 2 ≤ r) (eps : ℝ) (ep : 0 < eps)
    (lb : (1-1/(r:ℝ))*n^2 - eps*n^2 ≤ 2*(edges G:ℝ))
    (f : Division n r) (sur : Function.Surjective f)
    (few : ((edges G-crossing G f:ℕ):ℝ) ≤ eps*n^2) :
    ∃ g : Division n r, nearEq G g eps := by
  let T := univ.filter (fun g : Division n r => Function.Surjective g)
  have ne : T.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,sur⟩⟩
  obtain ⟨g,mg,best⟩ := exists_max_image T (crossing G) ne
  have good : bestCut G g := ⟨(mem_filter.mp mg).2,fun h sh =>
    best h (mem_filter.mpr ⟨mem_univ _,sh⟩)⟩
  have low : ((edges G-crossing G g:ℕ):ℝ) ≤ eps*n^2 := by
    apply le_trans _ few
    exact_mod_cast Nat.sub_le_sub_left (good.2 f sur) _
  refine ⟨g,good,low,?_⟩
  have sub : crossing G g ≤ edges G :=
    sizesMono12E inf_le_left
  have part : (crossing G g:ℝ) ≤ edges (skeleton g) := by
    exact_mod_cast (show crossing G g ≤ edges (skeleton g) from
      sizesMono12E inf_le_right)
  rw [Nat.cast_sub sub] at low
  intro i
  have term := single_le_sum (s:=univ) (f:=fun j => (((groupAt g j).card:ℝ)-n/(r:ℝ))^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [variance12E g hr] at term
  obtain ⟨u,_⟩ := sur i
  have np : 0 < n := Nat.zero_lt_of_lt u.isLt
  have gap : (((groupAt g i).card:ℝ)-n/(r:ℝ))^2 < (3*Real.sqrt eps*n)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ep.le]
    linarith only [term,part,lb,low,mul_pos ep (by positivity : 0 < (n:ℝ)^2)]
  exact (sq_lt_sq.mp gap).trans_eq (abs_of_pos (by positivity))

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


theorem low12E {h r C : ℕ} {F : Graph h} (hr : 2 ≤ r) (_hc : chrom F r) (reg : regime F r C)
    (δ : ℝ) (dp : 0 < δ) (_d1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, F.Free G →
      (1-1/(r:ℝ))*n^2 - (δ^2/8)*n^2 ≤ 2*(edges G:ℝ) →
      (((univ.filter fun i => (G.degree i:ℝ)<(1-1/(r:ℝ)-δ)*n).card:ℝ) ≤ δ*n) := by
  obtain ⟨B,nn,bound⟩ := total12E hr reg
  obtain ⟨N,high⟩ := exists_nat_gt ((8*B+2)/δ)
  filter_upwards [eventually_ge_atTop N] with n large
  intro G free lb
  let U := univ.filter fun i => (G.degree i:ℝ)<(1-1/(r:ℝ)-δ)*n
  by_contra! bad
  have big : 8*B+2 < δ*n :=
    (div_lt_iff₀' dp).mp (high.trans_le (by exact_mod_cast large))
  have highU : 2 < δ*n := by linarith
  have pos : 0 < δ*n := by linarith
  have many : ⌊δ*n⌋₊ < U.card := (Nat.floor_lt pos.le).mpr bad
  obtain ⟨T,sub,count⟩ := exists_subset_card_eq many.le
  have lo : δ*n ≤ 2*(T.card:ℝ) := by rw [count]; linarith [Nat.lt_floor_add_one (δ*n)]
  have hi : (T.card:ℝ) ≤ δ*n := by rw [count]; exact Nat.floor_le pos.le
  have small : B ≤ (δ*n)^2/8 := by nlinarith only [big,highU,sq_nonneg (δ*n-1)]
  let D := 1-1/(r:ℝ)
  have du : D ≤ 1 := sub_le_self _ (by positivity)
  have deg : (∑ i ∈ T, (G.degree i:ℝ)) ≤ T.card*(D*n-δ*n) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun i m => ?_
    rw [←sub_mul]
    exact (mem_filter.mp (sub m)).2.le
  have ub := bound n G free (univ \ T)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by simpa using card_le_univ T)] at ub
  refine deleteLow12E (t:=(n:ℝ)) (A:=2*(edges G:ℝ)) du pos lo hi small ?_ ?_
  · unfold D; linarith only [lb]
  · exact (erase12E G T).trans (add_le_add ub
      (mul_le_mul_of_nonneg_left deg (by norm_num)))

open SimpleGraph Finset Filter Audit.A8428
open scoped Classical

def fullBlow {t : ℕ} (T : Graph t) (s : ℕ) : SimpleGraph (Fin t × Fin s) := T.comap Prod.fst

theorem labelledCard6 {A B : Type} [Fintype A] [Fintype B]
    (T : SimpleGraph A) (G : SimpleGraph B) : G.labelledCopyCount T = Nat.card (T.Copy G) := by
  unfold labelledCopyCount
  exact Nat.card_eq_fintype_card.symm

theorem fibres6 {A B C : Type} [Finite A] [Finite B] [Finite C]
    (k : A → B) (j : ∀ f g : A, k f = k g → f ≠ g → C)
    (inj : ∀ f g h d f' g' h' d', j f g h d = j f' g' h' d' → f=f' ∧ g=g') :
    Nat.card A ^ 2 ≤ Nat.card B * (Nat.card C + Nat.card A) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite C
  let S := fun b => univ.filter (fun a => k a = b)
  let P := (univ : Finset B).biUnion fun b => S b ×ˢ S b
  have eq : (∑ b, (S b).card) = Fintype.card A := by
    simpa [S] using (sum_card_fiberwise_eq_card_filter (univ : Finset A) univ k)
  have pc : (∑ b, (S b).card^2) = P.card := by
    unfold P
    rw [card_biUnion]
    · simp [sq]
    intro b _ c _ ne
    apply Finset.disjoint_left.mpr
    intro z p q
    exact ne (((mem_filter.mp (mem_product.mp p).1).2).symm.trans (mem_filter.mp
      (mem_product.mp q).1).2)
  have key (x : ↥P) : k x.val.1 = k x.val.2 := by
    obtain ⟨b,_,h⟩ := mem_biUnion.mp x.property
    exact ((mem_filter.mp (mem_product.mp h).1).2).trans ((mem_filter.mp (mem_product.mp h).2).2).symm
  let code := fun x : ↥P => if d : x.val.1 = x.val.2 then (Sum.inr x.val.1 : C ⊕ A)
    else Sum.inl (j _ _ (key x) d)
  have mono : Function.Injective code := by
    intro x y u
    apply Subtype.ext
    unfold code at u
    split at u <;> split at u
    · rename_i d e
      exact Prod.ext (Sum.inr.inj u) (d.symm.trans ((Sum.inr.inj u).trans e))
    · contradiction
    · contradiction
    · have a := inj _ _ _ _ _ _ _ _ (Sum.inl.inj u)
      exact Prod.ext a.1 a.2
  have b := Fintype.card_le_of_injective _ mono
  rw [Fintype.card_coe,Fintype.card_sum] at b
  have u := sum_mul_sq_le_sq_mul_sq (univ : Finset B) (fun _ => (1:ℕ)) (fun i => (S i).card)
  simp only [one_mul,one_pow,eq,pc,sum_const,card_univ,smul_eq_mul,mul_one] at u
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact u.trans (Nat.mul_le_mul_left _ b)


variable {V : Type} [Fintype V] {n t h s : ℕ}

abbrev dup6 (i : V) (T : SimpleGraph V) :=
  T.comap (fun z : Option V => z.getD i)

theorem double6 (T : SimpleGraph V) (i : V) (G : Graph n) :
    (G.labelledCopyCount T : ℝ)^2 * (n:ℝ) ≤ (n:ℝ) ^ Fintype.card V *
      ((G.labelledCopyCount (dup6 i T) : ℝ) + G.labelledCopyCount T) := by
  let key := fun (f : T.Copy G) (x : {x : V // x ≠ i}) => f x.val
  let row := fun (f g : T.Copy G) (z : Option V) => z.elim (g i) f
  have res (f g : T.Copy G) (h : key f = key g) (x : V) (b : x ≠ i) :
      f x = g x := congrFun h ⟨x,b⟩
  have good (f g : T.Copy G) (h : key f = key g) (d : f ≠ g) (x) :
      f x ≠ g i := by
    intro u
    by_cases z : x=i
    · subst x
      apply d
      refine Copy.ext fun y => ?_
      by_cases b : y=i
      · exact b ▸ u
      exact res _ _ h y b
    exact z (g.injective ((res f g h x z).symm.trans u))
  have existsJ (f g : T.Copy G) (h : key f = key g) (d : f ≠ g) :
      ∃ z : (dup6 i T).Copy G, ∀ a, z a = row f g a := by
    refine ⟨⟨⟨row f g,?_⟩,?_⟩,fun _ => rfl⟩
    · intro a b z
      change T.Adj (a.getD i) (b.getD i) at z
      cases a <;> cases b
      · exact (z.ne rfl).elim
      · rename_i y
        change G.Adj (g i) (f y)
        rw [res f g h y z.ne.symm]
        exact g.toHom.map_adj z
      · rename_i x
        change G.Adj (f x) (g i)
        rw [res f g h x z.ne]
        exact g.toHom.map_adj z
      exact f.toHom.map_adj z
    · intro x y e
      cases x <;> cases y
      · rfl
      · exact (good _ _ h d _ e.symm).elim
      · exact (good _ _ h d _ e).elim
      exact congrArg some (f.injective e)
  choose j app using existsJ
  have u : Nat.card (T.Copy G)^2 ≤ Nat.card ({x : V // x ≠ i} → Fin n) *
      (Nat.card ((dup6 i T).Copy G)+Nat.card (T.Copy G)) := by
    apply fibres6 key j
    intro f g h d f' g' h' d' eq
    have val (a) : row f g a = row f' g' a := by rw [← app f g h d, eq, app f' g' h' d']
    have z : f = f' := Copy.ext fun a => val (some a)
    refine ⟨z,Copy.ext fun a => ?_⟩
    by_cases b : a=i
    · subst a; exact val none
    rw [← res f g h a b,← res f' g' h' a b,z]
  have num : Fintype.card {x : V // x ≠ i} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl (fun x => x=i),Fintype.card_subtype_eq]
    have : Nonempty V := ⟨i⟩
    have := Fintype.card_pos (α:=V)
    omega
  rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:={x : V // x ≠ i})] at u
  have v := Nat.mul_le_mul_right n u
  rw [mul_right_comm,← pow_succ,num] at v
  rw [labelledCard6,labelledCard6]
  exact_mod_cast v


theorem back6 (a x y N b : ℝ) (nb : 1 ≤ N) (b1 : b ≤ 1)
    (big : 2 ≤ N^(b/2)) (crude : x ≤ N^a)
    (z : x^2*N ≤ N^a*(y+x)) (v : y ≤ N^(a+1-b)) :
    x ≤ N^(a-b/4) := by
  have pos : 0 < N := by linarith
  have xs := crude.trans (Real.rpow_le_rpow_of_exponent_le nb
    (show a ≤ a+1-b by linarith))
  have w : x^2 * N ≤ (N^(a-b/4))^2 * N := by
    calc
      _ ≤ N^a*(y+x) := z
      _ ≤ N^a*(2*N^(a+1-b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ N^a*(N^(b/2)*N^(a+1-b)) := by gcongr
      _ = _ := by
        rw [← Real.rpow_add pos,← Real.rpow_add pos,sq,← Real.rpow_add pos]
        conv => rhs; rhs; rw [← Real.rpow_one N]
        rw [← Real.rpow_add pos]
        congr 1
        ring
  nlinarith [le_of_mul_le_mul_right w pos,Real.rpow_pos_of_pos pos (a-b/4)]

def drop6 (H : Graph h) (T : SimpleGraph V) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, H.Free G →
    (G.labelledCopyCount T : ℝ) ≤ (n:ℝ)^((Fintype.card V:ℝ)-b)

theorem step6 {H : Graph h} {T : SimpleGraph V} (i : V) (p : drop6 H (dup6 i T)) :
    drop6 H T := by
  obtain ⟨b,bp,bl,hi⟩ := p
  have ev : Tendsto (fun n : ℕ => (n:ℝ)^(b/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < b/2)).comp tendsto_natCast_atTop_atTop
  refine ⟨b/4,by positivity,by linarith,?_⟩
  filter_upwards [hi,ev.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1]
    with n l u n1
  intro G no
  have crude : (G.labelledCopyCount T:ℝ) ≤ (n:ℝ)^Fintype.card V := by
    have j := Nat.card_le_card_of_injective (fun f : T.Copy G => (f : V → Fin n))
      DFunLike.coe_injective
    rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:=V),← labelledCard6] at j
    exact_mod_cast j
  have big := l G no
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at big
  have est := double6 T i G
  rw [← Real.rpow_natCast (n:ℝ) (Fintype.card V)] at crude est
  exact back6 _ _ _ _ _ (by exact_mod_cast n1) bl u crude est big


theorem force6 {T : Graph t} {H : Graph h} (inc : H.IsContained (fullBlow T s)) :
    drop6 H T := by
  let X := Fin t × Fin s
  have main (k : ℕ) (A : Finset X) (left : Fintype.card X ≤ A.card+k)
      (Y : Type) [Fintype Y] (owner : Y → Fin t) (b : Fin t → Y)
      (sec : ∀ i, owner (b i) = i) (f : X → Y) (ii : Set.InjOn f ↑A)
      (tag : ∀ x ∈ A, owner (f x) = x.1) :
      drop6 H (T.comap owner) := by
    induction k generalizing A Y with
    | zero =>
      have full : A = univ := eq_univ_of_card A (by have b := card_le_univ A; omega)
      subst A
      obtain ⟨z⟩ := inc
      have inj : Function.Injective f := fun i j e => ii (mem_univ _) (mem_univ _) e
      have c : (fullBlow T s).Copy (T.comap owner) := by
        refine ⟨⟨f,?_⟩,inj⟩
        intro x y a
        change T.Adj (owner (f x)) (owner (f y))
        rw [tag x (mem_univ _),tag y (mem_univ _)]
        exact a
      refine ⟨1,by norm_num,le_rfl,Eventually.of_forall ?_⟩
      intro n G no
      have zero : G.labelledCopyCount (T.comap owner) = 0 :=
        labelledCopyCount_eq_zero.mpr (by rintro ⟨g⟩; exact no ⟨g.comp (c.comp z)⟩)
      rw [zero,Nat.cast_zero]
      positivity
    | succ k ih =>
      by_cases enough : Fintype.card X ≤ A.card + k
      · exact ih A enough Y owner b sec f ii tag
      obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
        (show A.card < (univ : Finset X).card by rw [card_univ]; omega)
      let g := fun y => if y=x then none else some (f y)
      let r := fun z : Option Y => owner (z.getD (b x.1))
      have gi : Set.InjOn g ↑(insert x A) := by
        intro u pu v pv e
        change u ∈ insert x A at pu
        change v ∈ insert x A at pv
        by_cases a : u=x <;> by_cases d : v=x
        · exact a.trans d.symm
        · simp [g,a,d] at e
        · simp [g,a,d] at e
        simp [g,a,d] at e
        exact ii ((mem_insert.mp pu).resolve_left a) ((mem_insert.mp pv).resolve_left d) e
      have w : ∀ y ∈ insert x A, r (g y) = y.1 := by
        intro y hy
        by_cases a : y=x
        · subst y; simp [r,g,sec]
        simpa [r,g,a] using tag y ((mem_insert.mp hy).resolve_left a)
      apply step6 (b x.1)
      exact ih (insert x A) (by rw [card_insert_of_notMem hx];omega)
        (Option Y) r (fun i => some (b i)) sec g gi w
  exact main (Fintype.card X) ∅ (by simp) (Fin t) id id (fun _ => rfl) Prod.fst
    (by simp) (by simp)

theorem few12S (hc : F.Colorable (r+1)) (a : ℝ) (ap : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, F.Free G →
    ((tuples12 G (r+1)).card:ℝ) ≤ a * (n:ℝ)^(r+1) := by
  let T := (⊤ : Graph (r+1))
  have inc : F.IsContained (fullBlow T h) := by
    obtain ⟨c⟩ := hc
    refine ⟨⟨⟨fun i => (c i,i),?_⟩,fun _ _ e => congrArg Prod.snd e⟩⟩
    intro i j hij
    exact (show c i ≠ c j from c.valid hij)
  obtain ⟨b,bp,_,hi⟩ := force6 inc
  have ev : Tendsto (fun n : ℕ => (n:ℝ)^(-b)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop bp).comp tendsto_natCast_atTop_atTop
  filter_upwards [hi,ev.eventually (ge_mem_nhds ap),eventually_gt_atTop 0] with n he w pos
  intro G no
  let j : ↥(tuples12 G (r+1)) → T.Copy G := fun f =>
    ⟨⟨f.val,fun {i k} e => (mem_filter.mp f.property).2 i k e⟩,
      fun i k eq => by
        by_contra ne
        have e := (mem_filter.mp f.property).2 i k ne
        change f.val i = f.val k at eq
        rw [eq] at e
        exact e.ne rfl⟩
  have inj : Function.Injective j := by
    intro f g e
    apply Subtype.ext
    exact congrArg (fun x : T.Copy G => (x : Fin (r+1) → Fin n)) e
  have q := Nat.card_le_card_of_injective j inj
  rw [← labelledCard6, Nat.card_eq_fintype_card, Fintype.card_coe] at q
  have u := he G no
  rw [Fintype.card_fin, sub_eq_add_neg, Real.rpow_add (by positivity),Real.rpow_natCast,mul_comm] at u
  exact le_trans (by exact_mod_cast q : ((tuples12 G (r+1)).card:ℝ) ≤ G.labelledCopyCount T)
    (u.trans (mul_le_mul_of_nonneg_right w (by positivity)))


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


-- [REPAIR] DOMAIN_CLARIFICATION L84,L168-170: the added edge count a is the one for order n, bounded by a common C. This covers fixed a as well. All comparison graphs used for this parameter have the same order.
-- [REPAIR] PROOF_COMPLETION L219-230: obtain the partition using sparse larger cliques and high degree tuples, and prove the strict balance bound by an exact variance identity, since the substitution at L226 is equality.
theorem prove_claim_12 : Audit.A8428.claim_12 := by
  intro eps ep r h hr F C reg hc
  have rp : 0 < r := by omega
  let δ : ℝ := min 1 (min (eps/(2*(r:ℝ)+5)) (1/(2*(r:ℝ))/(r+1)))
  have dp : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have small : ((r:ℝ)+1)*δ ≤ 1/(2*r) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have good : (2*(r:ℝ)+5)*δ ≤ eps := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  let u := δ*(1/(2*(r:ℝ)))^r/(r+1)
  have up : 0 < u := by unfold u; positivity
  filter_upwards [nearEdges12 eps ep r h hr F C reg hc,
    edgeDeficit12E eps ep r h hr F C reg hc,
    edgeDeficit12E (δ^2/8) (by positivity) r h hr F C reg hc,
    low12E hr hc reg δ dp d1, few12S hc.1 u up, eventually_gt_atTop 0]
    with n near def1 def2 low few hn
  intro a ac add G mx
  have lo := low G mx.1 (def2 a ac add G mx)
  obtain ⟨f,mem,cost⟩ := pick12S hr dp small lo hn (few G mx.1)
  obtain ⟨t,deg⟩ := mem_filter.mp mem
  obtain ⟨g,sg,cg⟩ := partition12S G hr hn δ dp f t deg cost
  exact ⟨near a ac add G mx,best12E G hr eps ep (def1 a ac add G mx) g sg
    (cg.trans (mul_le_mul_of_nonneg_right good (by positivity)))⟩



open Audit.A8428 Finset Filter SimpleGraph
open scoped Classical Topology

variable {n r h C a : ℕ} {F : Graph h} {G : Graph n} {f : Division n r}
  {x : Vec (Fin n)} {eps theta : ℝ}

theorem byGroups (f : Division n r) (v : Vec (Fin n)) :
    ∑ i, ∑ j ∈ groupAt f i, v j = ∑ j, v j := by
  simp only [groupAt,sum_filter]
  rw [sum_comm]
  simp

theorem across (f : Division n r) (hr : 2 ≤ r) (v : Vec (Fin n)) :
    energy (adjM (skeleton f)) v ≤ (1-1/(r:ℝ))*(∑ j, v j)^2 := by
  let b := fun i => ∑ j ∈ groupAt f i, v j
  let t := ∑ j, v j
  have h (i) : act (adjM (skeleton f)) v i = t - b (f i) := by
    unfold t b act groupAt
    rw [sum_filter,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases eq : f i = f j
    · simp [adjM,skeleton,eq]
    simp [adjM,skeleton,eq,Ne.symm eq]
  have eq : energy (adjM (skeleton f)) v = t^2 - ∑ i, b i^2 := by
    unfold energy
    simp_rw [h,mul_sub]
    rw [sum_sub_distrib,←sum_mul,←byGroups f (fun i => v i*b (f i))]
    congr 1
    · exact (sq t).symm
    exact sum_congr rfl fun i _ => by
      rw [sq,show b i*b i=(∑ j ∈ groupAt f i,v j*b i) by rw [←sum_mul]]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  have s := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) b
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one] at s
  have z : ∑ i, b i = t := byGroups f v
  rw [z] at s
  have p : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [eq]
  change _ ≤ (1-1/(r:ℝ))*t^2
  field_simp
  linarith

theorem shellBound (f : Division n r) (hr : 2 ≤ r) :
    2*(edges (skeleton f):ℝ) ≤ (1-1/(r:ℝ))*n^2 := by
  simpa [energy,act,degRow,handshake] using across f hr (fun _ => 1)




structure Peak (G : Graph n) (x : Vec (Fin n)) : Prop where
  pos : ∀ i, 0 < x i
  le : ∀ i, x i ≤ 1
  peak : ∃ i, x i=1
  eqn : eigen (adjM G) (rad G) x

theorem getPeak (c : G.Connected) : ∃ x, Peak G x := by
  have : Nonempty (Fin n) := c.nonempty
  obtain ⟨x,u,g,_⟩ := boxSet (graphNN G)
  obtain ⟨z,hz⟩ := u.2
  obtain ⟨e,p⟩ := perronStrict (graphNN G) (graphIrred c) (fun j => (u.1 j).1)
    ⟨z,by rw [hz]; exact one_pos⟩ g
  exact ⟨x,p,fun i => (u.1 i).2,⟨z,hz⟩,e⟩

theorem totalAdj (G : Graph n) : (∑ i, ∑ j, adjM G i j) = 2*edges G := by
  simp_rw [degRow]
  exact handshake G

theorem eigenEnergy (p : Peak G x) : energy (adjM G) x = rad G * mass x := by
  unfold energy mass
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [p.eqn]; ring

theorem weightedBound (hr : 2 ≤ r) (p : Peak G x) (f : Division n r) :
    2*n*mass x*(rad G*mass x) ≤
      (n:ℝ)^2*((1-1/(r:ℝ))*mass x^2) + mass x^2*(2*crossing G f)
      + 2*n*mass x*(2*edges G-2*crossing G f) := by
  let K := skeleton f
  let B := G ⊓ K
  let v (i) := x i^2
  have sub : energy (adjM K) v ≤ (1-1/(r:ℝ))*mass x^2 := across f hr v
  refine le_trans ?_ (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left sub (sq_nonneg (n:ℝ))) _) _)
  change _ ≤ _ + mass x ^ 2 * (2*edges B) + 2*n*mass x*(2*edges G-2*edges B)
  rw [←eigenEnergy p,←totalAdj B,←totalAdj G]
  unfold energy act
  rw [←sum_sub_distrib,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn : 0 ≤ mass x := sum_nonneg fun _ _ => sq_nonneg _
  have b : x i*x j ≤ 1 := (mul_le_of_le_one_right (p.pos _).le (p.le _)).trans (p.le _)
  by_cases g : G.Adj i j <;> by_cases k : K.Adj i j <;>
    simp [B,v,adjM,g,k] <;>
    first | linarith only [sq_nonneg ((n:ℝ)*x i*x j - mass x)] |
      linarith only [mul_le_of_le_one_right (show 0 ≤ 2*(n:ℝ)*mass x by positivity) b] |
      positivity

theorem massBound (p : Peak G x) (hn : 0 < n) (k : (n:ℝ)/4 ≤ rad G) :
    (n:ℝ) ≤ 16*mass x := by
  obtain ⟨z,hz⟩ := p.peak
  have b : (n:ℝ)/4 ≤ ∑ i, x i := by
    apply k.trans
    rw [←mul_one (rad G),←hz,←p.eqn]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (p.pos _).le
      (by unfold adjM; split <;> norm_num)
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
  unfold mass
  linarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ n/4) b 2]

theorem sizesMono {H : Graph n} (s : H ≤ G) : edges H ≤ edges G :=
  card_le_card (edgeFinset_mono s)

theorem cutBound (hr : 2 ≤ r) (hn : 4+r ≤ n) (big : 1 ≤ eps*n)
    (b : added F r n a) (m : maxRad F G) (p : Peak G x) (q : nearEq G f eps) :
    2*(edges (skeleton f):ℝ) - 2*crossing G f ≤ 66*eps*n^2 := by
  have k := q.2.1
  have e : crossing G f ≤ edges G := sizesMono inf_le_left
  rw [Nat.cast_sub e] at k
  have nr : (4:ℝ)+r ≤ n := by exact_mod_cast hn
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have np : (0:ℝ) < n := by linarith
  have low : (1-1/(r:ℝ))*n - 1 ≤ rad G := by
    apply le_trans _ (lowerBound hr (by omega) b m)
    have u : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [show 0 ≤ 2*(a:ℝ)/n by positivity]
  have v : (n:ℝ)/4 ≤ rad G := by
    have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) rr
    linarith [mul_le_mul_of_nonneg_right t np.le]
  have ma := massBound p (by omega) v
  have pm : 0 < mass x := by linarith
  have ep : 0 < eps := pos_of_mul_pos_left (by linarith : 0 < eps*n) np.le
  have w := weightedBound hr p f
  apply le_of_mul_le_mul_left _ (by positivity : 0 < mass x^2)
  linarith only [w,
    mul_le_mul_of_nonneg_left (shellBound f hr) (sq_nonneg (mass x)),
    mul_le_mul_of_nonneg_left k (show 0 ≤ 4*n*mass x by positivity),
    mul_le_mul_of_nonneg_left low (show 0 ≤ 2*n*mass x^2 by positivity),
    mul_le_mul_of_nonneg_left big (show 0 ≤ 2*n*mass x^2 by positivity),
    mul_le_mul_of_nonneg_left ma (show 0 ≤ 4*eps*n^2*mass x by positivity)]


noncomputable def loss (G : Graph n) (f : Division n r) (z : Fin n) :=
  (skeleton f).neighborFinset z \ G.neighborFinset z
noncomputable def hits (G : Graph n) (f : Division n r) (z : Fin n) (i : Fin r) :=
  G.neighborFinset z ∩ groupAt f i

variable {z y : Fin n} {i : Fin r} {t : ℝ}

theorem inGroup : z ∈ groupAt f i ↔ f z=i := by simp [groupAt]
theorem inLoss : y ∈ loss G f z ↔ f z ≠ f y ∧ ¬G.Adj z y := by simp only [loss,Finset.mem_sdiff,mem_neighborFinset]; rfl
theorem inHits : y ∈ hits G f z i ↔ G.Adj z y ∧ f y=i := by simp [hits,inGroup]

theorem lossEq (G : Graph n) (f : Division n r) (z) :
    ((loss G f z).card:ℝ) = (skeleton f).degree z - ((G ⊓ skeleton f).degree z:ℝ) := by
  let K := skeleton f
  have a := card_sdiff_add_card_inter (K.neighborFinset z) (G.neighborFinset z)
  have eq : K.neighborFinset z ∩ G.neighborFinset z = (G ⊓ K).neighborFinset z :=
    by ext; simp [and_comm]
  rw [eq,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at a
  rw [eq_sub_iff_add_eq]
  exact_mod_cast a

theorem crossHits (G : Graph n) (f : Division n r) (z) :
    (G ⊓ skeleton f).degree z + (hits G f z (f z)).card = G.degree z := by
  have eq : (G ⊓ skeleton f).neighborFinset z =
      G.neighborFinset z \ groupAt f (f z) := by ext; simp only [mem_neighborFinset,inf_adj,Finset.mem_sdiff,inGroup]; simp [skeleton,ne_comm]
  have a := card_sdiff_add_card_inter (G.neighborFinset z) (groupAt f (f z))
  rw [←eq,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at a
  exact a

theorem degreeDeficit (G : Graph n) (f : Division n r) (z) :
    (loss G f z).card + G.degree z + (groupAt f (f z)).card =
      n + (hits G f z (f z)).card := by
  have eq : (skeleton f).neighborFinset z = univ \ groupAt f (f z) :=
    by ext; simp only [mem_neighborFinset,Finset.mem_sdiff,inGroup]; simp [skeleton,ne_comm]
  have a : (loss G f z).card + (G ⊓ skeleton f).degree z = (skeleton f).degree z := by
    exact_mod_cast (eq_sub_iff_add_eq.mp (lossEq G f z))
  have b := card_sdiff_add_card_eq_card (subset_univ (groupAt f (f z)))
  rw [←eq,card_neighborFinset_eq_degree,card_univ,Fintype.card_fin] at b
  have := crossHits G f z
  omega

noncomputable def badSet (G : Graph n) (f : Division n r) (t : ℝ) :=
  univ.filter (fun z => t*n < ((loss G f z).card:ℝ))

theorem badBound (hr : 2 ≤ r) (hn : 4+r ≤ n) (big : 1 ≤ eps*n)
    (b : added F r n a) (m : maxRad F G) (p : Peak G x) (q : nearEq G f eps)
    (ep : 0 < eps) :
    ((badSet G f (Real.sqrt eps)).card:ℝ) ≤ 66*Real.sqrt eps*n := by
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let B := badSet G f (Real.sqrt eps)
  have e : (∑ z, ((loss G f z).card:ℝ)) ≤ 66*eps*n^2 := by
    simp only [lossEq,sum_sub_distrib,handshake]
    have u : (∑ i, ((G ⊓ skeleton f).degree i:ℝ)) = 2*crossing G f := by
      convert handshake (G ⊓ skeleton f) using 1
      congr 2
      funext i
      congr 2
      exact Subsingleton.elim _ _
      rfl
    rw [u]
    exact cutBound hr hn big b m p q
  have s : (∑ _z ∈ B, Real.sqrt eps*n) ≤ ∑ z, ((loss G f z).card:ℝ) :=
    (sum_le_sum (fun z hz => (mem_filter.mp hz).2.le)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) fun _ _ _ => Nat.cast_nonneg _)
  rw [sum_const,nsmul_eq_mul] at s
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Real.sqrt eps*n)
  change (B.card:ℝ)*(Real.sqrt eps*n) ≤ _
  linarith only [s,e,congrArg (fun u => u*(n:ℝ)^2) (Real.sq_sqrt ep.le)]


theorem rowEnergy {H : Graph n} (z : Fin n) (x : Vec (Fin n))
    (off : ∀ i j, i≠z → j≠z → (G.Adj i j ↔ H.Adj i j)) :
    energy (adjM G) x - energy (adjM H) x =
      2*x z*(act (adjM G) x z - act (adjM H) x z) := by
  let D (i) := adjM G z i - adjM H z i
  have sub (i) : x i * act (adjM G) x i - x i * act (adjM H) x i =
      (if i=z then x z*(act (adjM G) x z - act (adjM H) x z) else 0)
        + x z*(D i*x i) := by
    by_cases ne : i=z
    · subst i; simp [D,adjM,mul_sub]
    rw [ite_eq_right ne,zero_add,←mul_sub,act,act,←sum_sub_distrib,sum_eq_single z]
    · rw [graphSym G i,graphSym H i]
      unfold D; ring
    · intro j _ h
      simp [adjM,off i j ne h]
    · simp
  have row : ∑ i, D i*x i = act (adjM G) x z - act (adjM H) x z :=
    by simp [D,sub_mul,sum_sub_distrib,act]
  rw [energy,energy,←sum_sub_distrib]
  simp_rw [sub]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ z),←mul_sum,row]
  ring

theorem cutRow (G : Graph n) (f : Division n r) (z) :
    act (adjM (G ⊓ skeleton f)) (fun _ => 1) z =
    (G.degree z:ℝ)-(hits G f z (f z)).card := by
  rw [act]
  simp only [mul_one]
  have e : ∑ j, adjM (G ⊓ skeleton f) z j = ((G ⊓ skeleton f).degree z:ℝ) := by
    convert degRow (G ⊓ skeleton f) z using 1
    congr 2
    exact Subsingleton.elim _ _
  rw [e,eq_sub_iff_add_eq]
  exact_mod_cast crossHits G f z

theorem hitMin (k : bestCut G f) (z : Fin n) (i : Fin r) :
    (hits G f z (f z)).card ≤ (hits G f z i).card := by
  by_cases m : (hits G f z (f z)).Nonempty
  · obtain ⟨y,my⟩ := m
    obtain ⟨zy,fy⟩ := inHits.mp my
    let g := Function.update f z i
    have keep (u) (ne : u≠z) : g u=f u := Function.update_of_ne ne ..
    have gz : g z=i := Function.update_self ..
    have surj : Function.Surjective g := by
      intro j
      obtain ⟨u,rfl⟩ := k.1 j
      by_cases e : u=z
      · subst u; exact ⟨y,(keep _ zy.ne.symm).trans fy⟩
      exact ⟨u,keep _ e⟩
    have changeRow : hits G g z (g z) = hits G f z i := by
      ext u
      by_cases uz : u=z
      · subst u; simp [inHits]
      simp [inHits,keep _ uz,gz]
    have t := rowEnergy (G:=G ⊓ skeleton g) (H:=G ⊓ skeleton f) z (fun _ => 1)
      (by intro a b aa bb; simp [skeleton,keep _ aa,keep _ bb])
    have eq (u : Division n r) : energy (adjM (G ⊓ skeleton u)) (fun _ => 1) =
        2*(crossing G u:ℝ) := by
      simpa only [energy,act,one_mul,mul_one,crossing] using totalAdj (G ⊓ skeleton u)
    rw [eq,eq,cutRow,cutRow,changeRow] at t
    have b : (crossing G g:ℝ) ≤ crossing G f := by exact_mod_cast k.2 g surj
    exact_mod_cast (show ((hits G f z (f z)).card:ℝ) ≤ (hits G f z i).card by linarith)
  simp [not_nonempty_iff_eq_empty.mp m]


-- Avoid the already assigned vertices, the exceptional set, and all missing
-- cross-edges of the regular vertices already used.
def reserve (h : ℕ) (u : ℝ) := (h:ℝ) + (66+h)*u

theorem pickFresh (A S : Finset (Fin n)) (hs : S.card ≤ h)
    (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (ha : reserve h (t*n) < A.card) :
    ∃ z ∈ A, z ∉ S ∧ z ∉ badSet G f t ∧
      ∀ y ∈ S, y ∉ badSet G f t → f y ≠ f z → G.Adj y z := by
  let D := badSet G f t
  let U := (S \ D).biUnion (loss G f)
  have le : (U.card:ℝ) ≤ h*(t*n) := by
    calc
      _ ≤ ∑ i ∈ S \ D, ((loss G f i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ S \ D, t*n := by
        refine sum_le_sum fun i hi => le_of_not_gt (fun gt => ?_)
        exact (Finset.mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,gt⟩)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast
          (card_le_card (show S \ D ⊆ S from sdiff_subset)).trans hs) ht
  have c : (S ∪ D ∪ U).card < A.card := by
    have b : ((S ∪ D ∪ U).card:ℝ) ≤ S.card+D.card+(U.card:ℝ) := by
      exact_mod_cast ((card_union_le (S ∪ D) U).trans (Nat.add_le_add_right (card_union_le S D) _))
    unfold reserve at ha
    have g : (S.card:ℝ) ≤ h := by exact_mod_cast hs
    change (D.card:ℝ) ≤ _ at hb
    exact_mod_cast (show ((S ∪ D ∪ U).card:ℝ) < A.card by linarith)
  obtain ⟨z,m,nz⟩ := exists_mem_notMem_of_card_lt_card c
  refine ⟨z,m,fun u => nz (mem_union_left _ (mem_union_left _ u)),
    fun u => nz (mem_union_left _ (mem_union_right _ u)),?_⟩
  intro y my d e
  by_contra no
  exact nz (mem_union_right _ (mem_biUnion.mpr
    ⟨y,Finset.mem_sdiff.mpr ⟨my,d⟩,inLoss.mpr ⟨e,no⟩⟩))

theorem growCopy (f : Division n r) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (M : Finset (Fin h)) (g : Fin h → Fin n) (A : Fin h → Finset (Fin n))
    (size : ∀ i ∉ M, reserve h (t*n) < (A i).card)
    (initial : ∀ i ∈ M, ∀ j ∈ M,
      (g i=g j → i=j) ∧ (F.Adj i j → G.Adj (g i) (g j)))
    (fixed : ∀ i ∈ M, ∀ j ∉ M, F.Adj i j → ∀ z ∈ A j,
      G.Adj (g i) z ∨ (g i ∉ badSet G f t ∧ f (g i) ≠ f z))
    (cross : ∀ i ∉ M, ∀ j ∉ M, F.Adj i j → ∀ u ∈ A i, ∀ z ∈ A j, f u ≠ f z) :
    F.IsContained G := by
  let fit (u : Fin h → Fin n) (S : Finset (Fin h)) :=
    (∀ i ∈ M, u i=g i) ∧ (∀ i ∈ S, i ∉ M → u i ∈ A i ∧ u i ∉ badSet G f t) ∧
      ∀ i ∈ S, ∀ j ∈ S, (u i=u j → i=j) ∧ (F.Adj i j → G.Adj (u i) (u j))
  have step (T : Finset (Fin h)) : ∃ u, fit u (M ∪ T) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [union_empty]
      exact ⟨g,fun _ _ => rfl,fun _ h n => (n h).elim,initial⟩
    | @insert i T ni ih =>
      obtain ⟨u,old,new,pair⟩ := ih
      by_cases mi : i ∈ M
      · rw [union_insert,insert_eq_of_mem (mem_union_left _ mi)]
        exact ⟨u,old,new,pair⟩
      let S := M ∪ T
      have no : i ∉ S := by simp [S,mi,ni]
      have cs : (S.image u).card ≤ h := card_image_le.trans (by simpa using card_le_univ S)
      obtain ⟨z,mz,uz,dz,good⟩ := pickFresh (A i) _ cs ht hb (size i mi)
      let v := Function.update u i z
      have atI : v i = z := Function.update_self ..
      have keep (j) (mj : j ∈ S) : v j=u j :=
        Function.update_of_ne (show j ≠ i from fun e => no (e ▸ mj)) ..
      have one (j) (mj : j ∈ S) : z ≠ u j := fun e => uz (mem_image.mpr ⟨j,mj,e.symm⟩)
      have adj (j) (mj : j ∈ S) (a : F.Adj j i) : G.Adj (u j) z := by
        by_cases m : j ∈ M
        · rw [old j m]
          rcases fixed j m i mi a z mz with e|⟨d,k⟩
          · exact e
          exact good _ (mem_image.mpr ⟨j,mj,old _ m⟩) d k
        have e := new _ mj m
        exact good _ (mem_image.mpr ⟨j,mj,rfl⟩) e.2 (cross j m i mi a _ e.1 z mz)
      rw [union_insert]
      refine ⟨v,fun j m => (keep j (mem_union_left _ m)).trans (old j m),?_,?_⟩
      · intro j hj jm
        rcases mem_insert.mp hj with e|s
        · subst j; rw [atI]; exact ⟨mz,dz⟩
        rw [keep _ s]; exact new _ s jm
      intro j hj k hk
      rcases mem_insert.mp hj with e|sj <;> rcases mem_insert.mp hk with q|sk
      · subst j; subst k; simp
      · subst j; rw [atI,keep _ sk]
        exact ⟨fun q => (one _ sk q).elim,fun a => (adj k sk a.symm).symm⟩
      · subst k; rw [atI,keep _ sj]
        exact ⟨fun q => (one _ sj q.symm).elim,adj j sj⟩
      rw [keep _ sj,keep _ sk]
      exact pair _ sj _ sk
  obtain ⟨u,_,_,all⟩ := step univ
  rw [union_eq_right.mpr (subset_univ M)] at all
  exact ⟨⟨⟨u,fun {i j} a => (all i (mem_univ _) j (mem_univ _)).2 a⟩,
    fun i j eq => (all i (mem_univ _) j (mem_univ _)).1 eq⟩⟩


theorem addedCap (b : added F r n a) {H : Graph n} (free : F.Free H)
    (sub : turanGraph n r ≤ H) : (H.edgeFinset \ (turanGraph n r).edgeFinset).card ≤ a := by
  obtain ⟨Q,k⟩ := b.1
  obtain ⟨T,z,_,e⟩ := b.2 Q k
  rw [edgeTuran z] at e
  have le := k.2 H free
  rw [e,edgeCount] at le
  rw [card_sdiff_of_subset (edgeFinset_mono sub)]
  exact Nat.sub_le_iff_le_add'.mpr le

def starTest (r : ℕ) (z : Fin n) : Graph n where
  Adj i j := (turanGraph n r).Adj i j ∨ i≠j ∧ (i=z ∨ j=z)
  symm := by
    constructor
    rintro i j (a|⟨ne,b⟩)
    · exact Or.inl a.symm
    exact Or.inr ⟨ne.symm,b.symm⟩
  loopless := by constructor; simp

theorem starForces (hr : 2 ≤ r) (hn : (a+1)*r < n) (b : added F r n a) :
    ∃ M : Finset (Fin h), M.card ≤ 1 ∧ ∃ col : Fin h → Fin r,
      ∀ i ∉ M, ∀ j ∉ M, F.Adj i j → col i ≠ col j := by
  let z : Fin n := ⟨0,by omega⟩
  let H := starTest r z
  have rp : 0 < r := by omega
  have contains : F.IsContained H := by
    by_contra free
    have hcap := addedCap b (H:=H) free (fun _ _ q => Or.inl q)
    let y : Fin (a+1) → Fin n := fun i => ⟨(i.val+1)*r,lt_of_le_of_lt
      (Nat.mul_le_mul_right r i.isLt) hn⟩
    have pos (i) : z ≠ y i := by
      intro e
      have k : 0 = (i.val+1)*r := congrArg Fin.val e
      exact (Nat.mul_pos (Nat.succ_pos i.val) rp).ne k
    have g : (univ : Finset (Fin (a+1))).card ≤
        (H.edgeFinset \ (turanGraph n r).edgeFinset).card := by
      refine card_le_card_of_injOn (fun i => s(z,y i)) ?_ ?_
      · intro i _
        apply Finset.mem_sdiff.mpr
        constructor
        · exact mem_edgeFinset.mpr ((H.mem_edgeSet).mpr
            (Or.inr ⟨pos i,Or.inl rfl⟩))
        rw [mem_edgeFinset,mem_edgeSet,turanGraph_adj]
        simp [y,z]
      intro i _ j _ eq
      have k : y i=y j := ((Sym2.eq_iff.mp eq).resolve_right
        (fun s => pos j s.1)).2
      exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right rp (congrArg Fin.val k)))
    rw [card_univ,Fintype.card_fin] at g
    omega
  obtain ⟨c⟩ := contains
  let M := univ.filter fun i => c i=z
  refine ⟨M,card_le_one.mpr ?_,fun i => ⟨(c i).val % r,Nat.mod_lt _ rp⟩,?_⟩
  · intro i mi j mj
    exact c.injective' ((mem_filter.mp mi).2.trans (mem_filter.mp mj).2.symm)
  intro i ni j nj a eq
  have k : H.Adj (c i) (c j) := c.toHom.map_rel a
  rcases k with e|⟨_,d|d⟩
  · exact (turanGraph_adj.mp e) (congrArg Fin.val eq)
  · exact ni (mem_filter.mpr ⟨mem_univ _,d⟩)
  · exact nj (mem_filter.mpr ⟨mem_univ _,d⟩)

theorem innerBound (hr : 2 ≤ r) (hn : (a+1)*r < n) (b : added F r n a)
    (free : F.Free G) (k : bestCut G f)
    (ht : 0 ≤ t*n) (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n) (z : Fin n) :
    (innerDeg G f z:ℝ) ≤ reserve h (t*n) := by
  by_contra! large
  obtain ⟨M,c,col,co⟩ := starForces hr hn b
  apply free
  refine growCopy f ht hb M (fun _ => z) (fun i => hits G f z (col i)) ?_ ?_ ?_ ?_
  · intro i _
    exact large.trans_le (by exact_mod_cast hitMin k z (col i))
  · intro i hi j hj
    have e := card_le_one.mp c i hi j hj
    exact ⟨fun _ => e,fun a => (a.ne e).elim⟩
  · intro i hi j hj _ u hu
    exact Or.inl (inHits.mp hu).1
  intro i hi j hj a u hu v hv
  rw [(inHits.mp hu).2,(inHits.mp hv).2]
  exact co _ hi _ hj a


-- Give y all permitted neighbours outside class i, avoiding the exceptional
-- vertices. Any forbidden copy could replace y inside class i in G itself.
def patchRow (G : Graph n) (y : Fin n) (S : Finset (Fin n)) : Graph n where
  Adj u v := u≠v ∧ (if u=y then v ∈ S else if v=y then u ∈ S else G.Adj u v)
  symm := by
    constructor
    rintro u v ⟨ne,h⟩
    refine ⟨ne.symm,?_⟩
    split_ifs at h ⊢ <;> first | assumption | exact SimpleGraph.Adj.symm h | grind
  loopless := by constructor; simp

theorem patchFree (free : F.Free G) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (size : reserve h (t*n) < (groupAt f i).card) {S : Finset (Fin n)}
    (good : ∀ u ∈ S, u ∉ badSet G f t ∧ f u≠i) (y : Fin n) :
    F.Free (patchRow G y S) := by
  rintro ⟨c⟩
  have cs : (univ.image c).card ≤ h := card_image_le.trans (by simp)
  obtain ⟨z,mz,nz,_,keep⟩ := pickFresh _ _ cs ht hb size
  have no (j) : c j ≠ z := fun e => nz (mem_image.mpr ⟨j,mem_univ _,e⟩)
  let g (j) := if c j=y then z else c j
  have inj : Function.Injective g := by
    intro j k e
    apply c.injective'
    change c j=c k
    unfold g at e
    split at e <;> split at e <;> grind
  have hit (j) (h : c j ∈ S) : G.Adj (c j) z :=
    keep _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩) (good _ h).1
      (by rw [inGroup.mp mz]; exact (good _ h).2)
  have edge (j k) (a : F.Adj j k) : G.Adj (g j) (g k) := by
    have u : (patchRow G y S).Adj (c j) (c k) := c.toHom.map_rel a
    obtain ⟨ne,w⟩ := u
    unfold g
    split_ifs at w ⊢ <;> first | exact hit _ w | exact (hit _ w).symm | assumption | grind
  exact free ⟨⟨⟨g,fun {j k} => edge j k⟩,inj⟩⟩

theorem rowMax (m : maxRad F G) (p : Peak G x) {H : Graph n}
    (free : F.Free H) (y : Fin n)
    (off : ∀ i j, i≠y → j≠y → (G.Adj i j ↔ H.Adj i j)) :
    act (adjM H) x y ≤ act (adjM G) x y := by
  have : Nonempty (Fin n) := ⟨y⟩
  have pm : 0 < mass x := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨y,mem_univ _,sq_pos_of_pos (p.pos _)⟩
  have k : energy (adjM H) x ≤ energy (adjM G) x := by
    rw [eigenEnergy p]
    exact (rayleigh (graphNN H) (graphSym H) (fun i => (p.pos i).le) pm).trans
      (mul_le_mul_of_nonneg_right (m.2 H free) pm.le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((rowEnergy y x off) ▸ sub_nonneg.mpr k) (by linarith [p.pos y] : 0 < 2*x y))

theorem rowSum (G : Graph n) (x : Vec (Fin n)) (z : Fin n) :
    act (adjM G) x z = ∑ j ∈ G.neighborFinset z, x j := by
  rw [show G.neighborFinset z = univ.filter (G.Adj z) by ext; simp]
  simp [act,adjM,sum_filter,ite_mul]

theorem useRow (m : maxRad F G) (p : Peak G x) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (size : reserve h (t*n) < (groupAt f i).card) {S : Finset (Fin n)}
    (good : ∀ u ∈ S, u ∉ badSet G f t ∧ f u≠i) (out : y ∉ S) :
    ∑ j ∈ S, x j ≤ act (adjM G) x y := by
  let H := patchRow G y S
  have k := rowMax m p (patchFree m.1 ht hb size good y) y (by
    intro a b na nb
    change G.Adj a b ↔ _ ∧ _
    simp only [ite_eq_right na,ite_eq_right nb]
    exact ⟨fun a => ⟨a.ne,a⟩,And.right⟩)
  have e : H.neighborFinset y = S := by
    ext j
    rw [mem_neighborFinset]
    simp only [H,patchRow,ite_true]
    exact ⟨And.right,fun h => ⟨fun eq => out (eq.symm ▸ h),h⟩⟩
  rw [rowSum,e] at k
  exact k


theorem rowDegree (p : Peak G x) (z : Fin n) : act (adjM G) x z ≤ G.degree z := by
  rw [rowSum]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => p.le j) ?_
  simp

theorem degreeLower (m : maxRad F G) (p : Peak G x) (ht : 0 ≤ t*n)
    (hb : ((badSet G f t).card:ℝ) ≤ 66*t*n)
    (size : ∀ i, reserve h (t*n) < (groupAt f i).card)
    (localB : ∀ z, (innerDeg G f z:ℝ) ≤ reserve h (t*n)) (y : Fin n) :
    rad G ≤ (G.degree y:ℝ) + reserve h (t*n) + 66*t*n + 1 := by
  obtain ⟨z,hz⟩ := p.peak
  let U := hits G f z (f z) ∪ badSet G f t ∪ {y}
  let S := G.neighborFinset z \ U
  have good : ∀ u ∈ S, u ∉ badSet G f t ∧ f u≠f z := by
    intro u hu
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hu
    exact ⟨fun e => b (mem_union_left _ (mem_union_right _ e)),fun e =>
      b (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨a,inGroup.mpr e⟩)))⟩
  have out : y ∉ S := fun e => (Finset.mem_sdiff.mp e).2
    (mem_union_right _ (mem_singleton_self _))
  have k := (useRow m p ht hb (size _) good out).trans (rowDegree p y)
  have cap : (U.card:ℝ) ≤ reserve h (t*n) + 66*t*n + 1 := by
    have u : U.card ≤ (hits G f z (f z)).card + (badSet G f t).card + 1 := by
      have e := card_union_le (hits G f z (f z) ∪ badSet G f t) ({y} : Finset (Fin n))
      rw [card_singleton] at e
      exact e.trans (Nat.add_le_add_right (card_union_le _ _) _)
    refine (show (U.card:ℝ) ≤ (hits G f z (f z)).card + ((badSet G f t).card:ℝ) + 1 from
      by exact_mod_cast u).trans ?_
    exact add_le_add_left (add_le_add (localB z) hb) _
  have cover : G.neighborFinset z ⊆ S ∪ U := by
    intro j hj
    by_cases e : j ∈ U
    · exact mem_union_right _ e
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj,e⟩)
  have u : ∑ j ∈ U, x j ≤ (U.card:ℝ) := by
    exact (sum_le_sum (g:=fun _ => (1:ℝ)) fun j _ => p.le j).trans (by simp)
  have r : ∑ j ∈ G.neighborFinset z, x j ≤ ∑ j ∈ S ∪ U, x j :=
    sum_le_sum_of_subset_of_nonneg cover fun j _ _ => (p.pos _).le
  rw [sum_union (show Disjoint S U from disjoint_left.mpr fun _ e => (Finset.mem_sdiff.mp e).2),
    ←rowSum,p.eqn,hz,mul_one] at r
  linarith

theorem fullCross (m : maxRad F G) (p : Peak G x) (ht : 0 ≤ t*n)
    (size : ∀ i, reserve h (t*n) < (groupAt f i).card)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ t*n)
    (u : Fin n) (hu : u ∈ groupAt f i \ marked G f i) (v : Fin n)
    (hv : v ∉ groupAt f i) : G.Adj u v := by
  have clear (z) : z ∉ badSet G f t := fun h => (clean z).not_gt (mem_filter.mp h).2
  have hb : ((badSet G f t).card:ℝ) ≤ 66*t*n := by
    rw [eq_empty_of_forall_notMem clear,card_empty,Nat.cast_zero]
    linarith
  obtain ⟨mu,nu⟩ := Finset.mem_sdiff.mp hu
  have df : innerDeg G f u = 0 := Nat.eq_zero_of_not_pos fun h =>
    nu (mem_filter.mpr ⟨mu,h⟩)
  let S := univ \ groupAt f i
  have good (z) (hz : z ∈ S) : z ∉ badSet G f t ∧ f z≠i :=
    ⟨clear _,fun e => (Finset.mem_sdiff.mp hz).2 (inGroup.mpr e)⟩
  have k := useRow m p ht hb (size i) good (show u ∉ S from fun h => (Finset.mem_sdiff.mp h).2 mu)
  rw [rowSum] at k
  have sub : G.neighborFinset u ⊆ S := by
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    have g : j ∈ hits G f u (f u) := by rw [inGroup.mp mu]; exact mem_inter.mpr ⟨hj,h⟩
    exact (show 0 < innerDeg G f u from card_pos.mpr ⟨j,g⟩).ne' df
  by_contra no
  have q : 0 < ∑ j ∈ S \ G.neighborFinset u, x j :=
    sum_pos (fun j _ => p.pos j)
      ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨mem_univ _,hv⟩,
        fun h => no ((G.mem_neighborFinset u v).mp h)⟩⟩
  linarith [sum_sdiff (f:=x) sub]


noncomputable def delta (eps : ℝ) := eps^((1:ℝ)/3)

structure Scales (r h n : ℕ) (theta eps : ℝ) : Prop where
  hr : 2 ≤ r
  hn : 4+r ≤ n
  ep : 0 < eps
  big : 1 ≤ eps*n
  slow : (h:ℝ)+1 ≤ Real.sqrt eps*n
  tiny : (300+3*(h:ℝ))*Real.sqrt eps ≤ delta eps
  mid : (80+(h:ℝ))*delta eps < 1/(r:ℝ)
  small : delta eps < theta

theorem scalesEventually (hr : 2 ≤ r) (h : ℕ) (pt : 0 < theta) :
    ∀ᶠ eps : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, Scales r h n theta eps := by
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have cv : Tendsto (fun z : ℝ => z) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have small : Tendsto delta (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    cv.rpow_const_nhds_zero (by norm_num : (0:ℝ) < 1/3)
  have more : Tendsto (fun z : ℝ => z^((1:ℝ)/6)) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    cv.rpow_const_nhds_zero (by norm_num)
  filter_upwards [show ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin,
    small.eventually (eventually_lt_nhds pt),
    small.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < (1/r)/(80+(h:ℝ)))),
    more.eventually (eventually_lt_nhds (by positivity : (0:ℝ) < 1/(300+3*(h:ℝ))))]
    with e pe se me te
  have cvn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4+r),
    cvn.eventually (eventually_ge_atTop (1/e)),
    cvn.eventually (eventually_ge_atTop (((h:ℝ)+1)/Real.sqrt e))]
    with n hn le he
  refine ⟨hr,hn,pe,(div_le_iff₀' pe).mp le,(div_le_iff₀' (by positivity)).mp he,?_,
    (lt_div_iff₀' (by positivity)).mp me,se⟩
  have v : (300+3*(h:ℝ))*e^((1:ℝ)/6) < 1 := (lt_div_iff₀' (by positivity)).mp te
  have p : 0 < delta e := by unfold delta; positivity
  have eq : Real.sqrt e = e^((1:ℝ)/6)*delta e := by
    rw [delta,←Real.rpow_add pe,Real.sqrt_eq_rpow]
    norm_num
  rw [eq,←mul_assoc]
  exact mul_le_of_le_one_left p.le v.le

theorem scaleBounds (q : Scales r h n theta eps) :
    0 < (n:ℝ) ∧ 0 < delta eps ∧ Real.sqrt eps ≤ delta eps ∧
    (reserve h (Real.sqrt eps*n) + 66*Real.sqrt eps*n + 2) +
      reserve h (Real.sqrt eps*n) + 3*Real.sqrt eps*n ≤ delta eps*n := by
  have np : (0:ℝ) < n := by exact_mod_cast (by have := q.hn; omega : 0 < n)
  have dp : 0 < delta eps := Real.rpow_pos_of_pos q.ep _
  have tp : 0 < Real.sqrt eps := Real.sqrt_pos.mpr q.ep
  have s : Real.sqrt eps ≤ delta eps := by
    linarith [q.tiny,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) tp.le]
  refine ⟨np,dp,s,?_⟩
  unfold reserve
  linarith only [q.slow,mul_le_mul_of_nonneg_right q.tiny np.le,
    show 0 ≤ Real.sqrt eps*n by positivity,show 0 ≤ h*(Real.sqrt eps*n) by positivity]

theorem scaleSize (q : Scales r h n theta eps) (eq : nearEq G f eps) (i : Fin r) :
    reserve h (Real.sqrt eps*n) < (groupAt f i).card ∧
    reserve h (delta eps*n) < (groupAt f i).card := by
  obtain ⟨np,dp,s,_⟩ := scaleBounds q
  have le : reserve h (Real.sqrt eps*n) ≤ reserve h (delta eps*n) :=
    add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s np.le)
      (by positivity)) _
  suffices b : reserve h (delta eps*n) < (groupAt f i).card from ⟨le.trans_lt b,b⟩
  unfold reserve
  have u := (abs_lt.mp (eq.2.2 i)).1
  rw [div_eq_mul_one_div] at u
  linarith only [u,mul_le_mul_of_nonneg_right s np.le,q.slow,
    mul_lt_mul_of_pos_right q.mid np,mul_pos dp np]


theorem regularCut (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (b : added F r n a) (an : (a+1)*r < n) :
    poor G r eps=∅ ∧ heavy G f theta=∅ ∧
    ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n := by
  obtain ⟨np,dp,s,lim⟩ := scaleBounds q
  have tp := Real.sqrt_pos.mpr q.ep
  have tn : 0 ≤ Real.sqrt eps*n := (mul_pos tp np).le
  have inn := badBound q.hr q.hn q.big b m p eq q.ep
  have l := innerBound q.hr an b m.1 eq.1 tn inn
  have d := degreeLower m p tn inn (fun i => (scaleSize q eq i).1) l
  have nr : (4:ℝ)+r ≤ n := by exact_mod_cast q.hn
  have low : (1-1/(r:ℝ))*n - 1 ≤ rad G := by
    apply le_trans _ (lowerBound q.hr (by have := q.hn; omega) b m)
    have u : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith [show 0 ≤ 2*(a:ℝ)/n by positivity]
  have ns : 0 ≤ reserve h (Real.sqrt eps*n) := by unfold reserve; positivity
  refine ⟨eq_empty_of_forall_notMem ?_,eq_empty_of_forall_notMem ?_,?_⟩
  · intro z hz
    have u : (G.degree z:ℝ) ≤ (1-1/(r:ℝ)-3*r*delta eps)*n := (mem_filter.mp hz).2
    have rr : (2:ℝ) ≤ r := by exact_mod_cast q.hr
    linarith only [u,d z,low,lim,ns,tn,mul_pos dp np,mul_le_mul_of_nonneg_right rr (mul_pos dp np).le]
  · intro z hz
    have u := (mem_filter.mp hz).2
    linarith only [u,l z,lim,ns,tn,mul_lt_mul_of_pos_right q.small np,mul_pos dp np]
  intro z
  have c : ((loss G f z).card:ℝ) + G.degree z + (groupAt f (f z)).card =
      (n:ℝ) + innerDeg G f z := by exact_mod_cast degreeDeficit G f z
  have u := (abs_lt.mp (eq.2.2 (f z))).1
  rw [div_eq_mul_one_div] at u
  linarith only [c,u,d z,l z,low,lim]

def classMin (K : ℕ) := 100*(K+1)^2

theorem applyCut {P : ∀ n r : ℕ, ℕ → Graph n → Division n r → ℝ → ℝ → Prop}
    (test : ∀ {r h n a : ℕ} {G : Graph n} {F : Graph h} {f : Division n r}
      {eps theta : ℝ} {x : Vec (Fin n)},
      Scales r h n theta eps → nearEq G f eps → maxRad F G → Peak G x → added F r n a →
      (2*(a+1))*r*r < n → classMin (r*(2*a))*2*r < n → poor G r eps=∅ → heavy G f theta=∅ →
      (∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n) → P n r a G f theta eps) :
    cutCase P := by
  intro r h hr F C reg chromatic
  filter_upwards with l
  intro _
  filter_upwards [show ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin]
    with theta pt
  intro _
  filter_upwards [scalesEventually hr h pt] with eps scales
  intro _
  filter_upwards [scales,prove_claim_10 r h hr F C reg chromatic,
    eventually_gt_atTop (2*(C+1)*r*r),eventually_gt_atTop (classMin (r*(2*C))*2*r)]
      with n q conn big huge
  intro a ac b G m f eq
  obtain ⟨x,p⟩ := getPeak (conn a ac b G m)
  have an : 2*(a+1)*r*r < n := lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by omega))) big
  have small : 2*(a+1)*r < n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) an
  have a1 : (a+1)*r < n := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) small
  obtain ⟨poorE,heavyE,clean⟩ := regularCut q eq m p b a1
  have size : classMin (r*(2*a))*2*r < n := lt_of_le_of_lt (by unfold classMin; gcongr) huge
  exact test q eq m p b an size poorE heavyE clean



-- Place selected vertices into their own residue classes in a balanced graph
-- of the SAME order n. The extremal excess a is allowed to depend on n.
theorem place (f : Division n r) (V : Finset (Fin n)) (size : V.card*r < n) :
    ∃ e : Equiv.Perm (Fin n), ∀ z ∈ V, (e z).val % r = (f z).val := by
  let q := Fintype.equivFin V
  let j (z : V) : Fin n := ⟨(f z).val + (q z).val*r,by
    have k : (q z).val < V.card := (q z).isLt.trans_eq (Fintype.card_coe V)
    have a := (Nat.mul_le_mul_right r k).trans_lt size
    rw [Nat.succ_mul] at a
    have := (f z).isLt
    omega⟩
  have res (z : V) : (j z).val % r = (f z).val := by
    simp [j,Nat.mod_eq_of_lt (f z).isLt]
  have inj : Function.Injective j := by
    intro z w eq
    have d : (f z).val = (f w).val := by rw [←res,←res,eq]
    have t : (f z).val + (q z).val*r = (f w).val + (q w).val*r := congrArg Fin.val eq
    rw [d] at t
    have rp : 0 < r := by have := (f z).isLt; omega
    exact q.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right rp (Nat.add_left_cancel t)))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair (fun z : V => z.val) j
    (fun _ _ h => Subtype.ext h) inj
  exact ⟨e,fun z hz => by rw [show e z=j ⟨z,hz⟩ from he ⟨z,hz⟩]; exact res _⟩

def implant (G : Graph n) (r : ℕ) (V : Finset (Fin n)) (e : Equiv.Perm (Fin n)) :
    Graph n where
  Adj u v := if e.symm u ∈ V ∧ e.symm v ∈ V then G.Adj (e.symm u) (e.symm v)
    else (turanGraph n r).Adj u v
  symm := by
    constructor
    intro i j h
    split_ifs at h ⊢ <;> first | exact SimpleGraph.Adj.symm h | grind
  loopless := by constructor; simp

theorem implantFree (free : F.Free G) (hr : 2 ≤ r) (ht : 0 ≤ t*n)
    (size : ∀ i, reserve h (t*n) < (groupAt f i).card)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ t*n)
    {V : Finset (Fin n)} {e : Equiv.Perm (Fin n)}
    (lab : ∀ z ∈ V, (e z).val % r = (f z).val) :
    F.Free (implant G r V e) := by
  rintro ⟨c⟩
  let g := fun i => e.symm (c i)
  let col := fun i => (⟨(c i).val % r,Nat.mod_lt _ (by omega)⟩ : Fin r)
  let M := univ.filter fun i => g i ∈ V
  have inM (i) : i ∈ M ↔ g i ∈ V := by simp [M]
  have src (i j) (a : F.Adj i j) :
      if g i ∈ V ∧ g j ∈ V then G.Adj (g i) (g j) else (turanGraph n r).Adj (c i) (c j) :=
    c.toHom.map_rel a
  have cross (i j) (nj : j ∉ M) (a : F.Adj i j) : col i ≠ col j := by
    have u := src i j a
    rw [ite_eq_right (fun h => nj ((inM j).mpr h.2))] at u
    exact fun eq => (turanGraph_adj.mp u) (congrArg Fin.val eq)
  have clear (z) : z ∉ badSet G f t := fun h => (clean z).not_gt (mem_filter.mp h).2
  have hb : ((badSet G f t).card:ℝ) ≤ 66*t*n := by
    rw [eq_empty_of_forall_notMem clear,card_empty,Nat.cast_zero]
    linarith
  apply free
  refine growCopy f ht hb M g (fun i => groupAt f (col i))
    (fun i _ => size _) ?_ ?_ ?_
  · intro i mi j mj
    refine ⟨fun h => c.injective' (e.symm.injective h),fun a => ?_⟩
    have u := src i j a
    rwa [ite_eq_left (And.intro ((inM i).mp mi) ((inM j).mp mj))] at u
  · intro i mi j mj a z mz
    have u : col i=f (g i) := by
      apply Fin.ext
      have h := lab _ ((inM i).mp mi)
      simpa [col,g] using h
    exact Or.inr ⟨clear _,by rw [inGroup.mp mz,←u]; exact cross _ _ mj a⟩
  intro i _ j mj a u mu z mz
  rw [inGroup.mp mu,inGroup.mp mz]
  exact cross _ _ mj a


noncomputable def partsEdges (G : Graph n) (S : Finset (Fin n)) :=
  G.edgeFinset.filter fun e => ∀ z ∈ e, z ∈ S

noncomputable def endpoints (B : Finset (Sym2 (Fin n))) := B.biUnion Sym2.toFinset

theorem endsBound (B : Finset (Sym2 (Fin n))) : (endpoints B).card ≤ 2*B.card := by
  apply card_biUnion_le.trans
  rw [mul_comm,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun b _ => by rw [Sym2.card_toFinset]; split <;> norm_num

theorem pairEnds {B : Finset (Sym2 (Fin n))} {u v : Fin n} (m : s(u,v) ∈ B) :
    u ∈ endpoints B ∧ v ∈ endpoints B :=
  ⟨mem_biUnion.mpr ⟨_,m,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩,
   mem_biUnion.mpr ⟨_,m,Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)⟩⟩

theorem internalPay (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (b : added F r n a) (an : 2*(a+1)*r*r < n)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n)
    (i : Fin r) : inside G (groupAt f i) ≤ a := by
  let S := groupAt f i
  by_contra! gt
  obtain ⟨B,sub,c⟩ := exists_subset_card_eq (show a+1 ≤ (partsEdges G S).card from gt)
  let V := endpoints B
  have sz : V.card*r < n := by
    have u := endsBound B
    rw [c] at u
    have k : 2*(a+1)*r < n := lt_of_le_of_lt
      (Nat.le_mul_of_pos_right _ (by have := q.hr; omega)) an
    exact (Nat.mul_le_mul_right r u).trans_lt k
  obtain ⟨e,lab⟩ := place f V sz
  have tag (u) (mu : u ∈ V) : (e u).val % r = i.val := by
    obtain ⟨a,ma,t⟩ := mem_biUnion.mp mu
    rw [lab _ mu,inGroup.mp ((mem_filter.mp (sub ma)).2 _ (Sym2.mem_toFinset.mp t))]
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  let H := implant G r V e
  have free : F.Free H :=
    implantFree m.1 q.hr ht (fun i => (scaleSize q eq i).2) clean lab
  have includeT : turanGraph n r ≤ H := by
    intro u v E
    change if e.symm u ∈ V ∧ e.symm v ∈ V then _ else _
    split
    · next h =>
        have k := (tag _ h.1).trans (tag _ h.2).symm
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
        exact ((turanGraph_adj.mp E) k).elim
    · exact E
  have big : B.card ≤ (H.edgeFinset \ (turanGraph n r).edgeFinset).card := by
    refine card_le_card_of_injOn (Sym2.map e) ?_ (Sym2.map.injective e.injective).injOn
    intro d
    induction d using Sym2.inductionOn with
    | _ u v =>
      intro md
      obtain ⟨mu,mv⟩ := pairEnds md
      have a : G.Adj u v := (G.mem_edgeSet).mp
        (mem_edgeFinset.mp (mem_filter.mp (sub md)).1)
      rw [Sym2.map_mk]
      apply Finset.mem_sdiff.mpr
      rw [mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet]
      constructor
      · simp [H,implant,V,mu,mv,a]
      · exact fun s => (turanGraph_adj.mp s) ((tag _ mu).trans (tag _ mv).symm)
  have small := addedCap b free includeT
  omega

theorem markedBound (G : Graph n) (f : Division n r) (i : Fin r) :
    (marked G f i).card ≤ 2*inside G (groupAt f i) := by
  let B := partsEdges G (groupAt f i)
  refine (card_le_card ?_).trans (endsBound B)
  intro z hz
  obtain ⟨m,d⟩ := mem_filter.mp hz
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hits G f z (f z)).card from d)
  obtain ⟨zy,fy⟩ := inHits.mp hy
  have e : s(z,y) ∈ B := by
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr (G.mem_edgeSet.mpr zy),?_⟩
    intro u hu
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact m
    exact inGroup.mpr (fy.trans (inGroup.mp m))
  exact (pairEnds e).1


theorem transferDiff (G : Graph n) (f : Division n r)
    {V : Finset (Fin n)} {e : Equiv.Perm (Fin n)}
    (lab : ∀ z ∈ V, (e z).val % r = (f z).val)
    (ends : ∀ u v, G.Adj u v → f u=f v → u ∈ V) :
    (G.edgeFinset \ (skeleton f).edgeFinset).card ≤
        ((implant G r V e).edgeFinset \ (turanGraph n r).edgeFinset).card ∧
      ((turanGraph n r).edgeFinset \ (implant G r V e).edgeFinset).card ≤
        ((skeleton f).edgeFinset \ G.edgeFinset).card := by
  have tags (u v) (m : u ∈ V) (k : v ∈ V) :
      (turanGraph n r).Adj (e u) (e v) ↔ f u ≠ f v := by
    rw [turanGraph_adj,lab u m,lab v k,ne_eq,ne_eq,Fin.ext_iff]
  constructor
  · refine card_le_card_of_injOn (Sym2.map e) ?_ (Sym2.map.injective e.injective).injOn
    intro d
    induction d using Sym2.inductionOn with
    | _ u v =>
      intro h
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
      have adj := G.mem_edgeSet.mp (mem_edgeFinset.mp a)
      have same : f u=f v := by
        by_contra no
        exact b (mem_edgeFinset.mpr ((skeleton f).mem_edgeSet.mpr no))
      have m := ends _ _ adj same
      have k := ends _ _ adj.symm same.symm
      rw [Sym2.map_mk]
      apply Finset.mem_sdiff.mpr
      rw [mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet,tags _ _ m k]
      exact ⟨by simp [implant,m,k,adj],not_not.mpr same⟩
  refine card_le_card_of_injOn (Sym2.map e.symm) ?_ (Sym2.map.injective e.symm.injective).injOn
  intro d
  induction d using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨u,rfl⟩ := e.surjective u
    obtain ⟨v,rfl⟩ := e.surjective v
    intro h
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp h
    have adj := (turanGraph n r).mem_edgeSet.mp (mem_edgeFinset.mp a)
    rw [mem_edgeFinset,mem_edgeSet] at b
    simp only [implant,Equiv.symm_apply_apply] at b
    have s : u ∈ V ∧ v ∈ V := by
      by_contra no
      exact b (ite_eq_right no ▸ adj)
    rw [ite_eq_left s] at b
    rw [Sym2.map_mk,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    apply Finset.mem_sdiff.mpr
    rw [mem_edgeFinset,mem_edgeSet,mem_edgeFinset,mem_edgeSet]
    exact ⟨(tags _ _ s.1 s.2).mp adj,b⟩

theorem countDiff (b : added F r n a) {H : Graph n} (free : F.Free H) :
    (H.edgeFinset \ (turanGraph n r).edgeFinset).card ≤
      a + ((turanGraph n r).edgeFinset \ H.edgeFinset).card := by
  obtain ⟨Q,k⟩ := b.1
  obtain ⟨T,z,_,e⟩ := b.2 Q k
  rw [edgeTuran z] at e
  have le := k.2 H free
  rw [e,edgeCount] at le
  have x := card_sdiff_add_card_inter H.edgeFinset (turanGraph n r).edgeFinset
  have y := card_sdiff_add_card_inter (turanGraph n r).edgeFinset H.edgeFinset
  rw [inter_comm] at y
  change H.edgeFinset.card ≤ (turanGraph n r).edgeFinset.card + a at le
  omega


theorem insideBoundMain1 : Audit.A8428.claim_18 := by
  apply applyCut
  intro r h n a G F f eps theta x q eq m _ b an _ _ _ clean
  let V := univ.biUnion (marked G f)
  have total : V.card ≤ r*(2*a) := by
    refine card_biUnion_le.trans ?_
    have s (i) := (markedBound G f i).trans (Nat.mul_le_mul_left 2 (internalPay q eq m b an clean i))
    simpa using sum_le_sum (s:=univ) (fun i _ => s i)
  have sz : V.card*r < n := by
    have k : V.card ≤ 2*(a+1)*r := by rw [mul_comm] at total; nlinarith
    exact (Nat.mul_le_mul_right r k).trans_lt an
  obtain ⟨e,lab⟩ := place f V sz
  have ends (u v) (a : G.Adj u v) (same : f u=f v) : u ∈ V := by
    refine mem_biUnion.mpr ⟨f u,mem_univ _,mem_filter.mpr ⟨inGroup.mpr rfl,?_⟩⟩
    exact card_pos.mpr (show (hits G f u (f u)).Nonempty from ⟨v,inHits.mpr ⟨a,same.symm⟩⟩)
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  have free := implantFree m.1 q.hr ht (fun i => (scaleSize q eq i).2) clean lab
  obtain ⟨u,v⟩ := transferDiff G f lab ends
  exact u.trans ((countDiff b free).trans (Nat.add_le_add_left v _))


variable {K : ℕ} {V : Finset (Fin n)}

theorem ordinary (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (b : added F r n a) (an : 2*(a+1)*r*r < n)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n) :
    ∃ V : Finset (Fin n), V.card ≤ r*(2*a) ∧
      ∀ u ∉ V, ∀ v, (G.Adj u v ↔ f u ≠ f v) := by
  let V := univ.biUnion (marked G f)
  refine ⟨V,?_,?_⟩
  · refine card_biUnion_le.trans ?_
    have s (i) := (markedBound G f i).trans (Nat.mul_le_mul_left 2 (internalPay q eq m b an clean i))
    simpa using sum_le_sum (s:=univ) (fun i _ => s i)
  intro u hu v
  constructor
  · intro E same
    apply hu
    refine mem_biUnion.mpr ⟨f u,mem_univ _,mem_filter.mpr ⟨inGroup.mpr rfl,?_⟩⟩
    exact card_pos.mpr (show (hits G f u (f u)).Nonempty from ⟨v,inHits.mpr ⟨E,same.symm⟩⟩)
  intro ne
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  exact fullCross m p ht (fun i => (scaleSize q eq i).2) clean u
    (Finset.mem_sdiff.mpr ⟨inGroup.mpr rfl,fun h => hu (mem_biUnion.mpr
      ⟨f u,mem_univ _,h⟩)⟩) v (fun h => ne (inGroup.mp h).symm)

theorem largeClasses (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (huge : classMin K*2*r < n) (i : Fin r) : classMin K < (groupAt f i).card := by
  obtain ⟨np,dp,s,_⟩ := scaleBounds q
  have rp : (0:ℝ) < r := by exact_mod_cast (by have := q.hr; omega : 0 < r)
  have big : (classMin K:ℝ)*2 < n/(r:ℝ) :=
    (lt_div_iff₀ rp).mpr (by exact_mod_cast huge)
  have u := (abs_lt.mp (eq.2.2 i)).1
  rw [div_eq_mul_one_div] at u big
  have sz : 6*Real.sqrt eps < 1/(r:ℝ) :=
    by linarith only [q.mid,dp,s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) dp.le]
  exact_mod_cast (show (classMin K:ℝ) < (groupAt f i).card by
    linarith only [big,u,mul_lt_mul_of_pos_right sz np])

theorem radHalf (q : Scales r h n theta eps) (m : maxRad F G) (b : added F r n a) :
    (n:ℝ)/2-1 ≤ rad G := by
  have np := (scaleBounds q).1
  have nr : (4:ℝ)+r ≤ n := by exact_mod_cast q.hn
  have rr : (2:ℝ) ≤ r := by exact_mod_cast q.hr
  apply le_trans _ (lowerBound q.hr (by have := q.hn; omega) b m)
  have u : (r:ℝ)/(4*n) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith only [u,show 0 ≤ 2*(a:ℝ)/n by positivity,
    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) rr) np.le]

theorem baseRow (x : Vec (Fin n)) (u : Fin n) (mu : u ∈ groupAt f i) :
    act (adjM (skeleton f)) x u = (∑ v, x v) - ∑ v ∈ groupAt f i, x v := by
  have e : (skeleton f).neighborFinset u = univ \ groupAt f i := by
    ext v
    rw [mem_neighborFinset]
    simp [skeleton,inGroup,inGroup.mp mu,ne_comm]
  rw [rowSum,e]
  exact eq_sub_of_add_eq (sum_sdiff (subset_univ _))

theorem ordinaryEq (p : Peak G x) (u : Fin n) (mu : u ∈ groupAt f i)
    (ord : ∀ v, G.Adj u v ↔ f u ≠ f v) :
    rad G*x u = (∑ v, x v) - ∑ v ∈ groupAt f i, x v := by
  rw [←p.eqn,←baseRow x u mu]
  apply sum_congr rfl
  intro v _
  by_cases hv : f u = f v <;> simp [adjM,ord,skeleton,hv]


theorem classEqs (p : Peak G x)
    (vsize : V.card ≤ K) (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (i : Fin r) :
    |rad G*(∑ u ∈ groupAt f i, x u) -
      (groupAt f i).card*((∑ v, x v) - ∑ v ∈ groupAt f i, x v)| ≤ (K:ℝ)^2 := by
  have step (u : Fin n) (mu : u ∈ groupAt f i) :
      |rad G*x u - ((∑ v, x v) - ∑ v ∈ groupAt f i, x v)| ≤
      if u ∈ V then (K:ℝ) else 0 := by
    by_cases hu : u ∈ V
    · rw [ite_eq_left hu,←p.eqn,←baseRow x u mu,act,act,←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ v, if v ∈ V then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro v _
          by_cases mv : v ∈ V
          · rw [ite_eq_left mv]
            unfold adjM
            split_ifs <;> simp [abs_of_pos (p.pos v),p.le]
          have hv : G.Adj u v ↔ f u ≠ f v :=
            ⟨fun e => (ord v mv u).mp e.symm |>.symm,
              fun ne => ((ord v mv u).mpr ne.symm).symm⟩
          by_cases e : f u=f v <;> simp [adjM,skeleton,hv,e,mv]
        _ ≤ (K:ℝ) := by
          rw [←sum_filter]
          simpa using (show (V.card:ℝ) ≤ K by exact_mod_cast vsize)
    simp [hu,ordinaryEq p u mu (ord u hu)]
  have sub : (groupAt f i).filter (fun v => v ∈ V) ⊆ V := fun _ m => (mem_filter.mp m).2
  have l : (((groupAt f i).filter (fun v => v ∈ V)).card:ℝ) ≤ K :=
    by exact_mod_cast (card_le_card sub).trans vsize
  have k := (abs_sum_le_sum_abs _ _).trans (sum_le_sum step)
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at k
  exact k.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right l (by positivity))

theorem balanceGain {R A I J T M N U k : ℝ}
    (pa : 0 < A) (pk : 0 ≤ k) (pr : 100*(k+1)^2 < R)
    (um : 40*k^2 < U) (jm : 0 ≤ N) (mn : N+2 ≤ M)
    (mr : M ≤ 3*R) (nr : N ≤ R) (rt : R ≤ T)
    (base : R*A = T-I)
    (fi : |R*I - M*(T-I)| ≤ k^2)
    (fj : |R*J - N*(T-J)| ≤ k^2) :
    0 < U*A + 2*R*((T-(A+J))-R*A) := by
  have rp : 0 < R := by linarith only [pr,sq_nonneg (k+1)]
  have small : k^2 < R^2/2 := by
    have big : 2*k < R := by linarith only [pr,sq_nonneg k,pk]
    nlinarith only [sq_nonneg k,mul_lt_mul_of_pos_left big rp,
      mul_le_mul_of_nonneg_left big.le pk]
  have lower : 1/8 ≤ A := by
    apply le_of_mul_le_mul_left _ (show 0 < R^2 from sq_pos_of_pos rp)
    rw [←base] at fi
    linarith only [small,(abs_le.mp fi).2,congrArg (R*·) base,
      mul_le_mul_of_nonneg_left rt rp.le,
      mul_le_mul_of_nonneg_right mr (mul_pos rp pa).le]
  let D := (T-(A+J))-R*A
  have estimate : -2*k^2 ≤ (R+N)*D := by
    have k1 : 0 ≤ (M-N-2)*(R*A) := mul_nonneg (by linarith) (mul_pos rp pa).le
    unfold D
    linarith only [(abs_le.mp fi).1,(abs_le.mp fj).2,congrArg (M*·) base,
      congrArg (R*·) base,k1,mul_le_mul_of_nonneg_right nr pa.le]
  have bound : -2*k^2 ≤ R*D := by
    rcases le_total 0 D with dp|dp
    · exact le_trans (by nlinarith [sq_nonneg k]) (mul_nonneg rp.le dp)
    linarith only [estimate,mul_nonpos_of_nonneg_of_nonpos jm dp]
  change 0 < U*A + 2*R*D
  linarith only [bound,mul_lt_mul_of_pos_right um pa,
    mul_le_mul_of_nonneg_left lower (sq_nonneg k),sq_nonneg k]

theorem extraEnergy (H : Graph n) (x d : Vec (Fin n)) (dp : ∀ i, 0 ≤ d i) :
    energy (adjM H) x + (∑ i, 2*d i*act (adjM H) x i) ≤
    energy (adjM H) (fun i => x i + d i) := by
  have cross : (∑ i, x i * act (adjM H) d i) = ∑ i, d i * act (adjM H) x i := by
    simp only [act,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [graphSym H j]; ring
  have add (u) : act (adjM H) (fun i => x i + d i) u = act (adjM H) x u + act (adjM H) d u := by
    simp only [act,mul_add,sum_add_distrib]
  have pos (u) : 0 ≤ act (adjM H) d u :=
    sum_nonneg fun i _ => mul_nonneg (graphNN H _ _) (dp _)
  have split : (∑ i, 2*d i*act (adjM H) x i) =
      (∑ i, d i * act (adjM H) x i) + ∑ i, x i * act (adjM H) d i := by
    rw [cross,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [split,energy,energy,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [add]
  linarith only [mul_nonneg (dp i) (pos i)]


theorem moveGain (m : maxRad F G) (p : Peak G x) (rp : 0 < rad G)
    {H : Graph n} (free : F.Free H) (y : Fin n)
    (off : ∀ i j, i≠y → j≠y → (G.Adj i j ↔ H.Adj i j))
    (O : Finset (Fin n))
    (more : ∀ i ∈ O, act (adjM H) x i = rad G*x i + x y) :
    O.card*x y + 2*rad G*(act (adjM H) x y-rad G*x y) ≤ 0 := by
  have : Nonempty (Fin n) := ⟨y⟩
  let d (i : Fin n) := if i ∈ O then x y / rad G else (0:ℝ)
  let w (i) := x i + d i
  have dp (i) : 0 ≤ d i := by unfold d; split; exact (div_pos (p.pos y) rp).le; exact le_rfl
  have wp (i) : 0 < w i := add_pos_of_pos_of_nonneg (p.pos i) (dp i)
  have pm : 0 < mass w := sum_pos' (fun _ _ => sq_nonneg _)
    ⟨y,mem_univ _,sq_pos_of_pos (wp _)⟩
  have k : energy (adjM H) w ≤ rad G*mass w := by
    exact (rayleigh (graphNN H) (graphSym H) (fun i => (wp i).le) pm).trans
      (mul_le_mul_of_nonneg_right (m.2 H free) pm.le)
  have diff := rowEnergy y x off
  rw [eigenEnergy p,p.eqn] at diff
  have step (i) : 2*d i*act (adjM H) x i - rad G*(w i^2) + rad G*(x i^2) =
      if i ∈ O then x y*(x y / rad G) else 0 := by
    unfold w d
    by_cases hi : i ∈ O
    · rw [ite_eq_left hi,ite_eq_left hi,more _ hi]
      field_simp
      ring
    simp [hi]
  have changeEq : (∑ i, 2*d i*act (adjM H) x i) - rad G*mass w + rad G*mass x =
      O.card*(x y*(x y/rad G)) := by
    unfold mass
    rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    simp_rw [step]
    rw [←sum_filter]
    simp
  have bound : O.card*(x y*(x y/rad G)) + 2*x y*(act (adjM H) x y-rad G*x y) ≤ 0 :=
    by linarith only [diff,changeEq,(extraEnergy H x d dp).trans k]
  apply le_of_mul_le_mul_left _ (p.pos y)
  rw [mul_zero]
  linarith only [mul_le_mul_of_nonneg_left bound rp.le,
    congrArg (fun v => (O.card:ℝ)*x y*v) (mul_div_cancel₀ (x y) rp.ne')]

theorem swapBound (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (rp : 0 < rad G)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n)
    {j : Fin r} (ne : i≠j) (yi : y ∈ groupAt f i)
    (ord : ∀ v, G.Adj y v ↔ f y ≠ f v)
    (O : Finset (Fin n)) (old : ∀ u ∈ O, u ∈ groupAt f i ∧ u≠y) :
    O.card*x y + 2*rad G*(((∑ u, x u) - (x y + ∑ u ∈ groupAt f j, x u))-rad G*x y) ≤ 0 := by
  have ht := (mul_pos (scaleBounds q).2.1 (scaleBounds q).1).le
  have clear (z) : z ∉ badSet G f (delta eps) := fun h => (clean z).not_gt (mem_filter.mp h).2
  have hb : ((badSet G f (delta eps)).card:ℝ) ≤ 66*delta eps*n := by
    rw [eq_empty_of_forall_notMem clear,card_empty,Nat.cast_zero]
    linarith
  let S := univ \ insert y (groupAt f j)
  have out : y ∉ S := fun h => (Finset.mem_sdiff.mp h).2 (mem_insert_self ..)
  have good (u) (mu : u ∈ S) : u ∉ badSet G f (delta eps) ∧ f u ≠ j :=
    ⟨clear _,fun e => (Finset.mem_sdiff.mp mu).2 (mem_insert_of_mem (inGroup.mpr e))⟩
  let H := patchRow G y S
  have free : F.Free H := patchFree m.1 ht hb (scaleSize q eq j).2 good y
  have off (u v) (uy : u≠y) (vy : v≠y) : G.Adj u v ↔ H.Adj u v := by
    change G.Adj u v ↔ _ ∧ _
    simp only [ite_eq_right uy,ite_eq_right vy]
    exact ⟨fun a => ⟨a.ne,a⟩,And.right⟩
  have more (u) (mu : u ∈ O) : act (adjM H) x u = rad G*x u + x y := by
    obtain ⟨ui,uy⟩ := old u mu
    have us : u ∈ S := Finset.mem_sdiff.mpr ⟨mem_univ _,fun a =>
      (mem_insert.mp a).elim uy fun uj => ne ((inGroup.mp ui).symm.trans (inGroup.mp uj))⟩
    have nn : y ∉ G.neighborFinset u := by
      rw [mem_neighborFinset]
      exact fun e => (ord u).mp e.symm ((inGroup.mp yi).trans (inGroup.mp ui).symm)
    have e : H.neighborFinset u = insert y (G.neighborFinset u) := by
      ext v
      by_cases vy : v=y
      · subst v; rw [mem_neighborFinset]; simp [H,patchRow,uy,us]
      simp [vy,off u v uy vy]
    rw [←p.eqn,rowSum,rowSum,e,sum_insert nn,add_comm]
  have move := moveGain m p rp free y off O more
  have e : H.neighborFinset y = S := by
    ext u
    rw [mem_neighborFinset]
    simp only [H,patchRow,ite_true]
    exact ⟨And.right,fun h => ⟨fun eq => out (eq.symm ▸ h),h⟩⟩
  have yj : y ∉ groupAt f j := fun b => ne ((inGroup.mp yi).symm.trans (inGroup.mp b))
  have exactRow : act (adjM H) x y = (∑ u, x u) - (x y + ∑ u ∈ groupAt f j, x u) := by
    rw [rowSum,e,←sum_insert yj]
    exact eq_sub_of_add_eq (sum_sdiff (subset_univ _))
  rwa [exactRow] at move


theorem balanceBoundMain1 : Audit.A8428.claim_19 := by
  apply applyCut
  intro r h n a G F f eps theta x q eq m p b an huge _ _ clean i j
  by_contra! gt
  have ne : i≠j := by rintro rfl; omega
  obtain ⟨V,vsize,ord⟩ := ordinary q eq m p b an clean
  let K := r*(2*a)
  have low := radHalf q m b
  have cardAdd : (groupAt f i).card + (groupAt f j).card ≤ n := by
    have dis : Disjoint (groupAt f i) (groupAt f j) := Finset.disjoint_left.mpr
      (fun _ hi hj => ne ((inGroup.mp hi).symm.trans (inGroup.mp hj)))
    rw [←card_union_of_disjoint dis]
    simpa using card_le_univ (groupAt f i ∪ groupAt f j)
  have addR : ((groupAt f i).card:ℝ) + (groupAt f j).card ≤ n := by exact_mod_cast cardAdd
  have gap : ((groupAt f j).card:ℝ)+2 ≤ (groupAt f i).card := by
    exact_mod_cast (by omega : (groupAt f j).card+2 ≤ (groupAt f i).card)
  have nr : ((groupAt f j).card:ℝ) ≤ rad G := by linarith only [addR,gap,low]
  have bound : 100*((K:ℝ)+1)^2 < rad G := by
    apply lt_of_lt_of_le _ nr
    have big := largeClasses q eq huge j
    unfold classMin at big
    exact_mod_cast big
  have rp : 0 < rad G := by linarith only [bound,sq_nonneg ((K:ℝ)+1)]
  have mr : ((groupAt f i).card:ℝ) ≤ 3*rad G := by
    linarith only [gap,nr,Nat.cast_nonneg (α:=ℝ) K,sq_nonneg (K:ℝ),bound,addR,low,
      Nat.cast_nonneg (α:=ℝ) (groupAt f j).card]
  have rt : rad G ≤ ∑ i, x i := by
    obtain ⟨z,hz⟩ := p.peak
    rw [←mul_one (rad G),←hz,←p.eqn]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (p.pos _).le
      (by unfold adjM; split <;> norm_num)
  let W := groupAt f i \ V
  have count : 40*K^2+1 < W.card := by
    have big : classMin K < (groupAt f i).card := largeClasses q eq huge i
    unfold classMin at big
    have vb : (groupAt f i ∩ V).card ≤ K := (card_le_card inter_subset_right).trans vsize
    have sum : W.card + (groupAt f i ∩ V).card = (groupAt f i).card :=
      card_sdiff_add_card_inter _ _
    nlinarith only [big,vb,sum]
  obtain ⟨y,my⟩ := card_pos.mp (by omega : 0 < W.card)
  obtain ⟨yi,yv⟩ := Finset.mem_sdiff.mp my
  let O := W.erase y
  have os : 40*(K:ℝ)^2 < O.card := by
    exact_mod_cast (by unfold O; rw [card_erase_of_mem my]; omega : 40*K^2 < O.card)
  have old (u) (mu : u ∈ O) : u ∈ groupAt f i ∧ u≠y := by
    obtain ⟨uy,wu⟩ := mem_erase.mp mu
    exact ⟨(Finset.mem_sdiff.mp wu).1,uy⟩
  exact (swapBound q eq m p rp clean ne yi (ord y yv) O old).not_gt
    (balanceGain (p.pos y) (Nat.cast_nonneg K) bound os (Nat.cast_nonneg _) gap
      mr nr rt (ordinaryEq p y yi (ord y yv)) (classEqs p vsize ord i) (classEqs p vsize ord j))


theorem equalAdj1E (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (i j : Fin n) (off : ¬(i ∈ V ∧ j ∈ V)) :
    adjM G i j = adjM (skeleton f) i j := by
  have k : G.Adj i j ↔ f i ≠ f j := by
    by_cases h : i ∈ V
    · rw [G.adj_comm,ord j (fun e => off ⟨h,e⟩),ne_comm]
    exact ord i h j
  by_cases e : f i=f j <;> simp [adjM,k,skeleton,e]

theorem negCenter1E (hr : 2 ≤ r) (size : V.card ≤ K)
    (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (y : Vec (Fin n)) (yz : ∑ i, y i = 0) :
    energy (adjM G) y ≤ K*mass y := by
  have neg := across f hr y
  rw [yz,zero_pow (by decide : 2≠0),mul_zero] at neg
  have step (i j : Fin n) :
      y i*(adjM G i j*y j) - y i*(adjM (skeleton f) i j*y j) ≤
        if i ∈ V then (if j ∈ V then |y i| * |y j| else 0) else 0 := by
    by_cases both : i ∈ V ∧ j ∈ V
    · rw [ite_eq_left both.1,ite_eq_left both.2,←abs_mul]
      unfold adjM
      split_ifs <;> simp only [one_mul,zero_mul,mul_zero,sub_self,sub_zero,zero_sub] <;>
        first | exact le_abs_self _ | exact neg_le_abs _ | exact abs_nonneg _
    rw [equalAdj1E ord i j both,sub_self]
    split_ifs <;> positivity
  have lift : energy (adjM G) y - energy (adjM (skeleton f)) y ≤
      (∑ i ∈ V, |y i|)^2 := by
    simp only [energy,act,mul_sum,←sum_sub_distrib]
    have k := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => step i j
    simpa [sum_ite_mem,←mul_sum,←sum_mul,sq] using k
  have c := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun i => |y i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at c
  have m : ∑ i ∈ V, y i^2 ≤ mass y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  exact le_trans (by linarith only [lift,neg]) (c.trans
    (mul_le_mul (by exact_mod_cast size) m (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))


theorem degDiff1E (size : V.card ≤ K) (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (i : Fin n) :
    |(G.degree i:ℝ)-((n:ℝ)-(groupAt f (f i)).card)| ≤ if i ∈ V then (K:ℝ) else 0 := by
  have e : ((skeleton f).degree i:ℝ) = (n:ℝ) - (groupAt f (f i)).card := by
    simpa [act,degRow] using baseRow (fun _ => 1) i ((inGroup (f:=f)).mpr rfl)
  rw [←e,←degRow,←degRow,←sum_sub_distrib]
  by_cases hi : i ∈ V
  · rw [ite_eq_left hi]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, if j ∈ V then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro j _
        by_cases hj : j ∈ V
        · rw [ite_eq_left hj]
          unfold adjM
          split_ifs <;> norm_num
        rw [equalAdj1E ord i j (fun a => hj a.2)]
        simp [hj]
      _ ≤ (K:ℝ) := by
        rw [←sum_filter]
        simpa using (show (V.card:ℝ) ≤ K by exact_mod_cast size)
  simp only [fun j => equalAdj1E ord i j (fun a => hi a.1),sub_self,sum_const_zero,abs_zero,
    ite_eq_right hi,le_refl]

theorem degVariance1E (hr : 2 ≤ r) (size : V.card ≤ K)
    (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (bal : ∀ i j, (groupAt f i).card ≤ (groupAt f j).card+1) :
    ∃ d : ℝ, (∑ i, ((G.degree i:ℝ)-d)^2) ≤ (n:ℝ)/4+K*((K:ℝ)+1)^2 := by
  let m (j) := (groupAt f j).card
  have non : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨z,_,min⟩ := exists_min_image univ m non
  let d := (n:ℝ)-m z-1/2
  refine ⟨d,?_⟩
  have step (i) : ((G.degree i:ℝ)-d)^2 ≤ 1/4+if i∈V then ((K:ℝ)+1)^2 else 0 := by
    have b : (m (f i):ℝ) ≤ m z + 1 := by exact_mod_cast bal (f i) z
    have c : (m z:ℝ) ≤ m (f i) := by exact_mod_cast min _ (mem_univ _)
    have e : |(G.degree i:ℝ)-((n:ℝ)-m (f i))| ≤ if i ∈ V then (K:ℝ) else 0 :=
      degDiff1E size ord i
    unfold d
    by_cases hi : i ∈ V
    · rw [ite_eq_left hi] at e ⊢
      obtain ⟨l,u⟩ := abs_le.mp e
      have t : |(G.degree i:ℝ)-((n:ℝ)-m z-1/2)| ≤ (K:ℝ)+1 :=
        abs_le.mpr ⟨by linarith only [b,l],by linarith only [c,u]⟩
      linarith only [sq_le_sq.mpr (t.trans (le_abs_self _))]
    rw [ite_eq_right hi] at e ⊢
    obtain ⟨l,u⟩ := abs_le.mp e
    have t : |(G.degree i:ℝ)-((n:ℝ)-m z-1/2)| ≤ 1/2 :=
      abs_le.mpr ⟨by linarith only [b,l],by linarith only [c,u]⟩
    linarith only [sq_le_sq.mpr (t.trans (le_abs_self _))]
  apply le_trans (sum_le_sum (s:=univ) fun i _ => step i)
  rw [sum_add_distrib,←sum_filter]
  simp
  linarith only [mul_le_mul_of_nonneg_right (show (V.card:ℝ) ≤ K by exact_mod_cast size)
    (sq_nonneg ((K:ℝ)+1))]


theorem centerEq1E (p : Peak G x) (d t : ℝ)
    (y : Vec (Fin n)) (dec : ∀ i, x i = t+y i) (yz : ∑ i, y i = 0) :
    rad G*n*t = 2*edges G*t + (∑ i, ((G.degree i:ℝ)-d)*y i) ∧
    rad G*mass y = t*(∑ i, ((G.degree i:ℝ)-d)*y i) + energy (adjM G) y := by
  have row (i) : rad G*(t+y i) = (G.degree i:ℝ)*t + act (adjM G) y i := by
    rw [←dec i,←p.eqn,←degRow,act,act,Finset.sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [dec j,mul_add]
  have eq : (∑ i, ((G.degree i:ℝ)-d)*y i) = ∑ i, (G.degree i:ℝ)*y i := by
    simp only [sub_mul,sum_sub_distrib,←mul_sum,yz,mul_zero,sub_zero]
  rw [eq]
  constructor
  · have total : ∑ i, act (adjM G) y i = ∑ i, (G.degree i:ℝ)*y i := by
      unfold act
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp_rw [graphSym G _ i]; rw [←Finset.sum_mul,degRow]
    have k := sum_congr (s₁:=univ) rfl fun i _ => row i
    rw [←mul_sum,sum_add_distrib,yz,add_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_add_distrib,total,←Finset.sum_mul,handshake] at k
    linarith only [k]
  have step (i) : rad G*(y i^2) =
      t*((G.degree i:ℝ)*y i)+y i*act (adjM G) y i - (rad G*t)*y i :=
    by linarith only [congrArg (y i*·) (row i)]
  unfold mass energy
  rw [mul_sum]
  simp_rw [step]
  rw [sum_sub_distrib,←mul_sum,yz,mul_zero,sub_zero,sum_add_distrib,←mul_sum]

theorem nearAvg1E (hr : 2 ≤ r) (p : Peak G x)
    (size : V.card ≤ K) (ord : ∀ u ∉ V, ∀ v, G.Adj u v ↔ f u ≠ f v)
    (bal : ∀ i j, (groupAt f i).card ≤ (groupAt f j).card+1)
    (np : 0 < n) (close : (n:ℝ)/4+K*((K:ℝ)+1)^2 < 2*(rad G-K)) :
    rad G*n < 2*edges G+2 := by
  have nn : (0:ℝ) < n := by positivity
  have : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  obtain ⟨d,dev⟩ := degVariance1E hr size ord bal
  let t := (∑ i, x i) / n
  let y (i) := x i - t
  have tp : 0 < t := div_pos (sum_pos (fun i _ => p.pos i) univ_nonempty) nn
  have yz : ∑ i, y i = 0 := by
    unfold y
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ nn.ne').symm
  obtain ⟨a,b⟩ := centerEq1E p d t y (by intro i; unfold y; ring) yz
  have neg := negCenter1E hr size ord y yz
  let u := ∑ i, ((G.degree i:ℝ)-d)*y i
  let D := ∑ i, ((G.degree i:ℝ)-d)^2
  have cs : u^2 ≤ D*mass y :=
    sum_mul_sq_le_sq_mul_sq univ (fun i => (G.degree i:ℝ)-d) y
  have spec : (rad G-K)*mass y ≤ t*u := by unfold u; linarith only [neg,b]
  have big : D < 2*(rad G-K) := dev.trans_lt close
  have dn : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have rp : 0 < rad G-K := by linarith
  by_contra! ge
  have lo : 2*t ≤ u := by
    unfold u
    linarith only [a,mul_le_mul_of_nonneg_right ge tp.le]
  have up : 0 < u := by linarith
  linarith only [mul_le_mul_of_nonneg_left cs rp.le,mul_le_mul_of_nonneg_left spec dn,
    mul_lt_mul_of_pos_right big (mul_pos tp up),
    mul_le_mul_of_nonneg_left lo (mul_pos rp up).le]


theorem certMax1E (m : maxRad F G) (np : 0 < n) (v : rad G*n < 2*edges G+2) :
    maxEdge F G := by
  refine ⟨m.1,?_⟩
  intro H h
  have top := (avgBound H np).trans
    (mul_le_mul_of_nonneg_right (m.2 H h) (Nat.cast_nonneg _))
  exact Nat.le_of_lt_succ (by
    exact_mod_cast (show (edges H:ℝ) < edges G + 1 by linarith only [top,v]))

theorem large1E (q : Scales r h n theta eps) (eq : nearEq G f eps)
    (m : maxRad F G) (p : Peak G x) (b : added F r n a) (an : 2*(a+1)*r*r < n)
    (clean : ∀ z, ((loss G f z).card:ℝ) ≤ delta eps*n)
    (bal : ∀ i j, (groupAt f i).card ≤ (groupAt f j).card+1)
    (huge : 8*(r*(2*a)+1)^3 < n) : rad G*n < 2*edges G+2 := by
  have np : 0 < n := by omega
  obtain ⟨V,size,ord⟩ := ordinary q eq m p b an clean
  refine nearAvg1E q.hr p size ord bal np ?_
  have step (k : ℕ) (ge : 8*(k+1)^3 < n) :
      (n:ℝ)/4+k*((k:ℝ)+1)^2 < 2*(rad G-k) := by
    have lim : 8*((k:ℝ)+1)^3 < n := by exact_mod_cast ge
    have kp := Nat.cast_nonneg (α:=ℝ) k
    linarith only [lim,radHalf q m b,kp,sq_nonneg (k:ℝ),pow_nonneg kp 3]
  exact step _ huge

theorem moreParts1E (hr : 2 ≤ r) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, turanNumber n r + C < turanNumber n (r+1) := by
  have rr : (2:ℝ) ≤ r := by exact_mod_cast hr
  have rp : (0:ℝ) < r := by linarith
  have gap : 0 < 1/(r:ℝ) - 1/((r:ℝ)+1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt rp (by linarith))
  obtain ⟨N,large⟩ := exists_nat_gt ((((r:ℝ)+1)/4+2*C)/(1/(r:ℝ) - 1/((r:ℝ)+1)))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n v one
  have s : (n:ℝ) ≤ (n:ℝ)^2 := by
    have k : (1:ℝ) ≤ n := by exact_mod_cast one
    nlinarith
  have lim := (div_lt_iff₀ gap).mp (large.trans_le
    ((show (N:ℝ) ≤ n by exact_mod_cast v).trans s))
  have k := mul_turanNumber_le (n:=n) (r:=r)
  have z : (2:ℝ)*r*turanNumber n r ≤ ((r-1:ℕ):ℝ)*n^2 := by exact_mod_cast k
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at z
  have up : (2:ℝ)*turanNumber n r ≤ (1-1/(r:ℝ))*n^2 := by
    field_simp; linarith only [z]
  have low := countTuran (by omega : 2 ≤ r+1) n
  push_cast at low
  exact_mod_cast (show (turanNumber n r:ℝ)+C < turanNumber n (r+1)
    by linarith only [low,up,lim])


theorem chrom1E (hr : 2 ≤ r) (reg : regime F r C) : chrom F r := by
  obtain ⟨n,⟨⟨a,ac,b⟩,large⟩,more⟩ :=
    ((reg.and (eventually_gt_atTop (h*r))).and (moreParts1E hr C)).exists
  obtain ⟨H,m⟩ := b.1
  obtain ⟨T,ti,sub,eq⟩ := b.2 H m
  rw [edgeTuran ti] at eq
  constructor
  · have copy : ¬F.Free (turanGraph n (r+1)) := by
      intro free
      have k := m.2 _ free
      rw [eq,edgeCount (turanGraph n (r+1))] at k
      change turanNumber n (r+1) ≤ turanNumber n r + a at k
      omega
    obtain ⟨f⟩ := not_not.mp copy
    let c (i : Fin h) := (⟨(f i).val % (r+1),Nat.mod_lt _ (by omega)⟩ : Fin (r+1))
    refine ⟨Coloring.mk c (fun {i j} adj e => ?_)⟩
    have w : (turanGraph n (r+1)).Adj (f i) (f j) := f.toHom.map_rel adj
    exact (turanGraph_adj.mp w) (congrArg Fin.val e)
  rintro ⟨c⟩
  obtain ⟨e⟩ := ti
  let j (z : Fin h) : Fin n := ⟨(c z).val + z.val*r,by
    have u := (Nat.mul_le_mul_right r z.isLt).trans_lt large
    rw [Nat.succ_mul] at u
    have := (c z).isLt
    omega⟩
  have tag (z) : (j z).val % r = (c z).val := by
    simp [j,Nat.mod_eq_of_lt (c z).isLt]
  have inj : Function.Injective j := by
    intro z w eq
    have d : (c z).val = (c w).val := by rw [←tag,←tag,eq]
    have t : (c z).val + z.val*r = (c w).val + w.val*r := congrArg Fin.val eq
    rw [d] at t
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) (Nat.add_left_cancel t))
  have hit (u v) (a : F.Adj u v) : H.Adj (e.symm (j u)) (e.symm (j v)) := by
    apply sub
    rw [e.symm.map_adj_iff,turanGraph_adj,tag,tag]
    exact fun eq => c.valid a (Fin.ext eq)
  exact m.1 ⟨⟨⟨e.symm ∘ j,fun {u v} a => hit u v a⟩,e.symm.injective.comp inj⟩⟩

theorem ready1E : cutCase fun n r a G f _ _ =>
    (∀ i j, (groupAt f i).card ≤ (groupAt f j).card+1) →
    8*(r*(2*a)+1)^3 < n → rad G*n < 2*edges G+2 := by
  apply applyCut
  intro r h n a G F f eps theta x q eq m p b an _ _ _ clean bal huge
  exact large1E q eq m p b an clean bal huge


theorem mainAfter12 (h12 : Audit.A8428.claim_12) : Audit.A8428.claim_1 := by
  intro r hr h F C reg
  have cr := chrom1E hr reg
  have p := ready1E r h hr F C reg cr
  have q := balanceBoundMain1 r h hr F C reg cr
  obtain ⟨l,⟨p₁,q₁⟩,big⟩ := ((p.and q).and (eventually_gt_atTop (max C h))).exists
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have lp : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have tt : ∀ᶠ θ : ℝ in 𝓝[>] (0:ℝ), 0 < θ ∧ θ < 1/(100*(r:ℝ)^5*l) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨θ,⟨p₂,q₂⟩,tp,tl⟩ := (((p₁ big).and (q₁ big)).and tt).exists
  have ee : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < θ^3/2 := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨ε,⟨p₃,q₃⟩,ep,el⟩ := (((p₂ tl).and (q₂ tl)).and ee).exists
  have lim : 2*ε < θ^3 := by linarith
  filter_upwards [reg,p₃ lim,q₃ lim,h12 ε ep r h hr F C reg cr,
    eventually_gt_atTop (8*(r*(2*C)+1)^3)] with n b nd balanced existsCut huge
  intro G m
  obtain ⟨a,ac,ba⟩ := b
  obtain ⟨f,eq⟩ := (existsCut a ac ba G m).2
  have bound : 8*(r*(2*a)+1)^3 < n := lt_of_le_of_lt (by gcongr) huge
  exact certMax1E m (by omega) (nd a ac ba G m f eq (balanced a ac ba G m f eq) bound)


-- [REPAIR] PROOF_COMPLETION L700ff: use a degree variance bound around the midpoint and control the quadratic form on zero-sum vectors to get the strict edge comparison directly.
theorem prove_claim_1 : Audit.A8428.claim_1 := mainAfter12 prove_claim_12

end Sub.S10420
