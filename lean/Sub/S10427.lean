import Mathlib
import Audit.A7734

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10427

open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

variable {n t h k : ℕ} {G : Gr n} {i j : Fin n}


theorem edge7 (U : G.Subgraph) (e : Complete t ≃g U.coe) (u v : Fin n) :
    U.Adj u v ↔ u ∈ U.verts ∧ v ∈ U.verts ∧ u≠v := by
  refine ⟨fun a => ⟨a.fst_mem,a.symm.fst_mem,a.ne⟩,?_⟩
  rintro ⟨hu,hv,ne⟩
  let x : U.verts := ⟨u,hu⟩
  let y : U.verts := ⟨v,hv⟩
  have hxy : x ≠ y := fun h => ne (congrArg Subtype.val h)
  have h : (Complete t).Adj (e.symm x) (e.symm y) := e.symm.injective.ne hxy
  exact e.symm.map_adj_iff.mp h

theorem verts7 (U : G.Subgraph) (e : Complete t ≃g U.coe) :
    G.IsNClique t U.verts.toFinset := by
  constructor
  · rw [Set.coe_toFinset]
    exact fun u hu v hv ne => U.adj_sub ((edge7 U e u v).mpr ⟨hu,hv,ne⟩)
  rw [Set.toFinset_card,←Fintype.card_congr e.toEquiv,Fintype.card_fin]

theorem copy7 {S : Finset (Fin n)} (cl : G.IsNClique t S) :
    ∃ U : G.Subgraph, Nonempty (Complete t ≃g U.coe) ∧ U.verts.toFinset = S := by
  let e : Fin t ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans cl.2)).symm
  let f : (Complete t).Copy G := {
    toHom := ⟨fun i => (e i).val,fun {i j} ne =>
      cl.1 (e i).property (e j).property (fun h => ne (e.injective (Subtype.ext h)))⟩
    injective' := fun _ _ h => e.injective (Subtype.ext h) }
  refine ⟨f.toSubgraph,⟨f.isoToSubgraph⟩,?_⟩
  ext u
  rw [Set.mem_toFinset,Copy.toSubgraph,Subgraph.map_verts]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (e i).property
  intro hu
  obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
  exact ⟨i,Set.mem_univ _,congrArg Subtype.val hi⟩


theorem inject7 (U V : G.Subgraph) (e : Complete t ≃g U.coe) (g : Complete t ≃g V.coe)
    (eq : U.verts.toFinset = V.verts.toFinset) : U=V := by
  have same := Set.toFinset_inj.mp eq
  apply Subgraph.ext same
  funext u v
  exact propext (by rw [edge7 U e,edge7 V g,same])

theorem countAux7 (G : Gr n) (t : ℕ) (D : Finset G.Subgraph)
    (ok : ∀ U, U ∈ D ↔ Nonempty (Complete t ≃g U.coe)) :
    D.card = (G.cliqueFinset t).card := by
  refine card_bij (fun U _ => U.verts.toFinset) ?_ ?_ ?_
  · intro U h
    obtain ⟨e⟩ := (ok U).mp h
    exact mem_cliqueFinset_iff.mpr (verts7 U e)
  · intro U h V q eq
    obtain ⟨e⟩ := (ok U).mp h
    obtain ⟨g⟩ := (ok V).mp q
    exact inject7 U V e g eq
  intro S h
  obtain ⟨U,e,eq⟩ := copy7 (mem_cliqueFinset_iff.mp h)
  exact ⟨U,(ok U).mpr e,eq⟩

theorem cliqueCount7 (G : Gr n) (t : ℕ) :
    G.copyCount (Complete t) = (G.cliqueFinset t).card := by
  unfold copyCount
  apply countAux7
  intro U
  simp only [mem_filter,mem_univ,true_and]





theorem pairsLower2 (A : Finset (Fin n × Fin n)) (B : Finset (Finset (Fin n)))
    (g : Fin n × Fin n → Finset (Fin n))
    (rep : ∀ U ∈ B, ∃ x y : Fin n, x ≠ y ∧ (x,y) ∈ A ∧ (y,x) ∈ A ∧
      g (x,y) = U ∧ g (y,x) = U) : 2 * B.card ≤ A.card := by
  have h : ∀ U ∈ B, 2 ≤ (A.filter fun e => g e = U).card := by
    intro U w
    obtain ⟨x,y,ne,p,q,e,f⟩ := rep U w
    have sub : {(x,y),(y,x)} ⊆ A.filter (fun e => g e = U) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨p,e⟩
      exact mem_filter.mpr ⟨q,f⟩
    have sz : ({(x,y),(y,x)} : Finset (Fin n × Fin n)).card = 2 := by simp [ne]
    exact sz ▸ card_le_card sub
  have a := sum_le_sum h
  rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_comm] at a
  exact a.trans (card_filter_le _ _)

theorem edges2 (G : Gr n) :
    (univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)).card = 2 * G.copyCount (Complete 2) := by
  rw [cliqueCount7]
  let B := G.cliqueFinset 2
  let A := univ.filter (fun e : Fin n × Fin n => G.Adj e.1 e.2)
  let g := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  apply le_antisymm
  · have all : (A.filter fun e => g e ∈ B) = A := by
      apply filter_true_of_mem
      intro e he
      have z := (mem_filter.mp he).2
      apply mem_cliqueFinset_iff.mpr
      exact ⟨by simp [g,z], by simp [g,z.ne]⟩
    have up (U) (w : U ∈ B) : (A.filter fun e => g e = U).card ≤ 2 := by
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_cliqueFinset_iff.mp w).2
      have sz : ({(x,y),(y,x)} : Finset (Fin n × Fin n)).card = 2 := by simp [ne]
      rw [←sz]
      apply card_le_card
      rintro ⟨i,j⟩ m
      obtain ⟨h,e⟩ := mem_filter.mp m
      have neq : i ≠ j := (mem_filter.mp h).2.ne
      have a : i = x ∨ i = y := by
        have u : i ∈ ({x,y} : Finset (Fin n)) := by rw [← e]; simp [g]
        simpa using u
      have b : j = x ∨ j = y := by
        have u : j ∈ ({x,y} : Finset (Fin n)) := by rw [← e]; simp [g]
        simpa using u
      simp
      grind
    have a := sum_le_sum up
    rw [sum_card_fiberwise_eq_card_filter,all,sum_const,smul_eq_mul,mul_comm] at a
    exact a
  apply pairsLower2 A B g
  intro U w
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (mem_cliqueFinset_iff.mp w).2
  have z : G.Adj x y := (mem_cliqueFinset_iff.mp w).1 (by simp) (by simp) ne
  exact ⟨x,y,ne,mem_filter.mpr ⟨mem_univ _,z⟩,mem_filter.mpr ⟨mem_univ _,z.symm⟩,
    rfl,by simp [g,pair_comm]⟩





open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem centers11 {s t n : ℕ} (G : Gr n) (fr : (Bip s t).Free G)
    (A B : Finset (Fin n)) (sz : A.card = s)
    (edges : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) : B.card < t := by
  by_contra! large
  obtain ⟨C,sub,ct⟩ := exists_subset_card_eq large
  apply fr
  apply completeBipartiteGraph_isContained_iff.mpr
  exact ⟨A,C,by simpa using sz,by simpa using ct,fun x hx y hy ↦ edges x hx y (sub hy)⟩

theorem starOne11 {t n : ℕ} (tp : 0 < t) (G : Gr n) (fr : (Bip 1 t).Free G)
    (v : Fin n) : G.degree v ≤ t-1 := by
  rw [Nat.le_sub_iff_add_le tp,← card_neighborFinset_eq_degree]
  apply centers11 G fr {v} _ (card_singleton _)
  intro x hx y hy
  rw [mem_singleton.mp hx]
  simpa using hy

theorem countStar11 {s t n : ℕ} (G : Gr n) (fr : (Bip s t).Free G) :
    (∑ v, (G.degree v).descFactorial s) ≤ (t-1)*n^s := by
  let C (f : Fin s ↪ Fin n) := univ.filter fun v ↦ ∀ i, G.Adj v (f i)
  have small (f : Fin s ↪ Fin n) : (C f).card ≤ t-1 := by
    have h := centers11 G fr (univ.map f) (C f) (by simp) (by
      intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact ((mem_filter.mp hy).2 i).symm)
    omega
  let leaves (v : Fin n) (g : Fin s ↪ G.neighborSet v) : Fin s ↪ Fin n :=
    ⟨fun i ↦ (g i).val,Subtype.val_injective.comp g.injective⟩
  let encode : (Σ v : Fin n, Fin s ↪ G.neighborSet v) →
      (Σ f : Fin s ↪ Fin n, ↥(C f)) :=
    fun ⟨v,g⟩ ↦ ⟨leaves v g,v,mem_filter.mpr ⟨mem_univ _,fun i ↦ (g i).property⟩⟩
  have inj : Function.Injective encode := by
    rintro ⟨v,g⟩ ⟨w,q⟩ eq
    have e : v = w := congrArg (fun z ↦ z.2.val) eq
    subst w
    have d : leaves v g = leaves v q := congrArg Sigma.fst eq
    have same : g = q := by
      apply DFunLike.ext
      intro i
      exact Subtype.ext (DFunLike.congr_fun d i)
    rw [same]
  have count := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_sigma,Fintype.card_sigma] at count
  simp only [Fintype.card_embedding_eq,Fintype.card_fin,card_neighborSet_eq_degree,
    Fintype.card_coe] at count
  refine (count.trans (sum_le_sum fun f _ ↦ small f)).trans ?_
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)

theorem powers11 (s : ℕ) {η : ℝ} (hp : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, (d:ℝ)^s ≤ (1+η)*(d.descFactorial s:ℝ) + C := by
  obtain ⟨N,high⟩ := eventually_atTop.mp ((isEquivalent_descFactorial s).symm.isLittleO.bound hp)
  refine ⟨(N:ℝ)^s,by positivity,?_⟩
  intro d
  by_cases h : N ≤ d
  · have w := high d h
    simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at w
    have z := (le_abs_self _).trans w
    linarith [show 0 ≤ (N:ℝ)^s by positivity]
  · apply le_add_of_nonneg_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) s

theorem star11 {s t : ℕ} (sp : 0 < s) (st : s ≤ t) (eps : ℝ) (ep : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (G : Gr n), (Bip s t).Free G →
      (∑ v, (G.degree v:ℝ)^s) ≤ ((t:ℝ)-1+eps)*(n:ℝ)^s + C*n := by
  have tp : 0 < (t:ℝ) := by exact_mod_cast sp.trans_le st
  let η := eps/t
  have pos : 0 < η := div_pos ep tp
  obtain ⟨C,cp,lim⟩ := powers11 s pos
  refine ⟨C,cp,?_⟩
  intro n G fr
  have bound : (∑ v, ((G.degree v).descFactorial s:ℝ)) ≤ ((t:ℝ)-1)*(n:ℝ)^s := by
    have b := Nat.cast_le (α:=ℝ) |>.mpr (countStar11 G fr)
    rwa [Nat.cast_sum,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,Nat.cast_pow] at b
  have coeff : (1+η)*((t:ℝ)-1) ≤ t-1+eps := by
    have e : η*t = eps := div_mul_cancel₀ eps tp.ne'
    linarith
  refine (sum_le_sum (s:=univ) (fun v _ ↦ lim (G.degree v))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm _ C]
  refine add_le_add_left ?_ _
  refine (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ 1+η)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right coeff (by positivity)


open Finset Audit.A7734

theorem means11 {n s : ℕ} (np : 0 < n) (sp : 0 < s) {r A : ℝ}
    (rp : 0 < r) (rs : r ≤ s) (ap : 0 < A) (d : Fin n → ℝ)
    (nn : ∀ i, 0 ≤ d i) (bd : (∑ i, (d i)^s) ≤ A * (n:ℝ)^s) :
    (∑ i, (d i)^r) ≤ A^(r/s) * (n:ℝ)^(1+r-r/s) := by
  have sn : (0:ℝ) < s := by exact_mod_cast sp
  have pn : (0:ℝ) < n := by exact_mod_cast np
  have p : 1 ≤ (s:ℝ)/r := (one_le_div rp).mpr rs
  have dn (i) : 0 ≤ (d i)^r := Real.rpow_nonneg (nn i) _
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := univ) (f := fun i => (d i)^r) p (fun i _ => dn i)
  have dr (i) : ((d i)^r)^((s:ℝ)/r) = (d i)^s := by
    rw [← Real.rpow_mul (nn i),mul_div_cancel₀ _ rp.ne',Real.rpow_natCast]
  simp_rw [dr,card_univ,Fintype.card_fin] at h
  have step : (∑ i, (d i)^r)^((s:ℝ)/r) ≤ A * (n:ℝ)^((s:ℝ)/r-1+s) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ (n:ℝ)^((s:ℝ)/r-1))).trans
    rw [Real.rpow_add pn,Real.rpow_natCast]
    exact le_of_eq (by ring)
  have pos : 0 ≤ ∑ i, (d i)^r := sum_nonneg fun i _ => dn i
  have eq : ((s:ℝ)/r-1+s)*(r/s) = 1+r-r/s := by field_simp; ring
  have out := Real.rpow_le_rpow (Real.rpow_nonneg pos _) step (by positivity : 0 ≤ r/s)
  rw [← Real.rpow_mul pos,show (s:ℝ)/r*(r/s) = 1 by field_simp,Real.rpow_one,
    Real.mul_rpow ap.le (by positivity),← Real.rpow_mul pn.le,eq] at out
  exact out

theorem stepEx11 {m s : ℕ} (mp : 2 ≤ m) (ms : m ≤ s) :
    0 < powerK m (s-1) ∧ powerK m (s-1) ≤ s ∧
    1 + powerK m (s-1) - powerK m (s-1)/s = powerK (m+1) s ∧
    lost m (s-1) + powerK m (s-1)/s = lost (m+1) s ∧ 1 < powerK (m+1) s := by
  have p : (2:ℝ) ≤ m := by exact_mod_cast mp
  have q : (m:ℝ) ≤ s := by exact_mod_cast ms
  have sp : (0:ℝ) < s := by linarith
  have sm : (0:ℝ) < (s:ℝ)-1 := by linarith
  have lo : 0 ≤ lost m (s-1) := by unfold lost; positivity
  have hi : lost m (s-1) ≤ (m:ℝ)/2 := by
    rw [lost,Nat.cast_choose_two,Nat.cast_sub (by omega),Nat.cast_one,div_le_iff₀ sm]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (m:ℝ) by positivity)]
  have hi' : lost (m+1) s ≤ ((m:ℝ)+1)/2 := by
    rw [lost,Nat.cast_choose_two,Nat.cast_add_one,div_le_iff₀ sp]
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ (m:ℝ)+1 by positivity)]
  have iden : lost m (s-1) + powerK m (s-1)/s = lost (m+1) s := by
    unfold powerK lost
    rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub (by omega),
      Nat.cast_one,Nat.cast_add_one]
    field_simp
    ring
  refine ⟨?_,?_,?_,iden,?_⟩
  · unfold powerK
    linarith
  · unfold powerK
    linarith
  · unfold powerK at *
    rw [Nat.cast_add_one]
    linarith
  · rw [powerK,Nat.cast_add_one]
    linarith



open Filter Audit.A7734

theorem delta11 {m s t : ℕ} (mp : 2 ≤ m) (ms : m ≤ s) (st : s ≤ t)
    {eps : ℝ} (ep : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧ (1/(m.factorial:ℝ)+δ) * ((t:ℝ)-1)^lost m (s-1) *
      ((t:ℝ)-1+δ)^(powerK m (s-1)/s) / ((m:ℝ)+1) + δ ≤
      (1/((m+1).factorial:ℝ)+eps) * ((t:ℝ)-1)^lost (m+1) s := by
  have t2 : (2:ℝ) ≤ t := by exact_mod_cast mp.trans (ms.trans st)
  have tp : 0 < (t:ℝ)-1 := by linarith
  obtain ⟨_,_,_,expEq,_⟩ := stepEx11 mp ms
  let F (δ : ℝ) := (1/(m.factorial:ℝ)+δ) * ((t:ℝ)-1)^lost m (s-1) *
    ((t:ℝ)-1+δ)^(powerK m (s-1)/s) / ((m:ℝ)+1) + δ
  have con : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := first | positivity | left; linarith | linarith)
  have base : F 0 = (1/((m+1).factorial:ℝ)) * ((t:ℝ)-1)^lost (m+1) s := by
    unfold F
    simp only [add_zero]
    rw [mul_assoc,← Real.rpow_add tp,expEq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have lt : F 0 < (1/((m+1).factorial:ℝ)+eps) * ((t:ℝ)-1)^lost (m+1) s := by
    rw [base]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ ep) (Real.rpow_pos_of_pos tp _)
  obtain ⟨δ,dp,dl⟩ := (con.tendsto.eventually_lt_const lt).exists_gt
  exact ⟨δ,dp,dl.le⟩

theorem error11 {p δ C : ℝ} (pp : 1 < p) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C*n ≤ δ*(n:ℝ)^p := by
  have ev : Tendsto (fun n : ℕ => (n:ℝ)^(p-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr pp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ev.eventually (eventually_ge_atTop (C/δ)),eventually_ge_atTop 1] with n c pn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have b : C ≤ (n:ℝ)^(p-1)*δ := (div_le_iff₀ dp).mp c
  have eq : (n:ℝ)^p = (n:ℝ)^(p-1) * n := by
    rw [← Real.rpow_add_one np.ne',sub_add_cancel]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_right b np.le]





open SimpleGraph Finset Audit.A7734
open scoped Classical

theorem linkFree11 {n d s t : ℕ} (G : Gr n) (fr : (Bip (s+1) t).Free G)
    (v : Fin n) (e : Fin d ↪ Fin n) (near : ∀ i, G.Adj v (e i)) :
    (Bip s t).Free (G.comap e) := by
  intro bad
  obtain ⟨A,B,ca,cb,ab⟩ := completeBipartiteGraph_isContained_iff.mp bad
  have out : v ∉ A.map e := by
    intro hv
    obtain ⟨i,_,eq⟩ := mem_map.mp hv
    exact (near i).ne eq.symm
  apply fr
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨insert v (A.map e),B.map e,?_,by rw [card_map,cb],?_⟩
  · rw [card_insert_of_notMem out,card_map,ca,Fintype.card_fin,Fintype.card_fin]
  intro x hx y hy
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  rcases mem_insert.mp hx with rfl | h
  · exact near j
  obtain ⟨i,hi,rfl⟩ := mem_map.mp h
  exact ab hi hj

theorem linkClique11 {n d : ℕ} (G : Gr n) (m : ℕ) (v : Fin n)
    (e : Fin d ↪ Fin n) (cover : ∀ x, G.Adj v x → ∃ i, e i = x) :
    ((G.cliqueFinset (m+1)).filter fun K ↦ v ∈ K).card ≤ ((G.comap e).cliqueFinset m).card := by
  let lift := fun A : Finset (Fin d) ↦ insert v (A.map e)
  refine le_trans (card_le_card ?_) (card_image_le (f:=lift))
  intro K hk
  obtain ⟨cl,hv⟩ := mem_filter.mp hk
  have c := mem_cliqueFinset_iff.mp cl
  let A := univ.filter fun i ↦ e i ∈ K.erase v
  have eq : A.map e = K.erase v := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    intro hx
    obtain ⟨ne,mem⟩ := mem_erase.mp hx
    obtain ⟨i,rfl⟩ := cover x (c.isClique hv mem ne.symm)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  refine mem_image.mpr ⟨A,mem_cliqueFinset_iff.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi j hj ne
    exact c.isClique (mem_erase.mp (mem_filter.mp hi).2).2
      (mem_erase.mp (mem_filter.mp hj).2).2 (e.injective.ne ne)
  · rw [← card_map e,eq,card_erase_of_mem hv,c.card_eq,Nat.add_sub_cancel]
  · unfold lift
    rw [eq,insert_erase hv]

theorem sumLinks11 {n : ℕ} (G : Gr n) (m : ℕ) :
    (m+1)*(G.cliqueFinset (m+1)).card =
      ∑ v, ((G.cliqueFinset (m+1)).filter fun K ↦ v ∈ K).card := by
  calc
    _ = ∑ _ ∈ G.cliqueFinset (m+1), (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ = ∑ K ∈ G.cliqueFinset (m+1), ∑ v, if v ∈ K then 1 else 0 := by
      refine sum_congr rfl ?_
      intro K hk
      rw [← card_eq_sum_ite (subset_univ K), (mem_cliqueFinset_iff.mp hk).card_eq]
    _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]

theorem links11 (counts : ∀ {n : ℕ} (G : Gr n) (m : ℕ),
    G.copyCount (Complete m) = (G.cliqueFinset m).card) {n m s t : ℕ}
    (G : Gr n) (fr : (Bip (s+1) t).Free G) :
    ∃ D : ∀ v, Gr (G.degree v), (∀ v, (Bip s t).Free (D v)) ∧
      (m+1)*G.copyCount (Complete (m+1)) ≤ ∑ v, (D v).copyCount (Complete m) := by
  let bij (v : Fin n) := (Fintype.equivFinOfCardEq (G.card_neighborSet_eq_degree v)).symm
  let e (v : Fin n) : Fin (G.degree v) ↪ Fin n :=
    ⟨fun i ↦ (bij v i).val,Subtype.val_injective.comp (bij v).injective⟩
  refine ⟨fun v ↦ G.comap (e v),fun v ↦ linkFree11 G fr v (e v) (fun i ↦ (bij v i).property),?_⟩
  rw [counts,sumLinks11]
  apply sum_le_sum
  intro v _
  rw [counts]
  apply linkClique11
  intro x hx
  obtain ⟨i,hi⟩ := (bij v).surjective ⟨x,hx⟩
  exact ⟨i,congrArg Subtype.val hi⟩


open SimpleGraph Finset Filter Audit.A7734
open scoped Classical

theorem handshake11E {n : ℕ} (G : Gr n) :
    (∑ v, (G.degree v:ℝ)) = 2*(G.copyCount (Complete 2):ℝ) := by
  have eq (u) : (G.degree u:ℝ) = ∑ v, if G.Adj u v then (1:ℝ) else 0 := by
    rw [sum_boole,←card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  simp_rw [eq]
  rw [←Fintype.sum_prod_type' (f:=fun x y => if G.Adj x y then (1:ℝ) else 0),sum_boole,edges2]
  push_cast
  rfl

theorem moment11 {s t : ℕ} (sp : 2 ≤ s) (st : s ≤ t) (eps : ℝ) (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, (Bip s t).Free G →
      (∑ v, (G.degree v:ℝ)^s) ≤ ((t:ℝ)-1+eps)*(n:ℝ)^s := by
  obtain ⟨C,_,bound⟩ := star11 (by omega : 0 < s) st (eps/2) (by positivity)
  obtain ⟨N,lim⟩ := exists_nat_gt (C/(eps/2))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n large n1
  intro G free
  apply (bound n G free).trans
  have c : C ≤ (n:ℝ)*(eps/2) :=
    (div_le_iff₀ (by positivity : 0 < eps/2)).mp (lim.le.trans (by exact_mod_cast large))
  have g : (n:ℝ)^2 ≤ (n:ℝ)^s :=
    pow_le_pow_right₀ (by exact_mod_cast n1) sp
  linarith only [mul_le_mul_of_nonneg_right c (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left g ep.le]


theorem inflate11E {T e p : ℝ} (ht : 1 ≤ T) (ep : 0 < e) (pp : 0 ≤ p) (p1 : p ≤ 1) :
    (T+e)^p ≤ (1+e)*T^p := by
  have one : 1 ≤ 1+e := by linarith
  have tn : 0 ≤ T := by linarith
  have step : T+e ≤ (1+e)*T := by linarith [mul_le_mul_of_nonneg_left ht ep.le]
  have hi := Real.rpow_le_rpow_of_exponent_le one p1
  rw [Real.rpow_one] at hi
  apply (Real.rpow_le_rpow (by positivity) step pp).trans
  rw [Real.mul_rpow (by positivity) tn]
  exact mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg tn _)

theorem base11 {s t : ℕ} (sp : 0 < s) (st : s ≤ t) (eps : ℝ) (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, (Bip s t).Free G →
      (G.copyCount (Complete 2):ℝ) ≤
      (1 / ((2:ℕ).factorial : ℝ) + eps) * ((t:ℝ)-1)^lost 2 s * (n:ℝ)^powerK 2 s := by
  have sr : (1:ℝ) ≤ s := by exact_mod_cast sp
  have tr : (s:ℝ) ≤ t := by exact_mod_cast st
  have tn : 0 ≤ (t:ℝ)-1 := by linarith
  have id1 : lost 2 s = 1/(s:ℝ) := by norm_num [lost]
  have id2 : powerK 2 s = 1+1-1/(s:ℝ) := by rw [powerK,id1]; norm_num
  have f : ((2:ℕ).factorial:ℝ) = 2 := by norm_num [Nat.factorial]
  by_cases s1 : s = 1
  · subst s
    filter_upwards with n
    intro G free
    have d (v : Fin n) : (G.degree v:ℝ) ≤ (t:ℝ)-1 := by
      rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub (by omega : 1 ≤ t)]
      exact_mod_cast starOne11 (by omega) G free v
    have bound := sum_le_sum (s:=univ) fun v _ => d v
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,handshake11E] at bound
    rw [f,id1,id2,Nat.cast_one,div_one,Real.rpow_one,add_sub_cancel_right,Real.rpow_one]
    linarith only [bound,mul_nonneg (mul_nonneg ep.le tn) (Nat.cast_nonneg (α:=ℝ) n)]
  have s2 : 2 ≤ s := by omega
  filter_upwards [moment11 s2 st eps ep,eventually_gt_atTop 0] with n moment np
  intro G free
  have deg := means11 np sp (by norm_num : (0:ℝ) < 1) sr
    (by linarith : 0 < (t:ℝ)-1+eps) (fun v => (G.degree v:ℝ)) (fun _ => by positivity)
    (moment G free)
  simp_rw [Real.rpow_one] at deg
  rw [handshake11E] at deg
  have ht : 1 ≤ (t:ℝ)-1 := by linarith only [tr,show (2:ℝ) ≤ s by exact_mod_cast s2]
  have u := inflate11E ht ep (by positivity : (0:ℝ) ≤ 1/s)
    ((div_le_one (by positivity)).mpr sr)
  rw [f,id1,id2]
  have nn : 0 ≤ ((t:ℝ)-1)^(1/(s:ℝ)) := Real.rpow_nonneg tn _
  have non : 0 ≤ (n:ℝ)^(1+1-1/(s:ℝ)) := by positivity
  linarith only [deg,mul_le_mul_of_nonneg_right u non,mul_nonneg (mul_nonneg ep.le nn) non]



theorem extend11 {m s t : ℕ} {A r : ℝ} (ann : 0 ≤ A)
    (ev : ∀ᶠ d : ℕ in atTop, ∀ G : Gr d, (Bip s t).Free G →
      (G.copyCount (Complete m):ℝ) ≤ A * (d:ℝ)^r) :
    ∃ C : ℝ, ∀ d : ℕ, ∀ G : Gr d, (Bip s t).Free G →
      (G.copyCount (Complete m):ℝ) ≤ A * (d:ℝ)^r + C := by
  obtain ⟨N,ub⟩ := eventually_atTop.1 ev
  refine ⟨(2:ℝ)^N,?_⟩
  intro d G fr
  rcases le_total N d with small|big
  · exact (ub d small G fr).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [cliqueCount7]
  have z := card_le_univ (G.cliqueFinset m)
  rw [Fintype.card_finset,Fintype.card_fin] at z
  exact_mod_cast (z.trans (Nat.pow_le_pow_right (by decide) big))

theorem all11 {m s t : ℕ} (mp : 2 ≤ m) (ms : m-1 ≤ s) (st : s ≤ t)
    (eps : ℝ) (ep : 0 < eps) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Gr n, (Bip s t).Free G →
      (G.copyCount (Complete m):ℝ) ≤
      (1 / (m.factorial : ℝ) + eps) * ((t:ℝ)-1)^lost m s * (n:ℝ)^powerK m s := by
  induction m,mp using Nat.le_induction generalizing s eps with
  | base => exact base11 (by omega) st eps ep
  | succ m mp ih =>
    have ms' : m ≤ s := by omega
    obtain ⟨δ,dp,small⟩ := delta11 mp ms' st ep
    obtain ⟨rp,rs,rw1,_,pp⟩ := stepEx11 mp ms'
    let r := powerK m (s-1)
    let p := powerK (m+1) s
    let A := (1 / (m.factorial:ℝ)+δ) * ((t:ℝ)-1)^lost m (s-1)
    let B := ((t:ℝ)-1+δ)^(r/s)
    have tt : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    have tp := sub_pos.mpr tt
    have ann : 0 ≤ A := by unfold A; positivity
    obtain ⟨C,ext⟩ := extend11 ann (ih (s:=s-1) (by omega) (by omega) δ dp)
    filter_upwards [moment11 (mp.trans ms') st δ dp,
      error11 (C:=C/((m:ℝ)+1)) pp dp,eventually_gt_atTop 0] with n mom err np
    intro G fr
    have fr' : (Bip (s-1+1) t).Free G := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    obtain ⟨D,avoid,count⟩ := links11 cliqueCount7 (m:=m) G fr'
    have av : (∑ i, (G.degree i:ℝ)^r) ≤ B*(n:ℝ)^p := by
      have d := means11 np (by omega : 0 < s) rp rs
        (by positivity : 0 < (t:ℝ)-1+δ) (fun i => (G.degree i:ℝ))
        (fun _ => Nat.cast_nonneg _) (mom G fr)
      rw [rw1] at d
      exact d
    have u : ((m:ℝ)+1)*(G.copyCount (Complete (m+1)):ℝ) ≤ A*(B*(n:ℝ)^p) + n*C := by
      calc
        _ ≤ ∑ v, ((D v).copyCount (Complete m):ℝ) := by exact_mod_cast count
        _ ≤ ∑ v, (A*(G.degree v:ℝ)^r + C) := sum_le_sum fun v _ => ext _ _ (avoid v)
        _ ≤ _ := by
          rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
          exact add_le_add (mul_le_mul_of_nonneg_left av ann) le_rfl
    have z : 0 < (m:ℝ)+1 := by positivity
    calc
      _ ≤ (A*(B*(n:ℝ)^p) + n*C) / ((m:ℝ)+1) := (le_div_iff₀' z).mpr u
      _ = A*B/((m:ℝ)+1)*(n:ℝ)^p + C/((m:ℝ)+1)*n := by ring
      _ ≤ (A*B/((m:ℝ)+1)+δ)*(n:ℝ)^p := by rw [add_mul]; exact add_le_add le_rfl err
      _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)

theorem raise11 {m n : ℕ} (T : Gr m) (s t : ℕ) (sp : 0 < s) (tp : 0 < t)
    (C : ℝ) (bound : ∀ G : Gr n, (Bip s t).Free G → (G.copyCount T : ℝ) ≤ C) :
    extremal T (Bip s t) n ≤ C := by
  let S := {w : ℕ | ∃ G : Gr n, (Bip s t).Free G ∧ G.copyCount T = w}
  have no : (Bip s t).Free (⊥ : Gr n) := by
    rintro ⟨f⟩
    have z : (Bip s t).Adj (.inl ⟨0,sp⟩) (.inr ⟨0,tp⟩) := by simp [Bip]
    exact f.toHom.map_adj z
  have ne : S.Nonempty := ⟨_,⊥,no,rfl⟩
  have nn : 0 ≤ C := (Nat.cast_nonneg _).trans (bound _ no)
  have top : sSup S ≤ ⌊C⌋₊ := by
    apply csSup_le ne
    rintro w ⟨G,hG,rfl⟩
    exact Nat.le_floor (bound _ hG)
  exact (Nat.cast_le.mpr top).trans (Nat.floor_le nn)

-- [REPAIR] PROOF_COMPLETION L717-767: use falling factorials to count stars, split off bounded degrees to control the moment, and keep a uniform additive constant in each neighbourhood bound before summing. For s=1 use the exact maximum degree, including t=1.
theorem prove_claim_11 : Audit.A7734.claim_11 := by
  intro m s t mp ms st eps ep
  filter_upwards [all11 mp ms st eps ep] with n ub
  exact raise11 _ _ _ (by omega) (by omega) _ ub

end Sub.S10427
