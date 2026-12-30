import Mathlib
import Audit.A2678
import Audit.A2678s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s12

open Polynomial Audit.A2678 Audit.A2678s12

private def ok12 (d : ℕ) (p : Polynomial ℂ) : Prop :=
  p.natDegree = d ∧ p.leadingCoeff.im = 0 ∧ 0 < p.leadingCoeff.re

private noncomputable def base12 {d : ℕ} (a : Fin d → ℝ) : Polynomial ℂ :=
  ∏ i, (X - C (a i : ℂ))

private theorem deg12 {d : ℕ} {c : ℝ} (hc : c ≠ 0) (a : Fin d → ℝ) :
    (C (c:ℂ) * base12 a).natDegree = d := by
  rw [natDegree_C_mul (Complex.ofReal_ne_zero.mpr hc), base12,
    natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
  simp

private theorem coeff12 {d : ℕ} (c : ℝ) (a : Fin d → ℝ) :
    (C (c:ℂ) * base12 a).leadingCoeff = c := by
  rw [leadingCoeff_mul, leadingCoeff_C,base12,leadingCoeff_prod]
  simp

private theorem roots12 {d : ℕ} {c : ℝ} (hc : c ≠ 0) (a : Fin d → ℝ) :
    (C (c:ℂ) * base12 a).roots = Multiset.map (fun i => (a i:ℂ)) Finset.univ.val := by
  rw [roots_C_mul _ (Complex.ofReal_ne_zero.mpr hc),base12,Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private theorem ordered12 {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    {a : Fin d → ℝ} (ha : Monotone a) :
    ((C (c:ℂ) * base12 a).roots.map Complex.re).sort (· ≤ ·) = List.ofFn a := by
  rw [roots12 hc,Multiset.map_map]
  simp only [Function.comp_def,Complex.ofReal_re,Fin.univ_val_map,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
  exact ha.sortedLE_ofFn

private theorem real12 {d : ℕ} {c : ℝ} (hc : c ≠ 0) (a : Fin d → ℝ) :
    realRooted (C (c:ℂ) * base12 a) := by
  constructor
  · let p : Polynomial ℝ := C c * ∏ i, (X - C (a i))
    have hp : p.map Complex.ofRealHom = C (c:ℂ) * base12 a := by
      simp [p,base12,Polynomial.map_prod]
    intro n
    exact (congrArg (fun g : Polynomial ℂ => (g.coeff n).im) hp.symm).trans
      ((congrArg Complex.im (coeff_map (p := p) Complex.ofRealHom n)).trans rfl)
  · have nz : (C (c:ℂ) * base12 a) ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc))
        (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _)
    intro z hz
    have h := (mem_roots nz).mpr hz
    rw [roots12 hc] at h
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp h
    rfl

private theorem fact12 {d : ℕ} (p : Polynomial ℂ) (a : Fin d → ℝ) :
    factored (fun z => p.eval z) a ↔ Monotone a ∧ ∃ c : ℝ, 0 < c ∧ p = C (c:ℂ) * base12 a := by
  unfold factored
  constructor
  · rintro ⟨ha,c,hc,h⟩
    refine ⟨ha,c,hc,Polynomial.funext fun z => ?_⟩
    simpa only [eval_mul,eval_C,base12,eval_prod,eval_sub,eval_X] using h z
  · rintro ⟨ha,c,hc,rfl⟩
    refine ⟨ha,c,hc,fun z => ?_⟩
    simp only [eval_mul,eval_C,base12,eval_prod,eval_sub,eval_X]

private theorem sorted12 (s : Multiset ℝ) (d : ℕ) (hd : s.card = d) :
    ∃ a : Fin d → ℝ, Monotone a ∧ Multiset.map a Finset.univ.val = s := by
  let l := s.sort (· ≤ ·)
  have h : l.length = d := (Multiset.length_sort _).trans hd
  rw [← h]
  refine ⟨l.get,?_,?_⟩
  · exact (List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)).monotone_get
  · rw [Fin.univ_val_map,List.ofFn_get]
    exact Multiset.sort_eq _ _

private theorem split12 {d : ℕ} {p : Polynomial ℂ} (ok : ok12 d p) :
    realRooted p ↔ ∃ a : Fin d → ℝ, factored (fun z => p.eval z) a := by
  constructor
  · intro h
    have ne : p ≠ 0 := by
      intro he
      have := ok.2.2
      simp [he] at this
    have deg : p.roots.card = d := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans ok.1
    obtain ⟨a,ha,m⟩ := sorted12 (p.roots.map Complex.re) d (by simpa using deg)
    refine ⟨a,(fact12 _ _).mpr ⟨ha,p.leadingCoeff.re,ok.2.2,?_⟩⟩
    have e : (p.leadingCoeff.re:ℂ) = p.leadingCoeff := by
      apply Complex.ext <;> simp [ok.2.1]
    have hprod : base12 a = (p.roots.map fun z => X - C z).prod := by
      have e1 := congrArg (Multiset.map fun x : ℝ => (X : Polynomial ℂ) - C (x:ℂ)) m
      rw [Multiset.map_map, Multiset.map_map] at e1
      have e2 : (p.roots.map ((fun x : ℝ => (X : Polynomial ℂ) - C (x:ℂ)) ∘ Complex.re)) =
          p.roots.map (fun z => X - C z) := by
        apply Multiset.map_congr rfl
        intro z hz
        have hz' := h.2 z ((mem_roots ne).mp hz)
        have z' : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz']
        simp only [Function.comp_apply,z']
      exact congrArg Multiset.prod (e1.trans e2)
    rw [e,hprod]
    exact (IsAlgClosed.splits p).eq_prod_roots
  · rintro ⟨a,f⟩
    obtain ⟨_,c,hc,rfl⟩ := (fact12 p a).mp f
    exact real12 (ne_of_gt hc) a

private theorem pos12 {p : Polynomial ℂ} (hp : realRooted p) : p ≠ 0 := by
  intro he
  have h := hp.2 Complex.I (by simp [he,IsRoot])
  simp at h

private def segment12 {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i - 1 < n then a ⟨i-1,h⟩ else 0

private def truncate12 (n : ℕ) (b : ℕ → ℝ) (i : Fin n) := b (i.val+1)

private theorem recover12 {n : ℕ} (a : Fin n → ℝ) :
    truncate12 n (segment12 a) = a := by
  funext i
  simp [truncate12,segment12]

private theorem indices12 (n : ℕ) (b : ℕ → ℝ) :
    (∏ i ∈ Finset.Icc 1 n, (X - C (b i:ℂ))) = base12 (truncate12 n b) := by
  symm
  unfold base12
  refine Finset.prod_bij (fun i _ => i.val+1) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_Icc]
    omega
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel h)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨⟨i-1,by omega⟩,Finset.mem_univ _,Nat.sub_add_cancel hi.1⟩
  · intros
    rfl

private theorem intertwine12 {n : ℕ} {b : Fin n → ℝ} {a : Fin (n+1) → ℝ}
    (h : ∀ j : Fin n, a j.castSucc ≤ b j ∧ b j ≤ a j.succ) :
    Monotone a ∧ Monotone b := by
  have ha : Monotone a := Fin.monotone_iff_le_succ.mpr fun j => (h j).1.trans (h j).2
  refine ⟨ha,?_⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (h i).2.trans ((ha (show i.succ ≤ j.castSucc by exact lt)).trans (h j).1)

private theorem ofInter12 {n : ℕ} {g p : Polynomial ℂ} (h : interlaces g p)
    (ok : ok12 (n+1) p) :
    ∃ b : Fin n → ℝ, Monotone b ∧ (g.roots.map Complex.re).sort (· ≤ ·) = List.ofFn b ∧
      ∃ a : Fin (n+1) → ℝ, factored (fun z => p.eval z) a ∧
        ∀ j : Fin n, a j.castSucc ≤ b j ∧ b j ≤ a j.succ := by
  obtain ⟨hg,hp,m,s,t,A,B,hg',hp',bounds⟩ := h
  rw [indices12] at hg' hp'
  have ns : s ≠ 0 := by intro e; exact pos12 hg (by simp [e,hg'])
  have nt : t ≠ 0 := by intro e; exact pos12 hp (by simp [e,hp'])
  have length : m = n+1 := by
    have de := ok.1
    rwa [hp',deg12 nt] at de
  subst m
  rw [Nat.add_sub_cancel] at hg'
  let a := truncate12 (n+1) B
  let b := truncate12 n A
  have chain : ∀ j : Fin n, a j.castSucc ≤ b j ∧ b j ≤ a j.succ := by
    intro j
    exact bounds (j.val+1) (Finset.mem_Icc.mpr (by omega))
  obtain ⟨ma,mb⟩ := intertwine12 chain
  have ht := ok.2.2
  rw [hp',coeff12,Complex.ofReal_re] at ht
  refine ⟨b,mb,?_,a,(fact12 _ _).mpr ⟨ma,t,ht,hp'⟩,chain⟩
  rw [hg']
  exact ordered12 ns mb

private theorem toInter12 {n : ℕ} {p : Polynomial ℂ}
    {b : Fin n → ℝ} {a : Fin (n+1) → ℝ}
    (ha : factored (fun z => p.eval z) a)
    (chain : ∀ j : Fin n, a j.castSucc ≤ b j ∧ b j ≤ a j.succ) :
    interlaces (C ((1:ℝ):ℂ) * base12 b) p := by
  obtain ⟨_,c,hc,hp⟩ := (fact12 _ _).mp ha
  refine ⟨real12 one_ne_zero b,hp.symm ▸ real12 (ne_of_gt hc) a,
    n+1,1,c,segment12 b,segment12 a,?_,?_,?_⟩
  · rw [Nat.add_sub_cancel,indices12,recover12]
  · rw [indices12,recover12,hp]
  · intro i hi
    rw [Finset.mem_Icc] at hi
    let j : Fin n := ⟨i-1,by omega⟩
    have e : i = j.val+1 := by dsimp [j];omega
    rw [e]
    have e1 := congrFun (recover12 b) j
    have e2 := congrFun (recover12 a) j.castSucc
    have e3 := congrFun (recover12 a) j.succ
    change truncate12 _ (segment12 a) j.castSucc ≤ truncate12 _ (segment12 b) j ∧
      truncate12 _ (segment12 b) j ≤ truncate12 _ (segment12 a) j.succ
    rw [e1,e2,e3]
    exact chain j

private theorem common12 {n k : ℕ} (hk : 0 < k) (f : Fin k → Polynomial ℂ)
    (ok : ∀ i, ok12 (n+1) (f i)) :
    commonInterlacing f ↔ common n (fun i z => (f i).eval z) := by
  constructor
  · rintro ⟨g,h⟩
    let j : Fin k := ⟨0,hk⟩
    obtain ⟨b,mb,eg,_⟩ := ofInter12 (h j) (ok j)
    refine ⟨b,mb,fun i => ?_⟩
    obtain ⟨d,_,ed,a,ha,r⟩ := ofInter12 (h i) (ok i)
    have eq : d = b := List.ofFn_injective (ed.symm.trans eg)
    exact ⟨a,ha,eq ▸ r⟩
  · rintro ⟨b,_,h⟩
    refine ⟨C ((1:ℝ):ℂ) * base12 b,fun i => ?_⟩
    obtain ⟨a,ha,c⟩ := h i
    exact toInter12 ha c

private noncomputable def mix12 {k : ℕ} (f : Fin k → Polynomial ℂ) (c : Fin k → ℝ) :=
  ∑ i, C (c i : ℂ) * f i

private def all12 {k : ℕ} (f : Fin k → Polynomial ℂ) : Prop :=
  ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 → realRooted (mix12 f c)

private theorem combo12 {d k : ℕ} {f : Fin k → Polynomial ℂ} (ok : ∀ i, ok12 d (f i))
    {c : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1) :
    ok12 d (mix12 f c) := by
  let L := ∑ i, c i * (f i).leadingCoeff.re
  have pos : 0 < L := by
    obtain ⟨j,hj,g⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (ok i).2.2.le)
      ⟨j,hj,mul_pos (lt_of_le_of_ne (hc j) (Ne.symm g)) (ok j).2.2⟩
  have cl : (mix12 f c).coeff d = (L:ℂ) := by
    unfold L mix12
    rw [Polynomial.finsetSum_coeff,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh : (((f i).leadingCoeff.re):ℂ) = (f i).leadingCoeff := by
      apply Complex.ext <;> simp [(ok i).2.1]
    rw [Polynomial.coeff_C_mul, ←(ok i).1, Polynomial.coeff_natDegree,Complex.ofReal_mul,hh]
  have hn : (mix12 f c).coeff d ≠ 0 := cl.trans_ne (Complex.ofReal_ne_zero.mpr (ne_of_gt pos))
  have le : (mix12 f c).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (ok i).1.le
  have deg := natDegree_eq_of_le_of_coeff_ne_zero le hn
  refine ⟨deg,?_⟩
  rw [← Polynomial.coeff_natDegree,deg,cl,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨rfl,pos⟩

private theorem realFrom12 {k : ℕ} {f : Fin k → Polynomial ℂ}
    (h : commonInterlacing f ∨ all12 f) (i : Fin k) : realRooted (f i) := by
  rcases h with ⟨g,hg⟩|ha
  · exact (hg i).2.1
  · let c : Fin k → ℝ := fun j => if j = i then 1 else 0
    have r := ha c (fun j => by dsimp [c];split <;> simp) (by simp [c])
    have m : mix12 f c = f i := by
      unfold mix12
      rw [Finset.sum_eq_single i]
      · simp [c]
      · intro j _ e
        simp [c,e]
      · simp
    exact m ▸ r

private theorem represent12 {p : Polynomial ℂ} (hr : realRooted p) :
    ∃ q : Polynomial ℝ, q.map Complex.ofRealHom = p := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree+1), C (p.coeff i).re * X ^ i,?_⟩
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ p.as_sum_range_C_mul_X_pow.symm
  apply Finset.sum_congr rfl
  intro i _
  have hc : Complex.ofRealHom (p.coeff i).re = p.coeff i := by
    apply Complex.ext <;> simp [hr.1 i]
  rw [Polynomial.map_mul,Polynomial.map_C,hc,Polynomial.map_pow,Polynomial.map_X]

private theorem toReal12 {d k : ℕ} {f : Fin k → Polynomial ℂ}
    (ok : ∀ i, ok12 d (f i)) (rr : ∀ i, realRooted (f i)) :
    ∃ g : Fin k → Polynomial ℝ, (∀ i, (g i).natDegree = d ∧ 0 < (g i).leadingCoeff) ∧
      (fun i => (g i).map Complex.ofRealHom) = f := by
  choose g e using fun i => represent12 (rr i)
  refine ⟨g,fun i => ?_,funext e⟩
  have hh := ok i
  have hf : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
  unfold ok12 at hh
  rw [← e i,natDegree_map_eq_of_injective hf,leadingCoeff_map_of_injective hf] at hh
  exact ⟨hh.1,hh.2.2⟩

private theorem asReal12 {n k : ℕ} {g : Fin k → Polynomial ℝ} (hk : 0 < k)
    (hg : ∀ i, (g i).natDegree = n+1 ∧ 0 < (g i).leadingCoeff) :
    (commonInterlacing (fun i => (g i).map Complex.ofRealHom) ↔
      all12 (fun i => (g i).map Complex.ofRealHom)) ↔
    (common n (fun i z => (g i).eval₂ Complex.ofRealHom z) ↔
      ∀ c : Fin k → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        ∃ a : Fin (n+1) → ℝ, factored (fun z => ∑ i, (c i : ℂ) * (g i).eval₂ Complex.ofRealHom z) a) := by
  have ok : ∀ i, ok12 (n+1) ((g i).map Complex.ofRealHom) := by
    have hf : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
    intro i
    rw [ok12,natDegree_map_eq_of_injective hf,leadingCoeff_map_of_injective hf]
    exact ⟨(hg i).1,rfl,(hg i).2⟩
  rw [common12 hk _ ok]
  simp only [Polynomial.eval_map]
  apply iff_congr Iff.rfl
  unfold all12
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  apply forall_congr'
  intro hs
  rw [split12 (combo12 ok hc hs)]
  simp only [mix12, Polynomial.eval_finsetSum,eval_mul,eval_C,eval_map]

private theorem const12 {p : Polynomial ℂ} (h : ok12 0 p) :
    realRooted p ∧ interlaces 1 p := by
  have e : (p.leadingCoeff.re:ℂ) = p.leadingCoeff := by
    apply Complex.ext <;> simp [h.2.1]
  have hp : p = C (p.leadingCoeff.re:ℂ) := by
    rw [e,← coeff_natDegree,h.1]
    exact eq_C_of_natDegree_eq_zero h.1
  have r : realRooted p := by
    have eq : C (p.leadingCoeff.re:ℂ) * base12 (fun _ : Fin 0 => (0:ℝ)) = p := by
      simpa [base12] using hp.symm
    exact eq ▸ real12 (ne_of_gt h.2.2) (fun _ : Fin 0 => (0:ℝ))
  have r1 : realRooted 1 := by
    simpa [base12] using real12 (c:=1) one_ne_zero (fun _ : Fin 0 => (0:ℝ))
  refine ⟨r, r1,r,0,1,p.leadingCoeff.re,fun _ => 0,fun _ => 0,?_,?_,?_⟩
  · simp
  · simpa using hp
  · intro i hi
    simp at hi

private theorem family12 {k : ℕ} (h : Audit.A2678.claim_12) (f : Fin k → Polynomial ℂ)
    (deg : ∀ i j, (f i).natDegree = (f j).natDegree)
    (lead : ∀ i, (f i).leadingCoeff.im = 0 ∧ 0 < (f i).leadingCoeff.re) :
    commonInterlacing f ↔ all12 f := by
  by_cases hk : 0 < k
  · let j : Fin k := ⟨0,hk⟩
    cases m : (f j).natDegree with
    | zero =>
      have h0 : ∀ i, ok12 0 (f i) := fun i => ⟨(deg i j).trans m,lead i⟩
      exact ⟨fun _ c hc hs => (const12 (combo12 h0 hc hs)).1,
        fun _ => ⟨1,fun i => (const12 (h0 i)).2⟩⟩
    | succ n =>
      have hn : ∀ i, ok12 (n+1) (f i) := fun i => ⟨(deg i j).trans m, lead i⟩
      have go (g : commonInterlacing f ∨ all12 f) : commonInterlacing f ↔ all12 f := by
        obtain ⟨p,hp,e⟩ := toReal12 hn (realFrom12 g)
        rw [← e]
        exact (asReal12 hk hp).mpr (h n k p hk hp)
      exact ⟨fun a => (go (Or.inl a)).mp a,fun a => (go (Or.inr a)).mpr a⟩
  · have ke : k = 0 := by omega
    subst k
    constructor
    · intro _ c _ e
      simp at e
    · intro _
      exact ⟨1,fun i => Fin.elim0 i⟩

theorem solution : Audit.A2678.claim_12 ↔ Audit.A2678s12.claim_1 := by
  constructor
  · intro h k f deg lead
    exact family12 h f deg lead
  · intro h n k f hk hf
    apply (asReal12 hk hf).mp
    have inj : Function.Injective Complex.ofRealHom := Complex.ofReal_injective
    refine h k _ (fun i j => ?_) (fun i => ?_)
    · rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,
        (hf i).1,(hf j).1]
    · rw [leadingCoeff_map_of_injective inj]
      exact ⟨rfl,(hf i).2⟩

end Sub.S2678s12
