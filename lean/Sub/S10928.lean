import Mathlib
import Audit.A8889

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10928

open Audit.A8889 Finset
noncomputable def rayW {n : ℕ} (A : MatH30 n) (x : VecH30 n) : ℝ := (dotH30 x (fun i => ∑ j, A i j * x j)).re
noncomputable def massW {n : ℕ} (x : VecH30 n) : ℝ := (dotH30 x x).re

open Audit.A8889 Finset

-- Bundle all four lists of orthogonality constraints into one linear map.
-- The target has smaller dimension even if a list has redundant constraints.
theorem kerW {n : ℕ} (S T U W : Finset ℕ) (a b c d : ℕ → VecH30 n)
    (lt : S.card + T.card + U.card + W.card < n) :
    ∃ x : VecH30 n, x ≠ 0 ∧ (∀ i ∈ S, dotH30 (a i) x = 0) ∧
      (∀ i ∈ T, dotH30 (b i) x = 0) ∧ (∀ i ∈ U, dotH30 (c i) x = 0) ∧
      (∀ i ∈ W, dotH30 (d i) x = 0) := by
  let block (s : Finset ℕ) (v : ℕ → VecH30 n) : VecH30 n →ₗ[ℂ] (↥s → ℂ) :=
    { toFun := fun x i => dotH30 (v i.val) x
      map_add' := by
        intro x y; funext i
        simp only [dotH30,Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro z x; funext i
        simp only [dotH30,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  let F := (block S a).prod ((block T b).prod ((block U c).prod (block W d)))
  have bad : ¬ Function.Injective F := by
    intro hi
    have le := LinearMap.finrank_le_finrank_of_injective hi
    simp only [VecH30,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
      Fintype.card_coe] at le
    omega
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,eq,ne⟩ := bad
  have z : F (x-y) = 0 := by rw [map_sub,eq,sub_self]
  refine ⟨x-y,sub_ne_zero.mpr ne,?_,?_,?_,?_⟩
  · exact fun i hi => congrFun (congrArg Prod.fst z) ⟨i,hi⟩
  · exact fun i hi => congrFun (congrArg (fun w => w.2.1) z) ⟨i,hi⟩
  · exact fun i hi => congrFun (congrArg (fun w => w.2.2.1) z) ⟨i,hi⟩
  exact fun i hi => congrFun (congrArg (fun w => w.2.2.2) z) ⟨i,hi⟩

theorem massPosW {n : ℕ} {x : VecH30 n} (nz : x ≠ 0) : 0 < massW x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  simp only [massW,dotH30,Complex.re_sum,Complex.star_def,←Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re]
  exact sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i,mem_univ _,Complex.normSq_pos.mpr hi⟩

theorem rayAddW {n : ℕ} (A B : MatH30 n) (x : VecH30 n) :
    rayW (A+B) x = rayW A x + rayW B x := by
  simp only [rayW,dotH30,Pi.add_apply,add_mul,sum_add_distrib,mul_add,Complex.add_re]

theorem zeroStarW {n : ℕ} {x y : VecH30 n} (h : dotH30 x y = 0) : dotH30 y x = 0 := by
  have e := congrArg star h
  simpa only [dotH30,star_sum,star_mul,star_star,star_zero] using e

open Audit.A8889 Finset

theorem commonEqW {n : ℕ} {A B : MatH30 n} {u v w : ℝ} {x : VecH30 n}
    (h : commonH30 A B u v w x) : w = u+v := by
  obtain ⟨nz,ha,hb,hc⟩ := h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have eq := hc i
  simp only [Pi.add_apply,add_mul,sum_add_distrib,ha i,hb i] at eq
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show x i ≠ 0 from hi)
  rw [Complex.ofReal_add,add_mul,eq]

theorem sortedExclW {n : ℕ} {A : MatH30 n} {a : ℕ → ℝ} (s : spectrumH30 A a)
    (k : ℕ) (hk : k ∈ Icc 1 n) (lo : Bool) :
    ∃ S : Finset ℕ, S.card = (if lo then n-k else k-1) ∧
      ∀ i ∈ Icc 1 n, (if lo then a i < a k else a k < a i) → i ∈ S := by
  obtain ⟨kp,kn⟩ := mem_Icc.mp hk
  cases lo
  · refine ⟨Ico 1 k,Nat.card_Ico 1 k,?_⟩
    intro i hi lt
    change a k < a i at lt
    obtain ⟨ip,in'⟩ := mem_Icc.mp hi
    exact mem_Ico.mpr ⟨ip,lt_of_not_ge fun e => lt.not_ge (s.1 k i kp e in')⟩
  refine ⟨Ioc k n,Nat.card_Ioc k n,?_⟩
  intro i hi lt
  change a i < a k at lt
  obtain ⟨ip,in'⟩ := mem_Icc.mp hi
  exact mem_Ioc.mpr ⟨lt_of_not_ge (fun e => lt.not_ge (s.1 i k ip e kn)),in'⟩

open Audit.A8889 Finset

theorem dotExpandW {n : ℕ} {x : VecH30 n} {e : ℕ → VecH30 n}
    {c : ℕ → ℂ} (eu : ∀ j, x j = ∑ i ∈ Icc 1 n, c i * e i j) (y : VecH30 n) :
    dotH30 y x = ∑ i ∈ Icc 1 n, c i * dotH30 y (e i) := by
  simp only [dotH30,eu,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem adjointDotW {n : ℕ} (x y : VecH30 n) : dotH30 x y = star (dotH30 y x) := by
  simp only [dotH30,star_sum,star_mul,star_star]

theorem boundW {n : ℕ} {A : MatH30 n} {a : ℕ → ℝ} (s : spectrumH30 A a)
    (t : ℝ) (lo : Bool) : ∃ e : ℕ → VecH30 n, ∀ x : VecH30 n,
    (∀ i ∈ Icc 1 n, (if lo then a i < t else t < a i) → dotH30 (e i) x = 0) →
    (if lo then t * massW x ≤ rayW A x else rayW A x ≤ t * massW x) ∧
    (rayW A x = t * massW x → equationH30 A t x) := by
  obtain ⟨_,e,eig,ortho,span⟩ := s
  refine ⟨e,?_⟩
  intro x hx
  obtain ⟨c,ex⟩ := span x
  have coeff (i : ℕ) (hi : i ∈ Icc 1 n) : dotH30 (e i) x = c i := by
    rw [dotExpandW ex]
    calc
      _ = ∑ k ∈ Icc 1 n, if i = k then c k else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [ortho i hi k hk]
        split <;> simp
      _ = _ := by rw [sum_ite_eq,ite_eq_left hi]
  have rev (i : ℕ) (hi : i ∈ Icc 1 n) : dotH30 x (e i) = star (c i) := by
    rw [adjointDotW,coeff i hi]
  have mass : t * massW x = ∑ i ∈ Icc 1 n, t * Complex.normSq (c i) := by
    rw [massW,dotExpandW ex,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [rev i hi,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
  have act (u : Fin n) : (∑ j, A u j * x j) =
      ∑ i ∈ Icc 1 n, ((a i:ℂ) * c i) * e i u := by
    simp only [ex, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    calc
      _ = c i * ∑ j, A u j * e i j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => mul_left_comm _ _ _
      _ = _ := by rw [eig i hi u];ring
  have ray : rayW A x = ∑ i ∈ Icc 1 n, a i * Complex.normSq (c i) := by
    unfold rayW
    rw [dotExpandW (x := fun u => ∑ j, A u j * x j) act,Complex.re_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [rev i hi,mul_assoc,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  -- Equality forces all nonzero coefficients to have eigenvalue exactly t.
  have pairs :
      (if lo then t * massW x ≤ rayW A x else rayW A x ≤ t * massW x) ∧
      (rayW A x = t * massW x → ∀ i ∈ Icc 1 n,
        a i * Complex.normSq (c i) = t * Complex.normSq (c i)) := by
    rw [mass,ray]
    cases lo
    · have le (i : ℕ) (hi : i ∈ Icc 1 n) :
          a i * Complex.normSq (c i) ≤ t * Complex.normSq (c i) := by
        rcases le_or_gt (a i) t with h|h
        · exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)
        have z := (coeff i hi).symm.trans (hx i hi h)
        simp [z]
      exact ⟨sum_le_sum le,(sum_eq_sum_iff_of_le le).mp⟩
    have le (i : ℕ) (hi : i ∈ Icc 1 n) :
        t * Complex.normSq (c i) ≤ a i * Complex.normSq (c i) := by
      rcases le_or_gt t (a i) with h|h
      · exact mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg _)
      have z := (coeff i hi).symm.trans (hx i hi h)
      simp [z]
    exact ⟨sum_le_sum le,fun eq i hi => ((sum_eq_sum_iff_of_le le).mp eq.symm i hi).symm⟩
  refine ⟨pairs.1,?_⟩
  intro eq u
  rw [act,ex,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  by_cases z : c i = 0
  · simp [z]
  have same := mul_right_cancel₀ (Complex.normSq_pos.mpr z).ne' (pairs.2 eq i hi)
  rw [same,mul_assoc]


-- Choose one direction for the bounds on A and B and the opposite one for C.
-- W lets us require orthogonality to some previously chosen vectors as well.
theorem bothW {n : ℕ} {A B : MatH30 n} {a b c : ℕ → ℝ}
    (sa : spectrumH30 A a) (sb : spectrumH30 B b) (sc : spectrumH30 (A+B) c)
    (i j k : ℕ) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hk : k ∈ Icc 1 n)
    (W : Finset ℕ) (x : ℕ → VecH30 n) (lo : Bool)
    (lt : (if lo then n-j else j-1) + (if lo then n-k else k-1) +
      (if !lo then n-i else i-1) + W.card < n) :
    (if lo then a j+b k ≤ c i else c i ≤ a j+b k) ∧
    (c i = a j+b k → ∃ y, commonH30 A B (a j) (b k) (c i) y ∧
      ∀ t ∈ W, dotH30 (x t) y = 0) := by
  obtain ⟨S,ss,ss'⟩ := sortedExclW sa j hj lo
  obtain ⟨T,tt,tt'⟩ := sortedExclW sb k hk lo
  obtain ⟨U,uu,uu'⟩ := sortedExclW sc i hi (!lo)
  obtain ⟨ea,ba⟩ := boundW sa (a j) lo
  obtain ⟨eb,bb⟩ := boundW sb (b k) lo
  obtain ⟨ec,bc⟩ := boundW sc (c i) (!lo)
  obtain ⟨y,ny,ya,yb,yc,yw⟩ := kerW S T U W ea eb ec x (by rwa [ss,tt,uu])
  obtain ⟨pa,qa⟩ := ba y fun u hu h => ya u (ss' u hu h)
  obtain ⟨pb,qb⟩ := bb y fun u hu h => yb u (tt' u hu h)
  obtain ⟨pc,qc⟩ := bc y fun u hu h => yc u (uu' u hu h)
  have e := rayAddW A B y
  have pos := massPosW ny
  constructor
  · cases lo <;> simp at pa pb pc ⊢ <;>
      apply le_of_mul_le_mul_right _ pos <;> linarith only [pa,pb,pc,e]
  intro eq
  rw [eq] at pc qc ⊢
  refine ⟨y,⟨ny,qa ?_,qb ?_,qc ?_⟩,yw⟩
  all_goals cases lo <;> simp at pa pb pc <;> linarith only [pa,pb,pc,e]

theorem pickW {n : ℕ} {A B : MatH30 n} {a b c : ℕ → ℝ}
    (sa : spectrumH30 A a) (sb : spectrumH30 B b) (sc : spectrumH30 (A+B) c)
    (i j k : ℕ) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hk : k ∈ Icc 1 n)
    (W : Finset ℕ) (x : ℕ → VecH30 n) (lt : (n-j)+(n-k)+(i-1)+W.card < n)
    (eq : c i = a j + b k) :
    ∃ y, commonH30 A B (a j) (b k) (c i) y ∧ ∀ t ∈ W, dotH30 (x t) y = 0 :=
  (bothW sa sb sc i j k hi hj hk W x true lt).2 eq

theorem prove_claim_7 : Audit.A8889.claim_7 := by
  intro n A B _ _ a b c sa sb sc
  constructor
  · intro i j a1 a2 a3
    have H := bothW sa sb sc i j (i-j+1) (mem_Icc.mpr (by omega))
      (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) ∅ 0 false (by simp; omega)
    exact ⟨H.1,fun eq => (H.2 eq).imp fun _ h => h.1,fun ⟨_,h⟩ => commonEqW h⟩
  intro i j a1 a2 a3
  have H := bothW sa sb sc i j (i+n-j) (mem_Icc.mpr (by omega))
    (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) ∅ 0 true (by simp; omega)
  exact ⟨H.1,fun eq => (H.2 eq).imp fun _ h => h.1,fun ⟨_,h⟩ => commonEqW h⟩


open Audit.A8889 Finset

theorem distinctEigW8 {n : ℕ} {A : MatH30 n} (her : hermitianH30 A)
    {x y : VecH30 n} {u v : ℝ} (hx : equationH30 A u x) (hy : equationH30 A v y)
    (ne : u ≠ v) : dotH30 x y = 0 := by
  unfold equationH30 at hx hy
  have balanced : (u:ℂ) * dotH30 x y = (v:ℂ) * dotH30 x y := by
    calc
      _ = ∑ i, star ((u:ℂ) * x i) * y i := by
        simp [dotH30,mul_sum,mul_left_comm,mul_comm]
      _ = ∑ i, star (x i) * (∑ j, A i j * y j) := by
        simp_rw [←hx,star_sum,star_mul,sum_mul,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [← her i j,mul_assoc]
      _ = _ := by
        simp_rw [hy]
        simp only [dotH30,mul_sum,mul_left_comm]
  have uvc : (u:ℂ) ≠ (v:ℂ) := by exact_mod_cast ne
  exact (mul_eq_zero.mp (show ((u:ℂ)-v) * dotH30 x y = 0 by
    rw [sub_mul,balanced,sub_self])).resolve_left (sub_ne_zero.mpr uvc)

-- Extend the family at s = k+1. In the block with the same eigenvalue,
-- beginning at L, impose the s-L previous orthogonality conditions.
-- Earlier vectors are orthogonal by distinct Hermitian eigenvalues.
theorem prove_claim_8 : Audit.A8889.claim_8 := by
  intro n k low kn A B hA _ a b c sa sb sc eq
  clear low
  induction k with
  | zero =>
    refine ⟨fun _ => 0,?_,?_⟩
    · intro i hi; simp at hi
    intro i hi; simp at hi
  | succ k ih =>
    by_cases kp : k = 0
    · subst k
      refine ⟨fun _ => 0,?_,?_⟩
      · intro i hi; simp at hi
      intro i hi; simp at hi
    obtain ⟨x,common,orth⟩ := ih (by omega)
      (fun s hs => eq s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,(mem_Icc.mp hs).2.trans (by omega)⟩))
    let S := (Icc 2 (k+1)).filter fun t => c t = c (k+1)
    have ke : k+1 ∈ Icc 2 (k+1) := mem_Icc.mpr ⟨by omega,le_rfl⟩
    have plus : k+1 ∈ S := mem_filter.mpr ⟨ke,rfl⟩
    have non : S.Nonempty := ⟨_,plus⟩
    let L := S.min' non
    obtain ⟨lm,lc⟩ := mem_filter.mp (show L ∈ S from min'_mem S non)
    obtain ⟨lo,hi⟩ := mem_Icc.mp lm
    let W := Icc (L-1) (k-1)
    have lt : (n-(k+1))+(n-n)+(L-1)+W.card < n := by
      rw [show W.card = k-1+1-(L-1) from Nat.card_Icc _ _]
      omega
    obtain ⟨y,hy,wy⟩ := pickW sa sb sc L (k+1) n
      (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
      W x lt (lc.trans (eq _ ke).symm)
    rw [lc] at hy
    have old (j : ℕ) (p : 1 ≤ j) (q : j < k) : dotH30 (x j) y = 0 := by
      by_cases late : L-1 ≤ j
      · exact wy j (mem_Icc.mpr ⟨late,by omega⟩)
      have previous := common (j+1) (mem_Icc.mpr (by omega))
      rw [Nat.add_sub_cancel] at previous
      apply distinctEigW8 hA previous.2.1 hy.2.1
      intro same
      have inS : j+1 ∈ Icc 2 (k+1) := mem_Icc.mpr (by omega)
      have member : j+1 ∈ S := mem_filter.mpr ⟨inS, by
        rw [←eq _ inS,←eq _ ke,same]⟩
      have first : L ≤ j+1 := min'_le S _ member
      omega
    refine ⟨fun j => if j = k then y else x j,?_,?_⟩
    · intro s hs
      dsimp only
      obtain ⟨_,sl⟩ := mem_Icc.mp hs
      by_cases endpt : s = k+1
      · subst s; simpa only [Nat.add_sub_cancel,ite_true] using hy
      rw [ite_eq_right (by omega)]
      exact common s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1,by omega⟩)
    intro i u j v ne
    dsimp only
    obtain ⟨il,iu⟩ := mem_Icc.mp u
    obtain ⟨jl,ju⟩ := mem_Icc.mp v
    by_cases ie : i = k
    · rw [ite_eq_left ie,ite_eq_right (by omega)]
      exact zeroStarW (old j jl (by omega))
    rw [ite_eq_right ie]
    by_cases je : j = k
    · rw [ite_eq_left je]
      exact old i il (by omega)
    rw [ite_eq_right je]
    exact orth i (mem_Icc.mpr (by omega)) j (mem_Icc.mpr (by omega)) ne

end Sub.S10928
