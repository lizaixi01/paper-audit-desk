import Mathlib
import Audit.A8402

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10383

open Finset Colex Audit.A8402
open scoped Classical symmDiff
variable {I J x y z : Word} {A B : Family} {r d n m : ℕ} {C : ℝ}

-- Rank the coordinates by order, with no restriction on their original labels.
theorem first23 (I : Word) (m : ℕ) (h : m ≤ I.card) :
    ∃ J ⊆ I, J.card = m ∧ ∀ i ∈ J, ∀ j ∈ I \ J, i < j := by
  induction m generalizing I with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ m ih =>
    have s : I.Nonempty := card_pos.mp (by omega)
    let a := I.min' s
    have p : a ∈ I := min'_mem I s
    obtain ⟨J,t,c,e⟩ := ih (I.erase a) (by rw [card_erase_of_mem p]; omega)
    have u : a ∉ J := fun h => notMem_erase _ _ (t h)
    refine ⟨insert a J,insert_subset p (t.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem u,c],?_⟩
    intro i hi j hj
    obtain ⟨v,w⟩ := mem_sdiff.mp hj
    rw [mem_insert,not_or] at w
    rcases mem_insert.mp hi with rfl|l
    · exact lt_of_le_of_ne (min'_le _ _ v) (Ne.symm w.1)
    exact e i l j (mem_sdiff.mpr ⟨mem_erase.mpr ⟨w.1,v⟩,w.2⟩)

-- Count disjoint sums by retaining the chosen coordinates in the image.
theorem tally23 (u : ∀ y ∈ B, (y ∩ J).card ≤ d)
    (s : J.powersetCard r ⊆ A) :
    B.card * (J.card - d).choose r ≤ (plus A B).card * (d+r).choose r := by
  let P : Finset (Σ _ : Word, Word) := B.sigma fun y => (J \ y).powersetCard r
  let T := (plus A B).filter fun z => (z ∩ J).card ≤ d+r
  let Q : Finset (Σ _ : Word, Word) := T.sigma fun z => (z ∩ J).powersetCard r
  have lo : B.card * (J.card - d).choose r ≤ P.card := by
    rw [show B.card * (J.card - d).choose r = ∑ _y ∈ B, (J.card - d).choose r by simp]
    unfold P
    rw [card_sigma]
    refine sum_le_sum fun y hy => ?_
    rw [card_powersetCard]
    apply Nat.choose_le_choose
    have := u y hy
    have eq : J \ y = J \ (y ∩ J) := by
      ext i
      simp only [mem_sdiff,mem_inter]; tauto
    rw [eq,card_sdiff_of_subset inter_subset_right]
    omega
  have hi : Q.card ≤ (plus A B).card * (d+r).choose r := by
    refine le_trans (b := T.card * (d+r).choose r) ?_ (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))
    unfold Q
    rw [card_sigma,show T.card * (d+r).choose r = ∑ _z ∈ T, (d+r).choose r by simp]
    refine sum_le_sum fun z hz => ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose _ (mem_filter.mp hz).2
  refine lo.trans (le_trans ?_ hi)
  let f : (Σ _ : Word, Word) → (Σ _ : Word, Word) := fun p => ⟨p.2 ∆ p.1,p.2⟩
  apply card_le_card_of_injOn f
  · rintro ⟨y,x⟩ h
    obtain ⟨hy,hx⟩ := mem_sigma.mp h
    obtain ⟨a,b⟩ := mem_powersetCard.mp hx
    have g : x ⊆ J := a.trans sdiff_subset
    have m := s (mem_powersetCard.mpr ⟨g,b⟩)
    have e : x ∆ y = x ∪ y := symmDiff_eq_union (disjoint_left.mpr
      (fun i p q => (mem_sdiff.mp (a p)).2 q))
    have t : (x ∆ y) ∩ J ⊆ (y ∩ J) ∪ x := by
      rw [e]
      intro i
      simp only [mem_inter,mem_union]; tauto
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨plusMem.mpr ⟨_,m,_,hy,rfl⟩,?_⟩,mem_powersetCard.mpr ⟨?_,b⟩⟩
    · exact ((card_le_card t).trans (card_union_le _ _)).trans (Nat.add_le_add (u y hy) b.le)
    exact subset_inter (show x ⊆ x ∆ y by rw [e]; exact subset_union_left) g
  have inv : Function.LeftInverse (fun p : (Σ _ : Word, Word) => ⟨p.2 ∆ p.1,p.2⟩) f := by
    rintro ⟨x,y⟩
    simp [f,symmDiff_symmDiff_cancel_left]
  exact inv.injective.injOn

theorem push23 (s: smd I A) (j : J ⊆ I) (l : ∀ i ∈ J, ∀ k ∈ I \ J, i < k)
    (t: z ∪ x ∈ A) (hz: z ⊆ J) (hx: x ⊆ I \ J)
    (hy: y ⊆ J) (h: y.card ≤ x.card) (d: Disjoint y z) : z ∪ y ∈ A := by
  induction y using Finset.induction_on generalizing x z with
  | empty => simpa using s.1 _ t z subset_union_left
  | @insert i y iy ih =>
    rw [card_insert_of_notMem iy] at h
    obtain ⟨k,p⟩ := card_pos.mp (show 0 < x.card by omega)
    have hi := hy (mem_insert_self _ _)
    have lk := hx p
    have q := s.2 _ t k (mem_union_right _ p) i (j hi) (l _ hi _ lk)
      (fun u => (mem_union.mp u).elim (disjoint_left.mp d (mem_insert_self _ _))
        (fun r => (mem_sdiff.mp (hx r)).2 hi))
    have kz: k ∉ z := fun u => (mem_sdiff.mp lk).2 (hz u)
    have e: insert i ((z ∪ x).erase k)=insert i z ∪ x.erase k := by
      ext w
      simp only [mem_insert,mem_erase,mem_union]
      grind
    rw [e] at q
    have dh: Disjoint y (insert i z) := by
      refine disjoint_left.mpr fun w a b => ?_
      rcases mem_insert.mp b with rfl|b
      · exact iy a
      exact disjoint_left.mp d (mem_insert_of_mem a) b
    have r := ih q (insert_subset hi hz) ((erase_subset _ _).trans hx)
      ((subset_insert _ _).trans hy) (by rw [card_erase_of_mem p];omega) dh
    simpa only [insert_union,union_insert] using r

theorem count23 (a : smd I A) (b : B ⊆ A) (e : ball I 1 ⊆ A)
    (w : ∀ x ∈ B, x.card ≤ d)
    (big : I.card * (d+2).choose 2 ≤ (m-d).choose 2) :
    (I.card - m - 1) * B.card ≤ 2 * (plus A B).card := by
  by_cases h : m ≤ I.card
  · obtain ⟨J,j,u,l⟩ := first23 I m h
    by_cases v : ∀ x ∈ B, (x ∩ (I \ J)).card ≤ 1
    · have sub : (I \ J).powersetCard 1 ⊆ A := by
        intro x t
        obtain ⟨p,q⟩ := mem_powersetCard.mp t
        exact e (mem_filter.mpr ⟨mem_powerset.mpr (p.trans sdiff_subset),q.le⟩)
      have t := tally23 v sub
      rw [card_sdiff_of_subset j,u,Nat.choose_one_right,Nat.choose_one_right,
        mul_comm B.card,mul_comm (plus A B).card] at t
      exact t
    push Not at v
    obtain ⟨x,p,q⟩ := v
    have sub : J.powersetCard 2 ⊆ A := by
      intro y t
      obtain ⟨f,g⟩ := mem_powersetCard.mp t
      have st := a.1 _ (b p) (x ∩ (I \ J)) inter_subset_left
      simpa using push23 (z:=∅) (x:=x ∩ (I \ J)) a j l (by simpa using st)
        (empty_subset _) inter_subset_right f (by omega) (by simp)
    have t := tally23 (fun y z => le_trans (card_le_card inter_subset_left) (w y z)) sub
    rw [u] at t
    have t' := (Nat.mul_le_mul_left B.card big).trans t
    rw [←mul_assoc] at t'
    have small := Nat.le_of_mul_le_mul_right t' (Nat.choose_pos (by omega))
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show I.card-m-1 ≤ I.card by omega)).trans (by omega)
  rw [show I.card-m-1=0 by omega,zero_mul]
  exact Nat.zero_le _

noncomputable def width23 (n d : ℕ) :=
  ⌈Real.sqrt n*((d:ℝ)+2)⌉₊+1+d

theorem area23 (n d : ℕ) : n * (d+2).choose 2 ≤ (width23 n d - d).choose 2 := by
  let m := ⌈Real.sqrt n*((d:ℝ)+2)⌉₊
  have le : n*(d+2)^2 ≤ m^2 := by
    have h : Real.sqrt n*((d:ℝ)+2) ≤ (m:ℝ) := Nat.le_ceil _
    have v := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at v
    exact_mod_cast v
  have e : width23 n d-d=m+1 := by unfold width23 m;omega
  rw [e,Nat.choose_two_right,Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [mul_assoc]
  calc
    _ ≤ n * ((d+2)*(d+2-1)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ n * (d+2)^2 := by rw [sq];gcongr;omega
    _ ≤ m^2 := le
    _ ≤ (m+1)*(m+1-1) := by rw [sq, Nat.add_sub_cancel]; gcongr; omega

theorem weight23 (t : down A) (h : (A.card:ℝ) ≤ (n:ℝ)^C) (nn : 2 ≤ n) (u : x ∈ A) :
    x.card ≤ ⌊C * Real.log n / Real.log 2⌋₊ := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have v : x.powerset ⊆ A := fun y m => t _ u _ (mem_powerset.mp m)
  have c := card_le_card v
  rw [card_powerset] at c
  have k := Real.log_le_log (by positivity : (0:ℝ) < 2^x.card)
    (le_trans (by exact_mod_cast c : (2:ℝ)^x.card ≤ A.card) h)
  rw [Real.log_pow,Real.log_rpow p] at k
  exact Nat.le_floor ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr k)

theorem scale23 (ch : 1 ≤ C) (nn : 2 ≤ n) :
    (width23 n ⌊C * Real.log n / Real.log 2⌋₊:ℝ)+1 ≤
      2 * (4*C/Real.log 2 * Real.sqrt n * Real.log n) := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast nn
  have ss : 1 ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ n)
  let L := C * Real.log n / Real.log 2
  have k : 1 ≤ L := by
    have l := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
    unfold L
    rw [le_div_iff₀ (Real.log_pos (by norm_num)),one_mul]
    exact l.trans (le_mul_of_one_le_left ((Real.log_pos (by norm_num : (1:ℝ)<2)).le.trans l) ch)
  have lf : (⌊L⌋₊:ℝ) ≤ L := Nat.floor_le (by linarith)
  have lf' := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Real.sqrt n*((⌊L⌋₊:ℝ)+2) by positivity)
  have z : 2 * (4*C/Real.log 2 * Real.sqrt n * Real.log n) = 8 * Real.sqrt n * L := by
    unfold L
    ring
  rw [z,width23]
  push_cast
  change (⌈Real.sqrt n*((⌊L⌋₊:ℝ)+2)⌉₊:ℝ)+1+(⌊L⌋₊:ℝ)+1 ≤ 8 * Real.sqrt n * L
  nlinarith [mul_le_mul_of_nonneg_left lf (Real.sqrt_nonneg n)]

theorem sparse23 (ch : 1 ≤ C) (a : down A) (s : smd I A)
    (b : B ⊆ A) (e : ball I 1 ⊆ A) (h : (A.card:ℝ) ≤ (I.card:ℝ)^C) :
    ((I.card:ℝ)/2 - (4*C/Real.log 2)*Real.sqrt I.card*Real.log I.card)*B.card ≤
      (plus A B).card := by
  by_cases nn : 2 ≤ I.card
  · let d := ⌊C * Real.log I.card / Real.log 2⌋₊
    let m := width23 I.card d
    have w : ∀ x ∈ B, x.card ≤ d := fun x u => weight23 a h nn (b u)
    have t := count23 s b e w (area23 I.card d)
    have t' : ((I.card - m - 1:ℕ):ℝ) * B.card ≤ 2 * (plus A B).card := by exact_mod_cast t
    have h' : (I.card:ℝ) ≤ ((I.card-m-1:ℕ):ℝ)+m+1 := by
      exact_mod_cast (show I.card ≤ I.card-m-1+m+1 by omega)
    have p : (m:ℝ)+1 ≤ 2 * (4*C/Real.log 2 * Real.sqrt I.card * Real.log I.card) :=
      scale23 ch nn
    have q := mul_le_mul_of_nonneg_right (by linarith :
      ((I.card:ℝ)/2 - (4*C/Real.log 2)*Real.sqrt I.card*Real.log I.card) ≤
      ((I.card-m-1:ℕ):ℝ)/2) (by positivity : (0:ℝ) ≤ B.card)
    linarith
  have z : (∅:Word) ∈ A := e (by simp [ball])
  have sub : B ⊆ plus A B := fun _ t => plusMem.mpr ⟨_,z,_,t,by simp⟩
  refine le_trans (mul_le_of_le_one_left (by positivity) ?_) (Nat.cast_le.mpr (card_le_card sub))
  rcases (show I.card=0 ∨ I.card=1 by omega) with l|l <;> norm_num [l]

theorem freiman23 (ch : 1 ≤ C) (a : A ⊆ I.powerset) (b : B ⊆ A)
    (e : ball I 1 ⊆ A) (h : (A.card:ℝ) ≤ (I.card:ℝ)^C) :
    ((I.card:ℝ)/2 - (4*C/Real.log 2)*Real.sqrt I.card*Real.log I.card)*B.card ≤
      (plus A B).card := by
  refine reduceThree a (b.trans a) a (fun X Y _ => Y ⊆ X → ball I 1 ⊆ X →
    (X.card:ℝ) ≤ (I.card:ℝ)^C →
    ((I.card:ℝ)/2 - (4*C/Real.log 2)*Real.sqrt I.card*Real.log I.card)*Y.card ≤
      (plus X Y).card) ?_ ?_ b e h
  · intro X Y _ u v _ D j l ih y g t
    have q := compMono I D g
    rw [ballPacked _ _ _ j l] at q
    have k := ih (compMono I D y) q (by rw [compSz u j]; exact t)
    rw [compSz v j] at k
    exact k.trans (Nat.cast_le.mpr (prove_claim_11 I D j X u Y v).2)
  intro X Y _ _ _ _ s _ _ v z t
  exact sparse23 ch s.1 s v z t

-- [REPAIR] L122,L561-564,L574-598: allow any finite coordinate set. The proof uses H₁ ⊆ A only, so applies in particular to H₁ ⊆ B ⊆ A. Exact integer thresholds replace the asymptotic estimates, including the small dimensions, without weakening the conclusion.
theorem prove_claim_23 : Audit.A8402.claim_23 := by
  intro C ch
  refine ⟨4*C/Real.log 2,div_pos (by linarith) (Real.log_pos (by norm_num)),?_⟩
  intro I A a B b h u
  exact freiman23 ch a b (h.trans b) u

end Sub.S10383
