import Audit.A4338
import Audit.A4338s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4378

open Set Audit.A4338s1

def window {n : ℕ} (c : Fin n → ℤ → ℝ) (a b : ℝ) :=
  {s : ℝ | ∃ j k, c j k = s ∧ s ∈ Ico a b}

variable {n : ℕ} {lo hi : ℝ}

theorem event_finite {c : Clocks n} (h : valid c lo hi) (i : Fin n) (k : ℕ) :
    (events c i k).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (c i (k+1) / lo)
  have bound : c i (k+1) < N * lo := (div_lt_iff₀ h.1).mp hN
  have low (j : Fin n) (m : ℕ) : (m:ℝ) * lo ≤ c j m := by
    induction m with
    | zero => simp [h.2.1]
    | succ m ih =>
      push_cast
      linarith [(h.2.2 j m).1]
  apply (finite_iUnion (fun j : Fin n => (Set.finite_Iic N).image (c j))).subset
  intro x hx
  obtain ⟨j,m,rfl⟩ := mem_iUnion.mp hx.1
  refine mem_iUnion.mpr ⟨j,m,?_,rfl⟩
  have t := (low j m).trans_lt (hx.2.2.trans bound)
  have g := lt_of_mul_lt_mul_right t h.1.le
  exact (show m < N by exact_mod_cast g).le

def backwards (c : Clocks n) (lo : ℝ) (j : Fin n) (k : ℤ) : ℝ :=
  if 0 ≤ k then c j k.toNat else k * lo

theorem backwards_step {c : Clocks n} (h : valid c lo hi) (j : Fin n) (k : ℤ) :
    lo ≤ backwards c lo j (k+1) - backwards c lo j k ∧
      backwards c lo j (k+1) - backwards c lo j k ≤ hi := by
  by_cases hk : 0 ≤ k
  · have es : (k+1).toNat = k.toNat + 1 := by omega
    simpa [backwards,hk,show 0 ≤ k+1 by omega,es] using h.2.2 j k.toNat
  have le := (h.2.2 j 0).1.trans (h.2.2 j 0).2
  by_cases ek : k = -1
  · simp [ek,backwards,h.2.1,le]
  simp only [backwards,show ¬0 ≤ k + 1 by omega,hk,ite_false,Int.cast_add,Int.cast_one]
  constructor <;> linarith

theorem backwards_window {c : Clocks n} (h : valid c lo hi) (i : Fin n) (k : ℕ) :
    window (backwards c lo) (backwards c lo i k) (backwards c lo i ((k:ℤ)+1)) =
      events c i k := by
  have nz : 0 ≤ c i k := by
    have m : StrictMono (c i) :=
      strictMono_nat_of_lt_succ fun r => sub_pos.mp (h.1.trans_le (h.2.2 i r).1)
    exact (h.2.1 i).ge.trans (m.monotone (Nat.zero_le k))
  have b (j : Fin n) (m : ℕ) : backwards c lo j m = c j m := by simp [backwards]
  rw [b,← Int.natCast_succ,b]
  ext x
  constructor
  · rintro ⟨j,m,rfl,hx⟩
    have hm : 0 ≤ m := by
      by_contra hn
      have lt : (m:ℝ) < 0 := by exact_mod_cast lt_of_not_ge hn
      have nb := nz.trans hx.1
      simp only [backwards,hn,ite_false] at nb
      exact (mul_neg_of_neg_of_pos lt h.1).not_ge nb
    exact ⟨mem_iUnion.mpr ⟨j,m.toNat,by simp [backwards,hm]⟩,hx⟩
  · intro hx
    obtain ⟨j,m,e⟩ := mem_iUnion.mp hx.1
    exact ⟨j,m,(b j m).trans e,hx.2⟩

theorem from_integer_clock (g : Audit.A4338.claim_1) : Audit.A4338s1.claim_1 := by
  intro n c lo hi h i k
  refine ⟨event_finite h i k,?_⟩
  rw [← backwards_window h]
  exact g n lo hi (backwards c lo) h.1 (fun j r => (backwards_step h j r).1)
    (fun j r => (backwards_step h j r).2) i k

def Gap {J : Type} [One J] [Add J] (u : J → ℝ) (l h : ℝ) :=
  ∀ m : J, l ≤ u (m+1) - u m ∧ u (m+1) - u m ≤ h

theorem cut_at_first {a b : ℝ} (hp : 0 < lo) (ab : b-a ≤ hi) (lh : lo ≤ hi)
    (t : ℤ → ℝ) (h : Gap t lo hi) (fin : (range t ∩ Ico a b).Finite) :
    ∃ u : ℕ → ℝ, Gap u lo hi ∧ u 0 ∈ Icc 0 hi ∧
      (∀ m : ℤ, t m ∈ Ico a b → ∃ r, u r = t m - a) ∧
      (∀ m : ℤ, t m = a → a < b → u 0 = 0 ∧ u 1 = t (m+1) - a) := by
  have mono : StrictMono t := strictMono_int_of_lt_succ fun m => sub_pos.mp (hp.trans_le (h m).1)
  let S := t ⁻¹' (range t ∩ Ico a b)
  have ff : S.Finite := fin.preimage mono.injective.injOn
  rcases S.eq_empty_or_nonempty with he | hn
  · have none (m : ℤ) (hm : t m ∈ Ico a b) : False := by
      have mem : m ∈ S := ⟨mem_range_self _,hm⟩
      rw [he] at mem
      exact mem
    refine ⟨fun m => m * lo,?_,?_,fun m hm => (none m hm).elim,?_⟩
    · intro m
      push_cast
      constructor <;> linarith
    · simp [hp.le.trans lh]
    · intro m eq lt
      exact (none m (show t m ∈ Ico a b by rw [eq];exact ⟨le_rfl,lt⟩)).elim
  obtain ⟨p,mem,mi⟩ := ff.exists_minimal hn
  have minp (m : ℤ) (hm : t m ∈ Ico a b) : p ≤ m :=
    le_of_not_gt fun lt => lt.not_ge (mi (show m ∈ S from ⟨mem_range_self _,hm⟩) lt.le)
  refine ⟨fun r => t (p+r) - a,?_,?_,?_,?_⟩
  · intro m
    simp only [Nat.cast_add,Nat.cast_one,← add_assoc,sub_sub_sub_cancel_right]
    exact h _
  · simp only [Nat.cast_zero,add_zero,mem_Icc]
    exact ⟨sub_nonneg.mpr mem.2.1,by linarith [mem.2.2]⟩
  · intro m hm
    have le := minp m hm
    exact ⟨(m-p).toNat,by dsimp; rw [Int.toNat_of_nonneg (by omega)];ring_nf⟩
  · intro m eq lt
    have e : m = p := le_antisymm (mono.le_iff_le.mp (eq.le.trans mem.2.1))
      (minp m (by rw [eq];exact ⟨le_rfl,lt⟩))
    subst m
    simp [eq]

theorem wider_bound (hp : 0 < lo) (lh : lo ≤ hi) :
    ∃ H : ℝ, lo < H ∧ hi ≤ H ∧ ⌊H/lo⌋₊ = ⌊hi/lo⌋₊ := by
  rcases lh.eq_or_lt with rfl | lt
  · refine ⟨lo * (3/2),by linarith,by linarith,?_⟩
    rw [div_self hp.ne',Nat.floor_one,Nat.floor_eq_iff' (by decide)]
    constructor
    · rw [le_div_iff₀ hp]
      norm_num
      linarith
    · rw [div_lt_iff₀ hp]
      norm_num
      linarith
  exact ⟨hi,lt,le_rfl,rfl⟩

noncomputable def padded (u : ℕ → ℝ) (a : ℝ) (N : ℕ) (m : ℕ) :=
  if m < N then m * (a + u 0/N) else N * a + u (m-N)

theorem padded_tail (u : ℕ → ℝ) (a : ℝ) (N m : ℕ) :
    padded u a N (N+m) = N * a + u m := by simp [padded]

theorem padded_ok {H : ℝ} {N : ℕ} (hN : 0 < (N:ℝ)) (large : hi ≤ N*(H-lo))
    (h : hi ≤ H) (u : ℕ → ℝ) (g : Gap u lo hi) (m : u 0 ∈ Icc 0 hi) :
    Gap (padded u lo N) lo H := by
  have slope : lo ≤ lo + u 0/N ∧ lo + u 0/N ≤ H :=
    ⟨le_add_of_nonneg_right (div_nonneg m.1 hN.le),by
      have le : u 0/N ≤ H-lo := (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact m.2.trans large)
      linarith⟩
  have first (k : ℕ) (hk : k ≤ N) : padded u lo N k = k * (lo + u 0/N) := by
    rcases hk.eq_or_lt with rfl | lt
    · simp only [padded,lt_self_iff_false,ite_false,tsub_self]
      field_simp
    · simp [padded,lt]
  intro k
  by_cases hk : k < N
  · rw [first (k+1) hk,first k hk.le]
    push_cast
    rw [add_mul,one_mul,add_sub_cancel_left]
    exact slope
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hk)
  rw [add_assoc,padded_tail,padded_tail,add_sub_add_left_eq_sub]
  exact ⟨(g r).1,(g r).2.trans h⟩

theorem from_natural_clock (g : Audit.A4338s1.claim_1) : Audit.A4338.claim_1 := by
  intro n lo hi t hp l r i k
  let a := t i k
  let b := t i (k+1)
  have ab : b - a ≤ hi := r _ _
  have lt : a < b := sub_pos.mp (hp.trans_le (l i k))
  have lh := (l i k).trans (r i k)
  change (window t a b).ncard ≤ _
  by_cases fin : (window t a b).Finite
  case neg =>
    rw [Set.Infinite.ncard fin]
    exact Nat.zero_le _
  have part (j : Fin n) : (range (t j) ∩ Ico a b).Finite := by
    apply fin.subset
    rintro _ ⟨⟨m,rfl⟩,hx⟩
    exact ⟨j,m,rfl,hx⟩
  choose u gap init hits start using fun j =>
    cut_at_first hp ab lh (t j) (fun m => ⟨l j m,r j m⟩) (part j)
  obtain ⟨H,lh',h,fl⟩ := wider_bound hp lh
  obtain ⟨N,hN⟩ := exists_nat_gt (hi/(H-lo))
  have hpN : 0 < (N:ℝ) := (div_pos (hp.trans_le lh) (sub_pos.mpr lh')).trans hN
  have big := ((div_lt_iff₀ (sub_pos.mpr lh')).mp hN).le
  let c : Clocks n := fun j => padded (u j) lo N
  have ok : valid c lo H := by
    refine ⟨hp,fun j => ?_,fun j => padded_ok hpN big h _ (gap j) (init j)⟩
    simp [c,padded,show 0 < N by exact_mod_cast hpN]
  obtain ⟨f,bound⟩ := g n c lo H ok i N
  rw [fl] at bound
  apply le_trans _ bound
  refine ncard_le_ncard_of_injOn (fun x : ℝ => N*lo+(x-a)) ?_ ?_ f
  · rintro _ ⟨j,m,rfl,hm⟩
    obtain ⟨s,hs⟩ := hits j m hm
    refine ⟨mem_iUnion.mpr ⟨j,N+s,?_⟩,?_⟩
    · rw [show c j (N+s) = _ from padded_tail _ _ _ _,hs]
    obtain ⟨hl,hr⟩ := start i k rfl lt
    have ca : c i N = N*lo := by simpa [c,hl] using padded_tail (u i) lo N 0
    have cb : c i (N+1) = N*lo+(b-a) := by rw [show c i (N+1) = _ from padded_tail _ _ _ _,hr]
    rw [ca,cb,mem_Ico]
    constructor <;> linarith [hm.1,hm.2]
  · intro x _ y _ e
    dsimp at e
    linarith

theorem solution : Audit.A4338.claim_1 ↔ Audit.A4338s1.claim_1 :=
  ⟨from_integer_clock,from_natural_clock⟩

end Sub.S4378
