import Mathlib
import Audit.A7770

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10884

open Audit.A7770 Finset
open scoped Classical

variable {s r : ℕ}
noncomputable def height6 (m : Fin r → ℕ) (v : Speeds r) : ℕ :=
  Finset.univ.sup fun j => m j * (v j).natAbs

def Lat6 (b v : Speeds r) := dotZ b v = 0

structure Frame6 (b : Speeds r) (m : Fin r → ℕ) (h : Fin s → ℕ)
    (v : Fin s → Speeds r) : Prop where
  pos : ∀ i, 0 < h i
  short : ∀ i, height6 m (v i) ≤ s * h i
  basis : ∀ z : Speeds r, Lat6 b z → ∃ a : Speeds s, (∑ i, a i • v i) = z
  floorBound : ∀ a : Speeds s, ∀ i, a i ≠ 0 → h i ≤ height6 m (∑ j, a j • v j)

noncomputable def ball6 (b : Speeds r) (m : Fin r → ℕ) (D : ℕ) : Finset (Speeds r) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(D:ℤ)) D).filter (fun v => Lat6 b v ∧ height6 m v ≤ D)

structure Raw6 (b : Speeds r) (m : Fin r → ℕ) (w : Fin s → Speeds r)
    (C : Fin s → Speeds r →ₗ[ℤ] ℤ) (D : ℤ) : Prop where
  pos : 0 < D
  lat : ∀ i, Lat6 b (w i)
  dual : ∀ i j, C i (w j) = if i=j then D else 0
  expansion : ∀ z, Lat6 b z → D • z = ∑ i, C i z • w i
  mono : Monotone (fun i => height6 m (w i))
  lower : ∀ z, Lat6 b z → ∀ i, C i z ≠ 0 → height6 m (w i) ≤ height6 m z

structure Tri6 (b : Speeds r) (m : Fin r → ℕ) (w : Fin s → Speeds r)
    (C : Fin s → Speeds r →ₗ[ℤ] ℤ) (v : Fin s → Speeds r) : Prop where
  lat : ∀ i, Lat6 b (v i)
  diag : ∀ i, 0 < C i (v i)
  higher : ∀ i j, i < j → C j (v i) = 0
  divides : ∀ z, Lat6 b z → ∀ i, (∀ j, i < j → C j z = 0) → C i (v i) ∣ C i z
  short : ∀ i, height6 m (v i) ≤ s * height6 m (w i)

variable {b : Speeds r} {m : Fin r → ℕ} {w : Fin s → Speeds r}
  {C : Fin s → Speeds r →ₗ[ℤ] ℤ} {D : ℤ}

def latFunc6 (b : Speeds r) : Speeds r →ₗ[ℤ] ℤ where
  toFun z := dotZ b z
  map_add' := by
    intro z u
    simp [dotZ,add_mul,sum_add_distrib]
  map_smul' := by
    intro c z
    simp [dotZ,mul_sum,mul_assoc]

theorem smallRow6 (u : Raw6 b m w C D) (i : Fin s) (x : Speeds r)
    (lat : Lat6 b x) (hi : ∀ j, i < j → C j x=0)
    (bd : ∀ j, (C j x).natAbs ≤ D.natAbs) :
    height6 m x ≤ s * height6 m (w i) := by
  unfold height6
  apply Finset.sup_le
  intro k _
  change m k * (x k).natAbs ≤ s * height6 m (w i)
  have eq : D * x k = ∑ j, C j x * w j k := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (u.expansion x lat) k
  have size : ∀ j, m k * (C j x * w j k).natAbs ≤ D.natAbs * height6 m (w i) := by
    intro j
    rcases le_or_gt j i with le|gt
    · have ord : m k * (w j k).natAbs ≤ height6 m (w j) :=
        Finset.le_sup (f:=fun d => m d * (w j d).natAbs) (mem_univ k)
      rw [Int.natAbs_mul,mul_left_comm]
      exact Nat.mul_le_mul (bd j) (ord.trans (u.mono le))
    simp [hi j gt]
  refine Nat.le_of_mul_le_mul_left ?_ (Int.natAbs_pos.mpr u.pos.ne')
  calc
    _ = m k * (∑ j, C j x * w j k).natAbs := by rw [←eq,Int.natAbs_mul,mul_left_comm]
    _ ≤ m k * ∑ j, (C j x * w j k).natAbs := Nat.mul_le_mul_left _ (Int.natAbs_sum_le _ _)
    _ ≤ ∑ _j : Fin s, D.natAbs * height6 m (w i) := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun j _ => size j
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_left_comm]

theorem normalizeRow6 (u : Raw6 b m w C D) (i : Fin s) :
    ∃ v : Speeds r, Lat6 b v ∧ 0 < C i v ∧ (∀ j, i < j → C j v=0) ∧
      (∀ z, Lat6 b z → (∀ j, i < j → C j z=0) → C i v ∣ C i z) ∧
      height6 m v ≤ s * height6 m (w i) := by
  let P := fun d : ℤ => 0 < d ∧ ∃ x, Lat6 b x ∧ (∀ j, i < j → C j x = 0) ∧ C i x=d
  have hd : P D :=
    ⟨u.pos,w i,u.lat i,fun j lt => by rw [u.dual,ite_eq_right (ne_of_gt lt)],by rw [u.dual,ite_eq_left rfl]⟩
  obtain ⟨d,⟨p,x,l,h,g⟩,lo⟩ := Int.exists_least_of_bdd (P:=P)
    ⟨0,fun _ e => e.1.le⟩ ⟨D,hd⟩
  have le := lo D hd
  change latFunc6 b x=0 at l
  have div : ∀ z, Lat6 b z → (∀ j, i < j → C j z=0) → d ∣ C i z := by
    intro z a q
    change latFunc6 b z=0 at a
    apply Int.dvd_of_emod_eq_zero
    by_contra hn
    have pos := lt_of_le_of_ne (Int.emod_nonneg (C i z) p.ne') (Ne.symm hn)
    refine (Int.emod_lt_of_pos (C i z) p).not_ge (lo _ ⟨pos,z-(C i z / d) • x,?_,?_,?_⟩)
    · change latFunc6 b _=0
      rw [map_sub,map_smul,a,l,smul_zero,sub_zero]
    · intro j ij
      rw [map_sub,map_smul,q j ij,h j ij,smul_zero,sub_zero]
    rw [map_sub,map_smul,g,smul_eq_mul]
    exact sub_eq_of_eq_add (Int.emod_add_ediv_mul _ _).symm
  let t := fun j => if j < i then C j x / D else 0
  let v := x - ∑ j, t j • w j
  have lat : Lat6 b v := by
    change latFunc6 b v=0
    have zeros (j) : latFunc6 b (w j)=0 := u.lat j
    simp only [v,map_sub,map_sum,map_smul,zeros,smul_zero,sum_const_zero,l,sub_zero]
  have val (j) : C j v = C j x - t j * D := by
    simp only [v,map_sub,map_sum,map_smul,u.dual,smul_eq_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  have eq : C i v=d := by simp [val,t,g]
  have hi : ∀ j, i < j → C j v=0 := by
    intro j lt
    simp [val,h j lt,t,not_lt_of_ge lt.le]
  refine ⟨v,lat,eq.symm ▸ p,hi,by rw [eq];exact div,smallRow6 u i v lat hi ?_⟩
  intro j
  rcases lt_trichotomy j i with lt|rfl|gt
  · rw [val,show t j = C j x / D by simp [t,lt],
      sub_eq_of_eq_add (Int.emod_add_ediv_mul _ _).symm]
    have := Int.emod_nonneg (C j x) u.pos.ne'
    have := Int.emod_lt_of_pos (C j x) u.pos
    omega
  · rw [eq]
    omega
  simp [hi j gt]

theorem normalize6 (u : Raw6 b m w C D) : ∃ v, Tri6 b m w C v := by
  choose v l p h f a using normalizeRow6 u
  exact ⟨v,l,p,h,fun z j i => f i z j,a⟩

-- An integer multiple of the coordinate map lets us perform exchanges
-- without separately choosing rational coordinates or common denominators.
structure Scaled6 (b : Speeds r) (w : Fin s → Speeds r)
    (C : Fin s → Speeds r →ₗ[ℤ] ℤ) (D : ℤ) : Prop where
  ne : D ≠ 0
  lat : ∀ i, Lat6 b (w i)
  dual : ∀ i j, C i (w j) = if i=j then D else 0
  expansion : ∀ z, Lat6 b z → D • z = ∑ i, C i z • w i


variable {b : Speeds r} {w : Fin s → Speeds r} {C : Fin s → Speeds r →ₗ[ℤ] ℤ} {D : ℤ}

theorem startScaled6 {b : Speeds (s+1)} (nz : b≠0) :
    ∃ (w : Fin s → Speeds (s+1)), ∃ C D, Scaled6 b w C D := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp nz
  let q := p.succAbove
  let w : Fin s → Speeds (s+1) := fun i j =>
    (if j=q i then b p else 0) - (if j=p then b (q i) else 0)
  let C : Fin s → Speeds (s+1) →ₗ[ℤ] ℤ := fun i => LinearMap.proj (q i)
  have ne (i) : q i ≠ p := p.succAbove_ne i
  have inj : Function.Injective q := Fin.succAbove_right_injective
  have val (i j) : w i (q j) = if j=i then b p else 0 := by
    simp only [w,ne,ite_false,sub_zero,inj.eq_iff]
  refine ⟨w,C,b p,hp,?_,fun i j => val j i,?_⟩
  · intro i
    simp only [Lat6,dotZ,w,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
      Finset.sum_ite_eq',mem_univ,ite_true]
    ring
  intro z hz
  change ∑ i, z i * b i = 0 at hz
  funext k
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,C,LinearMap.proj_apply]
  by_cases eq : k=p
  · subst k
    rw [Fin.sum_univ_succAbove _ p] at hz
    have key (i) : w i p = -b (q i) := by simp [w,(ne i).symm]
    simp only [key,mul_neg,Finset.sum_neg_distrib]
    rw [mul_comm,eq_neg_iff_add_eq_zero]
    exact hz
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
  change b p * z (q j) = ∑ i, z (q i) * w i (q j)
  simp only [val,mul_ite,mul_zero,Finset.sum_ite_eq,mem_univ,ite_true,mul_comm]

-- If C i z is nonzero, replacing w i by z preserves a scaled basis.
theorem Scaled6.replace (u : Scaled6 b w C D) {z : Speeds r} (hz : Lat6 b z)
    (i : Fin s) (hi : C i z ≠ 0) :
    ∃ C' D', Scaled6 b (Function.update w i z) C' D' := by
  let A : Fin s → Speeds r →ₗ[ℤ] ℤ :=
    fun j => if j=i then D • C i else C i z • C j - C j z • C i
  have self (x) : A i x=D*C i x := by simp [A]
  have other {j} (ne : j≠i) (x) : A j x=C i z*C j x-C j z*C i x := by simp [A,ne]
  refine ⟨A,C i z * D,mul_ne_zero hi u.ne,?_,?_,?_⟩
  · intro j
    by_cases e : j=i
    · rw [e,Function.update_self]
      exact hz
    rw [Function.update_of_ne e]
    exact u.lat j
  · intro j k
    by_cases e : k=i
    · subst k
      rw [Function.update_self]
      by_cases f : j=i
      · subst j
        rw [self,ite_eq_left rfl,mul_comm]
      rw [other f,ite_eq_right f,mul_comm,sub_self]
    rw [Function.update_of_ne e]
    by_cases f : j=i
    · subst j
      simp [self,u.dual,Ne.symm e]
    rw [other f,u.dual,u.dual,ite_eq_right (Ne.symm e)]
    split <;> ring
  intro x hx
  have term (j : Fin s) :
      A j x • Function.update w i z j =
        C i z • (C j x • w j) - C i x • (C j z • w j) +
          (if i=j then (D*C i x) • z else 0) := by
    by_cases e : j=i
    · subst j
      rw [Function.update_self,self,ite_eq_left rfl,smul_comm (C i z),sub_self,zero_add]
    rw [Function.update_of_ne e,other e,ite_eq_right (Ne.symm e),add_zero,
      sub_smul,mul_smul,mul_smul,smul_comm (C j z)]
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_eq,mem_univ,
    ite_true,←Finset.smul_sum,←u.expansion x hx,←u.expansion z hz]
  rw [mul_smul,mul_smul,smul_comm (C i x) D,sub_add_cancel]

theorem Scaled6.order (u : Scaled6 b w C D) (e : Equiv.Perm (Fin s)) :
    Scaled6 b (w ∘ e) (C ∘ e) D := by
  refine ⟨u.ne,fun i => u.lat (e i),?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,u.dual,e.injective.eq_iff]
  intro z hz
  exact (u.expansion z hz).trans (Equiv.sum_comp e (fun i => C i z • w i)).symm

theorem Scaled6.positive (u : Scaled6 b w C D) :
    Scaled6 b w (fun i => D • C i) (D*D) := by
  refine ⟨mul_ne_zero u.ne u.ne,u.lat,?_,?_⟩
  · intro i j
    simp [u.dual,mul_ite]
  intro z hz
  rw [mul_smul,u.expansion z hz,Finset.smul_sum]
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul]

theorem greedy6 {b : Speeds (s+1)} (nz : b≠0) (m : Fin (s+1) → ℕ) :
    ∃ (w : Fin s → Speeds (s+1)), ∃ C D, Raw6 b m w C D := by
  let S : Set ℕ := {n | ∃ (w : Fin s → Speeds (s+1)), ∃ C D,
    Scaled6 b w C D ∧ (∑ i, height6 m (w i))=n}
  obtain ⟨w₀,C₀,D₀,u₀⟩ := startScaled6 nz
  have non : S.Nonempty := ⟨_,w₀,C₀,D₀,u₀,rfl⟩
  obtain ⟨w,C,D,u,cost⟩ := (show sInf S ∈ S from Nat.sInf_mem non)
  let f := fun i => height6 m (w i)
  let e := Tuple.sort f
  have v := (u.order e).positive
  refine ⟨_,_,_,mul_self_pos.mpr u.ne,v.lat,v.dual,v.expansion,Tuple.monotone_sort f,?_⟩
  intro z hz i h
  have ne : C (e i) z ≠ 0 := by
    intro eq
    exact h (by simp [eq])
  obtain ⟨A,d,ex⟩ := u.replace hz (e i) ne
  by_contra! short
  have le : sInf S ≤ ∑ j, height6 m (Function.update w (e i) z j) :=
    Nat.sInf_le (s:=S) ⟨_,A,d,ex,rfl⟩
  rw [←cost] at le
  apply (not_lt.mpr le)
  apply Finset.sum_lt_sum
  · intro j _
    by_cases eq : j=e i
    · rw [eq,Function.update_self]
      exact short.le
    rw [Function.update_of_ne eq]
  exact ⟨e i,mem_univ _,by rw [Function.update_self]; exact short⟩

variable {b : Speeds r} {m : Fin r → ℕ} {w v : Fin s → Speeds r}
    {C : Fin s → Speeds r →ₗ[ℤ] ℤ} {D : ℤ}

-- Eliminate the last permitted coordinate. Divisibility makes each
-- elimination integral, and the higher coordinates remain zero.
theorem Tri6.span (f : Tri6 b m w C v) (u : Raw6 b m w C D) (z : Speeds r)
    (hz : Lat6 b z) : ∃ a : Speeds s, (∑ i, a i • v i)=z := by
  suffices ∀ n ≤ s, ∀ z, Lat6 b z → (∀ i : Fin s, n ≤ i.val → C i z=0) →
      ∃ a : Speeds s, (∑ i, a i • v i)=z from
    this s le_rfl z hz (fun i h => (i.isLt.not_ge h).elim)
  intro n
  induction n with
  | zero =>
    intro _ x hx van
    have eq := u.expansion x hx
    have zero (i) := van i (Nat.zero_le _)
    simp only [zero,zero_smul,sum_const_zero] at eq
    have x0 : x=0 := by
      funext j
      have k : D * x j=0 := congrFun eq j
      exact (mul_eq_zero.mp k).resolve_left u.pos.ne'
    exact ⟨0,by simp [x0]⟩
  | succ n ih =>
    intro hn x hx van
    let i : Fin s := ⟨n,hn⟩
    have high (j) (lt : i < j) : C j x=0 := van j lt
    obtain ⟨d,hd⟩ := f.divides x hx i high
    have inLat : Lat6 b (x-d • v i) := by
      have lat : latFunc6 b (v i)=0 := f.lat i
      change latFunc6 b x=0 at hx
      change latFunc6 b _=0
      rw [map_sub,map_smul,hx,lat,smul_zero,sub_zero]
    have low (j : Fin s) (le : n ≤ j.val) : C j (x-d • v i)=0 := by
      rw [map_sub,map_smul,smul_eq_mul]
      rcases (show i ≤ j from le).eq_or_lt with eq|lt
      · rw [←eq,hd,mul_comm,sub_self]
      rw [high j lt,f.higher i j lt,mul_zero,sub_zero]
    obtain ⟨a,e⟩ := ih (Nat.le_of_succ_le hn) _ inLat low
    refine ⟨fun j => a j + if i=j then d else 0,?_⟩
    simp only [add_smul,ite_smul,zero_smul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,e,
      sub_add_cancel]

-- At the greatest index in the support, the diagonal term survives and
-- all other terms vanish. Its height bounds every earlier nonzero entry.
theorem Tri6.bound (f : Tri6 b m w C v) (u : Raw6 b m w C D)
    (a : Speeds s) (i : Fin s) (hi : a i≠0) :
    height6 m (w i) ≤ height6 m (∑ j, a j • v j) := by
  let S := univ.filter (fun j => a j≠0)
  have hit : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  let j := S.max' ⟨i,hit⟩
  have last : j ∈ S := S.max'_mem _
  have after (k) (lt : j < k) : a k=0 := by
    by_contra ne
    exact lt.not_ge (S.le_max' k (mem_filter.mpr ⟨mem_univ _,ne⟩))
  have lat : Lat6 b (∑ k, a k • v k) := by
    have row (k) : latFunc6 b (v k)=0 := f.lat k
    change latFunc6 b _=0
    simp only [map_sum,map_smul,row,smul_zero,sum_const_zero]
  refine (u.mono (S.le_max' i hit)).trans (u.lower _ lat j ?_)
  rw [map_sum,Finset.sum_eq_single j]
  · rw [map_smul,smul_eq_mul]
    exact mul_ne_zero (mem_filter.mp last).2 (f.diag j).ne'
  · intro k _ ne
    rw [map_smul]
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [f.higher _ _ lt,smul_zero]
    rw [after _ gt,zero_smul]
  exact fun no => (no (mem_univ _)).elim

theorem frame6 {s : ℕ} (hs : 0 < s) {b : Speeds (s+1)} (nz : b≠0)
    {m : Fin (s+1) → ℕ} (hm : ∀ i, 0 < m i) :
    ∃ h : Fin s → ℕ, ∃ v, Frame6 b m h v := by
  clear hs
  obtain ⟨w,C,D,u⟩ := greedy6 nz m
  obtain ⟨v,f⟩ := normalize6 u
  refine ⟨fun i => height6 m (w i),v,?_,f.short,f.span u,f.bound u⟩
  intro i
  have ne : w i≠0 := by
    intro eq
    have diag := u.dual i i
    rw [eq,map_zero,ite_eq_left rfl] at diag
    exact u.pos.ne diag
  obtain ⟨j,nj⟩ := Function.ne_iff.mp ne
  exact (Nat.mul_pos (hm j) (Int.natAbs_pos.mpr nj)).trans_le
    (Finset.le_sup (f:=fun k => m k * (w i k).natAbs) (mem_univ j))

-- The first power of two giving a separation greater than 2D
-- overshoots that threshold by at most a factor of two.
private theorem dyadicBox6 {D u : ℕ} (pos : 0 < u) (small : u ≤ D) :
    ∃ k : ℕ, 2*D < 2^k*u ∧ 2^k*u ≤ 4*D := by
  have ex : ∃ k : ℕ, 2*D < 2^k*u :=
    ⟨2*D,Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases eq : Nat.find ex with
  | zero => simp; omega
  | succ k =>
    have prior : 2^k*u ≤ 2*D := le_of_not_gt (Nat.find_min ex (by omega : k < Nat.find ex))
    rw [pow_succ',mul_assoc]
    omega

private theorem heightDiffBox6 {r D d : ℕ} {m : Fin r → ℕ} {x y z : Speeds r}
    (hx : height6 m x ≤ D) (hy : height6 m y ≤ D)
    (hd : 0 < d) (eq : x-y = (d : ℤ) • z) :
    d * height6 m z ≤ 2*D := by
  rw [mul_comm,←Nat.le_div_iff_mul_le hd]
  apply Finset.sup_le
  intro i hi
  apply (Nat.le_div_iff_mul_le hd).mpr
  have a : m i * (x i).natAbs ≤ D := (Finset.le_sup (f:=fun j => m j * (x j).natAbs) hi).trans hx
  have b : m i * (y i).natAbs ≤ D := (Finset.le_sup (f:=fun j => m j * (y j).natAbs) hi).trans hy
  have c := congrFun eq i
  change x i - y i = (d : ℤ) * z i at c
  have bd : (x i - y i).natAbs ≤ (x i).natAbs + (y i).natAbs := by omega
  rw [c,Int.natAbs_mul,Int.natAbs_natCast] at bd
  calc
    _ = m i * (d * (z i).natAbs) := by ring
    _ ≤ m i * ((x i).natAbs + (y i).natAbs) := Nat.mul_le_mul_left _ bd
    _ ≤ 2*D := by rw [mul_add]; omega

-- Among the coordinates where two representatives differ, the smallest
-- modulus divides every difference, including the zero coordinates.
private theorem separateBox6 {r s D : ℕ} {b : Speeds r} {m : Fin r → ℕ}
    {h : Fin s → ℕ} {v : Fin s → Speeds r} (f : Frame6 b m h v)
    (k : Fin s → ℕ) (sep : ∀ i, 2*D < 2^(k i)*h i)
    {x y : Speeds r} (hx : height6 m x ≤ D) (hy : height6 m y ≤ D)
    {a c : Speeds s} (ax : (∑ j, a j • v j) = x) (cy : (∑ j, c j • v j) = y)
    (same : ∀ j, ((2^(k j) : ℕ) : ℤ) ∣ a j - c j) : x = y := by
  by_cases eq : a = c
  · exact ax.symm.trans (eq.symm ▸ cy)
  have ne : (univ.filter (fun j => a j ≠ c j)).Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp eq
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨i,hi,least⟩ := exists_min_image _ k ne
  let d : ℕ := 2^(k i)
  have common (j) : (d : ℤ) ∣ a j - c j := by
    by_cases e : a j = c j
    · simp [e]
    have le := least j (mem_filter.mpr ⟨mem_univ _,e⟩)
    have dv : d ∣ (2^(k j) : ℕ) := pow_dvd_pow _ le
    exact dvd_trans (by exact_mod_cast dv) (same j)
  choose w hw using common
  have wi : w i ≠ 0 := by
    intro zero
    exact (mem_filter.mp hi).2 (sub_eq_zero.mp (by rw [hw,zero,mul_zero]))
  have diff : x-y = (d : ℤ) • (∑ j, w j • v j) := by
    rw [←ax,←cy,←Finset.sum_sub_distrib,Finset.smul_sum]
    exact sum_congr rfl fun j _ => by rw [←sub_smul,hw,mul_smul]
  have upper := heightDiffBox6 hx hy (show 0 < d by unfold d; positivity) diff
  exact False.elim ((sep i).not_ge ((Nat.mul_le_mul_left d (f.floorBound w i wi)).trans upper))

theorem boxUpper6 {r s : ℕ} {b : Speeds r} {m : Fin r → ℕ}
    {h : Fin s → ℕ} {v : Fin s → Speeds r} (f : Frame6 b m h v)
    (D : ℕ) (hd : ∀ i, h i ≤ D) :
    (ball6 b m D).card * (∏ i, h i) ≤ (4*D)^s := by
  choose k sep bound using fun i => dyadicBox6 (f.pos i) (hd i)
  let d := fun i => (2 : ℕ)^(k i)
  have nonzero (i) : NeZero (d i) := ⟨by unfold d; positivity⟩
  let S := ball6 b m D
  have spec (z : ↥S) : Lat6 b z.val ∧ height6 m z.val ≤ D := (mem_filter.mp z.property).2
  choose a ha using fun z : ↥S => f.basis z.val (spec z).1
  let code : ↥S → ∀ i, ZMod (d i) := fun z i => a z i
  have inj : Function.Injective code := by
    intro x y eq
    apply Subtype.ext
    refine separateBox6 f k sep (spec x).2 (spec y).2 (ha x) (ha y) ?_
    intro j
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (d j)).mp (congrFun eq.symm j)
  have count := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe,Fintype.card_pi,ZMod.card] at count
  calc
    _ ≤ (∏ i, d i) * (∏ i, h i) := Nat.mul_le_mul_right _ count
    _ = ∏ i, d i * h i := (prod_mul_distrib).symm
    _ ≤ ∏ _i : Fin s, 4*D := prod_le_prod (fun i _ => bound i)
    _ = _ := by simp

noncomputable def posBox6 (m : Fin r → ℕ) (D : ℕ) : Finset (Speeds r) :=
  Fintype.piFinset fun i => Icc (0:ℤ) ((D / m i : ℕ):ℤ)

theorem posBoxCard6 {m : Fin r → ℕ} (hm : ∀ i, 0 < m i) (D : ℕ) :
    D^r ≤ (∏ i, m i) * (posBox6 m D).card := by
  rw [posBox6, Fintype.card_piFinset, ← prod_mul_distrib]
  calc
    D^r = ∏ _i : Fin r, D := by simp
    _ ≤ _ := by
      apply prod_le_prod
      intro i _
      have aux (k : ℕ) : ((k:ℤ) + 1 - 0).toNat = k + 1 := by omega
      rw [Int.card_Icc, aux, mul_add, mul_one]
      have := Nat.mod_add_div D (m i)
      have := Nat.mod_lt D (hm i)
      omega

theorem posBoxFiber6 {b : Speeds r} {m : Fin r → ℕ} (D : ℕ) :
    (posBox6 m D).card ≤ (ball6 b m D).card * ((posBox6 m D).image (dotZ b)).card := by
  apply card_le_mul_card_image
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  apply card_le_card_of_injOn (fun x => x - y)
  · intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    have small (i : Fin r) : (x i - y i).natAbs ≤ D / m i := by
      have := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
      have := mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
      omega
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
    · intro i
      simp only [mem_Icc, Pi.sub_apply]
      have := (small i).trans (Nat.div_le_self D (m i))
      omega
    · unfold Lat6 dotZ
      simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr hxy
    · apply Finset.sup_le
      intro i _
      simp only [Pi.sub_apply]
      exact (Nat.mul_le_mul_left _ (small i)).trans (Nat.mul_div_le _ _)
  · intro x _ a _ h
    exact sub_left_injective h

theorem posBoxImage6 {b : Speeds r} {m : Fin r → ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ i, |(b i:ℝ)| ≤ 2*t*(m i:ℝ)) (D : ℕ) :
    (((posBox6 m D).image (dotZ b)).card:ℝ) ≤ 4*r*t*D + 1 := by
  let K : ℝ := r * (2*t*D)
  have kp : 0 ≤ K := by unfold K; positivity
  have sub : (posBox6 m D).image (dotZ b) ⊆ Icc (-⌊K⌋) ⌊K⌋ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]
    unfold dotZ
    push_cast
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin r, 2*t*(D:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        obtain ⟨lo,hi⟩ := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
        have lo' : 0 ≤ (x i:ℝ) := by exact_mod_cast lo
        have hi' : (x i:ℝ) ≤ ((D / m i : ℕ):ℝ) := by
          simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr hi
        have cap : (m i:ℝ) * ((D / m i : ℕ):ℝ) ≤ D := by exact_mod_cast Nat.mul_div_le D (m i)
        rw [abs_mul, abs_of_nonneg lo']
        calc
          _ ≤ ((D / m i : ℕ):ℝ) * (2*t*(m i:ℝ)) :=
            mul_le_mul hi' (hb i) (abs_nonneg _) (by positivity)
          _ = 2*t*((m i:ℝ) * ((D / m i : ℕ):ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = K := by simp [K]
  have floorPos := Int.floor_nonneg.mpr kp
  apply le_trans (Nat.cast_le.mpr (card_le_card sub))
  rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  have := Int.floor_le K
  unfold K at *
  linarith

theorem boxLower6 {s : ℕ} {b : Speeds (s+1)} {m : Fin (s+1) → ℕ}
    (hm : ∀ i, 0 < m i) {t : ℝ} (ht : 1≤t) (hb : ∀ i, |(b i:ℝ)| ≤ 2*t*(m i:ℝ))
    (D : ℕ) (d : 0<D) :
    (D:ℝ)^s ≤ (5*((s:ℝ)+1)*t) * (∏ i, (m i:ℝ)) * ((ball6 b m D).card:ℝ) := by
  have low := (posBoxCard6 hm D).trans (Nat.mul_le_mul_left _ (posBoxFiber6 (b:=b) (m:=m) D))
  have im := posBoxImage6 (by linarith : 0 ≤ t) hb D
  rw [Nat.cast_add, Nat.cast_one] at im
  have one : 1 ≤ ((s:ℝ)+1)*t*D :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by simp) ht) (by exact_mod_cast d)
  have big : (((posBox6 m D).image (dotZ b)).card:ℝ) ≤ 5*((s:ℝ)+1)*t*D := by linarith
  apply le_of_mul_le_mul_right _ (by exact_mod_cast d : 0 < (D:ℝ))
  rw [← pow_succ]
  calc
    _ ≤ (∏ i, (m i:ℝ)) * (((ball6 b m D).card:ℝ) * (((posBox6 m D).image (dotZ b)).card:ℝ)) :=
      by exact_mod_cast low
    _ ≤ (∏ i, (m i:ℝ)) * (((ball6 b m D).card:ℝ) * (5*((s:ℝ)+1)*t*D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left big (by positivity)) (by positivity)
    _ = _ := by ring

theorem heightProd6 {s : ℕ} {b : Speeds (s+1)} {m : Fin (s+1) → ℕ}
    {h : Fin s → ℕ} {v : Fin s → Speeds (s+1)} (f : Frame6 b m h v)
    (hm : ∀ i, 0 < m i) {t : ℝ} (ht : 1 ≤ t) (hb : ∀ i, |(b i:ℝ)| ≤ 2*t*(m i:ℝ)) :
    (∏ i, (h i:ℝ)) ≤ 4^s * (5*((s:ℝ)+1)*t) * (∏ i, (m i:ℝ)) := by
  let D := univ.sup h + 1
  have d : 0 < D := Nat.succ_pos _
  have hd (i) : h i ≤ D := (le_sup (f := h) (mem_univ i)).trans (Nat.le_succ _)
  have low := boxLower6 hm ht hb D d
  have high : ((ball6 b m D).card:ℝ) * (∏ i, (h i:ℝ)) ≤ (4*(D:ℝ))^s := by
    exact_mod_cast boxUpper6 f D hd
  have tp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (pow_pos (by exact_mod_cast d : 0 < (D:ℝ)) s)
  calc
    _ ≤ ((5*((s:ℝ)+1)*t) * (∏ i, (m i:ℝ)) * ((ball6 b m D).card:ℝ)) * (∏ i, (h i:ℝ)) :=
      mul_le_mul_of_nonneg_right low (by positivity)
    _ = 5*((s:ℝ)+1)*t * (∏ i, (m i:ℝ)) * (((ball6 b m D).card:ℝ) * (∏ i, (h i:ℝ))) :=
      mul_assoc _ _ _
    _ ≤ 5*((s:ℝ)+1)*t * (∏ i, (m i:ℝ)) * (4*(D:ℝ))^s :=
      mul_le_mul_of_nonneg_left high (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem factorGrowth6 {s : ℕ} (hs : 0 < s) :
    (s:ℝ)^(6*s^2) * (3*((s:ℝ)+1)^2*4)^s * (5*((s:ℝ)+1)) ≤
      2*((s:ℝ)+1)^(6*(s+1)^2) := by
  let R := (s:ℝ)+1
  have h2 : 2 ≤ R := by
    have sp : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    unfold R
    linarith
  have h1 : 1 ≤ R := by linarith
  have hp : 0 ≤ R := by linarith
  have step : 3*R^2*4 ≤ R^6 := by
    have f : 12 ≤ R^4 := le_trans (by norm_num : (12:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) h2 4)
    convert mul_le_mul_of_nonneg_left f (sq_nonneg R) using 1 <;> ring
  have cost : 5*R ≤ 2*R^3 := by
    have f : 5 ≤ 2*R^2 := by nlinarith
    convert mul_le_mul_of_nonneg_right f hp using 1
    ring
  have exponent : 6*s^2 + 6*s + 3 ≤ 6*(s+1)^2 := by nlinarith
  calc
    _ ≤ R^(6*s^2) * (R^6)^s * (2*R^3) := by
      have le : (s:ℝ) ≤ R := by unfold R; simp
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) le _)
        (pow_le_pow_left₀ (by positivity) step _) (by positivity) (by positivity))
        cost (by positivity) (by positivity)
    _ = 2*R^(6*s^2 + 6*s + 3) := by rw [pow_add, pow_add, pow_mul R 6 s]; ring
    _ ≤ 2*R^(6*(s+1)^2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 exponent) (by norm_num)

theorem factor6 {s : ℕ} (hs : 0 < s) {b : Speeds (s+1)} {m : Fin (s+1) → ℕ}
    {h : Fin s → ℕ} {v : Fin s → Speeds (s+1)} (f : Frame6 b m h v)
    (hm : ∀ i, 0 < m i) {t : ℝ} (ht : 1 ≤ t) (hb : ∀ i, |(b i:ℝ)| ≤ 2*t*(m i:ℝ)) :
    (2*t)^s * (s:ℝ)^(6*s^2) * (∏ i, (2 * (((s:ℝ)+1)*s*(h i:ℝ)) + 1)) ≤
    (2*t)^(s+1) * (((s:ℝ)+1)^(6*(s+1)^2)) * (∏ i, (m i:ℝ)) := by
  have tp : 0 < t := by linarith
  let R := (s:ℝ)+1
  have rp : 1 ≤ R := by unfold R; simp
  have rn : 0 ≤ R := by linarith
  have side (i : Fin s) : 2*(R*s*(h i:ℝ)) + 1 ≤ 3*R^2*(h i:ℝ) := by
    have hi : 1 ≤ (h i:ℝ) := by exact_mod_cast f.pos i
    have sr : (s:ℝ) ≤ R := by unfold R; simp
    have one : 1 ≤ R^2*(h i:ℝ) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ rp) hi
    have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sr rn)
      (Nat.cast_nonneg (α:=ℝ) (h i))
    linarith
  have sides : (∏ i, (2 * (R*s*(h i:ℝ)) + 1)) ≤ (3*R^2)^s * (∏ i, (h i:ℝ)) := by
    calc
      _ ≤ ∏ i, 3*R^2*(h i:ℝ) := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => side i)
      _ = _ := by rw [prod_mul_distrib]; simp
  have sides' := sides.trans (mul_le_mul_of_nonneg_left (heightProd6 f hm ht hb) (by positivity))
  calc
    _ ≤ (2*t)^s * (s:ℝ)^(6*s^2) * ((3*R^2)^s * (4^s * (5*R*t) * (∏ i, (m i:ℝ)))) :=
      mul_le_mul_of_nonneg_left sides' (by positivity)
    _ = (2*t)^s * t * (∏ i, (m i:ℝ)) * ((s:ℝ)^(6*s^2) * (3*R^2*4)^s * (5*R)) :=
      by rw [mul_pow (3*R^2)]; ring
    _ ≤ (2*t)^s * t * (∏ i, (m i:ℝ)) * (2*R^(6*(s+1)^2)) :=
      mul_le_mul_of_nonneg_left (factorGrowth6 hs) (by positivity)
    _ = _ := by rw [pow_succ (2*t) s]; unfold R; ring

private theorem domainMem6 {r : ℕ} {N : Fin r → ℝ} {x : Speeds r} :
    x ∈ coeffBox N ↔ ∀ i, |(x i : ℝ)| ≤ N i := by
  rw [coeffBox,Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  rw [mem_Icc,←abs_le,Int.le_floor,Int.cast_abs]

-- A collision yields a nonzero integral relation. Rounding the widths up
-- inside the original volume factors keeps every weight positive.
theorem clash6 {r : ℕ} {w : Speeds r} {N : Fin r → ℝ} {t : ℝ}
    (hn : ∀ i, 0 < N i) (ht : 1 ≤ t) (bad : ¬tProper t w N) :
    ∃ (b : Speeds r) (m : Fin r → ℕ), b ≠ 0 ∧ Lat6 b w ∧ (∀ i, 0 < m i) ∧
      (∀ i, N i ≤ (m i:ℝ)) ∧ (∀ i, (m i:ℝ) ≤ 2*N i+1) ∧
      (∀ i, |(b i:ℝ)| ≤ 2*t*(m i:ℝ)) := by
  unfold tProper Set.InjOn at bad
  push Not at bad
  obtain ⟨x,hx,y,hy,same,ne⟩ := bad
  let m := fun i => ⌊2*N i+1⌋₊
  have lower (i) : N i ≤ (m i:ℝ) := by
    unfold m
    linarith [Nat.lt_floor_add_one (2*N i+1),hn i]
  refine ⟨x-y,m,sub_ne_zero.mpr ne,?_,?_,lower,?_,?_⟩
  · change (∑ i, w i * (x i - y i)) = 0
    rw [←sub_eq_zero.mpr same,dotZ,dotZ,←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · intro i
    exact_mod_cast (hn i).trans_le (lower i)
  · intro i
    exact Nat.floor_le (by linarith [hn i] : 0 ≤ 2*N i+1)
  intro i
  have a := abs_le.mp (domainMem6.mp hx i)
  have c := abs_le.mp (domainMem6.mp hy i)
  have bound := mul_le_mul_of_nonneg_left (lower i) (show 0 ≤ t by linarith)
  rw [Pi.sub_apply,Int.cast_sub,abs_le]
  constructor <;> linarith

private theorem domainShort6 {r s : ℕ} {b : Speeds r} {m : Fin r → ℕ}
    {h : Fin s → ℕ} {v : Fin s → Speeds r} {N : Fin r → ℝ}
    (hn : ∀ i, 0 < N i) (f : Frame6 b m h v) (le : ∀ i, N i ≤ (m i:ℝ))
    {x : Speeds r} (hx : x ∈ coeffBox N) (i : Fin s) :
    |(dotZ (v i) x : ℝ)| ≤ (r:ℝ)*s*(h i:ℝ) := by
  unfold dotZ
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin r, (s:ℝ)*h i := by
      refine sum_le_sum fun j _ => ?_
      have cap : m j * (v i j).natAbs ≤ s * h i :=
        (Finset.le_sup (f:=fun k => m k * (v i k).natAbs) (mem_univ j)).trans (f.short i)
      have realCap : (m j:ℝ) * ((v i j).natAbs:ℝ) ≤ (s:ℝ) * h i := by exact_mod_cast cap
      rw [←Int.cast_natCast (R:=ℝ) (v i j).natAbs,Int.natCast_natAbs,Int.cast_abs] at realCap
      rw [abs_mul]
      exact (mul_le_mul ((domainMem6.mp hx j).trans (le j)) le_rfl (abs_nonneg _)
        ((hn j).le.trans (le j))).trans realCap
    _ = _ := by simp [mul_assoc]

-- Express w in the given frame, and transpose the finite sum to obtain
-- new coefficients. Their bounds use the shortness of each frame vector.
theorem encase6 {r s : ℕ} {w b : Speeds r} {m : Fin r → ℕ} {h : Fin s → ℕ}
    {v : Fin s → Speeds r} {N : Fin r → ℝ}
    (hn : ∀ i, 0 < N i) (f : Frame6 b m h v) (le : ∀ i, N i ≤ (m i:ℝ))
    (k : Lat6 b w) :
    ∃ a : Speeds s, prog w N ⊆ prog a (fun i => (r:ℝ)*s*(h i:ℝ)) := by
  obtain ⟨a,eq⟩ := f.basis w k
  refine ⟨a,?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨fun i => dotZ (v i) x,domainMem6.mpr (domainShort6 hn f le hx),?_⟩
  rw [←eq]
  simp only [dotZ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sizeBox6 {N : Fin r → ℝ} (hn : ∀ i, 0 < N i) (w : Speeds r) :
    ((prog w N).card:ℝ) ≤ ∏ i, (2*N i+1) := by
  have e : (prog w N).card ≤ (coeffBox N).card := card_image_le
  refine (Nat.cast_le.mpr e).trans ?_
  rw [coeffBox,Fintype.card_piFinset,Nat.cast_prod]
  refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) ?_
  intro i _
  have l := Int.floor_le (N i)
  have p := Int.floor_nonneg.mpr (hn i).le
  rw [Int.card_Icc,←Int.cast_natCast (R:=ℝ),Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith

theorem singleton6 {N : Fin 1 → ℝ} {w : Speeds 1} {t : ℝ}
    (ht : 1 ≤ t) (bad : ¬tProper t w N) :
    ∃ u : Speeds 1, ∃ M : Fin 1 → ℝ, (∀ i, 0 < M i) ∧
      tProper t u M ∧ prog w N ⊆ prog u M ∧ ((prog u M).card:ℝ) ≤ 1 := by
  have wz : w 0=0 := by
    by_contra no
    apply bad
    intro a _ b _ e
    funext i
    fin_cases i
    exact mul_right_cancel₀ no (by simpa [dotZ] using e)
  let u : Speeds 1 := fun _ => 1
  let M : Fin 1 → ℝ := fun _ => 1/2
  have one : coeffBox M = {0} := by
    ext a
    simp only [coeffBox,Fintype.mem_piFinset,mem_Icc,mem_singleton,M,
      show ⌊(1:ℝ)/2⌋ = 0 by norm_num]
    constructor
    · intro h
      funext i
      have := h i
      change a i=0
      omega
    intro eq
    subst a
    simp
  have single : prog u M = {0} := by simp [prog,one,dotZ]
  refine ⟨u,M,fun i => by norm_num [M],?_,?_,by simp [single]⟩
  · intro a _ b _ e
    funext i
    fin_cases i
    simpa [dotZ,u] using e
  rw [single]
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  simp [dotZ,wz]

theorem properAll6 : Audit.A7770.claim_6 := by
  intro r
  induction r with
  | zero => intro w N t h;omega
  | succ s ih =>
    intro w N t h hn ht
    have p : 1 ≤ (2*t)^(s+1) * ((↑(s+1):ℝ))^(6*(s+1)^2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by simp))
    have big : 1 ≤ ∏ i, (2*N i+1) :=
      one_le_prod₀ (fun i _ => by linarith [hn i])
    by_cases ok : tProper t w N
    · refine ⟨s+1,w,N,h,le_rfl,hn,ok,Subset.rfl,(sizeBox6 hn w).trans ?_⟩
      exact le_mul_of_one_le_left (by linarith) p
    by_cases z : s=0
    · subst s
      obtain ⟨u,M,k,j,e,l⟩ := singleton6 ht ok
      exact ⟨1,u,M,le_rfl,le_rfl,k,j,e,l.trans (one_le_mul_of_one_le_of_one_le p big)⟩
    have hs := Nat.pos_of_ne_zero z
    obtain ⟨b,m,nz,lat,hm',low,top,hb⟩ := clash6 hn ht ok
    obtain ⟨h',v,f⟩ := frame6 hs nz hm'
    obtain ⟨a,sub⟩ := encase6 hn f low lat
    let W := fun i => ((s:ℝ)+1)*s*(h' i:ℝ)
    have pw : ∀ i, 0 < W i := by
      intro i
      have := f.pos i
      unfold W
      positivity
    have cover : prog w N ⊆ prog a W := by simpa only [Nat.cast_add,Nat.cast_one,W] using sub
    obtain ⟨k,u,M,mk,sz,pos,pr,co,bd⟩ := ih a W t hs pw ht
    refine ⟨k,u,M,mk,sz.trans (Nat.le_succ s),pos,pr,cover.trans co,?_⟩
    have z' := factor6 hs f hm' ht hb
    rw [Nat.cast_add,Nat.cast_one]
    exact (bd.trans z').trans (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => top i)) (by positivity))

-- [REPAIR] INDEX_CLARIFICATION L298,L303,L312: the printed final index n in the two box conditions means the rank r, as in the tuple and the multiplicity definition. We check all r coordinates.
-- [REPAIR] PROOF_COMPLETION L305-310: We supply the cited result directly. We count in integer boxes in the lattice orthogonal to a collision and reduce rank until the dilated progression is proper.
theorem prove_claim_6 : Audit.A7770.claim_6 := properAll6

end Sub.S10884
