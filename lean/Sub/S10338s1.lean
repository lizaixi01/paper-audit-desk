import Mathlib
import Audit.A10338
import Audit.A10338s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10338s1

open Audit.A10338 Audit.A10338s1 Finset

private abbrev J1 (n : ℕ) := ↥(Finset.Icc (1 : ℕ) n)
private abbrev P1 (n : ℕ) := Equiv.Perm (J1 n)
private abbrev T1 (n k : ℕ) := Fin k → J1 n
private noncomputable def labels1 (n : ℕ) : Fin n ≃ J1 n :=
  Fintype.equivOfCardEq (by unfold J1; rw [Fintype.card_fin,Fintype.card_coe]; simp [Nat.card_Icc])

private def idx1 {n k : ℕ} (e : Fin n ≃ J1 n) (a : CosetIndex n k) :
    T1 n k × T1 n k := (fun i => e (a.1 i),fun i => e (a.2 i))

private theorem inject1 {n k : ℕ} (e : Fin n ≃ J1 n) :
    Function.Injective (idx1 (k:=k) e) := by
  intro x y h
  apply Prod.ext
  · exact Function.Embedding.ext fun i =>
      e.injective (congrFun (congrArg Prod.fst h) i)
  · exact Function.Embedding.ext fun i =>
      e.injective (congrFun (congrArg Prod.snd h) i)

private theorem ok1 {n k : ℕ} (e : Fin n ≃ J1 n) (a : CosetIndex n k) :
    (idx1 e a).1 ∈ A_k n k ∧ (idx1 e a).2 ∈ A_k n k :=
  ⟨mem_filter.mpr ⟨mem_univ _,e.injective.comp a.1.injective⟩,
   mem_filter.mpr ⟨mem_univ _,e.injective.comp a.2.injective⟩⟩

private theorem cover1 {n k : ℕ} (e : Fin n ≃ J1 n)
    {u v : T1 n k} (hu : u ∈ A_k n k) (hv : v ∈ A_k n k) :
    ∃ a : CosetIndex n k, idx1 e a = (u,v) := by
  have h₁ : Function.Injective u := (mem_filter.mp hu).2
  have h₂ : Function.Injective v := (mem_filter.mp hv).2
  refine ⟨(⟨e.symm ∘ u,e.symm.injective.comp h₁⟩,
    ⟨e.symm ∘ v,e.symm.injective.comp h₂⟩),?_⟩
  exact Prod.ext (funext fun i => e.apply_symm_apply (u i))
    (funext fun i => e.apply_symm_apply (v i))

private def family1 {n k : ℕ} (e : Fin n ≃ J1 n) (a : CosetIndex n k) : Set (P1 n) :=
  T_coset n k (idx1 e a).1 (idx1 e a).2

private theorem family_iff1 {n k : ℕ} (e : Fin n ≃ J1 n) (C : Set (P1 n)) :
    IsKCoset n k C ↔ ∃ a : CosetIndex n k, family1 e a = C := by
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    obtain ⟨a,ha⟩ := cover1 e hu hv
    exact ⟨a,by unfold family1; rw [ha]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,(ok1 e a).1,_,(ok1 e a).2,rfl⟩

private theorem mem1 {n k : ℕ} (e : Fin n ≃ J1 n)
    (a : CosetIndex n k) (π : PermN n) :
    e.permCongr π ∈ family1 e a ↔ inCoset a π := by
  simp [family1,T_coset,idx1,inCoset,Equiv.permCongr_apply]

private theorem weight1 {n k : ℕ} (e : Fin n ≃ J1 n)
    (a : CosetIndex n k) (π : PermN n) :
    charFun (family1 e a) (e.permCongr π) = cosetInd a π := by
  classical
  simp only [charFun,cosetInd,mem1]

private theorem span1 {n k : ℕ} (e : Fin n ≃ J1 n)
    (f : PermN n → ℝ) (g : P1 n → ℝ) (hg : ∀ π, g (e.permCongr π) = f π) :
    f ∈ Vk n k ↔ g ∈ V_k n k := by
  classical
  constructor
  · intro hf
    have h : (fun ρ => f (e.permCongr.symm ρ)) ∈ V_k n k := by
      clear hg
      induction hf using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨a,rfl⟩ := hx
        apply Submodule.subset_span
        refine ⟨family1 e a, (family_iff1 e _).mpr ⟨a,rfl⟩,?_⟩
        funext ρ
        obtain ⟨π,rfl⟩ := e.permCongr.surjective ρ
        simp only [Equiv.symm_apply_apply,weight1]
      | zero => exact (V_k n k).zero_mem
      | add _ _ _ _ hx hy => exact (V_k n k).add_mem hx hy
      | smul a _ _ hx => exact (V_k n k).smul_mem a hx
    have he : (fun ρ => f (e.permCongr.symm ρ)) = g := by
      funext ρ
      simp only [← hg,Equiv.apply_symm_apply]
    rwa [he] at h
  · intro h
    have hf : (fun π => g (e.permCongr π)) ∈ Vk n k := by
      clear hg
      induction h using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨C,hC,rfl⟩ := hx
        obtain ⟨a,rfl⟩ := (family_iff1 e _).mp hC
        exact Submodule.subset_span ⟨a,funext fun π => (weight1 e a π).symm⟩
      | zero => exact (Vk n k).zero_mem
      | add _ _ _ _ hx hy => exact (Vk n k).add_mem hx hy
      | smul a _ _ hx => exact (Vk n k).smul_mem a hx
    rwa [show (fun π => g (e.permCongr π)) = f from funext hg] at hf

private theorem sum1 {n k : ℕ} (e : Fin n ≃ J1 n) (b : T1 n k → T1 n k → ℝ)
    (π : PermN n) :
    (∑ u ∈ A_k n k, ∑ v ∈ A_k n k, b u v • charFun (T_coset n k u v)) (e.permCongr π)
      = ∑ a : CosetIndex n k, b (idx1 e a).1 (idx1 e a).2 * cosetInd a π := by
  classical
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun a _ => idx1 e a) ?_ ?_ ?_ ?_
  · exact fun a _ => mem_product.mpr (ok1 e a)
  · exact fun _ _ _ _ ha => inject1 e ha
  · rintro ⟨u,v⟩ h
    obtain ⟨a,ha⟩ := cover1 e (mem_product.mp h).1 (mem_product.mp h).2
    exact ⟨a,mem_univ _,ha⟩
  · intro a _
    exact congrArg (b (idx1 e a).1 (idx1 e a).2 * ·) (weight1 e a π).symm

private theorem repr1 {n k : ℕ} (e : Fin n ≃ J1 n)
    (f : PermN n → ℝ) (g : P1 n → ℝ) (hg : ∀ π, g (e.permCongr π) = f π) :
    (∃ w : CosetIndex n k → ℝ, (∀ a, 0 ≤ w a) ∧
      ∀ π, f π = ∑ a, w a * cosetInd a π) ↔
    (∃ b : T1 n k → T1 n k → ℝ, (∀ u ∈ A_k n k, ∀ v ∈ A_k n k, 0 ≤ b u v) ∧
      g = ∑ u ∈ A_k n k, ∑ v ∈ A_k n k, b u v • charFun (T_coset n k u v)) := by
  classical
  constructor
  · rintro ⟨w,hw,hf⟩
    let b : T1 n k → T1 n k → ℝ := fun u v =>
      Function.extend (idx1 e) w (fun _ => 0) (u,v)
    have hb (a : CosetIndex n k) : b (idx1 e a).1 (idx1 e a).2 = w a :=
      (inject1 e).extend_apply w (fun _ => 0) a
    refine ⟨b,?_,?_⟩
    · intro u hu v hv
      obtain ⟨a,ha⟩ := cover1 e hu hv
      have hz := hb a
      rw [ha] at hz
      exact (hw a).trans_eq hz.symm
    · funext ρ
      obtain ⟨π,rfl⟩ := e.permCongr.surjective ρ
      rw [hg,hf,sum1]
      apply sum_congr rfl
      intro a _
      rw [hb]
  · rintro ⟨b,hb,hf⟩
    refine ⟨fun a => b (idx1 e a).1 (idx1 e a).2,
      fun a => hb _ (ok1 e a).1 _ (ok1 e a).2,?_⟩
    intro π
    exact ((hg π).symm.trans (congrFun hf _)).trans (sum1 e b π)

private def sep1 {n k : ℕ} (D : Finset (CosetIndex n k)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ π, ¬ (inCoset a π ∧ inCoset b π)

private theorem union1 {n k : ℕ} (e : Fin n ≃ J1 n)
    (D : Finset (CosetIndex n k)) (F : Set (Set (P1 n)))
    (present : ∀ a ∈ D, family1 e a ∈ F)
    (complete : ∀ C ∈ F, ∃ a ∈ D, family1 e a = C)
    (sep : sep1 D) (π : PermN n) :
    charFun (Set.sUnion F) (e.permCongr π) = ∑ a ∈ D, cosetInd a π := by
  classical
  by_cases h : e.permCongr π ∈ Set.sUnion F
  · obtain ⟨C,hC,hπ⟩ := Set.mem_sUnion.mp h
    obtain ⟨a,ha,rfl⟩ := complete C hC
    have hx := (mem1 e a π).mp hπ
    rw [sum_eq_single_of_mem a ha]
    · simp [charFun,h,cosetInd,hx]
    · intro b hb hba
      have hy : ¬ inCoset b π := fun hy => sep b hb a ha hba π ⟨hy,hx⟩
      simp [cosetInd,hy]
  · simp only [charFun,ite_eq_right h]
    symm
    apply sum_eq_zero
    intro a ha
    have hx : ¬ inCoset a π := fun hx =>
      h (Set.mem_sUnion.mpr ⟨_,present a ha,(mem1 e a π).mpr hx⟩)
    simp [cosetInd,hx]

private theorem parts1 {n k : ℕ} (e : Fin n ≃ J1 n)
    (f : PermN n → ℝ) (g : P1 n → ℝ) (hg : ∀ π, g (e.permCongr π) = f π) :
    (∃ D : Finset (CosetIndex n k), (∀ π, f π = ∑ a ∈ D, cosetInd a π) ∧ sep1 D) ↔
    (∃ F : Set (Set (P1 n)), (∀ C ∈ F, IsKCoset n k C) ∧
      F.Pairwise Disjoint ∧ g = charFun (Set.sUnion F)) := by
  classical
  constructor
  · rintro ⟨D,hd,sep⟩
    let F : Set (Set (P1 n)) := family1 (k:=k) e '' (D : Set (CosetIndex n k))
    have present : ∀ a ∈ D, family1 e a ∈ F := fun a ha => ⟨a,ha,rfl⟩
    have complete : ∀ C ∈ F, ∃ a ∈ D, family1 e a = C := fun _ hc => hc
    refine ⟨F,?_,?_,?_⟩
    · intro C h
      obtain ⟨a,_,rfl⟩ := complete C h
      exact (family_iff1 e _).mpr ⟨a,rfl⟩
    · intro C hC B hB hne
      obtain ⟨a,ha,rfl⟩ := complete C hC
      obtain ⟨b,hb,rfl⟩ := complete B hB
      apply Set.disjoint_left.mpr
      intro ρ h₁ h₂
      obtain ⟨π,rfl⟩ := e.permCongr.surjective ρ
      exact sep a ha b hb (fun h => hne (congrArg (family1 e) h)) π
        ⟨(mem1 e a π).mp h₁,(mem1 e b π).mp h₂⟩
    · funext ρ
      obtain ⟨π,rfl⟩ := e.permCongr.surjective ρ
      exact (hg π).trans ((hd π).trans (union1 e D F present complete sep π).symm)
  · rintro ⟨F,hF,pair,hg'⟩
    let _ : Fintype F := Fintype.ofFinite F
    choose a ha using fun C : F => (family_iff1 (k:=k) e C.val).mp (hF C.val C.property)
    let D := univ.image a
    have present : ∀ t ∈ D, family1 e t ∈ F := by
      intro t ht
      obtain ⟨C,_,rfl⟩ := mem_image.mp ht
      rw [ha C]
      exact C.property
    have complete : ∀ C ∈ F, ∃ t ∈ D, family1 e t = C := by
      intro C hC
      exact ⟨a ⟨C,hC⟩,mem_image_of_mem _ (mem_univ _),ha ⟨C,hC⟩⟩
    have sep : sep1 D := by
      intro b hb c hc hbc π h
      obtain ⟨B,_,rfl⟩ := mem_image.mp hb
      obtain ⟨C,_,rfl⟩ := mem_image.mp hc
      have hne : B.val ≠ C.val := fun h => hbc (congrArg a (Subtype.ext h))
      have hB := (mem1 e _ π).mpr h.1
      have hC := (mem1 e _ π).mpr h.2
      rw [ha B] at hB
      rw [ha C] at hC
      exact Set.disjoint_left.mp (pair B.property C.property hne) hB hC
    refine ⟨D,?_,sep⟩
    intro π
    exact ((hg π).symm.trans (congrFun hg' _)).trans (union1 e D F present complete sep π)

theorem solution : Audit.A10338.claim_1 ↔ Audit.A10338s1.claim_1 := by
  constructor
  · intro h n k g hv hn
    let e := labels1 n
    let f := fun π => g (e.permCongr π)
    have hg : ∀ π, g (e.permCongr π) = f π := fun _ => rfl
    obtain ⟨hw,hb⟩ := h n k f ((span1 e f g hg).mpr hv) (fun π => hn _)
    exact ⟨(repr1 e f g hg).mp hw,
      fun bit => (parts1 e f g hg).mp (hb (fun π => bit _))⟩
  · intro h n k f hv hn
    let e := labels1 n
    let g := fun ρ => f (e.permCongr.symm ρ)
    have hg : ∀ π, g (e.permCongr π) = f π := fun π =>
      congrArg f (e.permCongr.symm_apply_apply π)
    obtain ⟨hw,hb⟩ := h n k g ((span1 e f g hg).mp hv) (fun ρ => hn _)
    exact ⟨(repr1 e f g hg).mpr hw,
      fun bit => (parts1 e f g hg).mpr (hb (fun ρ => bit _))⟩

end Sub.S10338s1
