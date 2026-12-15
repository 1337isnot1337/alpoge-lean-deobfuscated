/- Reading edition
Computes both components of integer polynomial evaluation on dual numbers using partial
derivatives and proves compatibility of evaluation with specialization of a block of
variables.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.Cone

private lemma dual_eval_fst_eq_aeval {K ι : Type} [CommRing K] (f : MvPolynomial ι ℤ) (b : ι → DualNumber K) :
    (eval₂ (Int.castRingHom _) b f).fst = aeval (fun j => (b j).fst) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : eval₂ (Int.castRingHom (DualNumber K)) b (C a) = a := by rw [eval₂_C]; rfl
    have h2 : aeval (fun j => (b j).fst) (C a : MvPolynomial ι ℤ) = a := by rw [aeval_C, algebraMap_int_eq]; rfl
    rw [h1, h2, TrivSqZeroExt.fst_intCast]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma dual_eval_snd_eq_sum_pderiv {K ι : Type} [CommRing K] [Fintype ι] [DecidableEq ι] (f : MvPolynomial ι ℤ)
    (b : ι → DualNumber K) :
    (eval₂ (Int.castRingHom _) b f).snd = ∑ j, (b j).snd * aeval (fun j => (b j).fst) (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : eval₂ (Int.castRingHom (DualNumber K)) b (C a) = a := by rw [eval₂_C]; rfl
    rw [h1, TrivSqZeroExt.snd_intCast]
    simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, TrivSqZeroExt.snd_mul, dual_eval_fst_eq_aeval, hp, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, pderiv_mul, pderiv_X, map_add, mul_add,
      Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm, apply_ite, Finset.sum_ite_eq]
    ring

private lemma map_aeval_eq_aeval_comp4 {A B ι : Type} [CommRing A] [CommRing B] (g : A →+* B) (a : ι → A)
    (f : MvPolynomial ι ℤ) : g (aeval a f) = aeval (g ∘ a) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma eval_after_specializing_left2 {R B ν σ : Type} [CommRing R] [CommRing B] (φ : R →+* B) (c : ν → R) (β : σ → B)
    (f : MvPolynomial (ν ⊕ σ) ℤ) :
    eval₂ φ β (aeval (Sum.elim (fun p => C (c p)) X) f) = aeval (Sum.elim (φ ∘ c) β) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : aeval (Sum.elim (fun p => C (c p)) X) (C a : MvPolynomial (ν ⊕ σ) ℤ) = (a : MvPolynomial σ R) := by
      rw [aeval_C]; exact map_intCast _ a
    have h2 : aeval (Sum.elim (φ ∘ c) β) (C a : MvPolynomial (ν ⊕ σ) ℤ) = (a : B) := by
      rw [aeval_C, algebraMap_int_eq]; rfl
    rw [h1, h2]
    exact map_intCast (eval₂Hom φ β) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => cases j <;> simp [hp]

theorem specialization_via_dual_numbers : TowerFinitenessImpliesSpreading := by
  intro hPremise Q K _ _ _ x hL hx
  classical
  let R₀ : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range x)
  let c : Fin Q.N → R₀ := fun p => ⟨x p, Algebra.subset_adjoin ⟨p, rfl⟩⟩
  let P : Fin Q.r → Fin Q.q → MvPolynomial (Fin Q.N ⊕ Fin Q.A) R₀ :=
    fun S i => aeval (Sum.elim (fun p => C (c p)) X) (Q.presentedSubmodule S i)
  have hP : ∀ (B : Type) [CommRing B] [Algebra R₀ B] S i (β : Fin Q.N ⊕ Fin Q.A → B),
      aeval β (P S i) = aeval (Sum.elim (fun p => algebraMap R₀ B (c p)) β) (Q.presentedSubmodule S i) := by
    intro B _ _ S i β
    rw [aeval_def]
    exact eval_after_specializing_left2 _ _ _ _
  have hFstDetermines : ∀ S, ∀ b b' : Fin Q.N ⊕ Fin Q.A → DualNumber K, (∀ j, (b j).fst = (b' j).fst) →
      IsUnit (aeval b (1 : MvPolynomial (Fin Q.N ⊕ Fin Q.A) R₀)) →
      (∀ i, aeval b (P S i) = 0 ∧ aeval b' (P S i) = 0) → b = b' := by
    intro S b b' hfst _ hb
    have key : ∀ b : Fin Q.N ⊕ Fin Q.A → DualNumber K, (∀ i, aeval b (P S i) = 0) → ∀ j, (b j).snd = 0 := by
      intro b hb
      have hFstEq : (fun j => (Sum.elim (fun p => algebraMap R₀ (DualNumber K) (c p)) b j).fst) =
          Sum.elim x (fun j => (b j).fst) := by
        funext j
        rcases j with p | j <;> simp [c, TrivSqZeroExt.algebraMap_eq_inl]
      have hBaseSol : Q.IsGlobalSection x S (fun j => (b j).fst) := fun i => by
        have h := congrArg TrivSqZeroExt.fst ((hP _ S i b).symm.trans (hb i))
        rwa [aeval_def, algebraMap_int_eq, dual_eval_fst_eq_aeval, hFstEq, TrivSqZeroExt.fst_zero] at h
      have hDualSol := hL.pullback_unique K x S (fun j => (b j).fst) hx hBaseSol (fun j => (b j).snd) fun i => by
        have h := congrArg TrivSqZeroExt.snd ((hP _ S i b).symm.trans (hb i))
        rw [aeval_def, algebraMap_int_eq, dual_eval_snd_eq_sum_pderiv, Fintype.sum_sum_type, hFstEq, TrivSqZeroExt.snd_zero] at h
        simpa [c, TrivSqZeroExt.algebraMap_eq_inl] using h
      exact fun j => congrFun hDualSol j
    funext j
    exact TrivSqZeroExt.ext (hfst j)
      (by rw [key b (fun i => (hb i).1), key b' (fun i => (hb i).2)])
  choose Z T hDataZ hT using fun S => hPremise R₀ K (Fin Q.N ⊕ Fin Q.A) (Fin Q.q) (P S) 1 (hFstDetermines S)
  have hZS : ∀ S β, β ∈ Z S ↔ Q.IsGlobalSection x S β := by
    intro S β
    rw [hDataZ]
    simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, true_and, hP]
    rfl
  have hSolUnion : Q.forms2 x = ⋃ S, (fun β : Fin Q.N ⊕ Fin Q.A → K => (S, fun p => β (Sum.inl p))) ''
      (Z S : Set (Fin Q.N ⊕ Fin Q.A → K)) := by
    ext ⟨S, z⟩
    simp only [System.forms2, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Finset.mem_coe, hZS,
      Prod.mk.injEq]
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨S, Sum.elim z b, hb, rfl, rfl⟩
    · rintro ⟨S', β, hβ, rfl, rfl⟩
      refine ⟨fun a => β (Sum.inr a), ?_⟩
      convert hβ using 1
      funext j
      rcases j with p | a <;> rfl
  obtain ⟨l₀, hl₀⟩ := hx.2
  let T' : Finset K := Finset.univ.image x ∪ {(aeval x (Q.δ Q.base l₀))⁻¹} ∪
    Finset.univ.biUnion fun S => T S ∪ (Z S).biUnion fun β => Finset.univ.image β
  refine ⟨by rw [hSolUnion]; exact Set.finite_iUnion fun S => (Z S).finite_toSet.image _, T', ?_⟩
  intro R hR
  have hxR : ∀ p, x p ∈ R := fun p =>
    hR (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ p))))
  have hdR : (aeval x (Q.δ Q.base l₀))⁻¹ ∈ R :=
    hR (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hTR : ∀ S, (T S : Set K) ⊆ R := fun S t ht =>
    hR (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ S, Finset.mem_union_left _ ht⟩))
  have hBetaMemR : ∀ S, ∀ β ∈ Z S, ∀ j, β j ∈ R := fun S β hβ j =>
    hR (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ S, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨β, hβ, Finset.mem_image_of_mem β (Finset.mem_univ j)⟩)⟩))
  have hle : R₀ ≤ R := Algebra.adjoin_le (by rintro _ ⟨p, rfl⟩; exact hxR p)
  let R' : Subalgebra R₀ K := { R.toSubsemiring with algebraMap_mem' := fun r => hle r.2 }
  let e : R' →+* R :=
    { toFun := fun a => ⟨a.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hFormsMem2 : ∀ (i : Q.forms2 x) p, i.1.2 p ∈ R := by
    rintro ⟨⟨S, z⟩, b, hb⟩ p
    exact hBetaMemR S _ ((hZS S _).2 hb) (Sum.inl p)
  have hcoe : ∀ {ι : Type} (a : ι → R) (f : MvPolynomial ι ℤ), ((aeval a f : R) : K) = aeval (fun j => (a j : K)) f :=
    fun a f => map_aeval_eq_aeval_comp4 (R.val : R →+* K) a f
  refine ⟨fun p => ⟨x p, hxR p⟩, fun i p => ⟨i.1.2 p, hFormsMem2 i p⟩, fun p => rfl, fun i p => rfl, ?_⟩
  intro L _ ρ
  refine ⟨⟨fun i => ?_, l₀, ?_⟩, ?_⟩
  · have h0 : aeval (fun p => (⟨x p, hxR p⟩ : R)) (Q.eqn i) = 0 := Subtype.ext (by rw [hcoe]; exact hx.1 i)
    rw [← map_aeval_eq_aeval_comp4, h0, map_zero]
  · have h1 : aeval (fun p => (⟨x p, hxR p⟩ : R)) (Q.δ Q.base l₀) * ⟨_, hdR⟩ = 1 :=
      Subtype.ext (by rw [Subalgebra.coe_mul, hcoe]; exact mul_inv_cancel₀ hl₀)
    rw [← map_aeval_eq_aeval_comp4]
    intro h
    have h2 := congrArg ρ h1
    rw [map_mul, h, zero_mul, map_one] at h2
    exact zero_ne_one h2
  · ext ⟨S, w⟩
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨hwMem, hwSpec, hwb⟩ := hT S R' (hTR S) L (ρ.comp e) (Sum.elim w b) (by simp) fun i => by
        rw [eval_after_specializing_left2]
        exact hb i
      have hs : Q.IsGlobalSection x S (fun j => (hwMem j : K)) := (hZS S _).1 hwSpec
      refine ⟨⟨(S, fun p => (hwMem (Sum.inl p) : K)), fun a => (hwMem (Sum.inr a) : K), ?_⟩, ?_⟩
      · convert hs using 1
        funext j
        rcases j with p | a <;> rfl
      · refine Prod.ext rfl (funext fun p => ?_)
        exact (congrFun hwb (Sum.inl p)).symm
    · rintro ⟨i, hi⟩
      simp only [Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      obtain ⟨b₀, hb₀⟩ := i.2
      have hbMem6 : ∀ a, b₀ a ∈ R := fun a => hBetaMemR _ _ ((hZS _ _).2 hb₀) (Sum.inr a)
      refine ⟨fun a => ρ ⟨b₀ a, hbMem6 a⟩, fun k => ?_⟩
      have h0 : aeval (Sum.elim (fun p => (⟨x p, hxR p⟩ : R))
          (Sum.elim (fun p => (⟨i.1.2 p, hFormsMem2 i p⟩ : R)) fun a => ⟨b₀ a, hbMem6 a⟩)) (Q.presentedSubmodule i.1.1 k) = 0 := by
        refine Subtype.ext ?_
        rw [hcoe]
        convert hb₀ k using 2
        congr 1
        funext j
        rcases j with p | p | a <;> rfl
      have h1 := congrArg ρ h0
      rw [map_aeval_eq_aeval_comp4, map_zero] at h1
      convert h1 using 2
      congr 1
      funext j
      rcases j with p | p | a <;> rfl

end ArithmeticCore.MilnorWood2.Cone
