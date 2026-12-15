/- Reading edition
Shows that a large subspace of quadratic sections yields, inside its fifth power, a finite
subspace regular at given places whose elements vanishing to higher order there must be
zero.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.F.FivePartCountingBounds
import P.Arithmetic.E.EvaluationAtFinitePlaces

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module

namespace EvaluationAtPlaces

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem exists_quintic_vanishing_subspace (hL : FunctionFieldInputs) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (Γ : Finset (Place5 k F)) (hU : U ≤ X.R 2 0) (hc : 3 * genus2 k F ≤ finrank k U + c + 3)
    (hg : 100 ≤ genus2 k F) (hΓ : Γ.card ≤ 4 * genus2 k F) (hK : ∀ P ∈ Γ, X.K P = 0) :
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W,
      (∀ P ∈ Γ, P.OrderAtLeast3 0 w) ∧ ((∀ P ∈ Γ, P.OrderAtLeast3 1 w) → w = 0) := by
  classical
  have : Infinite k := by
    have := (inferInstance : IsCurveFunctionField k F).isAlgClosed2
    infer_instance
  have hreg : U ≤ integralAtSubmodule hL Γ := fun f hf P hP => upperTail_zero_of_frame hL X (hK P hP) (hU hf)
  have hTailMul : ∀ (P : Place5 k F) {a b : F}, P.OrderAtLeast3 0 a → P.OrderAtLeast3 0 b →
      P.val (a * b) = P.val a * P.val b :=
    fun P _ _ ha hb => P.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul ha hb
  obtain ⟨part, hPart⟩ := exists_five_part_partition_card_le ↥Γ
  let A : Fin 5 → Finset (Place5 k F) := fun i =>
    (Finset.univ.filter fun x : ↥Γ => part x = i).map (Function.Embedding.subtype _)
  have hCardA : ∀ i, (A i).card = (Finset.univ.filter fun x : ↥Γ => part x = i).card :=
    fun i => Finset.card_map _
  have hMemPart : ∀ i (x : ↥Γ), x.1 ∈ A i ↔ part x = i := by
    intro i x
    simp [A]
  have hPartSub : ∀ i, ∀ P ∈ A i, P ∈ Γ := by
    intro i P hP
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hP
    obtain ⟨x, -, rfl⟩ := hP
    exact x.2
  have hPartCardBound : ∀ i, (A i).card ≤ 4 * genus2 k F / 5 + 1 := by
    intro i
    have := hPart i
    rw [Fintype.card_coe] at this
    rw [hCardA]
    omega
  have hPartsDisjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hPi hPMem2
    have hP := hPartSub i P hPi
    exact hij (((hMemPart i ⟨P, hP⟩).mp hPi).symm.trans ((hMemPart j ⟨P, hP⟩).mp hPMem2))
  have hu : ∀ i j : Fin 5, i ≠ j → ∃ u ∈ U, (∀ P ∈ A j, P.val u = 0) ∧
      ((A i).filter fun P => P.val u = 0).card ≤ c := by
    intro i j hij
    obtain ⟨Y, hY, hYProp⟩ := exists_evaluation_image hL X U c hU hc (A j) (A i) (hPartsDisjoint j i (Ne.symm hij))
      (fun P hP => hK P (by rcases Finset.mem_union.mp hP with h | h <;> exact hPartSub _ P h))
      (by have := hPartCardBound i; have := hPartCardBound j; omega)
    obtain ⟨y, hy, hy0⟩ := exists_few_zeros Y c (by rw [Fintype.card_coe]; exact hY)
    obtain ⟨u, huMem, hu0, huEq⟩ := hYProp y hy
    refine ⟨u, huMem, hu0, ?_⟩
    simp_rw [huEq] at hy0
    rwa [card_filter_subtype (A i) (fun P => P.val u = 0)] at hy0
  choose! u huMem hu0 hucard using hu
  have h4 : ∀ i : Fin 5, (Finset.univ.erase i).card = 4 := fun i => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  let m : Fin 5 → F := fun i => ∏ j ∈ Finset.univ.erase i, u i j
  have hmMemPow : ∀ i, m i ∈ U ^ 4 := by
    intro i
    have key : ∀ s : Finset (Fin 5), s ⊆ Finset.univ.erase i → ∏ j ∈ s, u i j ∈ U ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.prod_empty, Finset.card_empty, pow_zero]
        exact Submodule.one_le.mp le_rfl
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Submodule.mul_mem_mul
          (huMem i a (Finset.ne_of_mem_erase (hs (Finset.mem_insert_self a s))).symm)
          (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
    simpa [h4 i] using key _ (Finset.Subset.refl _)
  have hmMem : ∀ i, m i ∈ integralAtSubmodule hL Γ := fun i => pow_le_integralAt hL hreg 4 (hmMemPow i)
  have hmVal : ∀ i, ∀ P ∈ Γ, P.val (m i) = ∏ j ∈ Finset.univ.erase i, P.val (u i j) :=
    fun i P hP => (val_prod_and_regular hL P _ _ fun j hj =>
      hreg (huMem i j (Finset.ne_of_mem_erase hj).symm) P hP).1
  let Z : Fin 5 → Finset (Place5 k F) := fun i => (A i).filter fun P => P.val (m i) = 0
  have hZCard : ∀ i, (Z i).card ≤ 4 * c := by
    intro i
    have hsub : Z i ⊆ (Finset.univ.erase i).biUnion
        fun j => (A i).filter fun P => P.val (u i j) = 0 := by
      intro P hP
      obtain ⟨hPMem, h0⟩ := Finset.mem_filter.mp hP
      rw [hmVal i P (hPartSub i P hPMem)] at h0
      obtain ⟨j, hj, hj0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hPMem, hj0⟩⟩
    calc (Z i).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.univ.erase i, ((A i).filter fun P => P.val (u i j) = 0).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.univ.erase i, c :=
        Finset.sum_le_sum fun j hj => hucard i j (Finset.ne_of_mem_erase hj).symm
      _ = 4 * c := by rw [Finset.sum_const, h4 i, smul_eq_mul]
  have hY : ∀ i, ∃ Y : Submodule k (↥(A i \ Z i) → k), (A i \ Z i).card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ v ∈ U, (∀ P ∈ (∅ : Finset (Place5 k F)), P.val v = 0) ∧
        ∀ P : ↥(A i \ Z i), y P = P.1.val v := fun i =>
    exists_evaluation_image hL X U c hU hc ∅ (A i \ Z i) (Finset.disjoint_empty_left _)
      (fun P hP => by
        rw [Finset.empty_union] at hP
        exact hK P (hPartSub i P (Finset.mem_sdiff.mp hP).1))
      (by
        have := hPartCardBound i
        have := Finset.card_le_card (Finset.sdiff_subset (s := A i) (t := Z i))
        simp only [Finset.card_empty]
        omega)
  choose Y hYSpec35 hYProp using hY
  have h5 : U ^ 5 ≤ integralAtSubmodule hL Γ := pow_le_integralAt hL hreg 5
  let φ := evaluationLinearMap hL (U ^ 5) h5
  have hmul : ∀ i, ∀ v ∈ U, v * m i ∈ U ^ 5 := fun i v hWitness => by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ']
    exact Submodule.mul_mem_mul hWitness (hmMemPow i)
  let T : Fin 5 → Submodule k (↥Γ → k) := fun i =>
    Submodule.span k {f | ∃ v ∈ U, f = fun x : ↥Γ => x.1.val (v * m i)}
  have hTRange : ∀ i, T i ≤ LinearMap.range φ := by
    intro i
    rw [Submodule.span_le]
    rintro f ⟨v, hWitness, rfl⟩
    exact ⟨⟨v * m i, hmul i v hWitness⟩, rfl⟩
  have hT : ∀ i, ∀ f ∈ T i, ∀ x : ↥Γ, part x ≠ i → f x = 0 := by
    intro i f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v, hWitness, rfl⟩ := hf
      intro x hx
      have hxA : x.1 ∈ A (part x) := (hMemPart _ x).mpr rfl
      change x.1.val (v * m i) = 0
      rw [hTailMul x.1 (hreg hWitness x.1 x.2) (hmMem i x.1 x.2), hmVal i x.1 x.2,
        Finset.prod_eq_zero (i := part x) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
          (hu0 i (part x) (Ne.symm hx) x.1 hxA), mul_zero]
    | zero => intro x _; rfl
    | add f g _ _ hf hg => intro x hx; simp [hf x hx, hg x hx]
    | smul a f _ hf => intro x hx; simp [hf x hx]
  have hcard : ∀ i, (Finset.univ.filter fun x : ↥Γ => part x = i).card ≤
      finrank k (T i) + 5 * c := by
    intro i
    rw [← hCardA]
    have hDiffMemGamma : ∀ x : ↥(A i \ Z i), x.1 ∈ Γ := fun x => hPartSub i x.1 (Finset.mem_sdiff.mp x.2).1
    let ψ : (↥Γ → k) →ₗ[k] (↥(A i \ Z i) → k) :=
      LinearMap.pi fun x => (x.1.val (m i))⁻¹ • LinearMap.proj ⟨x.1, hDiffMemGamma x⟩
    have hYMap : Y i ≤ (T i).map ψ := by
      intro y hy
      obtain ⟨v, hWitness, -, hyv⟩ := hYProp i y hy
      refine ⟨fun x : ↥Γ => x.1.val (v * m i), Submodule.subset_span ⟨v, hWitness, rfl⟩, ?_⟩
      funext x
      have hm0 : x.1.val (m i) ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp x.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x.2).1, h⟩)
      simp only [ψ, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
      rw [hyv x, hTailMul x.1 (hreg hWitness x.1 (hDiffMemGamma x)) (hmMem i x.1 (hDiffMemGamma x))]
      field_simp
    have e1 : finrank k (Y i) ≤ finrank k ((T i).map ψ) := Submodule.finrank_mono hYMap
    have e2 := Submodule.finrank_map_le ψ (T i)
    have hAux := hYSpec35 i
    have hCardSdiff : (A i \ Z i).card + (Z i).card = (A i).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hBound := hZCard i
    omega
  have hQ := card_le_of_five_part_split part (LinearMap.range φ) T c hTRange hT hcard
  rw [Fintype.card_coe] at hQ
  obtain ⟨W₀, hCompl⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hinj : Function.Injective (φ.domRestrict W₀) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hWitness => ?_)
    have hmem : (v : ↥(U ^ 5)) ∈ LinearMap.ker φ ⊓ W₀ := ⟨hWitness, v.2⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  have hrange : LinearMap.range (φ.domRestrict W₀) = LinearMap.range φ := by
    rw [LinearMap.range_domRestrict]
    refine le_antisymm (LinearMap.map_le_range) ?_
    rintro y ⟨v, rfl⟩
    have hWitness : v ∈ LinearMap.ker φ ⊔ W₀ := by rw [hCompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hWitness
    exact ⟨b, hb, by rw [map_add, LinearMap.mem_ker.mp ha, zero_add]⟩
  let e := LinearEquiv.ofInjective _ hinj
  have : Module.Finite k W₀ := Module.Finite.equiv e.symm
  refine ⟨W₀.map (U ^ 5).subtype, Submodule.map_subtype_le _ _, inferInstance, ?_, ?_⟩
  · have e1 := (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) W₀).finrank_eq
    have e2 := e.finrank_eq
    rw [hrange] at e2
    omega
  · rintro w ⟨v, hWitness, rfl⟩
    refine ⟨fun P hP => h5 v.2 P hP, fun h1 => ?_⟩
    have hφ : φ v = 0 := by
      funext x
      change x.1.val v.1 = 0
      apply x.1.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul
      rw [map_zero, sub_zero]
      exact h1 x.1 x.2
    have hmem : v ∈ LinearMap.ker φ ⊓ W₀ := ⟨hφ, hWitness⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem
    simp [hmem]

end EvaluationAtPlaces

theorem quintic_vanishing_statement : VanishingSubspaceReduction := fun hL _ _ _ _ _ _ X U c Γ => EvaluationAtPlaces.exists_quintic_vanishing_subspace hL X U c Γ

end ArithmeticCore.ValuedFunctionFields.Pair
