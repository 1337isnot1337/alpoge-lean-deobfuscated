/- Reading edition
Shows the derivative of a uniformizer is nonzero with order equal to minus the canonical
degree, and uses this to prove the span statement from the setup.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace Span

theorem ne_zero_and_inv_mem_iff_valuation_eq_one {F : Type} [Field F] (V : ValuationSubring F) {x : F} (hx : x ∈ V) :
    (x ≠ 0 ∧ x⁻¹ ∈ V) ↔ V.valuation x = 1 := by
  constructor
  · rintro ⟨h0, hi⟩
    have h1 := (V.valuation_le_one_iff x).2 hx
    have h2 := (V.valuation_le_one_iff x⁻¹).2 hi
    rw [map_inv₀] at h2
    have h3 : V.valuation x ≠ 0 := by simpa using h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h3)).1 h2)
  · intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨h0, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]

theorem exists_valuation_eq_one_of_sum_mul_eq_one {F ι : Type} [Field F] (V : ValuationSubring F) (s : Finset ι) (c w : ι → F)
    (hc : ∀ i ∈ s, c i ∈ V) (hw : ∀ i ∈ s, w i ∈ V) (h : V.valuation (∑ i ∈ s, c i * w i) = 1) :
    ∃ i ∈ s, V.valuation (w i) = 1 := by
  by_contra hNonzero
  simp only [not_exists, not_and] at hNonzero
  have hlt : V.valuation (∑ i ∈ s, c i * w i) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul]
    have h1 := (V.valuation_le_one_iff _).2 (hc i hi)
    have h2 := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (hw i hi)) (hNonzero i hi)
    calc V.valuation (c i) * V.valuation (w i) ≤ 1 * V.valuation (w i) := mul_le_mul' h1 le_rfl
      _ < 1 := by rwa [one_mul]
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem valuation_order_zero {k K : Type} [Field k] [Field K] [Algebra k K] (P : Place5 k K) : P.order3 0 = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hn : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨m, hm⟩
    have hmem : m + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hm hmem
    omega
  simp [Place5.order3, h0, hn]

theorem deriv_uniformizer_order {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (hC : FunctionFieldInputs)
    (Φ : Frame k K) (P : Place5 k K) {z : K} (hz : P.order3 z = 1) :
    Φ.D z ≠ 0 ∧ P.order3 (Φ.D z) = -Φ.K P := by
  refine ⟨fun h0 => ?_, by have := hC.valSub2 k K Φ P z hz; omega⟩
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    rintro c rfl
    by_cases hc : c = 0
    · subst hc
      rw [map_zero, valuation_order_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hC.valZero k K P c hc] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D', hD'⟩ := hC.valMul2 k K z hnc
  have hD := hC.valInv k K D' Φ.D z hD'
  have h1 := Φ.hD
  rw [hD, h0, zero_smul] at h1
  simp at h1

end Span

theorem span_holds : SpanOfSetupAndInputs := by
  intro hK hLK hLocal L Ω F _ _ _ _ _ _ t hB X b S M hM G hG hd
  have hC : FunctionFieldInputs := hK.saturated_of_lift_base
  obtain ⟨-, -, -, hFinite, -, hBasis⟩ := hLK.one L Ω F t hB X b S M hM G hG
  have : FiniteDimensional Ω (riemannRochSpace2 Ω (negativeWeightDivisor M G)) := hC.finiteDim Ω F (negativeWeightDivisor M G)
  obtain ⟨r, e, hSpan, hEBound⟩ := hBasis (riemannRochSpace2 Ω (negativeWeightDivisor M G)) inferInstance
  have he : ∀ k, e k ∈ integralSections M G := fun k => by
    rw [hFinite]
    refine ⟨by rw [← hSpan]; exact Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    have h1 := hEBound fun j => if j = k then (1 : Ω) else 0
    have h2 : ∑ j, (if j = k then (1 : Ω) else 0) • e j = e k := by simp
    rw [h2] at h1
    rw [h1]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = k <;> simp [hj]
  have hRepr : ∀ φ ∈ integralSections M G, ∃ c : Fin r → Ω, (∀ j, b.1 (c j) ≤ 1) ∧ ∑ j, c j • e j = φ := by
    intro φ hφ
    rw [hFinite] at hφ
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hSpan]; exact hφ.1)
    refine ⟨c, fun j => ?_, hc⟩
    have h1 := hEBound c
    rw [hc] at h1
    rw [h1] at hφ
    exact Finset.sup_le_iff.1 hφ.2 j (Finset.mem_univ _)
  obtain ⟨-, hR⟩ := hLK.rings L Ω F t hB X b S M hM
  have hLKSpec := hLK.is_ample_iff_is_stable_of_nodal_cover L Ω F t hB X b S M hM G hG
  refine ⟨Finset.univ.image e, ?_, fun β => ?_⟩
  · intro a ha
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    exact he k
  obtain ⟨hRb, hRbProp, -, hRedSpec⟩ := hR β
  have hO : ∀ f ∈ integralSections M G, f / G β ∈ M.CoordPolynomial β := fun f hf => hf β
  have hValOne : ∀ a ∈ M.CoordPolynomial β, M.ev β a ≠ 0 → (componentPlaceValuationSubring M β).valuation a = 1 := fun a ha h => by
    obtain ⟨h0, hi⟩ := ((hRedSpec a ha).2.2.2).1 h
    exact (Span.ne_zero_and_inv_mem_iff_valuation_eq_one _ (hRedSpec a ha).1).1 ⟨h0, (hRedSpec a⁻¹ hi).1⟩
  have hUnitInvMem : ∀ a ∈ M.CoordPolynomial β, (componentPlaceValuationSubring M β).valuation a = 1 → a ≠ 0 ∧ a⁻¹ ∈ M.CoordPolynomial β := fun a ha h => by
    obtain ⟨h0, hi⟩ := (Span.ne_zero_and_inv_mem_iff_valuation_eq_one _ (hRedSpec a ha).1).2 h
    exact ⟨h0, (hRedSpec a ha).2.2.1 hi⟩
  obtain ⟨φ, hφ, hPhiOrd⟩ := (hLKSpec β).1 fun i => by have := hd i; omega
  obtain ⟨c, hc, hSumEq⟩ := hRepr φ hφ
  have hsum : φ / G β = ∑ j, algebraMap Ω F (c j) * (e j / G β) := by
    rw [← hSumEq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_div_assoc]
  have hUnit := hValOne _ (hO φ hφ) (by rw [hPhiOrd]; exact one_ne_zero)
  rw [hsum] at hUnit
  obtain ⟨k, -, hk⟩ := Span.exists_valuation_eq_one_of_sum_mul_eq_one (componentPlaceValuationSubring M β) Finset.univ _ _ (fun j _ => hRbProp _ (hc j))
    (fun j _ => (hRedSpec _ (hO _ (he j))).1) hUnit
  obtain ⟨hDivNe, hInvMem⟩ := hUnitInvMem _ (hO _ (he k)) hk
  have hekNe : e k ≠ 0 := (div_ne_zero_iff.1 hDivNe).1
  rw [inv_div] at hInvMem
  refine ⟨e k, Finset.mem_image_of_mem _ (Finset.mem_univ _), hekNe, hInvMem, fun hβ => ?_⟩
  obtain ⟨⟨A, hA⟩, -⟩ := hK.model.split L Ω F t hB X b S M hM β
  have hMulMem15 : ∀ x ∈ M.CoordPolynomial β, ∀ y ∈ M.CoordPolynomial β, x * y ∈ M.CoordPolynomial β := by
    intro x hx y hy
    rw [← hA] at hx hy ⊢
    exact A.mul_mem hx hy
  have hDivMem : ∀ f ∈ integralSections M G, f / e k ∈ M.CoordPolynomial β := fun f hf => by
    have h1 : f / e k = f / G β * (G β / e k) := by
      have := hG.ne β
      field_simp
    rw [h1]
    exact hMulMem15 _ (hO f hf) _ hInvMem
  have hDerivMem : ∀ o ∈ M.CoordPolynomial β, M.gen X β * X.D o ∈ M.CoordPolynomial β := fun o ho =>
    (((hLocal L Ω F t hB X b S M hM 0 0 (fun c => by simp) (fun c => by simp)).2 β).2 o ho).2
  obtain ⟨φ₂, hφ₂, hPhi2Spec, -⟩ := (hLKSpec β).2 hd
  obtain ⟨c₂, hc₂, hcTwoBound2⟩ := hRepr φ₂ hφ₂
  have hψ : φ₂ / e k ∈ M.CoordPolynomial β := hDivMem _ hφ₂
  have hGenDMem : M.gen X β * X.D (φ₂ / e k) ∈ M.CoordPolynomial β := hDerivMem _ hψ
  have hw : (componentPlaceValuationSubring M β).valuation (M.gen X β * X.D (φ₂ / e k)) = 1 := by
    have hV := hM.toIsReductionModel
    have hPar := hM.par β
    obtain ⟨-, hVertex, hz⟩ := hK.model.vertex L Ω F t hB X b S M hM β.1
    have hLoc := ((hK.loc.cover2 L Ω F t hB X b).1 _ _ hVertex).2
    have hrd := hK.loc.rank4 L Ω F t hB X b S M hM
    have hTailRed : ∀ a ∈ M.CoordPolynomial β, β.2.OrderAtLeast3 0 (M.red β.1 a) := fun a ha => ((hRb a).1 (hRedSpec a ha).1).2
    have hRedOne : M.red β.1 1 = 1 := by simpa using hV.chartRegular β.1 1
    have hu : e k / G β ∈ M.CoordPolynomial β := hO _ (he k)
    have hxy : M.red β.1 (G β / e k) * M.red β.1 (e k / G β) = 1 := by
      have h1 : G β / e k * (e k / G β) = 1 := by
        have := hG.ne β
        field_simp
      rw [← hV.addLe _ _ _ hInvMem.2.1 hu.2.1, h1, hRedOne]
    have hx0 : M.red β.1 (G β / e k) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    have hy0 : M.red β.1 (e k / G β) ≠ 0 := right_ne_zero_of_mul_eq_one hxy
    have hValZero : β.2.order3 (M.red β.1 (G β / e k)) = 0 := by
      have h1 := hC.existence3 L (S.K β.1) β.2 _ _ hx0 hy0
      rw [hxy] at h1
      have h2 : β.2.order3 (1 : S.K β.1) = 0 := by
        simpa using hC.valZero L (S.K β.1) β.2 1 one_ne_zero
      have h3 := (hTailRed _ hInvMem).resolve_left hx0
      have h4 := (hTailRed _ hu).resolve_left hy0
      omega
    have hRedNe : M.red β.1 (φ₂ / G β) ≠ 0 := fun h => by
      rw [h, Span.valuation_order_zero] at hPhi2Spec
      exact absurd hPhi2Spec (by norm_num)
    have hRedValueOne : β.2.order3 (M.red β.1 (φ₂ / e k)) = 1 := by
      have h1 : φ₂ / e k = φ₂ / G β * (G β / e k) := by
        have := hG.ne β
        field_simp
      rw [h1, hV.addLe _ _ _ (hO _ hφ₂).2.1 hInvMem.2.1, hC.existence3 L (S.K β.1) β.2 _ _ hRedNe hx0, hPhi2Spec,
        hValZero, add_zero]
    have hA1 : M.v β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) ≤ 1 := (hLoc _).trans hψ.2.1
    have hB1 : M.v β.1 (X.D (M.par β) / X.D (M.z β.1)) ≤ 1 := (hLoc _).trans hPar.1.2.1
    have hRedDeriv : M.red β.1 (X.D (φ₂ / e k) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (φ₂ / e k)) := by
      simpa [GaussianRayAgreement.reduceQuotientByDerivPow] using hrd β.1 _ hψ.2.1
    have hRedParDeriv : M.red β.1 (X.D (M.par β) / X.D (M.z β.1)) = (S.X β.1).D (M.red β.1 (M.par β)) := by
      simpa [GaussianRayAgreement.reduceQuotientByDerivPow] using hrd β.1 _ hPar.1.2.1
    obtain ⟨hRedNeZero3, hDerivOrd⟩ := Span.deriv_uniformizer_order hC (S.X β.1) β.2 hRedValueOne
    obtain ⟨hOrdA, hOrdB⟩ := Span.deriv_uniformizer_order hC (S.X β.1) β.2 hPar.2.1
    have hB0 : X.D (M.par β) ≠ 0 := fun h => hOrdA (by
      rw [← hRedParDeriv, h, zero_div]
      exact (hV.regularMem _ 0 (by simp)).2 (by simp))
    have hgen : M.gen X β = 1 / X.D (M.par β) := by simp [GaussianRayAgreement.gen, hβ]
    have hDerivSplit : X.D (φ₂ / e k) / X.D (M.z β.1) =
        M.gen X β * X.D (φ₂ / e k) * (X.D (M.par β) / X.D (M.z β.1)) := by
      rw [hgen]
      field_simp
    have hRedDerivSplit : (S.X β.1).D (M.red β.1 (φ₂ / e k)) =
        M.red β.1 (M.gen X β * X.D (φ₂ / e k)) * (S.X β.1).D (M.red β.1 (M.par β)) := by
      rw [← hRedDeriv, ← hRedParDeriv, hDerivSplit]
      exact hV.addLe _ _ _ hGenDMem.2.1 hB1
    have hw0 : M.red β.1 (M.gen X β * X.D (φ₂ / e k)) ≠ 0 := fun h => hRedNeZero3 (by rw [hRedDerivSplit, h, zero_mul])
    have hValGenZero : β.2.order3 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) = 0 := by
      have h1 := hC.existence3 L (S.K β.1) β.2 _ _ hw0 hOrdA
      rw [← hRedDerivSplit] at h1
      omega
    refine hValOne _ hGenDMem fun h0 => ?_
    have h1 := hC.valMul L (S.K β.1) β.2 (M.red β.1 (M.gen X β * X.D (φ₂ / e k))) (Or.inr (by omega))
    change β.2.val (M.red β.1 _) = 0 at h0
    rw [h0, map_zero, sub_zero] at h1
    rcases h1 with h | h
    · exact hw0 h
    · omega
  have hGenSum : M.gen X β * X.D (φ₂ / e k) =
      ∑ j, algebraMap Ω F (c₂ j) * (M.gen X β * X.D (e j / e k)) := by
    rw [← hcTwoBound2, Finset.sum_div, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_div_assoc, Derivation.map_smul, Algebra.smul_def]
    ring
  rw [hGenSum] at hw
  obtain ⟨j, -, hj⟩ := Span.exists_valuation_eq_one_of_sum_mul_eq_one (componentPlaceValuationSubring M β) Finset.univ _ _ (fun j _ => hRbProp _ (hc₂ j))
    (fun j _ => (hRedSpec _ (hDerivMem _ (hDivMem _ (he j)))).1) hw
  obtain ⟨hj0, hjInv⟩ := hUnitInvMem _ (hDerivMem _ (hDivMem _ (he j))) hj
  exact ⟨e j, Finset.mem_image_of_mem _ (Finset.mem_univ _), right_ne_zero_of_mul hj0,
    hDerivMem _ (hDivMem _ (he j)), hjInv⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
