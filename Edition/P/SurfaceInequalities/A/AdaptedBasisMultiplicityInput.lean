/- Reading edition
Combines a closedness statement, pluriform space dimensions and adapted basis local
integrality to derive the multiplicity input giving positive multiplicities whose
reciprocal sum is bounded by a given parameter.
-/

import P.SurfaceInequalities.C.ChartSystemsAndGeneratorStatements
import P.SurfaceInequalities.M.ModelDataReductionViaAdaptedBases
import P.SurfaceInequalities.P.PlaceComparisonAndBudgetLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem multiplicity_input_of_adapted_basis : WeightedBasisVanishingStatement → Closed2 → PluriformSpaceDimensions → AdaptedBasisLocalIntegrality → AdmissibleGeneratorsFromCharts := by
  intro hTB hFinal hRRestrict hPatchLocal F K₀ _ _ _ _ hF K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s hONeTop hd hg hO hResult hA
  obtain ⟨ν, m, hRankGap, hν, hm, hs, hScaleSpec, hFrobNonunit, hEvalAux⟩ := hTB F K₀ hF O d hONeTop hd n B θ ch s _ hA
    fun w hw => (hRRestrict F K₀ hF K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue Qbar ℝ), TangentFrame.IsCompatible6 v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → WronskianProductCoordinateBounds v X n₀ n₁ (fun w j => algebraMap K₀ K (hRankGap w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v hWitness _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hIntegralBound : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (hWitness.apply_le_one _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (hWitness.apply_up_le_iff _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (hIntegralBound b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have hAlgebraMapSmul : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, hyMem43, y2⟩ := (hEvalAux n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, hyMem43, map_sum, hAlgebraMapSmul]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), hIntegralBound _]
    · obtain ⟨y, hyMem43, y2⟩ := (hEvalAux n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, hyMem43, map_sum, hAlgebraMapSmul]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), hIntegralBound _]
  choose witness21 hSpec85 using fun i => hFinal F K₀ hF O d hONeTop hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (hRankGap w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion witness21).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (hResult _).2 ⟨_, rfl⟩⟩
    rw [(hRRestrict F K₀ hF K X d hadj hx hD w).1]
    have hSetEq17 : {φ | IsRegular3 d w φ} = (Submodule.span F (Set.range (hRankGap w)) : Set K₀) := by
      ext φ; exact (hScaleSpec w hw).2.1 φ
    rw [hSetEq17, model_data_reduction_proof.span_map_span_eq_span_range]; rfl
  intro v hWitness
  have hValLeIff : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (hWitness a).trans (hO a).symm
  refine ⟨fun w hw a U hUProp hUAux => hPatchLocal F K₀ hF K X d hadj hx hD O n B θ hONeTop hA.1 w _ (hRankGap w)
    (hScaleSpec w hw) v hValLeIff a U hUProp hUAux, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with hCast2
  have hMemComap : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have hAlgMapMemIff : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F Qbar K, hV]; exact hValLeIff a
  have hOSubW : IsCompatible6 O W := by
    intro a; rw [hMemComap, ← IsScalarTower.algebraMap_apply]; exact hAlgMapMemIff a
  set i := ch W with hi
  have hBSubW : (B i : Set K₀) ⊆ W := hA.2.1 W hOSubW
  have P := hA.1 i
  obtain ⟨c, hcMem, u, hθ⟩ := P.log W hBSubW
  have hThetaLog : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have hThetaNeZero : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have hDivMem : ∀ w, 2 ≤ w → ∀ j, hRankGap w j / θ i ^ w ∈ B i := fun w hw j =>
    model_data_reduction_proof.basis_div_pow_mem O d B θ (hScaleSpec w hw) j i
  have hDivEq : ∀ w j, algebraMap K₀ K (hRankGap w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (hRankGap w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), hThetaNeZero,
    ⟨algebraMap K₀ K c, (hMemComap c).1 hcMem, algebraMap K₀ K u, by rw [pow_one]; exact hThetaLog⟩, ?_, ?_⟩
  · intro w hw j
    rw [hDivEq]; exact (hMemComap _).1 (hBSubW (hDivMem w hw j))
  intro hT
  have hWNotMem : W ∉ witness21 i := by
    intro hMem
    apply hT
    have hSetEq17 : {φ ∈ V | C.IsDefinedOver F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, hResult]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (hMemComap f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(hMemComap f).1 hf, f, rfl⟩
    rw [hSetEq17]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hMem⟩, rfl⟩
  have hBAux := hSpec85 i W hWNotMem hOSubW hBSubW
  have hResidueApprox : ∀ b ∈ B i, ∃ a : Qbar, algebraMap K₀ K b - algebraMap Qbar K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, hpProp, hpb⟩ := hBAux b hb
    refine model_data_reduction_proof.exists_constant_sub_mem_nonunits O V (fun a => (hAlgMapMemIff a).2 a.2) _ ((hMemComap b).1 (hBSubW hb)) p hpProp ?_
    rw [hCast2, model_data_reduction_proof.mem_comap_nonunits_iff] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := hResidueApprox _ (hDivMem w hw j)
    exact ⟨a, by rw [hDivEq]; exact ha⟩
  have hSplitTwo : algebraMap K₀ K (hRankGap 2 j) =
      algebraMap K₀ K (hRankGap 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← hDivEq, div_mul_cancel₀ _ (pow_ne_zero _ hThetaNeZero)]
  have hq : algebraMap K₀ K (hRankGap 2 j / θ i ^ 2) ∈ V := (hMemComap _).1 (hBSubW (hDivMem 2 le_rfl j))
  by_cases hAllNonunit : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have hFrobNonunit : hRankGap 2 j / θ i ^ 2 ∈ W.nonunits := hFrobNonunit j hj W hOSubW hAllNonunit
    rw [hCast2, model_data_reduction_proof.mem_comap_nonunits_iff] at hFrobNonunit
    have h2 := model_data_reduction_proof.mul_mem_nonunits_left V (V.pow_mem ((hMemComap c).1 hcMem) 2) hFrobNonunit
    refine ⟨algebraMap K₀ K (hRankGap 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [hSplitTwo, hThetaLog]; ring
  ·
    push Not at hAllNonunit
    obtain ⟨b, hb, hbProp⟩ := hAllNonunit
    obtain ⟨a, ha⟩ := hResidueApprox b hb
    set u' := algebraMap K₀ K b - algebraMap Qbar K a with hu'
    have hDerivU : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [hCast2, model_data_reduction_proof.mem_comap_nonunits_iff] at hbProp
    obtain ⟨hs0, hValLt⟩ := model_data_reduction_proof.ne_zero_and_inv_mem_of_not_mem_nonunits V hbProp
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, hDerivU]
    have hDuNeZero : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply hDuNeZero; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact model_data_reduction_proof.mul_mem_nonunits_left V hValLt ha
    have hThetaFactor : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := model_data_reduction_proof.mul_mem_nonunits_left V hq hc'
    have h2 := model_data_reduction_proof.mul_mem_nonunits_left V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (hRankGap 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (hRankGap 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (hRankGap 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [hSplitTwo, hThetaFactor]; ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
