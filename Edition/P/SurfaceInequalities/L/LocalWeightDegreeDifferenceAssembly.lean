/- Reading edition
Combines relative volume estimates, finite place weights, and bounds on accumulated errors
to derive a degree difference inequality for smooth curves over number fields.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace degree_difference_of_relative_volume

theorem degree_error_bound_of_auxiliary_bounds {c ε L D degree25 d a a0 H height9 V h constantValue2 hFirstBound9 sectionCount upperCount T κ e1 e2 : ℝ}
    (hc : 1 ≤ c) (hε : 0 < ε) (hL : 0 ≤ L) (hD : 0 ≤ D) (hDegPos18 : 0 < degree25) (hFinrankLe2 : degree25 ≤ d)
    (ha : 0 ≤ a) (ha0 : 0 ≤ a0)
    (he1 : e1 * (a + 1) = ε / 4) (hEpsSplit2 : e2 * ((a0 + 1) * (a + 1)) = ε / 4)
    (hErrorOnePos : 0 ≤ e1) (hErrorTwoPos : 0 ≤ e2)
    (hQ : degree25 * H ≤ a * (L + D + 1)) (hb : height9 ≤ a0 * (H + 1))
    (hV : degree25 * V ≤ h + degree25 * (e2 * height9 + constantValue2)) (hR : sectionCount ≤ upperCount) (hT : T = upperCount + ε * L) :
    degree25 * (V + c * ((sectionCount + (κ + e1) * D) / degree25 + e1 * H) + hFirstBound9) ≤
      h + (c * (T + (κ + ε) * D) + (c * ε + ε * d + d * |constantValue2| + d * |hFirstBound9|)) := by
  have key : degree25 * (V + c * ((sectionCount + (κ + e1) * D) / degree25 + e1 * H) + hFirstBound9) =
      degree25 * V + c * (sectionCount + (κ + e1) * D) + c * e1 * (degree25 * H) + degree25 * hFirstBound9 := by
    field_simp
    ring
  rw [key, hT]
  have hc0 : 0 ≤ c := by linarith
  have hSumNonneg : 0 ≤ L + D + 1 := by linarith
  have hEOneMulBound : e1 * a ≤ ε / 4 := by nlinarith
  have he1Le : e1 ≤ ε / 4 := by nlinarith
  have hETwoMulMulBound : e2 * a0 * a ≤ ε / 4 := by
    have : a0 * a ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hErrorTwoPos]
  have hETwoMulBound : e2 * a0 ≤ ε / 4 := by
    have : a0 ≤ (a0 + 1) * (a + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hErrorTwoPos]
  have hMulLe : degree25 * e2 * height9 ≤ degree25 * e2 * (a0 * (H + 1)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hScaleLe : e2 * a0 * (degree25 * H) ≤ e2 * a0 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have hProdLe : e2 * a0 * a * (L + D + 1) ≤ ε / 4 * (L + D + 1) :=
    mul_le_mul_of_nonneg_right hETwoMulMulBound hSumNonneg
  have hDLe : e2 * a0 * degree25 ≤ ε / 4 * d := mul_le_mul hETwoMulBound hFinrankLe2 hDegPos18.le (by positivity)
  have hFirstLe : c * e1 * (degree25 * H) ≤ c * e1 * (a * (L + D + 1)) :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have hSecondLe : c * (e1 * a) * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEOneMulBound hc0) hSumNonneg
  have hThirdLe : c * e1 * D ≤ c * (ε / 4) * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1Le hc0) hD
  have hAbsSystem : degree25 * constantValue2 ≤ d * |constantValue2| := (mul_le_mul_of_nonneg_left (le_abs_self constantValue2) hDegPos18.le).trans
    (mul_le_mul_of_nonneg_right hFinrankLe2 (abs_nonneg _))
  have hAbsFirst : degree25 * hFirstBound9 ≤ d * |hFirstBound9| := (mul_le_mul_of_nonneg_left (le_abs_self hFirstBound9) hDegPos18.le).trans
    (mul_le_mul_of_nonneg_right hFinrankLe2 (abs_nonneg _))
  have hScaledSectionsLe : c * sectionCount ≤ c * upperCount := mul_le_mul_of_nonneg_left hR hc0
  have hQuarterScale : ε / 4 * (L + D + 1) ≤ c * (ε / 4) * (L + D + 1) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hSumNonneg
  have hEpsMul3 : 0 ≤ ε * d := mul_nonneg hε.le (hDegPos18.le.trans hFinrankLe2)
  have hNonnegL : 0 ≤ c * ε * L := by positivity
  have hCEpsDNonneg : 0 ≤ c * ε * D := by positivity
  have hCEpsNonneg : 0 ≤ c * ε := by positivity
  linarith

theorem le_mul_of_factorization {v product4 degree25 factor8 X Y : ℝ} (hWitness : v ≤ product4 * X) (hE : product4 = degree25 * factor8) (heF : 0 ≤ factor8)
    (hk : degree25 * X ≤ Y) : v ≤ factor8 * Y := by
  rw [hE] at hWitness
  have := mul_le_mul_of_nonneg_left hk heF
  linarith

theorem sum_smul_mem_embedding_range {E K : Type} [Field E] [NumberField E] [Algebra E Qbar] [Field K] [Algebra Qbar K]
    (C : SmoothCurveData E) (j : C.field →+* K) (hl : IsGeneratingCurveEmbedding C j) {N : ℕ} (c : Fin N → E)
    (f : Fin N → K) (hf : ∀ k, f k ∈ Set.range j) : (∑ k, up (c k) • f k) ∈ Set.range j := by
  rw [← RingHom.coe_range]
  refine Subring.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy⟩ := hf k
  rw [Algebra.smul_def, ← hy, ← hl.1]
  exact j.range.mul_mem (j.mem_range_self _) (j.mem_range_self _)

theorem valuation_subring_ne_top4 {F : Type} [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : (v.valuation F).valuationSubring ≠ ⊤ := by
  intro htop
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have hmem : π⁻¹ ∈ (v.valuation F).valuationSubring := htop ▸ ValuationSubring.mem_top _
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
    WithZero.exp_le_one_iff] at hmem
  norm_num at hmem

theorem fin {F : Type} [Field F] [NumberField F] (C : SmoothCurveData F) (m : ℕ) (B : ℝ)
    (hB : BddBelow (uniformCurveBounds C m)) (hN : (uniformCurveBounds C 1).Nonempty)
    (hmem : ∀ h ∈ uniformCurveBounds C 1, h + B ∈ uniformCurveBounds C m) : degree3 C m - degree3 C 1 ≤ B := by
  have : degree3 C m - B ≤ degree3 C 1 := by
    apply le_csInf hN
    intro h hh
    have := csInf_le hB (hmem h hh)
    unfold degree3
    linarith
  linarith

theorem slot_optional_label_card_le {F : Type} [Field F] [NumberField F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
    (r : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℕ) : ∃ R : FinitePlace F →₀ ℕ,
      (∀ l, R l = if l.maximalIdeal ∈ S then r l.maximalIdeal else 0) ∧
      R.sum (fun l k => (k : ℝ) * logAbsNorm l) =
        ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
  let emb : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↪ FinitePlace F :=
    ⟨FinitePlace.mk, fun a a' h => by
      simpa [FinitePlace.maximalIdeal_mk] using congrArg FinitePlace.maximalIdeal h⟩
  let f : FinitePlace F → ℕ := fun l => if l.maximalIdeal ∈ S then r l.maximalIdeal else 0
  have hf : ∀ l, f l ≠ 0 → l ∈ S.map emb := by
    intro l hl
    by_cases h : l.maximalIdeal ∈ S
    · exact Finset.mem_map.2 ⟨_, h, FinitePlace.mk_maximalIdeal l⟩
    · simp [f, h] at hl
  refine ⟨Finsupp.onFinset _ f hf, fun l => Finsupp.onFinset_apply, ?_⟩
  rw [Finsupp.onFinset_sum hf (fun _ => by simp), Finset.sum_map]
  refine Finset.sum_congr rfl fun v hWitness => ?_
  have he : emb v = FinitePlace.mk v := rfl
  rw [he]
  simp [f, logAbsNorm, FinitePlace.maximalIdeal_mk, hWitness]

end degree_difference_of_relative_volume

theorem degree_difference_of_relative_volume : LocalWeightBoundStep := by
  intro hSetup6 hGN hProj hTRpow hBase hL2 hFiber hPhiLemma hDF hSP hPartitionAux g d m ε hg hm hε
  obtain ⟨n, hnPos, hHomogeneous⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hfb⟩ := hPartitionAux g n hg
  have hpa : |hnPos| + 1 ≠ 0 := by positivity
  have hProdNeZero : (|A₀| + 1) * (|hnPos| + 1) ≠ 0 := by positivity
  have he1 : ε / (4 * (|hnPos| + 1)) * (|hnPos| + 1) = ε / 4 := by field_simp
  have hEpsSplit2 : ε / (4 * ((|A₀| + 1) * (|hnPos| + 1))) * ((|A₀| + 1) * (|hnPos| + 1)) = ε / 4 := by
    field_simp
  have hErrorOnePos : 0 < ε / (4 * (|hnPos| + 1)) := by positivity
  have hErrorTwoPos : 0 < ε / (4 * ((|A₀| + 1) * (|hnPos| + 1))) := by positivity
  obtain ⟨hFirstBound9, hFirstSpec⟩ := hfb d m _ hm hErrorOnePos
  obtain ⟨constantValue2, hc⟩ := hPhiLemma N₀ g _ hErrorTwoPos
  refine ⟨(m : ℝ) * ((m : ℝ) - 1) / 2 * ε + ε * d + d * |constantValue2| + d * |hFirstBound9|, ?_⟩
  intro F _ _ C S r hd hgen hGenus hS
  obtain ⟨z, G, hLabelBound, hGSpec⟩ := hHomogeneous F C S hd hgen hGenus
  obtain ⟨K, _, _, _, _, j, P, hExistsX, hGenusAux, hH, hHNonneg, hLogHeightLe⟩ := hBase F C n z G hLabelBound
  have hg' : genus2 Qbar K = g := hGenusAux.trans hgen
  obtain ⟨Y, s, b, V, hYProp, hLogBound, hVolumeBound, hvol⟩ := hFirstSpec F K P hd hg'
  have hYxInputs : P.IsDefinedOver F Y.x := hYProp.rat
  have hcmp := hc F K C j hExistsX n P Y s b V hLogHeightLe hYProp hVolumeBound
  have hGenusTwo : 2 ≤ C.genus2 := hgen ▸ hg
  have hg2 : 2 ≤ genus2 Qbar K := hg' ▸ hg
  have hDegPos18 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hFinrankLe2 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) :=
    Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact Real.log_intCast_nonneg _
  obtain ⟨R, hRDef, hRSpec⟩ := degree_difference_of_relative_volume.slot_optional_label_card_le S r
  have hRLower : ∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, ExistsAdaptedRationalGenerators P Y g l ν ∧ 3 * ν ≤ R l := by
    intro l
    by_cases hl : l.maximalIdeal ∈ S
    · have hRl : R l = r l.maximalIdeal := by simp [hRDef, hl]
      rw [hRl]
      rcases hS _ hl with h | ⟨ν, hν, h3⟩
      · exact Or.inl h
      · refine Or.inr ⟨ν, ?_, h3⟩
        rw [← hg']
        exact hL2 F K C j hExistsX n P Y l ν hg2 hLogHeightLe hYxInputs hν
    · refine Or.inr ⟨0, ?_, by simp [hRDef, hl]⟩
      rw [← hg']
      exact hL2 F K C j hExistsX n P Y l 0 hg2 hLogHeightLe hYxInputs
        (hGN F C _ (degree_difference_of_relative_volume.valuation_subring_ne_top4 _) (hGenus _ hl))
  apply degree_difference_of_relative_volume.fin C m _ (hDF F C m hGenusTwo (by omega)).2 (hDF F C 1 hGenusTwo one_pos).1
  intro h hh E _ _ _ C' p hp
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] Qbar := IsAlgClosed.lift
  let _ : Algebra E Qbar := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', hJPrimeEmb, hRangeIff⟩ := hFiber F K C j hExistsX n P hLogHeightLe E C' p hcomp hp
  have hInputsBaseChange : ∀ y, P.IsDefinedOver F y → P.IsDefinedOver E y := fun y hy γ _ => hy γ fun a => γ.commutes a
  have hInputsInRange : ∀ y, P.IsDefinedOver F y → y ∈ Set.range j' := fun y hy => (hRangeIff y).1 (hInputsBaseChange y hy)
  refine (hTRpow E K C' j' hJPrimeEmb Y m _ (hInputsInRange _ hYxInputs) (by omega)).2 ?_
  intro N f γ γ' hF
  have hIn : IsInBaseField F ≤ IsInBaseField E := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap F E c, hcomp c⟩
  have hN : TangentFrame.AdmissibleLocalBasisMatrices P Y m f γ γ' := by
    refine ⟨fun v => ⟨(hF.inf v).1, fun i σ hσ => ?_⟩,
      fun v => ⟨(hF.fin v).1, fun i v' V hv' hV => ?_⟩, hF.unit⟩
    · exact (hProj E K C' j' hJPrimeEmb F n P Y σ m hInputsInRange hYxInputs _
        (degree_difference_of_relative_volume.sum_smul_mem_embedding_range C' j' hJPrimeEmb _ _ hF.mem) ((hF.inf v).2 i σ hσ)).1 hm
    · obtain ⟨c, hc, u, -, he⟩ := (hF.fin v).2 i v' V hv' hV
      exact ⟨c, hc, u, he⟩
  have hWitness := hvol E Y R N f γ γ' hIn hYxInputs hRLower hF.basis.1 hF.basis.2 hN
  have hEF : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have hmTwo : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ m * (m - 1) / 2 := by nlinarith
  refine degree_difference_of_relative_volume.le_mul_of_factorization hWitness hEF (Nat.cast_nonneg _) ?_
  refine degree_difference_of_relative_volume.degree_error_bound_of_auxiliary_bounds hc1 hε hL hD hDegPos18 hFinrankLe2 (abs_nonneg _) (abs_nonneg _) he1 hEpsSplit2
    hErrorOnePos.le hErrorTwoPos.le ?_ ?_ (hcmp h hh) hRSpec.le ?_
  · unfold SmoothCurveData.bound at hGSpec
    try simp only [TangentFrame.logAbsDiscriminant2]
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self hnPos) hL
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self hnPos) hD
    have h3 := le_abs_self hnPos
    nlinarith
  · exact hLogBound.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
