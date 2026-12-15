/- Reading edition
Combines Jacobian, uniformizer and logarithmic estimates at each centered valuation to
prove that weighted bounded forms on K restrict to weighted bounded forms on an
intermediate field model.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace weighted_forms_descend

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem exists_valuation_subring_comap_eq4 {E : IntermediateField L K} (D : ValuationSubring E) :
    ∃ O : ValuationSubring K, O.comap (algebraMap E K) = D := by
  obtain ⟨A, hA, hloc⟩ :=
    IsLocalRing.exists_factor_valuationRing ((algebraMap E K).comp D.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra hxD
  have hx0 : x ≠ 0 := fun h => hxD (h ▸ D.zero_mem)
  have hinv : x⁻¹ ∈ D := (D.mem_or_inv_mem x).resolve_left hxD
  have hunit : IsUnit (((algebraMap E K).comp D.subtype).codRestrict A.toSubring hA
      ⟨x⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap E K x, hx⟩ (Subtype.ext ?_)
    simp [hx0]
  have := hloc
  obtain ⟨c, hc⟩ := (IsLocalHom.map_nonunit _ hunit).exists_right_inv
  have hc' : x⁻¹ * (c : E) = 1 := congrArg Subtype.val hc
  rw [inv_mul_eq_one₀ hx0] at hc'
  exact hxD (hc' ▸ c.2)

theorem comap_valuation_eq_iff {E : Type} [Field E] (φ : E →+* K) (O : ValuationSubring K) (a c : E) :
    (O.comap φ).valuation a = (O.comap φ).valuation c ↔ O.valuation (φ a) = O.valuation (φ c) := by
  rw [le_antisymm_iff, le_antisymm_iff, comap_valuation_le_iff7, comap_valuation_le_iff7]

theorem log_jacobian_det_eq_prod_inv_mul_det {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) :
    logJacobian4 D u = (∏ i, (u i)⁻¹) * jacobianDet7 D u := by
  unfold logJacobian4 jacobianDet7
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      (Matrix.of fun a i => D a (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

theorem tprod_smul_const_eq_pow_smul {E : Type} [Field E] [Algebra L E] (p m : ℕ) (j : E) (τ : Fin p → E) :
    (PiTensorProduct.tprod E fun _ : Fin m => j • wedgeD2 L p τ : PluriForm2 L E p m) =
      j ^ m • (PiTensorProduct.tprod E fun _ : Fin m => wedgeD2 L p τ : PluriForm2 L E p m) := by
  rw [(PiTensorProduct.tprod E).map_smul_univ (fun _ => j) (fun _ => wedgeD2 L p τ)]
  simp [Finset.prod_const]

theorem add_div_multiplicity_le_of_pointwise_bound {E : IntermediateField L K} (X : ImportedModel L K) (μ : ValuationSubring K → ENNReal)
    (D : ValuationSubring E) (m a : ℕ) (ha : a ≤ m)
    (h : ∀ O e, IsModelCenter X O → HasRamificationIndex E O D e →
      (m : ENNReal) / (e * μ O) ≤ ((m - a : ℕ) : ENNReal)) :
    (a : ENNReal) + m / ramifiedWeight X μ E D ≤ m := by
  have hle : (m : ENNReal) / ramifiedWeight X μ E D ≤ ((m - a : ℕ) : ENNReal) := by
    unfold ramifiedWeight
    rw [div_eq_mul_inv]
    simp_rw [ENNReal.inv_iInf, ENNReal.mul_iSup]
    refine iSup_le fun O => iSup_le fun e => iSup_le fun hO => ?_
    rw [← div_eq_mul_inv]
    exact h O e hO.1 hO.2
  calc (a : ENNReal) + m / ramifiedWeight X μ E D ≤ a + ((m - a : ℕ) : ENNReal) :=
        by gcongr
    _ = m := by rw [← Nat.cast_add, Nat.add_sub_cancel' ha]

theorem weight_ratio_le_at_center (hDvr2 : ModelDivisorHasUniformizerAndConstants) (X : ImportedModel L K) (Δ : WeightedEquationSystem X) (O : ValuationSubring K)
    (m e n' : ℕ) (G y x : K) (hP : IsModelCenter X O) (π : K) (hπ : IsUniformizer3 O π)
    (hValG : O.valuation G = O.valuation π ^ (e * n')) (he0 : 0 < e) (hy0 : y ≠ 0)
    (hValPowLe2 : O.valuation G ^ Δ.level ≤ O.valuation y ^ m) (hx1 : O.valuation x < 1)
    (hyx : y = x ^ Δ.level ∨ ∃ j, Δ.IsNormalizedDivisorEquationValue O j x ∧ y = x ^ Δ.weight j) :
    (m : ENNReal) / (e * orbifoldWeight Δ O) ≤ n' := by
  have hLevelNe2 : Δ.level ≠ 0 := Δ.levelPos.ne'
  obtain ⟨-, π₀, hπ₀⟩ := hDvr2 L K X O hP
  have hPi0ValPos : 0 < O.valuation π₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ₀.1.1)
  have hPi0ValLtOne : O.valuation π₀ < 1 := hπ₀.1.valuation_lt_one
  rw [hπ.eq hπ₀.1] at hValG
  have hLevelPos4 : (0 : ℤ) < Δ.level := by exact_mod_cast Δ.levelPos
  have hExpPos : ∀ t : ℤ, O.valuation x = O.valuation π₀ ^ t → 0 < t := by
    intro t ht
    by_contra h
    rw [not_lt] at h
    have h' := (zpow_le_zpow_iff_right_of_lt_one₀ hPi0ValPos hPi0ValLtOne).2 h
    rw [zpow_zero, ← ht] at h'
    exact absurd hx1 (not_lt.2 h')
  have e1 : O.valuation G ^ Δ.level = O.valuation π₀ ^ ((e * n' * Δ.level : ℕ) : ℤ) := by
    rw [hValG, ← pow_mul, zpow_natCast]
  rcases hyx with rfl | ⟨weightIdx, hWeight30, rfl⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hLevelNe2)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have hValEq54 := hExpPos t ht
    have e2 : O.valuation (x ^ Δ.level) ^ m = O.valuation π₀ ^ (t * ((Δ.level * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := hValPowLe2
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ hPi0ValPos hPi0ValLtOne).1 h0
    push_cast at h
    have hm : (m : ℤ) ≤ e * n' := by
      nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
        (show (0 : ℤ) ≤ Δ.level * m by positivity)]
    have hm' : m ≤ n' * e := by
      have : (m : ℤ) ≤ n' * e := by linarith
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e : ℕ) : ENNReal) := by exact_mod_cast hm'
      _ = n' * (e * 1) := by push_cast; ring
      _ ≤ n' * (e * orbifoldWeight Δ O) := by
        gcongr
        unfold orbifoldWeight
        exact le_sup_left
  · have hLevelLe : (Δ.level : ENNReal) / Δ.weight weightIdx ≤ orbifoldWeight Δ O := by
      obtain ⟨b, l, hb, hvx, hmax⟩ := hWeight30
      unfold orbifoldWeight
      refine le_sup_of_le_right (le_iSup₂_of_le weightIdx ⟨b, hb, fun l' => ?_⟩ le_rfl)
      unfold chartEquation2
      calc O.valuation (MvPolynomial.aeval X.x (Δ.eqn weightIdx l') / X.x b ^ Δ.deg weightIdx)
          = O.valuation (MvPolynomial.aeval X.x (Δ.eqn weightIdx l')) *
              (O.valuation (X.x b ^ Δ.deg weightIdx))⁻¹ := by
            rw [map_div₀, div_eq_mul_inv]
        _ ≤ O.valuation (MvPolynomial.aeval X.x (Δ.eqn weightIdx l)) *
              (O.valuation (X.x b ^ Δ.deg weightIdx))⁻¹ :=
            mul_le_mul_left (hmax l') _
        _ = O.valuation x := by rw [hvx, map_div₀, div_eq_mul_inv]
        _ < 1 := hx1
    by_cases hw : Δ.weight weightIdx = 0
    · have htop : orbifoldWeight Δ O = ⊤ := by
        rw [hw, Nat.cast_zero, ENNReal.div_zero (by exact_mod_cast hLevelNe2)] at hLevelLe
        exact top_le_iff.1 hLevelLe
      rw [htop, ENNReal.mul_top (by exact_mod_cast he0.ne'), ENNReal.div_top]
      exact zero_le
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow hw)
    obtain ⟨t, ht⟩ := hπ₀.2 x hx0
    have hValEq54 := hExpPos t ht
    have e2 : O.valuation (x ^ Δ.weight weightIdx) ^ m =
        O.valuation π₀ ^ (t * ((Δ.weight weightIdx * m : ℕ) : ℤ)) := by
      rw [map_pow, ht, zpow_mul, zpow_natCast, pow_mul]
    have h0 := hValPowLe2
    rw [e1, e2] at h0
    have h := (zpow_le_zpow_iff_right_of_lt_one₀ hPi0ValPos hPi0ValLtOne).1 h0
    push_cast at h
    have hmw : m * Δ.weight weightIdx ≤ n' * e * Δ.level := by
      have : (m : ℤ) * Δ.weight weightIdx ≤ n' * e * Δ.level := by
        nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ t by omega)
          (show (0 : ℤ) ≤ Δ.weight weightIdx * m by positivity)]
      exact_mod_cast this
    apply ENNReal.div_le_of_le_mul
    calc (m : ENNReal) ≤ ((n' * e * Δ.level : ℕ) : ENNReal) / (Δ.weight weightIdx : ENNReal) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hw))
            (Or.inl (ENNReal.natCast_ne_top _))]
          exact_mod_cast hmw
      _ = n' * (e * (Δ.level / Δ.weight weightIdx)) := by
          push_cast
          rw [mul_div_assoc, mul_assoc]
      _ ≤ n' * (e * orbifoldWeight Δ O) := by gcongr

theorem exists_regular_power_with_multiplicity_bound [CharZero L] (hDvr2 : ModelDivisorHasUniformizerAndConstants) (hChain7 : WedgeAndJacobianComparison) (hLog : RegularityOfScaledLogWedge) (X : ImportedModel L K)
    (Δ : WeightedEquationSystem X) (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E)
    (f : Fin (p + 1) → E) (i : Fin (p + 1)) (hτ : IsTranscendenceBasis L τ)
    (derivs5 : Fin p → Derivation L K K) (hDual20 : ∀ a i, derivs5 a (τ i : K) = if a = i then 1 else 0)
    (O : ValuationSubring K) (u : E) (hu : IsDiscreteUniformizer (O.comap (algebraMap E K)) u)
    (hO : ∃ (w : Fin p → K) (y : K),
      (∀ i, w i ∈ IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K))) ∧
      logJacobian4 derivs5 w ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, ((f i : K) / logJacobian4 derivs5 w ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (w i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧
          (y = x ^ Δ.level ∨ ∃ j, Δ.IsNormalizedDivisorEquationValue O j x ∧ y = x ^ Δ.weight j))) :
    ∃ k ≤ m, IsRegularOn2 L p m (O.comap (algebraMap E K) : Set E)
        (u ^ (m - k) • scaledWedgePower L m τ (f i)) ∧
      ∀ e, IsModelCenter X O → HasRamificationIndex E O (O.comap (algebraMap E K)) e →
        (m : ENNReal) / (e * orbifoldWeight Δ O) ≤ k := by
  set D := O.comap (algebraMap E K) with hDDef2
  have hu0 : u ≠ 0 := hu.1.1
  have hR1 : ∀ (w : Fin p → E) (c : E) (k : ℕ), (∀ a, w a ≠ 0) → k ≤ m →
      D.valuation c ≤ D.valuation u ^ k →
      IsRegularOn2 L p m (D : Set E) (u ^ (m - k) • scaledWedgePower L m w (c / (∏ a, w a) ^ m)) := by
    intro w c k hw hk hc
    have h := hLog L E p m D u (u ^ (m - k) * c) w hu hw (by
      rw [map_mul, map_pow]
      calc D.valuation u ^ (m - k) * D.valuation c
          ≤ D.valuation u ^ (m - k) * D.valuation u ^ k := mul_le_mul_right hc _
        _ = D.valuation u ^ m := by rw [← pow_add, Nat.sub_add_cancel hk])
    unfold scaledWedgePower at h ⊢
    rwa [smul_smul, ← mul_div_assoc]
  obtain ⟨w, y, hWMem5, hyMem, hy0, hg, hOSpec⟩ := hO
  have hwMemE : ∀ a, w a ∈ E := by
    have hle : IntermediateField.adjoin L
        (Set.range (fun a => (τ a : K)) ∪ Set.range fun i => (f i : K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact (τ a).2
      · exact (f a).2
    exact fun a => hle (hWMem5 a)
  let gensE : Fin p → E := fun a => ⟨w a, hwMemE a⟩
  obtain ⟨j, hWedge, hDet⟩ := hChain7 L K E p τ gensE hτ
  have hDerivDet : jacobianDet7 derivs5 (fun a => (τ a : K)) = 1 := by
    unfold jacobianDet7
    have h : (Matrix.of fun a b => derivs5 a (τ b : K)) = 1 := by
      ext a b
      simp [hDual20, Matrix.one_apply]
    rw [h, Matrix.det_one]
  have hJacEq : logJacobian4 derivs5 w = (∏ a, (w a)⁻¹) * (j : K) := by
    have h := hDet derivs5
    rw [hDerivDet, mul_one] at h
    rw [log_jacobian_det_eq_prod_inv_mul_det, ← h]
  have hFactorsNe : (∏ a, (w a)⁻¹) ≠ 0 ∧ (j : K) ≠ 0 := by
    rw [hJacEq] at hyMem
    exact mul_ne_zero_iff.1 hyMem
  have hw0 : ∀ a, w a ≠ 0 := fun a h =>
    Finset.prod_ne_zero_iff.1 hFactorsNe.1 a (Finset.mem_univ a) (by rw [h, inv_zero])
  have hGensNeZero : ∀ a, gensE a ≠ 0 := fun a h => hw0 a (by
    have h' := congrArg (fun t : E => (t : K)) h
    simpa [gensE] using h')
  have hj0 : j ≠ 0 := fun h => hFactorsNe.2 (by simp [h])
  have hProdNe : (∏ a, w a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hw0 a
  have hProdGensNeZero : (∏ a, gensE a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hGensNeZero a
  set g : E := f i * (∏ a, gensE a) ^ m / j ^ m with hgDef2
  have hcoe : (((∏ a, gensE a : E)) : K) = ∏ a, w a := by
    rw [← IntermediateField.algebraMap_apply, map_prod]
    rfl
  have hgEq : ((g : E) : K) = (f i : K) / logJacobian4 derivs5 w ^ m := by
    rw [hJacEq, Finset.prod_inv_distrib, hgDef2, IntermediateField.coe_div, IntermediateField.coe_mul,
      IntermediateField.coe_pow, IntermediateField.coe_pow, hcoe]
    have hjNeZero : (j : K) ≠ 0 := hFactorsNe.2
    rw [inv_mul_eq_div, div_pow]
    field_simp
  have hη : scaledWedgePower L m τ (f i) = scaledWedgePower L m gensE (g / (∏ a, gensE a) ^ m) := by
    unfold scaledWedgePower
    rw [hWedge, tprod_smul_const_eq_pow_smul, smul_smul]
    congr 1
    rw [hgDef2]
    field_simp
  have hValNeZero : ∀ {z : K}, z ≠ 0 → O.valuation z ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hValPowLe2 : O.valuation (g : K) ^ Δ.level ≤ O.valuation y ^ m := by
    have h := (O.valuation_le_one_iff _).2 (hg i)
    rw [← hgEq, map_div₀, map_pow, map_pow] at h
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ (hValNeZero hy0)))).1 h
  have hLevelNe2 : Δ.level ≠ 0 := Δ.levelPos.ne'
  have hy1 : O.valuation y ≤ 1 := by
    rcases hOSpec with ⟨-, rfl⟩ | ⟨x, hx1, rfl | ⟨weightIdx, -, rfl⟩⟩
    · exact (map_one _).le
    · rw [map_pow]; exact pow_le_one' hx1.le _
    · rw [map_pow]; exact pow_le_one' hx1.le _
  have hg1 : O.valuation (g : K) ≤ 1 := (pow_le_one_iff hLevelNe2).1 (hValPowLe2.trans (pow_le_one' hy1 m))
  have hgValLe : (O.comap (algebraMap E K)).valuation g ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
      ← O.valuation_le_one_iff]
    exact hg1
  have hExtension : ∀ e, IsModelCenter X O → HasRamificationIndex E O (O.comap (algebraMap E K)) e →
      (m : ENNReal) / (e * orbifoldWeight Δ O) ≤ m := by
    intro e _ he
    apply ENNReal.div_le_of_le_mul
    have h1 : (1 : ENNReal) ≤ e * orbifoldWeight Δ O :=
      one_le_mul (by exact_mod_cast he.ramification_index_pos3) (by unfold orbifoldWeight; exact le_sup_left)
    calc (m : ENNReal) = m * 1 := (mul_one _).symm
      _ ≤ m * (e * orbifoldWeight Δ O) := mul_le_mul_right h1 _
  rcases hOSpec with ⟨hunit, -⟩ | ⟨x, hx1, hyx⟩
  · have hProdValOne : O.valuation (algebraMap E K (∏ a, gensE a)) = 1 := by
      rw [IntermediateField.algebraMap_apply, hcoe, map_prod]
      simp [hunit]
    refine ⟨m, le_rfl, ?_, hExtension⟩
    rw [Nat.sub_self, pow_zero, one_smul, hη]
    refine ⟨1, fun _ => g / (∏ a, gensE a) ^ m, fun _ _ => gensE, fun _ => ?_, fun _ _ a => ?_, ?_⟩
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      simp only [map_div₀, map_pow, hProdValOne, one_pow, div_one]
      rw [IntermediateField.algebraMap_apply]
      exact hg1
    · rw [SetLike.mem_coe, ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
      exact (hunit a).le
    · simp [scaledWedgePower]
  · by_cases hg0 : g = 0
    · refine ⟨m, le_rfl, ?_, hExtension⟩
      rw [hη]
      exact hR1 gensE g m hGensNeZero le_rfl (by rw [hg0, map_zero]; exact zero_le)
    obtain ⟨n, hn⟩ := hu.2 g hg0
    have hu1 : D.valuation u < 1 := hu.1.valuation_lt_one
    have huValPos : 0 < D.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    have hnNonneg : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ huValPos hu1).1 (hn ▸ hgValLe)
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le hnNonneg
    rw [zpow_natCast] at hn
    refine ⟨min m n', min_le_left _ _, ?_, ?_⟩
    · rw [hη]
      exact hR1 gensE g _ hGensNeZero (min_le_left _ _)
        (hn ▸ pow_le_pow_right_of_le_one' hu1.le (min_le_right _ _))
    intro e hP he
    have hEData := hExtension e hP he
    have he0 := he.ramification_index_pos3
    obtain ⟨-, π, u', hπ, hu', hgSpec⟩ := he
    have h1 : O.valuation (algebraMap E K g) = O.valuation (algebraMap E K (u' ^ n')) :=
      (comap_valuation_eq_iff _ O g (u' ^ n')).1 (by rw [← hDDef2, hn, map_pow, hu.1.eq hu'])
    have hValG : O.valuation (g : K) = O.valuation π ^ (e * n') := by
      calc O.valuation (g : K) = O.valuation (algebraMap E K g) := rfl
        _ = O.valuation (algebraMap E K (u' ^ n')) := h1
        _ = O.valuation (u' : K) ^ n' := by rw [map_pow, map_pow]; rfl
        _ = _ := by rw [hgSpec, ← pow_mul]
    rcases le_total m n' with h | h
    · rw [min_eq_left h]
      exact hEData
    · rw [min_eq_right h]
      exact weight_ratio_le_at_center hDvr2 X Δ O m e n' (g : K) y x hP π hπ hValG he0 hy0 hValPowLe2 hx1 hyx

end weighted_forms_descend

open weighted_forms_descend in
theorem weighted_forms_descend : SubfieldBoundedFormsStep := by
  intro hDetAux hDvr2 hChain7 hLog L K _ _ _ _ X Δ p m E Y τ f hE hF i D hD
  classical
  obtain ⟨discWitness, u, hu⟩ := hDvr2 L E Y D hD
  obtain ⟨hind, -, derivs5, hDual20, hO⟩ :=
    hDetAux L K X Δ p m (fun a => (τ a : K)) (fun i => (f i : K)) hF
  have hτ : IsTranscendenceBasis L τ := by
    obtain ⟨s, hs⟩ := hE
    have hTauIndep : AlgebraicIndependent L τ :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom L E K) hind
    exact hTauIndep.isTranscendenceBasis_of_trdeg_le_of_finite hs.cardinalMk_eq_trdeg.ge
  have hValuationExists : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k ≤ m,
      IsRegularOn2 L p m (D : Set E) (u ^ (m - k) • scaledWedgePower L m τ (f i)) ∧
      ∀ e, IsModelCenter X O → HasRamificationIndex E O D e →
        (m : ENNReal) / (e * orbifoldWeight Δ O) ≤ k := by
    intro O hOComap
    have hLInO : ∀ a : L, algebraMap L K a ∈ O := fun a => by
      have h := discWitness a
      rw [← hOComap, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at h
      exact h
    subst hOComap
    exact exists_regular_power_with_multiplicity_bound hDvr2 hChain7 hLog X Δ p m E τ f i hτ derivs5 hDual20 O u hu (hO O hLInO)
  obtain ⟨placeSet, hPlacesSpec⟩ := exists_valuation_subring_comap_eq4 D
  have hex : ∃ a, IsRegularOn2 L p m (D : Set E) (u ^ a • scaledWedgePower L m τ (f i)) := by
    obtain ⟨k, -, hk, -⟩ := hValuationExists placeSet hPlacesSpec
    exact ⟨_, hk⟩
  have hbound : ∀ O : ValuationSubring K, O.comap (algebraMap E K) = D → ∃ k,
      Nat.find hex + k ≤ m ∧ ∀ e, IsModelCenter X O → HasRamificationIndex E O D e →
        (m : ENNReal) / (e * orbifoldWeight Δ O) ≤ k := by
    intro O hO
    obtain ⟨k, hkLe, hk, hBound127⟩ := hValuationExists O hO
    have h1 : Nat.find hex ≤ m - k := Nat.find_min' hex hk
    exact ⟨k, by omega, hBound127⟩
  obtain ⟨k₀, hk₀, -⟩ := hbound placeSet hPlacesSpec
  refine ⟨u, Nat.find hex, hu.1, add_div_multiplicity_le_of_pointwise_bound X _ D m _ (by omega) fun O e hP he => ?_,
    Nat.find_spec hex⟩
  obtain ⟨k, hk, hBound127⟩ := hbound O he.1
  exact (hBound127 e hP he).trans (Nat.cast_le.2 (by omega))

end ArithmeticCore.PluriformRegularity
