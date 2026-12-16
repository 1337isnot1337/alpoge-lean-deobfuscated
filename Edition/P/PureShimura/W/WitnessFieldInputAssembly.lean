/- Reading edition
Combines bounded fiber witnesses with group, compactness, and transport inputs to derive
the field-input property used in later model constructions.
-/

import P.PureShimura.T.TranscendentalRatioDiscVariationAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChevalleyRelationsWithScaleBound
import P.PureShimura.F.FrobeniusLiftStripStatements
import P.PureShimura.B.BoundedComplexityCoreStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction25
open Matrix TriBits Polynomial
theorem field_input_of_witnesses (hW : boundedFiberWitnesses) (hI : FiniteGrowthAlgebra.iwasawaDecompStatement) (hC : FiniteGrowthAlgebra.cartanDecompStatement) (hF : PadicFrobeniusLift.CartanRefinementBounded) (hT : PadicFrobeniusLift.PolynomialDeformationBounded) : RoutingEqualitiesYieldPairs := fun s => by
  obtain ⟨c0, c, -, h0⟩ := s.hH.1.exists_sl2_scale_bound
  obtain ⟨c1, -, h1⟩ := hI _ _ s.H s.hH.1
  obtain ⟨c2, -, h2⟩ := hC _ _ s.H s.hH.1
  obtain ⟨fieldBound, -, h3⟩ := hF _ _ s.H s.hH.1
  obtain ⟨towerBound, -, h4⟩ := hT _ _ s.H s.hH.1
  refine ⟨c0 + c1 + c2 + fieldBound + (s.s.N * towerBound + towerBound), by omega, ?_⟩
  rintro p e rfl hc r Λ b
  have pp := e.v.hp.1
  have hp : ¬ IsUnit (p : e.W) := (IsLocalRing.mem_maximalIdeal _).1
    ((IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal e.W) bot_ne_top).le (base_scale_input r.scale2.1.1))
  have ok : ∀ c, c < p → FiniteGrowthAlgebra.withinBounds c e.W.toSubring := fun c h => by
    obtain ⟨a, t⟩ := (isUnit_factorial_of_lt_prime pp hp h).exists_left_inv
    exact ⟨a.1, a.2, by simpa using congrArg e.W.subtype t⟩
  have hWCondition := (hW.2 p e).1
  have hι : Function.Injective e.W.subtype := Subtype.val_injective
  have hσ : e.σ.toRingHom.comp e.W.subtype = e.W.subtype.comp e.frobeniusOnValuationRing := RingHom.ext fun _ => rfl
  have p0 : (p : e.K) ≠ 0 := e.hϖ ▸ e.ϖ.ne_zero
  have hSubringData := h0 c0 le_rfl e.W (isUnit_factorial_of_lt_prime pp hp (by omega))
  have γ := (hSubringData.map e.W.subtype).toTaggedIndex
  have hPolynomialData := ((hSubringData.map e.W.subtype).map (C : e.K →+* e.K[X])).toTaggedIndex
  let 𝒦 := levelSubgroup3 Λ e.W.toSubring γ
  let 𝒢 := levelSubgroup3 Λ ⊤ γ
  let ℒ := levelSubgroup3 Λ (mapRingHom e.W.subtype).range hPolynomialData
  let σ := unitsMatrixMap (n := e.s.N) e.σ.toRingHom
  let ι := unitsMatrixMap (n := e.s.N) e.W.subtype
  let π := fun ν => tensorPowUnit e.H ν e.ϖ
  have hSigmaFixesPi : ∀ ν, σ (π ν) = π ν := frob_cocharUnit e
  have sj : ∀ x, ∃ y, σ y = x := fun x => ⟨_, unitsMap_symm_apply e.σ x⟩
  have hSigmaMemIff : ∀ x, σ x ∈ 𝒦 ↔ x ∈ 𝒦 := fun x => ⟨fun h => Eq.mp (congrArg (· ∈ 𝒦) (unitsMap_symm_apply e.σ.symm x))
    (map_mem_G2 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.symm.toRingHom γ.two (fun a h => (sigma_mem e _).1 (Eq.mpr (congrArg (· ∈ e.W) (e.σ.apply_symm_apply a)) h)) h),
    map_mem_G2 (A := e.W.toSubring) (A' := e.W.toSubring) e.σ.toRingHom γ.two fun a => (sigma_mem e a).2⟩
  have hSigmaMapsG : ∀ x ∈ 𝒢, σ x ∈ 𝒢 := fun x => map_mem_G2 (A := ⊤) (A' := ⊤) e.σ.toRingHom γ.two fun _ _ => trivial
  have hKSubsetG : ∀ x ∈ 𝒦, x ∈ 𝒢 := fun x => map_mem_G2 (A := e.W.toSubring) (A' := ⊤) (RingHom.id _) γ.two fun _ _ => trivial
  have hPiMemG : ∀ ν, π ν ∈ 𝒢 := fun ν => FiniteGrowthAlgebra.T_le_G (A := ⊤) (FiniteGrowthAlgebra.torusElt_mem_T ν (u := e.ϖ) trivial trivial)
  have hKLift : ∀ x ∈ 𝒦, ∃ y, isLatticeAutomorphism e.H Λ y.1 ∧ ι y = x := fun x => exists_unit_preimage_of_mem_G (A' := e.W.toSubring) hι hSubringData.toTaggedIndex fun a h => ⟨⟨a, h⟩, rfl⟩
  have hTwistedFactorization : ∀ h, e.modularRelationBound Λ e.μ b h → ∃ h' ∈ 𝒢, ∃ k ∈ 𝒦, ∃ j ∈ 𝒦, h'.1 = h ∧ (h' * (k * π e.μ * σ j) * (σ h')⁻¹).1 = b := by
    rintro h ⟨a, k, k1_2, j, hFirstCond, E⟩
    obtain ⟨h, rfl⟩ := (γ.mem_lieAut_of_mem_G a).1
    obtain ⟨k, rfl⟩ := (γ.mem_lieAut_of_mem_G k1_2).1
    obtain ⟨j, rfl⟩ := (γ.mem_lieAut_of_mem_G hFirstCond).1
    obtain ⟨j, rfl⟩ := sj j
    exact ⟨h, a, k, k1_2, j, (hSigmaMemIff j).1 hFirstCond, rfl, twisted_conj_val_eq E⟩
  have wf : ∀ b ∈ 𝒢, ∀ h G, e.LocalCompatibility2 Λ b.1 h G → ∃ h' ∈ 𝒢, ∃ g, h'.1 = h ∧ G = hCofWeight p e.H e.μ e.W * g.1 ∧ ι g ∈ 𝒦 ∧
      h'⁻¹ * b * σ h' = (ι g)⁻¹ * π e.μ := by
    rintro b b1 h _ ⟨a, ⟨g, g1, rfl⟩, E⟩
    obtain ⟨h, rfl⟩ := (γ.mem_lieAut_of_mem_G a).1
    obtain ⟨g, rfl⟩ := g1.1.1
    replace E : h⁻¹ * b * σ h = (ι g)⁻¹ * π e.μ := (twisted_eq_iff_conj (tensorMap_eq_p_smul_inv e) p0 b h g).1 E
    have : ι g ∈ 𝒢 := by
      convert mul_mem (hPiMemG e.μ) (inv_mem (mul_mem (mul_mem (𝒢.inv_mem a) b1) (hSigmaMapsG _ a))) using 1
      rw [E]; group
    exact ⟨h, a, g, rfl, rfl, (h1 Λ _ e.W (ok _ (by omega)) _ this).1 fun i j => (g.1 i j).2, E⟩
  refine ⟨fun h a => ?_, fun h G a b1 => ?_, fun N h h' G₀ G₀' a w w' sz => ?_⟩
  · obtain ⟨h, a', k, k1_2, j, hFirstCond, rfl, rfl⟩ := hTwistedFactorization h a
    obtain ⟨g, g1, E⟩ := hKLift _ (inv_mem (mul_mem hFirstCond k1_2))
    refine ⟨j⁻¹.1, 𝒦.inv_mem hFirstCond, _, 𝒢.mul_mem a' (hKSubsetG _ (inv_mem hFirstCond)), ⟨_, g1, rfl⟩, (twisted_eq_iff_conj (σ := e.σ.toRingHom) (tensorMap_eq_p_smul_inv e) p0 _ (h * j⁻¹) g).2 ?_⟩
    show _ * σ _ = (ι g)⁻¹ * π e.μ
    rw [E, map_mul, map_inv]; group
  · obtain ⟨b, rfl⟩ := (γ.mem_lieAut_of_mem_G b1).1
    obtain ⟨h, a', g, rfl, -, g1, E⟩ := wf b b1 h G a
    exact ⟨a', _, 𝒦.inv_mem g1, 1, one_mem _, by rw [mul_one, ← coe_units_inv]; exact congrArg Units.val E⟩
  obtain ⟨b, b1, rfl⟩ : ∃ b' ∈ 𝒢, b'.1 = b := let ⟨_, a, _, k, _, j, _, E⟩ := hTwistedFactorization h a
    ⟨_, mul_mem (mul_mem a (mul_mem (mul_mem (hKSubsetG _ k) (hPiMemG _)) (hSigmaMapsG _ (hKSubsetG _ j)))) (inv_mem (hSigmaMapsG _ a)), E⟩
  obtain ⟨h, a1, g, rfl, rfl, g1, E⟩ := wf b b1 _ _ w
  obtain ⟨h', a2, g', rfl, rfl, g2, E'⟩ := wf b b1 _ _ w'
  have a3 := mul_mem (inv_mem a1) a2
  rw [← coe_units_inv] at sz
  obtain ⟨γ₀, hγ, up⟩ := exists_map_eq_pow_smul_inv_of_upper (p := p) (N := N) hι hSubringData.killingMatrix2 (mem_lieAut_of_mem_G γ a3) (γ' := of fun i j => ⟨_, sz i j⟩) rfl
  have hSigmaConjugacy : (h⁻¹ * h')⁻¹ * ((ι g)⁻¹ * π e.μ) * σ (h⁻¹ * h') = (ι g')⁻¹ * π e.μ := by rw [← E, ← E', map_mul, map_inv]; group
  obtain ⟨ν, ⟨-, k₁, k1_2, k₂, hRightFactorMem, hFactorization⟩, -⟩ := h2 Λ _ e.W e.ϖ hWCondition (ok _ (by omega)) _ a3
  obtain ⟨k₁, rfl⟩ := (γ.mem_lieAut_of_mem_G k1_2).1
  obtain ⟨k₂, rfl⟩ := (γ.mem_lieAut_of_mem_G hRightFactorMem).1
  replace hFactorization : h⁻¹ * h' = k₁ * π ν * k₂ := Units.ext hFactorization
  obtain ⟨μ', k₀, k, j, -, m₀, mk, hJMem, E2⟩ := h3 Λ _ e.W e.ϖ hWCondition (ok _ (by omega)) e.μ ν (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁).1 (abs_weight_dotProduct_le_one e.toTaggedSlotIndex)
    ⟨_, 𝒦.mul_mem (𝒦.inv_mem k1_2) (inv_mem g1), _, (hSigmaMemIff _).2 k1_2, congrArg Units.val (show _ = k₁⁻¹ * (ι g)⁻¹ * π e.μ * σ k₁ by group)⟩
    ⟨_, 𝒦.mul_mem hRightFactorMem (inv_mem g2), _, 𝒦.inv_mem ((hSigmaMemIff _).2 hRightFactorMem), congrArg Units.val
      (show (π ν)⁻¹ * (k₁⁻¹ * ((ι g)⁻¹ * π e.μ) * σ k₁) * π ν = k₂ * (ι g')⁻¹ * π e.μ * (σ k₂)⁻¹ by
        rw [mul_assoc k₂, ← hSigmaConjugacy, hFactorization, map_mul, map_mul, hSigmaFixesPi]; group)⟩
  obtain ⟨k₀, rfl⟩ := (γ.mem_lieAut_of_mem_G m₀.1).1
  obtain ⟨k, rfl⟩ := (γ.mem_lieAut_of_mem_G mk.1).1
  obtain ⟨j, rfl⟩ := (γ.mem_lieAut_of_mem_G hJMem.1).1
  obtain ⟨k, rfl⟩ := sj k
  obtain ⟨j, rfl⟩ := sj j
  have hConjugateMemK : ∀ ν x, PadicFrobeniusLift.isPrimrecApproximation e.H Λ e.W.toSubring e.ϖ ν (σ x).1 → x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 := fun ν x a =>
    ⟨(hSigmaMemIff _).1 a.1, (hSigmaMemIff _).1 (by rw [map_mul, map_mul, map_inv, hSigmaFixesPi]; exact a.2)⟩
  have hPolynomialLift : ∀ ν x, x ∈ 𝒦 ∧ (π ν)⁻¹ * x * π ν ∈ 𝒦 → ∃ U : (SquareMatrix e.s.N e.K[X])ˣ, normProduct towerBound U.1 ∧ unitsMatrixMap (evalRingHom 0) U = x ∧
      unitsMatrixMap (evalRingHom 1) U ∈ diagonalUnits e.K e.s.N ∧ U ∈ ℒ ∧ (unitsMatrixMap C (π ν))⁻¹ * U * unitsMatrixMap C (π ν) ∈ ℒ := fun ν x a => by
    obtain ⟨U, u1, hLeMul3, hWeightOne2, u4, hULiftCondition⟩ := h4 Λ _ e.W e.ϖ hWCondition.2.1 (ok _ (by omega)) ν x.1 a
    obtain ⟨U, rfl⟩ := (hPolynomialData.mem_lieAut_of_mem_G u4).1
    exact ⟨U, u1, Units.ext hLeMul3, FiniteGrowthAlgebra.exists_diagonal_of_mem_T hWeightOne2, u4, by rw [map_cocharUnit]; exact hULiftCondition⟩
  replace m₀ : k₀ ∈ 𝒦 ∧ (π ν)⁻¹ * k₀ * π ν ∈ 𝒦 := m₀
  replace mk := hConjugateMemK _ _ mk
  replace hJMem := hConjugateMemK _ _ hJMem
  obtain ⟨U, u1, hLeMul3, hWeightOne2, u4⟩ := hPolynomialLift ν (j * k₀)⁻¹ ⟨inv_mem (mul_mem hJMem.1 m₀.1), by convert inv_mem (mul_mem hJMem.2 m₀.2) using 1; group⟩
  obtain ⟨V, v1, v2, v3, hVLiftCondition⟩ := hPolynomialLift _ _ mk
  have hPiAdd : ∀ ν μ, π (ν + μ) = π ν * π μ := fun ν μ => cocharUnit_add ν μ _
  rw [hPiAdd] at mk hVLiftCondition
  obtain ⟨α, α', β, β', G, G', hBoundedPredsDefinable, hExistsScalarsFormula, hDeltaLe, hFourCoordinateTensor, hJacobianDefinable, hBoundedEquivDefinable, hMulBound, hDiscrBound, hProductBound⟩ := exists_powerSeries_conjugacy_with_degree_bounds hι hσ hp (fun i => e.H.wt i ⬝ᵥ e.μ = 1)
    (u := fun i => (p : e.W) ^ (1 - e.H.wt i ⬝ᵥ e.μ).toNat) (fun i (t : _ = _) => by simp [t])
    (fun i (t : ¬ _ = _) => mt (isUnit_pow_iff (by have := abs_le.1 (abs_weight_dotProduct_le_one e.toTaggedSlotIndex i); omega)).1 hp) (tensorMap_eq_p_smul_inv e) (frobenius_comp_poly_to_series r.scale2.1.2.2.1 r.scale2.1.2.2.2)
    (isLatticeAutomorphism e.H Λ) 𝒦 (diagonalUnits e.K e.s.N) ℒ (fun x a => (hKLift x a).imp fun _ a => a.2)
    (fun x a => (exists_unit_preimage_of_mem_G (φ := mapRingHom e.W.subtype) (A' := (mapRingHom e.W.subtype).range) (Polynomial.map_injective _ hι)
      (hSubringData.map C).toTaggedIndex (fun _ a => a) a).imp fun _ a => ⟨map_ringHom2 a.1 _, a.2⟩) (fun _ a => a)
    (fun x => map_mem_G2 (A := e.W.toSubring) (A' := (mapRingHom e.W.subtype).range) C γ.two fun a h => ⟨C ⟨a, h⟩, map_C _⟩)
    (fun x => map_mem_G2 (A := (mapRingHom e.W.subtype).range) (A' := e.W.toSubring) (evalRingHom 1) hPolynomialData.two
      (by rintro _ ⟨q, rfl⟩; exact Eq.mpr (congrArg (· ∈ e.W.toSubring) (eval_one_map e.W.subtype q)) (q.eval 1).2)) hSigmaMemIff map_mem_diagonalUnits
    hγ ⟨hSigmaFixesPi _, hSigmaFixesPi _, hSigmaFixesPi _⟩ (by rw [← hPiAdd, add_comm, hPiAdd]) ⟨g1, k1_2, hRightFactorMem⟩ m₀ mk hJMem u4 hVLiftCondition ⟨⟨_, rfl⟩, ⟨_, rfl⟩, hWeightOne2, v3⟩ hFactorization hSigmaConjugacy (Units.ext E2) hLeMul3 v2 u1 v1
    (pScaling_map (p := p) (H := e.H) (μ := e.μ) (MvPowerSeries.C : e.W →+* FormalCoordinateData 1 e.W))
  refine ⟨G, G', _, ⟨_, _, γ₀, w, w', ?_, ⟨⟨w.2.1, w'.2.1⟩, up, conj_relation_of_twisted_eq hι hσ (tensorMap_eq_p_smul_inv e) hγ (by simp) hSigmaConjugacy⟩,
    ⟨_, α, α', β, β', rfl, hBoundedPredsDefinable, hExistsScalarsFormula, hDeltaLe, hFourCoordinateTensor, hJacobianDefinable, rfl⟩, hBoundedEquivDefinable, hMulBound⟩, fun i j => isPolynomialOfDegreeLE_iff_coeff_eq_zero.1 ((hDiscrBound i j).mono ?_), fun i j => isPolynomialOfDegreeLE_iff_coeff_eq_zero.1 ((hProductBound i j).mono (by omega))⟩
  · rw [hγ, mul_smul_comm, ← Units.val_mul, _root_.mul_inv_rev, mul_inv_cancel_left, inv_inv]
  · rw [add_mul, add_mul (_ * towerBound)]
    exact le_add_left (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ pp.pos) _)
end PureShimura2.LatticeModel.Reduction25
