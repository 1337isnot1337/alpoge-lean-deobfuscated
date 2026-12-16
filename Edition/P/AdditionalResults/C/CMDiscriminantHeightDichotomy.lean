/- Reading edition
For a CM point with discriminant b² − 4c, either the discriminant is bounded or log|j(τ)|
is bounded, and combines this with the growth of j to prove the CM height bound.
-/

import Mathlib
import P.AdditionalResults.C.CMLatticeArithmeticAndFieldDegree
import P.AdditionalResults.S.SelfIsogenyBoundFromCMHeight
import P.AdditionalResults.L.LogNormVersusLogarithmicHeight
import P.AdditionalResults.S.StableCyclicSubgroupFromGaloisOrbit
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.E.ExplicitCyclicIsogenyOrderBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.Bounds20

open WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U

noncomputable section

theorem uniform_bounds_of_preliminary (τ : ℂ) (hτ : τ ∈ upperHalf) (l : ℂ) (hNe19 : l ≠ 0) (hNeZero33 : l ≠ 1)
    (hjl : (CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ = jComplex τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast (scale16 (AuxVar2 τ hτ) s hs) (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l := by
  obtain ⟨periodLattice, -, hPeriodSpec⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_period_realization l hNe19 hNeZero33
  obtain ⟨hJ1, hJ2, hJFinal⟩ := ModularUnlikelyIntersections.J.lattice_uniformization_holds.2.1
  have hPeriodInvariantEq : ModularUnlikelyIntersections.P.periodJInvariant (AuxVar2 τ hτ) = ModularUnlikelyIntersections.P.periodJInvariant periodLattice := by
    rw [hJ2 periodLattice l hPeriodSpec, hjl, hJ1 (AuxVar2 τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show jComplex (τ / 1) = jComplex τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := hJFinal _ _ hPeriodInvariantEq
  refine ⟨s, hs, ?_⟩
  have hLatticeEq : (scale16 (AuxVar2 τ hτ) s hs).lattice = periodLattice.lattice := by
    ext z
    rw [mem_scaleLattice_iff]
    constructor
    · intro h
      have : z ∈ (periodLattice.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (periodLattice.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (AuxVar2 τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, e3⟩ := invariants_eq_of_lattice_eq _ periodLattice hLatticeEq
  unfold CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast
  rw [e2, e3]
  exact hPeriodSpec

theorem cm_disc_bound_dichotomy (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B)
    (hFirstFamily : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ hFirstFamily) (tauPoint : ℂ) (b c : ℤ) (hMem102 : tauPoint ∈ upperHalf)
    (hq : tauPoint ^ 2 + (b : ℂ) * tauPoint + (c : ℂ) = 0) (hj0 : jComplex tauPoint ∈ hFirstFamily) (r : ℂ) (hrSpec3 : r ∈ hFirstFamily)
    (hRSq3 : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ hFirstFamily ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ CyclicIsogenyBounds.isogenyBoundFactor A B d1 ^ CyclicIsogenyBounds.k1_2 ∨
        Real.log ‖jComplex tauPoint‖ ≤ (d1 : ℝ) * ((CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 * Real.log (6 * N))) := by
  have hTauMem10 : tauPoint ∈ hFirstFamily := by
    have hrSq : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [hRSq3]; push_cast; ring
    have e : (2 * tauPoint + b - r) * (2 * tauPoint + b + r) = 0 := by linear_combination 4 * hq - hrSq
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ hFirstFamily := inv_mem (intCast_mem hFirstFamily 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : tauPoint = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem hrSpec3 (intCast_mem hFirstFamily b)) h2
    · have e' : tauPoint = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem hrSpec3) (intCast_mem hFirstFamily b)) h2
  obtain ⟨l, hNe19, hNeZero33, hjl, numberField, hFieldInclusion, hLFNeOne, hOneLeF, hDegreeOne⟩ := legendre_param_statement_holds hFirstFamily hF0 (jComplex tauPoint) hj0
  obtain ⟨s, hs, hsSpec⟩ := uniform_bounds_of_preliminary tauPoint hMem102 l hNe19 hNeZero33 hjl
  set L := scale16 (AuxVar2 tauPoint hMem102) s hs with hL
  set κ : ℤ := (3 - b) / 2 with hKappa4
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have hTauRoot : ((1 : ℤ) : ℂ) * tauPoint ^ 2 + (b : ℂ) * tauPoint + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := ModularUnlikelyIntersections.J.isogeny_arithmetic_facts_spec.2.2.2.1 tauPoint 1 b c κ hMem102 one_ne_zero hTauRoot hp1 hκ
  rw [ModularUnlikelyIntersections.J.cmMatrix_det] at hlo hhi
  set β : ℂ := tauPoint + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have hDet : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have hTwoLeNorm : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have hDetPos : 0 < g.det := by
    rw [hDet]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have hPrimitive : ModularUnlikelyIntersections.J.IsPrimitiveMatrix g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (tauPoint + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * tauPoint)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (tauPoint + ((κ + b : ℤ) : ℂ)) * (s * tauPoint) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * tauPoint)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := cyclic_kernel_of_primitive L β g hPrimitive hDetPos hb1 hb2
  have hBetaMem5 : β ∈ numberField := add_mem (hFieldInclusion hTauMem10) (intCast_mem numberField _)
  have hEllMem4 : l ∈ numberField := hLFNeOne
  have hBetaNe : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < tauPoint.im from hMem102))
  have hBetaPreservesLattice : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have hBetaWMelattice : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := galois_cyclic_statement_holds isogeny_coefficients_conjugate_holds numberField l β hEllMem4 hBetaMem5 hBetaNe L hsSpec hBetaPreservesLattice w hw
  set L' := scale16 L β⁻¹ (inv_ne_zero hBetaNe) with hL'
  have hLatticeIff : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [mem_scaleLattice_iff, inv_inv]
  have hKernelEq : CyclicIsogenyBounds.PeriodMethod.U.latticeImageSubgroup L L' (CyclicIsogenyBounds.legendreA2Coeff l) (CyclicIsogenyBounds.legendreCurveAt l) = AddSubgroup.zmultiples (uniformizedPoint L l w) := by
    obtain ⟨hLeft, hRight, -⟩ := latticePoint_addHom_props l L hsSpec
    apply le_antisymm
    · rw [CyclicIsogenyBounds.PeriodMethod.U.latticeImageSubgroup, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((hLatticeIff z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show uniformizedPoint L l z ∈ AddSubgroup.zmultiples (uniformizedPoint L l w)
      rw [e, hLeft, uniformization_int_mul l L hsSpec, (hRight _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (hLatticeIff w).2 hBetaWMelattice, rfl⟩
  have hOmega1 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ hBetaNe]
  have hOmega2 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ hBetaNe]
  have hIsogeny := CyclicIsogenyBounds.PeriodMethod.subgroup_size_determinant_formula l L L' g hsSpec hOmega1 hOmega2
  rw [hKernelEq] at hIsogeny
  have hao : addOrderOf (uniformizedPoint L l w) = g.det.natAbs := by
    rw [← hIsogeny]
    unfold CyclicIsogenyBounds.legendreSubgroupCard
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr hDetPos.ne'
  have hNDet : (N : ℤ) = g.det := Int.natAbs_of_nonneg hDetPos.le
  set lF : numberField := ⟨l, hLFNeOne⟩ with hlCast
  have hst : CyclicIsogenyBounds.HasStableCyclicSubgroup (CyclicIsogenyBounds.legendreCurveAt lF) N :=
    ModularUnlikelyIntersections.G.stable_cyclic_statement_holds numberField hOneLeF lF hNe19 hNeZero33 (uniformizedPoint L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField numberField := {}
  have hΔ : (CyclicIsogenyBounds.legendreCurveAt lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap numberField ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, ModularUnlikelyIntersections.G.Iterate3.cellSide_map, (ModularUnlikelyIntersections.G.Iterate3.legendre_c4_discriminant _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 hNeZero33
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hNe19)) (pow_ne_zero _ this) e
  have : (CyclicIsogenyBounds.legendreCurveAt lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := CyclicIsogenyBounds.ExplicitBoundsAndTwoVarietyInputs.order_or_j_height_bound A B hA hU numberField (CyclicIsogenyBounds.legendreCurveAt lF) N hst
  have hDiscEq : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [hDiscEq] at hlo hhi
  refine ⟨Module.finrank ℚ numberField, N, hDegreeOne, hN1, ?_, ?_, ?_⟩
  · rw [hNDet, hDet]
    exact hhi
  · rw [hNDet, hDet]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have hJFormula : (CyclicIsogenyBounds.legendreCurveAt lF).j = (CyclicIsogenyBounds.legendreCurveAt lF).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have hJEq : (((CyclicIsogenyBounds.legendreCurveAt lF).j : numberField) : ℂ) = jComplex tauPoint := by
        rw [hJFormula, ← hjl]
        exact (ModularUnlikelyIntersections.G.Iterate3.legendre_jInvariant_map (algebraMap numberField ℂ) lF).symm
      have hli := log_norm_le_degree_height numberField hOneLeF (CyclicIsogenyBounds.legendreCurveAt lF).j
      rw [hJEq] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem quartic_bound_of_log_estimate (X y C1 P Z C : ℝ) (hy : 0 < y) (hXEq12 : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (hSumLe49 : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (hOneLe2 : 1 ≤ C)
    (hLogBound47 : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have htNonneg : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htPowFour : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have htSq : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination htPowFour + hXEq12
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have hPiBound : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [htSq]
    linarith
  have htLeZ : t ≤ Z := by
    by_contra h
    push Not at h
    have hOneLeT : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right hSumLe49 htNonneg
    have e3 : C ≤ C * t := le_mul_of_one_le_right (by linarith) hOneLeT
    have htSqLe : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← htPowFour]
  exact pow_le_pow_left₀ htNonneg htLeZ 4

theorem cm_height_bound_proof : CMDiscriminantBound := by
  obtain ⟨-, -, -, -, -, hHermitianBound, C1, hBound⟩ := ModularUnlikelyIntersections.J.jInvariantProperties
  refine ⟨1 + 2 * |hHermitianBound| + |C1|, by positivity, ?_⟩
  intro A B hA hU hFirstFamily hF0 tauPoint b c hMem102 hq hj0 hsq
  obtain ⟨r, hrSpec3, hRSq3⟩ := hsq
  have hRankPos : 1 ≤ Module.finrank ℚ hFirstFamily := Module.finrank_pos
  have hKc : 1024 ≤ CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) := CyclicIsogenyBounds.auxiliary_bound_ge_1024 hA B (by omega)
  have hOneLeK : (1 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) : ℝ) ^ CyclicIsogenyBounds.k1_2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) by omega))
  set K' : ℝ := (CyclicIsogenyBounds.isogenyBoundFactor A B (6 * Module.finrank ℚ hFirstFamily) : ℝ) ^ CyclicIsogenyBounds.k1_2 with hK'
  set d0 : ℝ := (Module.finrank ℚ hFirstFamily : ℝ) with hD0Def
  have hOneLeD0 : (1 : ℝ) ≤ d0 := by rw [hD0Def]; exact_mod_cast hRankPos
  set C := 1 + 2 * |hHermitianBound| + |C1| with hC
  have hOneLe2 : 1 + |C1| ≤ C := by linarith [abs_nonneg hHermitianBound]
  have hCLarge : 1 + 2 * |hHermitianBound| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with hDataZ
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < tauPoint.im := hMem102
  have hXEq12 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * tauPoint.im ^ 2 := by
    have hRealPart := congrArg Complex.re hq
    have hIm := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hRealPart hIm
    have hb : (b : ℝ) = -2 * tauPoint.re := by
      have e : ((b : ℝ) + 2 * tauPoint.re) * tauPoint.im = 0 := by linear_combination hIm
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * tauPoint.im ^ 2 := by
      push_cast
      rw [hb] at hRealPart ⊢
      linear_combination (-4) * hRealPart
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : hHermitianBound ≤ tauPoint.im
  · have hLogBound47 := (hBound tauPoint hY).2
    obtain ⟨d1, N, hD1, hN1, hNX, hNSpec, hNBound⟩ :=
      cm_disc_bound_dichotomy A B hA hU hFirstFamily hF0 tauPoint b c hMem102 hq hj0 r hrSpec3 hRSq3
    have hNLeX : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have hXLeFourN : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast hNSpec
    have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans hOneLeN hNLeX
    have hKLe : (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast bound_mono5 (by linarith) B hD1) _
    have hK0 : (0 : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 := pow_nonneg (Nat.cast_nonneg _) _
    rcases hNBound with hc1 | hCoeffLe13
    · have h1 : (N : ℝ) ≤ (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 := by exact_mod_cast hc1
      have hOneLeZ : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ hOneLeZ (by norm_num)
    · have hLogLe : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := log_six_mul_le_quartic_root X hX1
      have hProdNonneg : 0 ≤ (d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 := mul_nonneg (Nat.cast_nonneg _) hK0
      have hProdLe : (d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [hD0Def]; exact_mod_cast hD1) hKLe hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans hLogLe hq4) hProdNonneg
      have hImBound : 2 * Real.pi * tauPoint.im - C1 ≤
          8 * ((d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans hLogBound47 hCoeffLe13) h2
        linarith
      have hSumLe49 : 8 * ((d1 : ℝ) * (CyclicIsogenyBounds.isogenyBoundFactor A B d1 : ℝ) ^ CyclicIsogenyBounds.k1_2) + C ≤ Z := by
        rw [hDataZ]
        linarith
      exact quartic_bound_of_log_estimate X tauPoint.im C1 _ Z C hy hXEq12 hX1 hProdNonneg hSumLe49 (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) hImBound
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [hXEq12]
      have : tauPoint.im ≤ |hHermitianBound| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * tauPoint.im ≤ C := by linarith
      have h3 : 4 * tauPoint.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have hOneLeC : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg hHermitianBound]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ hOneLeC) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end ModularUnlikelyIntersections.G.Bounds20

namespace ModularUnlikelyIntersections.G

theorem cm_height_statement_holds : CMDiscriminantBound := Bounds20.cm_height_bound_proof

theorem self_isogeny_bound_holds : hTwoLeShift := self_isogeny_statement_of_cm cm_field_extension_statement_holds cm_height_statement_holds

end ModularUnlikelyIntersections.G
