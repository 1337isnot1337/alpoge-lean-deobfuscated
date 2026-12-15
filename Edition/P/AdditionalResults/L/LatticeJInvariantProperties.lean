/- Reading edition
Shows the lattice discriminant g2³ − 27g3² never vanishes, the lattice j-invariant equals
j of the period ratio, equal j-invariants give homothetic lattices, and j-fibres are
SL2(ℤ)-orbits.
-/

import Mathlib
import P.AdditionalResults.W.WeierstrassInvariantsDetermineLattice
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J.WeierstrassLattices

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

theorem zeta_four_cube_eq_zeta_six_sq : (60 * (2 * riemannZeta 4)) ^ 3 = 27 * (140 * (2 * riemannZeta 6)) ^ 2 ∧
    140 * (2 * riemannZeta 6) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [riemannZeta_four, CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.riemannZeta_six]
    ring
  · rw [CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.riemannZeta_six]
    have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num)
      (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ) (by norm_num)))

theorem unitLattice_disc_ne_zero_and_j (τ : ℍ) (h : 0 < ((τ : ℂ) / 1).im) :
    (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ h).g₂ ^ 3 - 27 * (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ h).g₃ ^ 2 ≠ 0 ∧
      ModularUnlikelyIntersections.P.periodJInvariant (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ h) = ModularUnlikelyIntersections.jScaled τ := by
  obtain ⟨hα, hβ⟩ := zeta_four_cube_eq_zeta_six_sq
  set α : ℂ := 60 * (2 * riemannZeta 4) with hAlphaEq2
  set β : ℂ := 140 * (2 * riemannZeta 6) with hBetaDef
  have hG := CyclicIsogenyBounds.PeriodMethod.lattice_sum_modular_identities (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ h) τ rfl rfl
  have hA : (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ h).g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, hAlphaEq2]
    ring
  have hB : (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ h).g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, hBetaDef]
    ring
  have hEisensteinRel : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  have hd : (α * E₄ τ) ^ 3 - 27 * (β * E₆ τ) ^ 2 = 27 * 1728 * β ^ 2 * discriminant τ := by
    linear_combination E₄ τ ^ 3 * hα - 27 * β ^ 2 * hEisensteinRel
  have hDiscProdNeZero : 27 * 1728 * β ^ 2 * discriminant τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hβ)) hΔ
  refine ⟨by rw [hA, hB, hd]; exact hDiscProdNeZero, ?_⟩
  rw [ModularUnlikelyIntersections.P.periodJInvariant, hA, hB, hd, ModularUnlikelyIntersections.jScaled, div_eq_div_iff hDiscProdNeZero hΔ]
  linear_combination 1728 * E₄ τ ^ 3 * discriminant τ * hα

theorem discriminant_and_j_of_scaled_periods (L L' : PeriodPair) (s : ℂ) (hs : s ≠ 0) (h1 : L'.ω₁ = s * L.ω₁)
    (h2 : L'.ω₂ = s * L.ω₂) :
    L'.g₂ ^ 3 - 27 * L'.g₃ ^ 2 = s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) ∧
      ModularUnlikelyIntersections.P.periodJInvariant L' = ModularUnlikelyIntersections.P.periodJInvariant L := by
  obtain ⟨e2, e3⟩ := CyclicIsogenyBounds.PeriodMethod.period_invariant_scaling L L' s hs h1 h2
  have hu : s⁻¹ ^ 12 ≠ 0 := pow_ne_zero _ (inv_ne_zero hs)
  refine ⟨by rw [e2, e3]; ring, ?_⟩
  rw [ModularUnlikelyIntersections.P.periodJInvariant, ModularUnlikelyIntersections.P.periodJInvariant, e2, e3,
    show 1728 * (s⁻¹ ^ 4 * L.g₂) ^ 3 = s⁻¹ ^ 12 * (1728 * L.g₂ ^ 3) by ring,
    show (s⁻¹ ^ 4 * L.g₂) ^ 3 - 27 * (s⁻¹ ^ 6 * L.g₃) ^ 2 =
      s⁻¹ ^ 12 * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ hu]

theorem disc_ne_zero_and_j_eq_of_pos_ratio (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧ ModularUnlikelyIntersections.P.periodJInvariant L = ModularUnlikelyIntersections.jComplex (L.ω₂ / L.ω₁) := by
  have h1 := CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.first_period_ne_zero2 L
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, h⟩
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  obtain ⟨hd, hj⟩ := unitLattice_disc_ne_zero_and_j τ hτ
  obtain ⟨sd, sj⟩ := discriminant_and_j_of_scaled_periods (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ) L L.ω₁ h1
    (show L.ω₁ = L.ω₁ * 1 by ring) (show L.ω₂ = L.ω₁ * (L.ω₂ / L.ω₁) by field_simp)
  refine ⟨by rw [sd]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h1)) hd, ?_⟩
  rw [sj, hj]
  exact (ModularUnlikelyIntersections.jComplex_coe τ).symm

theorem invariants_eq_of_lattice_eq (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  refine ⟨?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.eisenstein_congr L L' h]
  · rw [PeriodPair.g₃, PeriodPair.g₃, CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.eisenstein_congr L L' h]

theorem lattice_discriminant_ne_zero2 (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  obtain ⟨L', hL, hpos⟩ := CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.exists_positive_ratio_basis L
  obtain ⟨e2, e3⟩ := invariants_eq_of_lattice_eq L L' hL.symm
  rw [e2, e3]
  exact (disc_ne_zero_and_j_eq_of_pos_ratio L' hpos).1

theorem latticeJ_eq_curve_j_of_cubic (L : PeriodPair) (l : ℂ) (h : CyclicIsogenyBounds.PeriodMethod.ad_cube_zero_real_cast L (CyclicIsogenyBounds.legendreA2Coeff l) = CyclicIsogenyBounds.f l) :
    ModularUnlikelyIntersections.P.periodJInvariant L = (CyclicIsogenyBounds.legendreCurveAt l).c₄ ^ 3 / (CyclicIsogenyBounds.legendreCurveAt l).Δ := by
  rw [← CyclicIsogenyBounds.PeriodMethod.U.shifted_curve_eq_legendre_curve L l h]
  have hc : (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L (CyclicIsogenyBounds.legendreA2Coeff l)).c₄ = 12 * L.g₂ := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve]
    ring
  have hD : (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L (CyclicIsogenyBounds.legendreA2Coeff l)).Δ = L.g₂ ^ 3 - 27 * L.g₃ ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve]
    ring
  rw [hc, hD, ModularUnlikelyIntersections.P.periodJInvariant]
  ring

theorem homothetic_of_latticeJ_eq (L L' : PeriodPair) (hj : ModularUnlikelyIntersections.P.periodJInvariant L = ModularUnlikelyIntersections.P.periodJInvariant L') :
    ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ) := by
  obtain ⟨L1, hLOneProp, hpos⟩ := CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.exists_positive_ratio_basis L
  obtain ⟨e2, e3⟩ := invariants_eq_of_lattice_eq L L1 hLOneProp.symm
  have hA := lattice_discriminant_ne_zero2 L1
  have ha := lattice_discriminant_ne_zero2 L'
  have hr : L1.g₂ ^ 3 * L'.g₃ ^ 2 = L'.g₂ ^ 3 * L1.g₃ ^ 2 := by
    have h0 := hj
    rw [ModularUnlikelyIntersections.P.periodJInvariant, ModularUnlikelyIntersections.P.periodJInvariant, e2, e3, div_eq_div_iff hA ha] at h0
    linear_combination (-1 / 46656 : ℂ) * h0
  obtain ⟨s, hs, hsProp, hsSpec⟩ := CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.exists_scale_of_invariant_ratio_eq _ _ _ _
    (fun h => hA (sub_eq_zero.mpr h)) (fun h => ha (sub_eq_zero.mpr h)) hr
  have hp : 0 < ((s * L1.ω₂) / (s * L1.ω₁)).im := by
    rw [mul_div_mul_left _ _ hs]
    exact hpos
  obtain ⟨f2, hfSpec⟩ := CyclicIsogenyBounds.PeriodMethod.period_invariant_scaling L1 (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio _ _ hp) s hs rfl rfl
  have hLatticeEqPrime : (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio _ _ hp).lattice = L'.lattice :=
    ModularUnlikelyIntersections.J.invariants_determine_lattice _ L' (by rw [f2, hsProp]) (by rw [hfSpec, hsSpec])
  refine ⟨s, hs, ?_⟩
  rw [← hLatticeEqPrime, ← hLOneProp]
  have hLatticeEq : (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio _ _ hp).lattice =
      L1.lattice.map (LinearMap.mulLeft ℤ s) := by
    rw [PeriodPair.lattice, PeriodPair.lattice, Submodule.map_span, Set.image_pair]
    rfl
  rw [hLatticeEq, Submodule.map_coe]
  rfl

theorem int_comb_eq_zero (τ : ℍ) {a b : ℤ} (h : (a : ℂ) * (τ : ℂ) + b = 0) : a = 0 ∧ b = 0 := by
  have hImEq := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hImEq
  have ha : a = 0 := by
    rcases mul_eq_zero.mp hImEq with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  refine ⟨ha, ?_⟩
  rw [ha] at h
  simpa using h

theorem j_fiber_eq_orbit_proof : ModularUnlikelyIntersections.P.JFiberIsOrbit := by
  intro τ τ' hj
  have hτ : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  have hτ' : 0 < ((τ' : ℂ) / 1).im := by
    rw [div_one]
    exact τ'.im_pos
  obtain ⟨s, hs, hL⟩ := homothetic_of_latticeJ_eq (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ)
    (CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ' hτ') (by rw [(unitLattice_disc_ne_zero_and_j τ hτ).2, (unitLattice_disc_ne_zero_and_j τ' hτ').2, hj])
  have m1 : (1 : ℂ) ∈ (fun z => s * z) '' ((CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₁_mem_lattice _
  have hTauPrimeMemImage : (τ' : ℂ) ∈ (fun z => s * z) '' ((CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ hτ).lattice : Set ℂ) := by
    rw [← hL]
    exact PeriodPair.ω₂_mem_lattice _
  have hsMemLattice : s ∈ ((CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨1, PeriodPair.ω₁_mem_lattice _, mul_one s⟩
  have hsTauMemLattice : s * (τ : ℂ) ∈ ((CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.ofRatio 1 τ' hτ').lattice : Set ℂ) := by
    rw [hL]
    exact ⟨τ, PeriodPair.ω₂_mem_lattice _, rfl⟩
  obtain ⟨x1, hx1, e1⟩ := m1
  obtain ⟨xTwo, hx2, e2⟩ := hTauPrimeMemImage
  obtain ⟨p, q, hpq⟩ := PeriodPair.mem_lattice.mp hx1
  obtain ⟨r, t, hrt⟩ := PeriodPair.mem_lattice.mp hx2
  obtain ⟨mOne, n1, h3⟩ := PeriodPair.mem_lattice.mp hsMemLattice
  obtain ⟨mTwo, nTwo, h4⟩ := PeriodPair.mem_lattice.mp hsTauMemLattice
  change (p : ℂ) * 1 + q * τ = x1 at hpq
  change (r : ℂ) * 1 + t * τ = xTwo at hrt
  change (mOne : ℂ) * 1 + n1 * τ' = s at h3
  change (mTwo : ℂ) * 1 + nTwo * τ' = s * τ at h4
  have hsMulEqOne : s * ((p : ℂ) + q * τ) = 1 := by rw [← e1, ← hpq, mul_one]
  have E2 : s * ((r : ℂ) + t * τ) = τ' := by rw [← e2, ← hrt, mul_one]
  have hLinCombRT := int_comb_eq_zero τ' (a := r * n1 + t * nTwo - 1) (b := r * mOne + t * mTwo) (by
    push_cast
    linear_combination (r : ℂ) * h3 + (t : ℂ) * h4 + E2)
  have hLinCombPQ := int_comb_eq_zero τ' (a := p * n1 + q * nTwo) (b := p * mOne + q * mTwo - 1) (by
    push_cast
    linear_combination (p : ℂ) * h3 + (q : ℂ) * h4 + hsMulEqOne)
  have hDetMulEqOne : (t * p - r * q) * (nTwo * mOne - mTwo * n1) = 1 := by
    have ha : r * n1 + t * nTwo = 1 := by linarith [hLinCombRT.1]
    have hb : r * mOne + t * mTwo = 0 := hLinCombRT.2
    have hc : p * n1 + q * nTwo = 0 := hLinCombPQ.1
    have hd : p * mOne + q * mTwo = 1 := by linarith [hLinCombPQ.2]
    linear_combination (p * mOne + q * mTwo) * ha + hd - (r * mOne + t * mTwo) * hc
  have hDetEqOneOrNegOne : t * p - r * q = 1 ∨ t * p - r * q = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one hDetMulEqOne
  have key : (τ' : ℂ) * ((p : ℂ) + q * τ) = r + t * τ := by
    linear_combination ((r : ℂ) + t * τ) * hsMulEqOne - ((p : ℂ) + q * τ) * E2
  have hReEq2 := congrArg Complex.re key
  have hKeyImEq := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im] at hReEq2 hKeyImEq
  have hsq : τ'.im * (((p : ℝ) + q * τ.re) ^ 2 + (q * τ.im) ^ 2) = ((t : ℝ) * p - r * q) * τ.im := by
    linear_combination ((p : ℝ) + q * τ.re) * hKeyImEq - (q : ℝ) * τ.im * hReEq2
  have hDetEqOne : t * p - r * q = 1 := by
    rcases hDetEqOneOrNegOne with h | h
    · exact h
    · exfalso
      have hr : ((t : ℝ) * p - r * q) = -1 := by exact_mod_cast h
      rw [hr] at hsq
      have := τ.im_pos
      have := τ'.im_pos
      nlinarith [sq_nonneg ((p : ℝ) + q * τ.re), sq_nonneg ((q : ℝ) * τ.im)]
  have hw : (p : ℂ) + q * τ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsMulEqOne
    exact zero_ne_one hsMulEqOne
  let γ : SL(2, ℤ) := ⟨!![t, r; q, p], by rw [Matrix.det_fin_two_of]; exact hDetEqOne⟩
  refine ⟨γ, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [eq_div_iff (by rw [add_comm]; exact hw)]
  linear_combination key

theorem latticeJ_properties_proof : ModularUnlikelyIntersections.P.LatticeJProperties :=
  ⟨fun L h => (disc_ne_zero_and_j_eq_of_pos_ratio L h).2, latticeJ_eq_curve_j_of_cubic, homothetic_of_latticeJ_eq⟩

end

end ModularUnlikelyIntersections.J.WeierstrassLattices

namespace ModularUnlikelyIntersections.J

theorem latticeJ_properties_holds : ModularUnlikelyIntersections.P.LatticeJProperties := WeierstrassLattices.latticeJ_properties_proof

theorem j_fiber_eq_orbit_holds : ModularUnlikelyIntersections.P.JFiberIsOrbit := WeierstrassLattices.j_fiber_eq_orbit_proof

theorem lattice_uniformization_holds : ModularUnlikelyIntersections.P.LatticeAndJFiberProperties := ⟨invariants_determine_lattice, latticeJ_properties_holds, j_fiber_eq_orbit_holds⟩

end ModularUnlikelyIntersections.J
