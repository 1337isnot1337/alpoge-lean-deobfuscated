/- Reading edition
Parametrizes symmetric period matrices by symmetric-pair coordinates and shows the scaled
theta null map is analytic with image the cone. Also proves derivative-vanishing
propagation from 4-torsion to all dyadic characteristics.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.T.ThetaNullConeDefinitions

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem symMatrix_isSymm2 (u : SymParamSpace g) : (toMatrix3 u).IsSymm := IsSymm.ext fun i j => by simp [toMatrix3, Sym2.eq_swap]

theorem siegel_iff_imag_pos_def {u : SymParamSpace g} : CellAssignment (toMatrix3 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (toMatrix3 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨symMatrix_isSymm2 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [toMatrix3, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem differentiable_symMatrix_entry2 (i j : Fin g) : Differentiable ℂ fun u : SymParamSpace g => toMatrix3 u i j := by
  simp only [toMatrix3, of_apply]; fun_prop

theorem exists_coords_of_symm (h : Ω.IsSymm) (c : ℂ) : ∃ u : SymParamSpace g, u.1 = c ∧ toMatrix3 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [toMatrix3]⟩

theorem siegel_coords_open_connected : IsOpen {u : SymParamSpace g | CellAssignment (toMatrix3 u)} ∧ IsPreconnected {u : SymParamSpace g | CellAssignment (toMatrix3 u)} ∧
    {u : SymParamSpace g | CellAssignment (toMatrix3 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v hv a b a0 hbNonneg hab => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := exists_posDef_l1_lower_bound hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((toMatrix3 x).map Complex.im - (toMatrix3 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (differentiable_symMatrix_entry2 i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v hv
    refine siegel_iff_imag_pos_def.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((toMatrix3 v).map Complex.im - (toMatrix3 u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine abs_dotProduct_le _ _ fun i => ?_
      change |((toMatrix3 v).map Complex.im - (toMatrix3 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact abs_dotProduct_le _ _ fun j => hv i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (toMatrix3 v).map Complex.im *ᵥ x - x ⬝ᵥ (toMatrix3 u).map Complex.im *ᵥ x)]
  · refine siegel_iff_imag_pos_def.2 fun x hx => ?_
    have e : (toMatrix3 (a • u + b • v)).map Complex.im = a • (toMatrix3 u).map Complex.im + b • (toMatrix3 v).map Complex.im := by
      ext i j; simp [toMatrix3]
    have h1 := siegel_iff_imag_pos_def.1 hu x hx
    have h2 := siegel_iff_imag_pos_def.1 hv x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := exists_coords_of_symm (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, symMatrix_isSymm2 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem image_eq_thetaNullCone : scaledThetaVector r '' {u : SymParamSpace g | CellAssignment (toMatrix3 u)} = thetaNullCone g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := exists_coords_of_symm h.1 (Complex.log c)
    exact ⟨u, h, by rw [scaledThetaVector, h1, Complex.exp_log c0]⟩

theorem analyticOnNhd_thetaNullMap : AnalyticOnNhd ℂ (scaledThetaVector r) {u : SymParamSpace g | CellAssignment (toMatrix3 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : SymParamSpace g => remaining_condition (toMatrix3 u) (withTensor (hpq2 b)) i := by
    intro i
    simp only [remaining_condition, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (differentiable_symMatrix_entry2 i j).mul_const _).add_const _
  simp only [scaledThetaVector, thetaNullVector, thetaChar, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (analyticOnNhd_of_differentiableOn2 siegel_coords_open_connected.1 (by fun_prop))
    (AnalyticOnNhd.mul (analyticOnNhd_of_differentiableOn2 siegel_coords_open_connected.1 ?_) (analyticOnNhd_riemannTheta siegel_coords_open_connected.1
      (fun i j => (differentiable_symMatrix_entry2 i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine differentiable_ex.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem m_smul_torsion_mem2 {m : ℕ} (b : LayeredIndex (Fin g) m) : m • hpq2 b ∈ intLattice (Fin g) := by
  refine mem_int_lattice_iff2.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [hpq2, ofIntPair]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [hpq2, ofIntPair]; field_simp

theorem hasDerivAt_theta_product_zero {θ : ℂ → RatCharSpace (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, RiemannThetaRelations (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ intLattice _ → HasDerivAt (θ · a) 0 0) {x e : RatCharSpace (Fin g)} (hx : 2 ^ (j + 3) • x ∈ intLattice _)
    (he : 2 • e ∈ intLattice _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → RatCharSpace (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : LayeredIndex (Fin g) 2), 2 ^ (j + 2) • (a i + hpq2 b) ∈ intLattice _ := fun i b => by
    have hPowMem : 2 ^ (j + 2) • hpq2 b ∈ intLattice _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (m_smul_torsion_mem2 b) _
    have hHalfMem : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ intLattice _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ hPowMem
    fin_cases i
    · convert add_mem hx (nsmul_mem hHalfMem 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact hHalfMem
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : LayeredIndex (Fin g) 2, ex (hyPolar (hpq2 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + hpq2 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : LayeredIndex (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (hyPolar (hpq2 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.exists_torsion_shift_prod_norm_le a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.thetaRel.even, Fintype.card_fin]
  field_simp

theorem deriv_eq_zero_of_dyadic {θ : ℂ → RatCharSpace (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, RiemannThetaRelations (fun t : ℚ => ex t) (θ s))
    (p : NonvanishingOnTorsionCosets 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ intLattice _ → deriv (θ · a) 0 = 0) : ∀ a, hYBound8 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ intLattice _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ intLattice _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := hasDerivAt_theta_product_zero t ih hy (e := 0) (by simp)
      have d2 := hasDerivAt_theta_product_zero t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have hDerivShift : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have hDerivUnique := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have hDerivZero : deriv (θ · x) 0 = 0 := by simpa [hDerivShift, ne] using hDerivUnique
      exact (a x).hasDerivAt.congr_deriv hDerivZero
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end diagonalEqualizer.K.IsFormulaDefinable

end
