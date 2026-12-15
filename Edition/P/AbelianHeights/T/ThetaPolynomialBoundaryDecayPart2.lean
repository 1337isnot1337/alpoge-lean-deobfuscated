/- Reading edition
Defines evaluation maps, boundary restrictions, and phase-permutation endomorphisms on
rational theta-constant polynomials, then uses polynomial Lipschitz bounds to prove
exponential decay in the imaginary diagonal entry for weighted-homogeneous cusp-vanishing
polynomials on reduced Siegel matrices.
-/

module
public import P.AbelianHeights.T.ThetaConstantDegenerationBounds
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomialsPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g : ℕ}

abbrev HomogenizedThetaPolynomial (g M : ℕ) : Type := MvPolynomial (Option (ThetaCharacteristic g M)) ℚ

def thetaPolyWeight (g M : ℕ) : Option (ThetaCharacteristic g M) → ℕ := fun o => o.elim 0 fun _ => 1

def evalChartAlgebra (g M : ℕ) : HomogenizedThetaPolynomial g M →ₐ[ℚ] SiegelChartAlgebra g :=
  aeval fun o => o.elim (algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M)) (thetaGenerator M)

def evalComplex {M : ℕ} (v : ThetaCharacteristic g M → ℂ) : HomogenizedThetaPolynomial g M →ₐ[ℚ] ℂ :=
  aeval fun o => o.elim (thetaRootOfUnity M) v

def boundaryEval {g' : ℕ} (M : ℕ) (j : Fin (g' + 1)) : HomogenizedThetaPolynomial (g' + 1) M →ₐ[ℚ] SiegelChartAlgebra g' :=
  aeval fun o => o.elim (algebraMap ℂ (SiegelChartAlgebra g') (thetaRootOfUnity M))
    fun a => if (a.1 j : ℕ) = 0 then thetaGenerator M (a.erase j) else 0

abbrev PhasePermAction (g M : ℕ) : Type := Equiv.Perm (ThetaCharacteristic g M) × (ThetaCharacteristic g M → Fin (8 * M ^ 2))

def phasePermEndo {M : ℕ} (s : PhasePermAction g M) : HomogenizedThetaPolynomial g M →ₐ[ℚ] HomogenizedThetaPolynomial g M :=
  aeval fun o => o.elim (X none) fun a => X none ^ (s.2 a : ℕ) * X (some (s.1 a))

theorem eval_chart_algebra_mem (M : ℕ) (r : HomogenizedThetaPolynomial g M) : evalChartAlgebra g M r ∈ thetaJacobianAlgebra g M := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (thetaJacobianAlgebra g M).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p o hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rcases o with _ | a
    · simpa [evalChartAlgebra] using twist_root_mem_jacobian_algebra (g := g) M
    · simpa [evalChartAlgebra] using theta_constant_mem_jacobian_algebra M a

private theorem mv_poly_bound_and_lipschitz {σ : Type} [Fintype σ] (B : ℝ) (ζ : ℂ)
    (p : MvPolynomial (Option σ) ℚ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ v w : σ → ℂ, (∀ a, ‖v a‖ ≤ B) → (∀ a, ‖w a‖ ≤ B) →
      ‖aeval (fun o => o.elim ζ v) p‖ ≤ K ∧
        ‖aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p‖ ≤ L * ∑ a, ‖v a - w a‖ := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    refine ⟨‖(algebraMap ℚ ℂ q)‖, 0, norm_nonneg _, le_rfl, fun v w _ _ => ⟨?_, ?_⟩⟩
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self, norm_zero, zero_mul]
  | add p q hp hq =>
    obtain ⟨K₁, L₁, hK₁, hL₁, h₁⟩ := hp
    obtain ⟨K₂, L₂, hK₂, hL₂, h₂⟩ := hq
    refine ⟨K₁ + K₂, L₁ + L₂, add_nonneg hK₁ hK₂, add_nonneg hL₁ hL₂, fun v w hWitness hw => ⟨?_, ?_⟩⟩
    · rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w hWitness hw).1 (h₂ v w hWitness hw).1)
    · rw [map_add, map_add, add_sub_add_comm, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h₁ v w hWitness hw).2 (h₂ v w hWitness hw).2)
  | mul_X p o hp =>
    obtain ⟨K, L, hK, hL, h⟩ := hp
    set R := max ‖ζ‖ B
    have hR : 0 ≤ R := (norm_nonneg ζ).trans (le_max_left _ _)
    refine ⟨K * R, K + L * R, mul_nonneg hK hR, add_nonneg hK (mul_nonneg hL hR), fun v w hWitness hw => ?_⟩
    have hx : ∀ u : σ → ℂ, (∀ a, ‖u a‖ ≤ B) → ‖(o.elim ζ u : ℂ)‖ ≤ R := by
      intro u hu
      rcases o with _ | a
      · exact le_max_left _ _
      · exact (hu a).trans (le_max_right _ _)
    have hS : 0 ≤ ∑ a, ‖v a - w a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hd : ‖(o.elim ζ v : ℂ) - o.elim ζ w‖ ≤ ∑ a, ‖v a - w a‖ := by
      rcases o with _ | a
      · simpa using hS
      · exact Finset.single_le_sum (f := fun a => ‖v a - w a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    obtain ⟨hFirstVW, hSecondVW⟩ := h v w hWitness hw
    have hFirstWW := (h w w hw hw).1
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      exact mul_le_mul hFirstVW (hx v hWitness) (norm_nonneg _) hK
    · have e : aeval (fun o => o.elim ζ v) p * o.elim ζ v - aeval (fun o => o.elim ζ w) p * o.elim ζ w =
          aeval (fun o => o.elim ζ v) p * (o.elim ζ v - o.elim ζ w) +
            (aeval (fun o => o.elim ζ v) p - aeval (fun o => o.elim ζ w) p) * o.elim ζ w := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ K * ∑ a, ‖v a - w a‖ + L * (∑ a, ‖v a - w a‖) * R :=
            add_le_add (mul_le_mul hFirstVW hd (norm_nonneg _) hK)
              (mul_le_mul hSecondVW (hx w hw) (norm_nonneg _) (mul_nonneg hL hS))
        _ = (K + L * R) * ∑ a, ‖v a - w a‖ := by ring

private theorem eval_complex_boundary_eq_zero {g' M : ℕ} {c : ℝ} (j : Fin (g' + 1))
    (r : HomogenizedThetaPolynomial (g' + 1) M) (hr : boundaryEval M j r = 0) {τ : Matrix (Fin (g' + 1)) (Fin (g' + 1)) ℂ}
    (hτ : IsReducedSiegel c τ) : evalComplex (degenerateThetaConstant M j τ) r = 0 := by
  obtain ⟨x, hx, hκ⟩ := exists_siegelChart_point (hτ.minorMatrix j).1 1
  have hc : ((ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x).restrictScalars ℚ).comp (boundaryEval M j) =
      evalComplex (degenerateThetaConstant M j τ) := by
    unfold boundaryEval evalComplex
    rw [comp_aeval]
    congr 1
    funext o
    rcases o with _ | a
    · simp only [Option.elim, AlgHom.restrictScalars_apply, AlgHom.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [Option.elim, AlgHom.restrictScalars_apply, degenerateThetaConstant]
      split_ifs
      · show (thetaGenerator M (a.erase j)).1 x = _
        rw [scaledThetaConstant_apply, hκ, hx, one_mul]
      · exact map_zero _
  rw [← hc, AlgHom.comp_apply, hr, map_zero]

theorem theta_poly_boundary_decay (g' : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ M : ℕ, 0 < M → ∀ (j : Fin (g' + 1)) (r : HomogenizedThetaPolynomial (g' + 1) M) (d : ℕ),
      r.IsWeightedHomogeneous (thetaPolyWeight (g' + 1) M) d → boundaryEval M j r = 0 →
        ∃ C : ℝ, ∀ τ, IsReducedSiegel c τ →
          ‖evalComplex (thetaConstant M τ) r‖ ≤ C * Real.exp (-c' * (τ j j).im / M ^ 2) := by
  obtain ⟨c', hc', hcSpec⟩ := thetaConstant_degeneration_bound g' hc
  obtain ⟨B₁, hB₁⟩ := thetaConstant_norm_bounded (g' + 1) hc
  obtain ⟨B₀, hB₀⟩ := thetaConstant_norm_bounded g' hc
  refine ⟨c', hc', fun M hM j r d _ hr => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hcSpec M hM
  obtain ⟨K, L, -, hL, hKL⟩ := mv_poly_bound_and_lipschitz (max B₁ B₀) (thetaRootOfUnity M) r
  refine ⟨L * (Fintype.card (ThetaCharacteristic (g' + 1) M) * C₁), fun τ hτ => ?_⟩
  have hWitness : ∀ a, ‖thetaConstant M τ a‖ ≤ max B₁ B₀ := fun a =>
    ((norm_le_pi_norm _ a).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hw : ∀ a, ‖degenerateThetaConstant M j τ a‖ ≤ max B₁ B₀ := by
    intro a
    unfold degenerateThetaConstant
    split_ifs
    · exact ((norm_le_pi_norm _ _).trans (hB₀ M _ (hτ.minorMatrix j))).trans (le_max_right _ _)
    · rw [norm_zero]
      exact ((norm_nonneg _).trans (hB₁ M τ hτ)).trans (le_max_left _ _)
  have hTermBound := eval_complex_boundary_eq_zero j r hr hτ
  have hsum : ∑ a, ‖thetaConstant M τ a - degenerateThetaConstant M j τ a‖ ≤
      Fintype.card (ThetaCharacteristic (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2)) := by
    calc _ ≤ ∑ _a : ThetaCharacteristic (g' + 1) M, C₁ * Real.exp (-c' * (τ j j).im / M ^ 2) :=
          Finset.sum_le_sum fun a _ => hC₁ τ hτ j a
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := (hKL _ _ hWitness hw).2
  change ‖evalComplex (thetaConstant M τ) r - evalComplex (degenerateThetaConstant M j τ) r‖ ≤ _ at h
  rw [hTermBound, sub_zero] at h
  calc _ ≤ _ := h
    _ ≤ L * (Fintype.card (ThetaCharacteristic (g' + 1) M) * (C₁ * Real.exp (-c' * (τ j j).im / M ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum hL
    _ = _ := by ring

end ArithmeticCore.AbelianHeights2
