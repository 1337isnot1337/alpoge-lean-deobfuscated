/- Reading edition
Combines height bounds in dimensions g and 8g into a discriminant-weighted bound and
proves computability from the input functions.
-/

import P.AdditionalResults.A.AbelianVarietyBridgeTransfer
import P.Periods.C.ComputableLevelsFromTangentHeights

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds NumberField Module AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem ThetaHeightBound2.to_uniform_height_bound (h : ThetaHeightBound2 (8 * g) M C) (hM : M ≠ 0) (hNormOne10 : 8 ∣ M)
    (hB : ∀ n ≤ degreeDiscriminantBound (g + M + d), C n ≤ B) :
    EnlargedPeriodHeightBound g M d (degreeDiscriminantBound (g + M + d)) (degreeDiscriminantBound (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, ρ, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hFactor1, hFactor2, hFactor3⟩ := exists_triangular_factorization (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := uniformization_of_period_retraction k z.sg z₂ z₃ hFactor2 hFactor1 hFactor3 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (n := AbelianVarietyGalois.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) hNormOne10 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) additional_joint_input_proof⟩

theorem ThetaHeightBound2.to_scaled_height_bound (h : ThetaHeightBound2 g M C) (hM : M ≠ 0) (hNormOne10 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ degreeDiscriminantBound (g + M + d + m), C n ≤ B) :
    FixedPeriodHeightBound g M d m (degreeDiscriminantBound (g + M + d + m)) (degreeDiscriminantBound (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x hxSpec hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hxSpec hN hm ker exp
  obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (n := AbelianVarietyGalois.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) hNormOne10 good (b.toLevelStructure hm q) (by omega) hm (by omega) fun _ => b.hasCompatibleGaloisLift hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) additional_joint_input_proof⟩

def discriminantWeightedHeightSum (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  degreeDiscriminantBound n + degreeDiscriminantBound n * ((List.range (degreeDiscriminantBound n + 1)).map (specializedHeightSumBound e C g)).sum

def pairedDimensionHeightBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  discriminantWeightedHeightSum e C (8 * x.1) (x.1 + scaledDegreeFactorial e (8 * x.1) + x.2.1) +
    discriminantWeightedHeightSum e C x.1 (x.1 + scaledDegreeFactorial e x.1 + x.2.1 + x.2.2)

theorem paired_bound_of_tangent_height_bound {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : HeightFunctions.EliminationBound e C) :
    PeriodLatticeMain.IsWeightedPerturbation (pairedDimensionHeightBound e C) :=
  have h := level_bounds_of_weighted_tangent2 h
  PeriodLatticeMain.isWeightedPerturbation_sum
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.to_uniform_height_bound (h _).1 (h _).2.1 fun _ => le_sum_map_range _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.to_scaled_height_bound (h g).1 (h g).2.1 hk fun _ => le_sum_map_range _⟩

attribute [local irreducible] Computable degreeDiscriminantBound specializedHeightSumBound scaledDegreeFactorial in
theorem computable_bound_function {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (pairedDimensionHeightBound e C) := by
  have hM := computable_scaled_degree_factorial he
  have hP : Computable fun x : ℕ × ℕ => degreeDiscriminantBound x.2 := degree_discriminant_bound_computable.comp .snd
  have hB : Computable₂ (discriminantWeightedHeightSum e C) := Computable2.tailComplementSum.add hP (Computable2.tailComplementSum.mul hP (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map
    (Computable2.tailComplementSum.computable_list_range4 (Computable.succ.comp hP)) (h := fun x n => specializedHeightSumBound e C x.1 n)
      ((computable_specialized_height_sum he hC).comp (Computable.fst.comp .fst) .snd))))
  exact Computable2.tailComplementSum.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end PeriodLatticeRealization
