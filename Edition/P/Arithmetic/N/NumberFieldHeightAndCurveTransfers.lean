/- Reading edition
Transfers effective bounds and height invariance to number fields, bounds primitive
generator heights using discriminants, and converts a monotone curve bound by an explicit
factor.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction
import P.Arithmetic.S.SmallIntegralPrimitiveGenerator
import P.Consequences.H.HeightInvarianceAndRootBound
import P.Consequences.C.CurveCountingAssemblySpecifications
import P.Consequences.U.UniformPolynomialRadicalPredicates

namespace ArithmeticCore.DiophantineExamples.Field
open NumberField Module IntermediateField

theorem of_effective_form {e C} (h : V.Vojta.TupleHeightConductorBound e C) : TupleHeightConductorBound e C := h
theorem linear_discriminant_bound_of_corollary {A} (h : ArithmeticResults.LinearDiscriminantPolynomialBound A) : LinearDiscriminantPolynomialBound A := h

theorem height_invariant_under_embedding : HeightInvariantUnderEmbedding2 := fun _ _ _ _ _ _ i x => letI := i.toAlgebra; ArithmeticResults.height_algebraMap_eq x

theorem exists_generator_height_le_discr (F : Type) [Field F] [NumberField F] : ∃ θ : F, ℚ⟮θ⟯ = ⊤ ∧
    ht θ ≤ 2 * (finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨θ, h, b⟩ := exists_integral_generator_house_le2 F
  refine ⟨θ, h, le_trans ?_ (log_house_le_of_sqrt_bound2 _ _ _ (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)) b)⟩
  have fin (w : FinitePlace F) : Real.posLog (w (θ : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _), ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F w.maximalIdeal θ
  have sum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq, div_le_iff₀' (by exact_mod_cast finrank_pos), ← sum, Finset.sum_mul]
  simp only [fin, finsum_zero, add_zero]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Real.posLog_eq_log_max_one (apply_nonneg w _)]
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  rw [← w.norm_embedding_eq]
  exact norm_le_pi_norm (canonicalEmbedding F θ) w.embedding

theorem field_bound_of_monotone_curve_bound {G : ℕ → ℕ} (hG : Monotone G) (h : ArithmeticResults.Curves2.DiscriminantAndHeightCountBound G) :
    BoundedCommonExtension fun m => G m * (2 * m + 3) := by
  intro m F E _ _ _ _ hm
  have emb : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ m → ∃ (i : F →ₐ[ℚ] AlgebraicClosure ℚ) (θ : F),
      i.fieldRange = ℚ⟮i θ⟯ ∧ finrank ℚ ℚ⟮i θ⟯ = finrank ℚ F ∧ 0 ≤ Real.log |(discr F : ℝ)| ∧
      ht θ ≤ 2 * (m + 1) * (1 + Real.log |(discr F : ℝ)|) := fun F _ _ le => by
    obtain ⟨θ, t, b⟩ := exists_generator_height_le_discr F
    have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have e : (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).fieldRange = ℚ⟮IsAlgClosed.lift (R := ℚ) θ⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← t, adjoin_map, Set.image_singleton]
    exact ⟨_, θ, e, e ▸ (AlgEquiv.ofInjectiveField _).toLinearEquiv.finrank_eq.symm, l, b.trans (by gcongr)⟩
  obtain ⟨i, a, chartData4, detInvWeight, li, bi⟩ := emb F ((Nat.le_mul_of_pos_right _ finrank_pos).trans hm)
  obtain ⟨j, b, basisVec2, disjoint_center, hLabel, hBij⟩ := emb E ((Nat.le_mul_of_pos_left _ finrank_pos).trans hm)
  let M := ℚ⟮i a, j b⟯
  have : FiniteDimensional ℚ M := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := {}
  have sup : M = ℚ⟮i a⟯ ⊔ ℚ⟮j b⟯ := by rw [← adjoin_union]; rfl
  let i' : F →+* M := i.toRingHom.codRestrict M fun x => (sup ▸ le_sup_left : ℚ⟮i a⟯ ≤ M) (chartData4 ▸ ⟨x, rfl⟩)
  let j' : E →+* M := j.toRingHom.codRestrict M fun x => (sup ▸ le_sup_right : ℚ⟮j b⟯ ≤ M) (basisVec2 ▸ ⟨x, rfl⟩)
  have deg : finrank ℚ M ≤ m := by rw [sup]; exact (finrank_sup_le _ _).trans (by rwa [detInvWeight, disjoint_center])
  have gen : adjoin ℚ ({i' a, j' b} : Set M) = ⊤ :=
    lift_injective M (by rw [lift_adjoin, lift_top, Set.image_pair]; rfl)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨M, _, ‹_›, i', j', deg, ((h M).1 _ (2 * (m + 1) * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|))
    gen (by positivity) ?_).trans ?_⟩
  · rintro x (rfl | rfl)
    · exact (height_invariant_under_embedding _ _ i' a).trans_le (bi.trans (by nlinarith))
    · exact (height_invariant_under_embedding _ _ j' b).trans_le (hBij.trans (by nlinarith))
  · push_cast
    rw [mul_assoc (G m : ℝ)]
    exact mul_le_mul (by exact_mod_cast hG deg) (by nlinarith) (by positivity) (Nat.cast_nonneg _)

end ArithmeticCore.DiophantineExamples.Field
