/- Reading edition
Shows that a modular function with bounded cyclotomic expansions for its conjugates
satisfies a bounded theta relation. The proof rescales the first variable of a polynomial
relation and controls its degree.
-/

module
public import P.AbelianHeights.S.SiegelRelationsForThetaModules
public import P.AbelianHeights.T.TransportOfTwistedThetaProducts
public import P.AbelianHeights.T.ThetaDeterminantExpansionBounds
public import P.AbelianHeights.B.BoundedRelationMonotonicity

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_symmetric_index (g : ℕ) : Fintype.card (SymmetricIndex g) = normalizedDimensionGain g := by
  rw [normalizedDimensionGain, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private def scaleFirstCoeffs {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) : MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial m (c ^ m none * P.coeff m)

private theorem coeff_scale_first {σ : Type} (c : ℤ) (P : MvPolynomial (Option σ) ℤ) (m : Option σ →₀ ℕ) :
    (scaleFirstCoeffs c P).coeff m = c ^ m none * P.coeff m := by
  classical
  rw [scaleFirstCoeffs, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, mul_zero]

private theorem aeval_scale_first {σ : Type} [Fintype σ] (c : ℤ) (P : MvPolynomial (Option σ) ℤ)
    (z : Option σ → ℂ) :
    aeval z (scaleFirstCoeffs c P) = aeval (fun o => Option.elim o ((c : ℂ) * z none) fun i => z (some i)) P := by
  conv_rhs => rw [P.as_sum]
  rw [scaleFirstCoeffs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow,
    mul_pow]
  ring

private theorem exponent_le_total_degree_of_mem_support7 {σ : Type} {P : MvPolynomial σ ℤ} {a : σ →₀ ℕ}
    (ha : a ∈ P.support) (s : σ) : a s ≤ P.totalDegree :=
  (Finsupp.le_degree s a).trans (le_totalDegree ha)

theorem theta_relation_of_bounded_expansion (hM : 0 < M) {k H E C δ : ℕ} (hVanishing14 : lowFourierVanishingImpliesZero g M C) (hC : 1 ≤ C)
    (hk : 1 ≤ k) (hH : 2 ^ g ≤ H) (hδ : 0 < δ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) (U : SiegelChartAlgebra g)
    (V : ActionSignature g M → SiegelChartAlgebra g) (hU : U ∈ thetaJacobianAlgebra g M)
    (hUEval : ∀ x : siegelChartOpen g, U.1 x = x.1 none ^ k * u (symmetricMatrixOfCoordinates x.1))
    (hV : ∀ Γ : ThetaChartTransformation g M, Γ.comap7 (V Γ.discreteData2) = (δ : ℂ) • U)
    (hVSpec7 : ∀ κ, hasBoundedCyclotomicExpansion M k H E (V κ)) : hasBoundedThetaRelation (radicalInstanceSize g M k H E C δ) M k u := by
  classical
  intro f
  let X : Option (Option (SymmetricIndex g)) → SiegelChartAlgebra g :=
    fun o => Option.elim o ((δ : ℂ) • U) fun i => thetaGenerator M (f i)
  let Y : ActionSignature g M → Option (Option (SymmetricIndex g)) → SiegelChartAlgebra g :=
    fun κ o => Option.elim o (V κ) fun i => twistedThetaConstant κ (f i)
  let w : Option (Option (SymmetricIndex g)) → ℕ := fun o => Option.elim o k fun _ => 1
  have hcard : Fintype.card (Option (Option (SymmetricIndex g))) = normalizedDimensionGain g + 2 := by
    rw [Fintype.card_option, Fintype.card_option, card_symmetric_index]
  have hX : ∀ o, X o ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale (w o) (X o) := by
    rintro (_ | i)
    · refine ⟨?_, isHomogeneousInScale.smul ⟨u, hUEval⟩ _⟩
      change (δ : ℂ) • U ∈ thetaJacobianAlgebra g M
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem hU δ
    · exact ⟨theta_constant_mem_jacobian_algebra M (f i), scaled_theta_constant_homogeneous M (f i)⟩
  have hY : ∀ (Γ : ThetaChartTransformation g M) o, Γ.comap7 (Y Γ.discreteData2 o) = X o := by
    rintro Γ (_ | i)
    · exact hV Γ
    · exact transport_twistedThetaConstant hM Γ (f i)
  have hHeightAll : ∀ κ o, hasBoundedCyclotomicExpansion M (w o) H E (Y κ o) := by
    rintro κ (_ | i)
    · exact hVSpec7 κ
    · exact ((bounded_expansion_theta_constant hM (κ.1 (f i))).mono hH (Nat.zero_le E)).root_pow_smul hM _
  have hw : ∀ o, 1 ≤ w o ∧ w o ≤ k := by
    rintro (_ | _)
    · exact ⟨hk, le_rfl⟩
    · exact ⟨le_rfl, hk⟩
  obtain ⟨P, hP0, hPdeg, hPEval, hPRest⟩ := exists_bounded_relation_of_determination hM X Y w (some none) hcard.ge rfl hw
    (Nat.one_le_two_pow.trans hH) hC hX hY hHeightAll hVanishing14
  rw [hcard] at hPdeg hPEval
  have hDeltaNeZero : (δ : ℤ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hsub : (scaleFirstCoeffs (δ : ℤ) P).support ⊆ P.support := fun m hm => by
    rw [mem_support_iff, coeff_scale_first] at hm
    exact mem_support_iff.mpr (right_ne_zero_of_mul hm)
  refine ⟨scaleFirstCoeffs (δ : ℤ) P, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hP0
    intro h
    have h' := congrArg (fun q => q.coeff m) h
    rw [coeff_scale_first] at h'
    have h'' : (δ : ℤ) ^ m none * P.coeff m = 0 := h'
    exact hm ((mul_eq_zero.mp h'').resolve_left (pow_ne_zero _ hDeltaNeZero))
  · refine ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)).trans
      (hPdeg.trans (Nat.le_add_right _ _))
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)
  · refine le_trans ?_ Nat.lt_two_pow_self.le
    calc ∑ a ∈ (scaleFirstCoeffs (δ : ℤ) P).support, ((scaleFirstCoeffs (δ : ℤ) P).coeff a).natAbs
        ≤ ∑ a ∈ P.support, ((scaleFirstCoeffs (δ : ℤ) P).coeff a).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ a ∈ P.support, δ ^ a none * (P.coeff a).natAbs := by
          simp only [coeff_scale_first, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      _ ≤ ∑ a ∈ P.support, δ ^ relationDegreeBound3 g M (normalizedDimensionGain g + 2) k C * (P.coeff a).natAbs :=
          Finset.sum_le_sum fun a ha => Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right hδ ((exponent_le_total_degree_of_mem_support7 ha none).trans hPdeg))
      _ = δ ^ relationDegreeBound3 g M (normalizedDimensionGain g + 2) k C * ∑ a ∈ P.support, (P.coeff a).natAbs :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ δ ^ relationDegreeBound3 g M (normalizedDimensionGain g + 2) k C * relationSizeBound2 g M (normalizedDimensionGain g + 2) k H E C :=
          Nat.mul_le_mul_left _ hPEval
      _ ≤ radicalInstanceSize g M k H E C δ := by
          rw [radicalInstanceSize, mul_comm]
          exact Nat.le_add_left _ _
  · rintro ⟨μ, τ⟩ hτ
    obtain ⟨x, hxMem, hxSpec⟩ := exists_siegelChart_point hτ μ
    have hAevalZero : aeval (fun o => (X o).1 x) P = 0 := by
      have h := comp_aeval_apply (f := X) ((ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x).restrictScalars ℤ) P
      rw [hPRest, map_zero] at h
      exact h.symm
    rw [aeval_scale_first]
    refine (congrArg (fun z => aeval z P) (funext fun o => ?_)).trans hAevalZero
    rcases o with _ | i
    · change ((δ : ℤ) : ℂ) * (μ ^ k * u τ) = ArithmeticCore.HeightUnderFieldExtension.holomorphicAlgebra.value2 x ((δ : ℂ) • U)
      rw [map_smul, smul_eq_mul]
      change _ = _ * U.1 x
      rw [hUEval, hxMem, hxSpec, Int.cast_natCast]
    · change μ * thetaConstant M τ (f i) = (thetaGenerator M (f i)).1 x
      rw [scaledThetaConstant_apply, hxMem, hxSpec]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
