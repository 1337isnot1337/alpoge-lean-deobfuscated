/- Reading edition
Uses the nonsingular dependent Jacobian to show that independent coordinates form a
transcendence basis and constructs a tangent basis of derivations. Warning: the section
name `ProjectiveChartBounds` holds no projective chart and no bound.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

private theorem derivation_aeval {ι : Type} [Fintype ι] (D : Derivation ℚ K K) (x : ι → K)
    (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem deriv_eq_zero_of_zero_on_generators {ι : Type} {w : ι → K} (hw : gen w = ⊤)
    (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

section ProjectiveChartBounds
variable {σ ν : Type} [Finite σ] [Fintype ν] [DecidableEq ν]
  {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K}

private theorem derivation_eq_zero_of_jacobian_ne_zero (hgen : gen x = ⊤) (hRhoVanishes : ∀ i, aeval x (ρ i) = 0)
    (hDetNeZero : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (D : Derivation ℚ K K) (hD : ∀ s, D (x (.inl s)) = 0) : D = 0 := by
  have hJacMul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).mulVec
      (fun j => D (x (.inr j))) = 0 := by
    have := Fintype.ofFinite σ
    ext i
    have h := congrArg D (hRhoVanishes i)
    rw [map_zero, derivation_aeval, Fintype.sum_sum_type] at h
    simpa [hD, Matrix.mulVec, dotProduct] using h
  refine deriv_eq_zero_of_zero_on_generators hgen D ?_
  rintro (s | j)
  · exact hD s
  · exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hDetNeZero hJacMul) j

private theorem exists_dual_derivations (hDualDerivs : DualDerivationsExist) {ι : Type} [Finite ι] [DecidableEq ι]
    {T : ι → K} (hT : IsTranscendenceBasis ℚ T) :
    ∃ D : ι → Derivation ℚ K K, ∀ i j, D i (T j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  have hT' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (T ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hT)
  obtain ⟨D, -, hD⟩ := hDualDerivs K ⊥ _ (T ∘ e.symm) hT'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem transcendence_basis_of_regular_coords (hDualDerivs : DualDerivationsExist) (hgen : gen x = ⊤)
    (hRhoVanishes : ∀ i, aeval x (ρ i) = 0)
    (hDetNeZero : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x ∘ .inl)) : IsTranscendenceBasis ℚ (x ∘ .inl) := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, hLowerSub, hUpperSub, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range (x ∘ .inl)) (Set.range x) (Set.range_comp_subset_range _ _) hind.to_subtype_range
  have : Finite u := (Set.finite_range x).subset hUpperSub
  obtain ⟨D, hD⟩ := exists_dual_derivations hDualDerivs hu
  have hRangeEq : u = Set.range (x ∘ .inl) := by
    refine Set.Subset.antisymm (fun a ha => ?_) hLowerSub
    by_contra hna
    have h0 := derivation_eq_zero_of_jacobian_ne_zero hgen hRhoVanishes hDetNeZero (D ⟨a, ha⟩) fun s => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨x (.inl s), hLowerSub ⟨s, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨s, (congrArg Subtype.val h).symm⟩ hna
  subst hRangeEq
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

end ProjectiveChartBounds

theorem tangent_basis_of_dual_derivations : TangentBasisOfDualDerivations := by
  intro hDualDerivs _ σ ν K _ _ _ _ _ _ ρ x hgen hRhoVanishes hDetNeZero hind
  obtain ⟨D, hD⟩ := exists_dual_derivations hDualDerivs (transcendence_basis_of_regular_coords hDualDerivs hgen hRhoVanishes hDetNeZero hind)
  let ev : Derivation ℚ K K →ₗ[K] σ → K :=
    { toFun := fun E t => E (x (.inl t)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hEvalDual (s : σ) : ev (D s) = fun t => if s = t then 1 else 0 := funext (hD s)
  have hli : LinearIndependent K D := by
    refine LinearIndependent.of_comp ev ?_
    convert (Pi.basisFun K σ).linearIndependent using 1
    ext s t
    simp [hEvalDual, Pi.single_apply, eq_comm]
  have hSpanTop : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro E _
    have hE : E = ∑ s, ev E s • D s := by
      rw [← sub_eq_zero]
      refine derivation_eq_zero_of_jacobian_ne_zero hgen hRhoVanishes hDetNeZero _ fun s => ?_
      have h : ev (E - ∑ s, ev E s • D s) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        simp only [map_smul, hEvalDual]
        exact pi_eq_sum_univ (ev E)
      exact congrFun h s
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  refine ⟨Module.Basis.mk hli hSpanTop, ?_⟩
  simp only [Module.Basis.mk_apply]
  refine ⟨hRhoVanishes, hDetNeZero, hD, fun s i => ?_⟩
  have h := congrArg (D s) (hRhoVanishes i)
  rw [map_zero, derivation_aeval] at h
  simpa [mul_comm] using h

end ArithmeticCore.V.Vojta.Field
