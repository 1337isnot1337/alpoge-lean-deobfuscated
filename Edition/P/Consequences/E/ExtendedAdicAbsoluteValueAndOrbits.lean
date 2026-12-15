/- Reading edition
Pulls the spectral norm back from an algebraic closure of the completion and constructs
finite automorphism orbits whose products have absolute values realized in the base field.
-/

module
public import P.Consequences.B.BadReductionGaloisLineStabilizer

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField Polynomial WithZeroMulInt

section Construction

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private theorem toNNReal_exp_eq_pow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    toNNReal he (WithZero.exp n) = e ^ n := by
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

private theorem adic_norm_eq_valuation_toNNReal (x : F) :
    ‖(x : w.adicCompletion F)‖ =
      (toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x) : ℝ) := by
  rw [FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

@[instance_reducible]
private noncomputable def adicNontriviallyNormedField :
    NontriviallyNormedField (w.adicCompletion F) :=
  { (inferInstance : NormedField (w.adicCompletion F)) with
    non_trivial := by
      obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
      refine ⟨((π⁻¹ : F) : w.adicCompletion F), ?_⟩
      rw [adic_norm_eq_valuation_toNNReal, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, toNNReal_exp_eq_pow,
        zpow_one]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal w }

attribute [local instance] adicNontriviallyNormedField

private theorem adic_completion_char_zero : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

attribute [local instance] adic_completion_char_zero

private theorem exists_base_element_same_norm (k : w.adicCompletion F) :
    ∃ c : F, ‖algebraMap F (w.adicCompletion F) c‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  have hWitness : Valued.v k ≠ 0 := by simpa using hk
  refine ⟨π ^ (-WithZero.log (Valued.v k)), ?_⟩
  rw [show algebraMap F (w.adicCompletion F) (π ^ (-WithZero.log (Valued.v k))) =
    ((π ^ (-WithZero.log (Valued.v k)) : F) : w.adicCompletion F) from rfl,
    adic_norm_eq_valuation_toNNReal, FinitePlace.norm_def w k, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log hWitness]

private abbrev AdicAlgebraicClosure := AlgebraicClosure (w.adicCompletion F)

private noncomputable def closureToAdicClosure :
    AlgebraicClosure F →ₐ[F] AdicAlgebraicClosure w :=
  IsAlgClosed.lift

private theorem closure_to_adic_closure_injective : Function.Injective (closureToAdicClosure w) :=
  (closureToAdicClosure w).toRingHom.injective

private theorem root_mem_closure_embedding_range {q : F[X]} (hq : q ≠ 0) {z : AdicAlgebraicClosure w}
    (hz : aeval z q = 0) : z ∈ Set.range (closureToAdicClosure w) := by
  have hs : (q.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have hRoot5 : ((q.map (algebraMap F (AlgebraicClosure F))).map
      (closureToAdicClosure w).toRingHom).IsRoot z := by
    rw [Polynomial.map_map]
    erw [AlgHom.comp_algebraMap]
    rw [IsRoot.def, eval_map_algebraMap, hz]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hq) hRoot5
  exact ⟨y, hy⟩

private theorem exists_restricted_automorphism (τ : AdicAlgebraicClosure w ≃ₐ[w.adicCompletion F]
    AdicAlgebraicClosure w) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ a, closureToAdicClosure w (σ a) = τ (closureToAdicClosure w a) := by
  let ι := closureToAdicClosure w
  let g : AlgebraicClosure F →ₐ[F] AdicAlgebraicClosure w :=
    ((τ.restrictScalars F : AdicAlgebraicClosure w ≃ₐ[F] _) : _ →ₐ[F] _).comp ι
  have hg : ∀ a, g a ∈ ι.range := by
    intro a
    have hq : minpoly F a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    obtain ⟨y, hy⟩ := root_mem_closure_embedding_range w hq (z := g a) (by
      simp only [g, AlgHom.comp_apply, aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective ι (closure_to_adic_closure_injective w)
  let σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    (e.symm : ι.range →ₐ[F] AlgebraicClosure F).comp (g.codRestrict ι.range hg)
  refine ⟨AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀), fun a => ?_⟩
  have h := AlgEquiv.ofInjective_apply ι (closure_to_adic_closure_injective w) (e.symm ⟨g a, hg a⟩)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def extendedAdicAbsoluteValue : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun a := spectralNorm (w.adicCompletion F) (AdicAlgebraicClosure w) (closureToAdicClosure w a)
  map_mul' a b := by
    simp only [map_mul]
    exact map_mul (spectralMulAlgNorm (w.adicCompletion F) (AdicAlgebraicClosure w)) _ _
  nonneg' a := spectralNorm_nonneg _
  eq_zero' a := by
    change spectralMulAlgNorm (w.adicCompletion F) (AdicAlgebraicClosure w) _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, map_eq_zero_iff _ (closure_to_adic_closure_injective w)]
  add_le' a b := by
    simp only [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans (max_le_add_of_nonneg
      (spectralNorm_nonneg _) (spectralNorm_nonneg _))

private theorem abs_eq_of_adic_minpoly_eq {a b : AlgebraicClosure F}
    (h : minpoly (w.adicCompletion F) (closureToAdicClosure w a) =
      minpoly (w.adicCompletion F) (closureToAdicClosure w b)) :
    extendedAdicAbsoluteValue w a = extendedAdicAbsoluteValue w b := by
  change spectralNorm _ _ _ = spectralNorm _ _ _
  unfold spectralNorm
  rw [h]

private def adicMinpolyPreservingAut : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {σ | ∀ a, minpoly (w.adicCompletion F) (closureToAdicClosure w (σ a)) =
    minpoly (w.adicCompletion F) (closureToAdicClosure w a)}

private theorem extended_abs_eq_base_norm (x : F) :
    extendedAdicAbsoluteValue w (algebraMap F (AlgebraicClosure F) x) =
      ‖algebraMap F (w.adicCompletion F) x‖ := by
  change spectralNorm _ _ _ = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F)
    (AdicAlgebraicClosure w), spectralNorm_extends]

private theorem exists_orbit_product_base_norm (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ adicMinpolyPreservingAut w, σ x = y) ∧
        extendedAdicAbsoluteValue w (∏ y ∈ s, y) = extendedAdicAbsoluteValue w (algebraMap F _ c) := by
  classical
  set K := w.adicCompletion F
  set ι := closureToAdicClosure w
  set P := minpoly K (ι x) with hP
  set q := minpoly F x
  have hq : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hIntegral46 : IsIntegral K (ι x) := Algebra.IsIntegral.isIntegral _
  let s := (q.aroots (AlgebraicClosure F)).toFinset.filter (fun y => minpoly K (ι y) = P)
  have hmem : ∀ y, y ∈ s ↔ ∃ σ ∈ adicMinpolyPreservingAut w, σ x = y := by
    intro y
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AdicAlgebraicClosure w)).mp hy
      obtain ⟨σ, hσ⟩ := exists_restricted_automorphism w τ
      refine ⟨σ, fun a => by rw [hσ, minpoly.algEquiv_eq], closure_to_adic_closure_injective w ?_⟩
      rw [hσ]
      exact hτ
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨hq, ?_⟩, hσ x⟩
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hroots : s.map ⟨ι, closure_to_adic_closure_injective w⟩ =
      (P.aroots (AdicAlgebraicClosure w)).toFinset := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyAux2 := (Finset.mem_filter.mp hy).2
      exact ⟨minpoly.ne_zero hIntegral46, by rw [← hyAux2]; exact minpoly.aeval _ _⟩
    · rintro ⟨-, hz⟩
      have hdvd : P ∣ q.map (algebraMap F K) := minpoly.dvd K (ι x) (by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      have hzEq2 : aeval z q = 0 := by
        rw [← aeval_map_algebraMap K]
        exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
      obtain ⟨y, rfl⟩ := root_mem_closure_embedding_range w hq hzEq2
      refine ⟨y, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      refine ⟨⟨hq, closure_to_adic_closure_injective w ?_⟩, ?_⟩
      · rw [← aeval_algHom_apply, hzEq2, map_zero]
      · exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hIntegral46) hz
          (minpoly.monic hIntegral46)).symm
  have hcard : s.card = P.natDegree := by
    rw [← Finset.card_map ⟨ι, closure_to_adic_closure_injective w⟩, hroots,
      ← card_rootSet_eq_natDegree (K := AdicAlgebraicClosure w)
        (minpoly.irreducible hIntegral46).separable (IsAlgClosed.splits _)]
    simp [rootSet_def, hP]
  obtain ⟨c, hc⟩ := exists_base_element_same_norm w (P.coeff 0)
  refine ⟨s, c, hmem, ?_⟩
  have imported_bound_spec : ∀ y ∈ s, extendedAdicAbsoluteValue w y = extendedAdicAbsoluteValue w x := fun y hy =>
    abs_eq_of_adic_minpoly_eq w (Finset.mem_filter.mp hy).2
  rw [extended_abs_eq_base_norm, hc, map_prod, Finset.prod_congr rfl imported_bound_spec, Finset.prod_const, hcard]
  change spectralNorm K (AdicAlgebraicClosure w) (ι x) ^ _ = _
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos hIntegral46).ne']

theorem exists_extended_adic_abs_and_orbits : DecompositionDataExists := by
  intro F _ _ w
  refine ⟨extendedAdicAbsoluteValue w, adicMinpolyPreservingAut w, ?_, fun a => rfl, ?_, ?_, exists_orbit_product_base_norm w⟩
  · intro a b
    change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x hx
    have hWitness : w.valuation F x ≠ 0 := by simpa using hx
    rw [extended_abs_eq_base_norm, show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F)
      from rfl, adic_norm_eq_valuation_toNNReal, ← WithZero.exp_log hWitness, toNNReal_exp_eq_pow, projectiveVanishingOrder, neg_neg,
      NNReal.coe_zpow, NNReal.coe_natCast]
  · intro σ hσ a
    exact abs_eq_of_adic_minpoly_eq w (hσ a)

end Construction

end ArithmeticResults
