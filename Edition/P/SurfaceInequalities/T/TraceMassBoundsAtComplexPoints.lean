/- Reading edition
Bounds norms of traces at transcendental complex specializations by sums over embeddings
using subadditivity of rpow for exponents in (0,1], proving the trace mass reduction.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace trace_mass_reduction_proof

theorem sum_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ENNReal) {e : ℝ} (he : 0 < e)
    (he1 : e ≤ 1) : (∑ j ∈ s, f j) ^ e ≤ ∑ j ∈ s, f j ^ e := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos he]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ he.le he1).trans (add_le_add le_rfl ih)

theorem norm_sum_pow_rpow_le_sum_enorm_rpow {ι : Type*} [Fintype ι] (z : ι → ℂ) {m i : ℕ} (hm : 2 ≤ m) (hi : 0 < i) :
    ENNReal.ofReal (‖∑ j, z j ^ i‖ ^ (2 / (m * i) : ℝ)) ≤ ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
  have hTwoLeM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < m := by linarith
  have hiPos : (0 : ℝ) < i := by linarith
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  have he1 : (2 / (m * i) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he.le, ofReal_norm]
  calc ‖∑ j, z j ^ i‖ₑ ^ (2 / (m * i) : ℝ)
      ≤ (∑ j, ‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := by
        refine ENNReal.rpow_le_rpow ?_ he.le
        exact (enorm_sum_le _ _).trans (le_of_eq (by simp [enorm_pow]))
    _ ≤ ∑ j, (‖z j‖ₑ ^ i) ^ (2 / (m * i) : ℝ) := sum_rpow_le_sum_rpow _ _ he he1
    _ = ∑ j, ‖z j‖ₑ ^ (2 / m : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        field_simp

theorem frame_coordinate_transcendental {K : Type} [Field K] [Algebra Qbar K] (X : Frame Qbar K) :
    Transcendental Qbar X.x := by
  show ¬IsAlgebraic Qbar X.x
  intro halg
  have hint : IsIntegral Qbar X.x := halg.isIntegral
  have hDegOne := IsAlgClosed.degree_eq_one_of_irreducible Qbar (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Qbar X.x hDegOne
  have h1 := X.hD
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem eval_transcendental_injective (σ : Qbar →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) :
    Function.Injective (Polynomial.eval₂RingHom σ T) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  let _ : Algebra Qbar ℂ := σ.toAlgebra
  have : IsScalarTower ℚ Qbar ℂ := IsScalarTower.of_algebraMap_eq fun r =>
    DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ ℂ)
      ((algebraMap Qbar ℂ).comp (algebraMap ℚ Qbar))) r
  apply hT
  refine IsAlgebraic.restrictScalars ℚ (S := Qbar) ⟨p, hp0, ?_⟩
  simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

theorem exists_hom_adjoin_transcendental {K : Type} [Field K] [Algebra Qbar K] (x : K) (hx : Transcendental Qbar x)
    (σ : Qbar →+* ℂ) {T : ℂ} (hT : ¬IsAlgebraic ℚ T) : ∃ τ : Qbar⟮x⟯ →+* ℂ,
      ∀ p : Polynomial Qbar, τ (Polynomial.aeval (AdjoinSimple.gen Qbar x) p) = p.eval₂ σ T := by
  refine ⟨(RatFunc.liftRingHom (Polynomial.eval₂RingHom σ T)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (eval_transcendental_injective σ hT))).comp
    ((RatFunc.algEquivOfTranscendental x hx).symm : Qbar⟮x⟯ →+* RatFunc Qbar), fun p => ?_⟩
  simp [RatFunc.algEquivOfTranscendental_symm_aeval, RatFunc.liftRingHom_algebraMap]

theorem eval_norm_le_sum_over_embeddings {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F Qbar]
    [Algebra K₀ K] [Algebra Qbar K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F Qbar K]
    (X : Frame Qbar K) (hadj : adjoin Qbar (Set.range (algebraMap K₀ K)) = ⊤)
    (σ : Qbar →+* ℂ) (m i : ℕ) (φ t : K₀) (q p : Polynomial Qbar) (hm : 2 ≤ m) (hi : 0 < i)
    (ht : algebraMap K₀ K t = X.x)
    (hp : Polynomial.aeval (AdjoinSimple.gen Qbar X.x) p =
      Algebra.trace Qbar⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i))
    (T : ℂ) (hT : ¬IsAlgebraic ℚ T) :
    ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      ∑' χ : {χ : embeddingsOver K₀ (σ.comp (algebraMap F Qbar)) // χ.1 t = T},
        ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
  classical
  have hx := frame_coordinate_transcendental X
  obtain ⟨τ, hτ⟩ := exists_hom_adjoin_transcendental X.x hx σ hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hiPos : (0 : ℝ) < i := by exact_mod_cast hi
  have he : (0 : ℝ) < 2 / (m * i) := by positivity
  by_cases hq : q.eval₂ σ T = 0
  · simp [hq]
  by_cases hfin : FiniteDimensional Qbar⟮X.x⟯ K
  swap
  · have h0 : Algebra.trace Qbar⟮X.x⟯ K = 0 := Algebra.trace_eq_zero_of_not_exists_basis _
      (fun ⟨s, ⟨b⟩⟩ => hfin (Module.Finite.of_basis b))
    have hp0 : p.eval₂ σ T = 0 := by rw [← hτ p, hp, h0, LinearMap.zero_apply, map_zero]
    simp [hp0, Real.zero_rpow he.ne']
  have := hfin
  let _ : Algebra Qbar⟮X.x⟯ ℂ := τ.toAlgebra
  have : CharZero Qbar⟮X.x⟯ :=
    charZero_of_injective_algebraMap (algebraMap Qbar Qbar⟮X.x⟯).injective
  have : Algebra.IsIntegral Qbar⟮X.x⟯ K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable Qbar⟮X.x⟯ K := Algebra.IsSeparable.of_integral _ _
  have hPsiPoly2 : ∀ (ψ : K →ₐ[Qbar⟮X.x⟯] ℂ) (r : Polynomial Qbar),
      ψ (algebraMap Qbar⟮X.x⟯ K (Polynomial.aeval (AdjoinSimple.gen Qbar X.x) r)) =
        r.eval₂ σ T := by
    intro ψ r
    rw [ψ.commutes, RingHom.algebraMap_toAlgebra, hτ]
  have hPsiPoly : ∀ (ψ : K →ₐ[Qbar⟮X.x⟯] ℂ) (r : Polynomial Qbar),
      ψ (Polynomial.aeval X.x r) = r.eval₂ σ T := by
    intro ψ r
    have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom Qbar Qbar⟮X.x⟯ K)
      (AdjoinSimple.gen Qbar X.x) r
    simp only [IsScalarTower.coe_toAlgHom', AdjoinSimple.algebraMap_gen] at h
    rw [h, hPsiPoly2]
  have hPsiAlgebraMap : ∀ (ψ : K →ₐ[Qbar⟮X.x⟯] ℂ) (c : Qbar), ψ (algebraMap Qbar K c) = σ c := by
    intro ψ c
    have h := hPsiPoly ψ (Polynomial.C c)
    simpa using h
  have hPsiX : ∀ ψ : K →ₐ[Qbar⟮X.x⟯] ℂ, ψ X.x = T := by
    intro ψ
    have h := hPsiPoly ψ Polynomial.X
    simpa using h
  have hTraceSum := trace_eq_sum_embeddings ℂ (K := Qbar⟮X.x⟯) (L := K)
    (x := (algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i)
  rw [← hp, RingHom.algebraMap_toAlgebra, hτ] at hTraceSum
  simp only [map_pow, map_mul, hPsiPoly] at hTraceSum
  have hEvalFactor : p.eval₂ σ T = q.eval₂ σ T ^ (m * i) *
      ∑ ψ : K →ₐ[Qbar⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i := by
    rw [hTraceSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  have hNormEq : ‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2 =
      ‖∑ ψ : K →ₐ[Qbar⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ) := by
    have hQ : 0 < ‖q.eval₂ σ T‖ := norm_pos_iff.2 hq
    rw [hEvalFactor, norm_mul, norm_pow, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    have h2 : ((m * i : ℕ) : ℝ) * (2 / (m * i)) = 2 := by push_cast; field_simp
    rw [h2, Real.rpow_two]
    exact mul_div_cancel_left₀ _ (by positivity)
  let ι : (K →ₐ[Qbar⟮X.x⟯] ℂ) → {χ : embeddingsOver K₀ (σ.comp (algebraMap F Qbar)) // χ.1 t = T} :=
    fun ψ => ⟨⟨(ψ : K →+* ℂ).comp (algebraMap K₀ K), by
      ext a
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F Qbar K]
      exact hPsiAlgebraMap ψ _⟩, by
      simp only [RingHom.comp_apply]
      rw [ht]
      exact hPsiX ψ⟩
  have hinj : Function.Injective ι := by
    intro ψ₁ ψ₂ h
    have h' : ∀ a, ψ₁ (algebraMap K₀ K a) = ψ₂ (algebraMap K₀ K a) := fun a =>
      congrArg (fun χ : {χ : embeddingsOver K₀ (σ.comp (algebraMap F Qbar)) // χ.1 t = T} =>
        χ.1.1 a) h
    let E : IntermediateField Qbar K :=
      ((ψ₁ : K →+* ℂ).eqLocusField (ψ₂ : K →+* ℂ)).toIntermediateField fun c => by
        rw [RingHom.mem_eqLocusField]
        exact (hPsiAlgebraMap ψ₁ c).trans (hPsiAlgebraMap ψ₂ c).symm
    have hle : adjoin Qbar (Set.range (algebraMap K₀ K)) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact RingHom.mem_eqLocusField.2 (h' a)
    rw [hadj] at hle
    ext y
    exact RingHom.mem_eqLocusField.1 (hle (IntermediateField.mem_top (x := y)))
  rw [hNormEq]
  calc ENNReal.ofReal (‖∑ ψ : K →ₐ[Qbar⟮X.x⟯] ℂ, ψ (algebraMap K₀ K φ) ^ i‖ ^ (2 / (m * i) : ℝ))
      ≤ ∑ ψ : K →ₐ[Qbar⟮X.x⟯] ℂ, ‖ψ (algebraMap K₀ K φ)‖ₑ ^ (2 / m : ℝ) :=
        norm_sum_pow_rpow_le_sum_enorm_rpow (fun ψ : K →ₐ[Qbar⟮X.x⟯] ℂ => ψ (algebraMap K₀ K φ)) hm hi
    _ = ∑ χ ∈ Finset.univ.image ι, ‖χ.1.1 φ‖ₑ ^ (2 / m : ℝ) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
    _ ≤ _ := ENNReal.sum_le_tsum _

end trace_mass_reduction_proof

theorem trace_mass_reduction_proof : TraceMassReduction := by
  intro _ F K₀ _ _ _ _ _ K _ _ _ _ _ _ _ _ X d hadj _ _ σ m i φ t q p hm hi ht hp
  unfold embeddingMass
  refine MeasureTheory.lintegral_mono_ae ?_
  have hAlgVolZero : MeasureTheory.volume {T : ℂ | IsAlgebraic ℚ T} = 0 :=
    (Algebraic.countable ℚ ℂ).measure_zero _
  have hae : ∀ᵐ T : ℂ, ¬IsAlgebraic ℚ T := MeasureTheory.ae_iff.2 (by simpa using hAlgVolZero)
  filter_upwards [hae] with T hT
  exact trace_mass_reduction_proof.eval_norm_le_sum_over_embeddings X hadj σ m i φ t q p hm hi ht hp T hT

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
