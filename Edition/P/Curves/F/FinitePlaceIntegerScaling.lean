/- Reading edition
Shows that scaling elements by a positive integer N changes only finitely many finite
places and shifts their log sum by −[E:ℚ]·log N, supporting a normalized derivative growth
bound.
-/

import P.Curves.C.ConstantRescalingOfSections
import P.Curves.L.LogarithmicDifferentialHeightReduction
import P.Curves.B.BoundedDegreeParameterFramework

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open WeightedCopyFamily SmoothCurveData.MainAssembly NumberField Module Height

theorem pluriform_bound_of_valuation_witnesses {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (v : AbsoluteValue F ℝ) (m M N : ℕ)
    (τ s : K) (hW : ∀ W : ValuationSubring K, (∀ a, algebraMap F K a ∈ W ↔ v a ≤ 1) →
      ∃ z : K × K, IsDerivativeRatioWitness F τ M z ∧ (N : K) * (s * (z.1 / z.2) ^ m) ∈ W) :
    IsLogarithmic2 (((N : K) * s) • power2 F m (KaehlerDifferential.D F K τ)) v := by
  intro W hWitness
  obtain ⟨⟨u, d⟩, ⟨hD, hd, -⟩, hf⟩ := hW W hWitness
  simp only at hD hd
  refine ⟨(N : K) * (s * (u / d) ^ m), hf, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, LocalGermData.differential_power_succ_zero]
  · rw [hD, smul_smul, LocalGermData.differential_power_smul, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

theorem finite_places_natCast_mul_log {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) (α : FinitePlace E → E)
    (hα : ∀ v, α v ≠ 0) (hfin : (Set.range α).Finite) : {v : FinitePlace E | v ((N : E) * α v) ≠ 1}.Finite ∧
      ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α v)) =
        -(finrank ℚ E * Real.log N) + ∑ᶠ v : FinitePlace E, Real.log (v (α v)) := by
  have hNCast3 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS : (⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα w)
  have hFiniteSupport : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport hNCast3
  have hsub : ∀ v : FinitePlace E, v (α v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α, Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v hWitness => Set.mem_biUnion ⟨v, rfl⟩ hWitness
  constructor
  · refine (hFiniteSupport.union hS).subset fun v hWitness => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply hWitness
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  · rw [← sum_log_finitePlace_natCast N hN, ← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr hNCast3) ((map_ne_zero v).mpr (hα v))]
    · exact hFiniteSupport.subset fun v hWitness h1 => hWitness (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v hWitness => hsub v fun h1 => hWitness (by beta_reduce; rw [h1, Real.log_one])

theorem uniform_height_bound_of_gauge : CopyFamilyHypotheses → UniformLogHeightDifferenceBound := by
  intro G m k M N hm
  have gauge := G.weightProperties
  refine ⟨(k + 2) * Real.log ((N : ℕ) : ℝ), ?_⟩
  intro E _ _ C x T n n' a b h ha hb hCanonData hcan
  obtain ⟨τ, l, Y, Z, hτ, hl, hY, hYAux, hFibreInterp, hZc, hMemAll⟩ := hCanonData
  choose y hYMem33 hExistsIndex3 bounded_cover using fun v : InfinitePlace E =>
    hMemAll (fun N' => {e : E | ‖v.embedding e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge E).2.1 v.embedding)
  choose y' hYSpec33 hYBound34 hGaugeLift using fun v : FinitePlace E =>
    hMemAll (fun N' => {e : E | v (((N' : ℕ) : E) * e) ≤ 1}) ((gauge E).2.2 v)
  have hfin : (Set.range fun v : FinitePlace E => (y' v).2).Finite :=
    (hY.image Prod.snd).subset (Set.range_subset_iff.2 fun v => ⟨y' v, hYSpec33 v, rfl⟩)
  have hNCast3 : ((N : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
  obtain ⟨f1, f2⟩ := finite_places_natCast_mul_log N N.pos (fun v => (y' v).2) (fun v => (hYAux _ (hYSpec33 v)).2.2) hfin
  have hCanonApply := hcan τ (fun v => (y v).1) (fun v => (y v).2) (fun v => algebraMap E _ ((N : ℕ) : E) * (y' v).1)
    (fun v => ((N : ℕ) : E) * (y' v).2) hτ
    (fun v => ⟨hYAux _ (hYMem33 v), fun σ hσ => ⟨Z, hFibreInterp, hZc, fun χ =>
      bounded_cover v (fun N' => {e | ‖χ.1 e‖ ≤ ((N' : ℕ) : ℝ)}) ((gauge C.field).2.1 χ.1) fun M' e he => by
        have hNormLe : ‖v.embedding e‖ ≤ ((M' : ℕ) : ℝ) := he
        show ‖χ.1 (algebraMap E C.field e)‖ ≤ ((M' : ℕ) : ℝ)
        rw [← RingHom.comp_apply, χ.2, ← InfinitePlace.apply, hσ, ← InfinitePlace.norm_embedding_eq]
        exact hNormLe⟩⟩)
    (fun v => ⟨isSection_const_mul G.curvePointPair (hYAux _ (hYSpec33 v)) hNCast3, by
      rw [map_natCast]
      exact pluriform_bound_of_valuation_witnesses v.1 m M N τ (y' v).1 fun W hW => by
        obtain ⟨z, hz, hfz⟩ := hGaugeLift v (fun M' => {e | ((M' : ℕ) : C.field) * e ∈ W})
          ((gauge C.field).1 W) fun M' e he => by
            have := (hW (((M' : ℕ) : E) * e)).2 he
            show ((M' : ℕ) : C.field) * algebraMap E C.field e ∈ W
            simpa only [map_mul, map_natCast] using this
        exact ⟨z, hZc z hz, hfz⟩⟩) f1
  have hcmp := G.comparison9 E n n' m k N a b l (fun v => (y v).2) (fun v => (y' v).2) hm N.pos ha hb hl hfin
    (fun v => ⟨(hYAux _ (hYMem33 v)).2.2, by
      obtain ⟨j, hj⟩ := hExistsIndex3 v
      exact ⟨j, fun i => by
        obtain ⟨g, hg, e⟩ := hj i
        exact ⟨g, by rw [← InfinitePlace.norm_embedding_eq]; exact hg, e⟩⟩⟩)
    fun v => ⟨(hYAux _ (hYSpec33 v)).2.2, hYBound34 v⟩
  rw [f2] at hCanonApply
  have s1 := mul_le_mul_of_nonneg_left hCanonApply (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
