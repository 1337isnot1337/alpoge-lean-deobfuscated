/- Reading edition
Relates Euclidean inner products and norms to coordinate dot products, compares squared
norms under isometric intertwiners, and computes weighted word products to derive a volume
comparison under metric changes.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.U.UnitaryTraceAndNormEquality
import P.Varieties.H.HolomorphicVariationOfFamilies
import P.Varieties.M.ModelPullbackAlongHomeomorphism
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace Specialization9
variable {n r r' : ℕ}

theorem inner_ev_eq_dot (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem norm_sq_sum_eq_norm_ev (x : Fin r → ℂ) : normSq2 x = ‖ev x‖ ^ 2 := by simp [normSq2, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : normSq2 x ≤ normSq2 (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    FrameModel.norm_eq_of_inner_self_eq (by rw [inner_ev_eq_dot, inner_ev_eq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [inner_ev_eq_dot, ← a, h3, dotProduct_smul, ← inner_ev_eq_dot, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [norm_sq_sum_eq_norm_ev, norm_sq_sum_eq_norm_ev]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n}

theorem wordCoords_nil (K : SectionHilbertModel G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.wordCoords b [] Ω = co b (K.top Ω) := one_mulVec _
theorem wordCoords_cons (K : SectionHilbertModel G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.wordCoords b (μ :: l) Ω = selfOpMatrix b (K.endoAction μ) *ᵥ K.wordCoords b l Ω := by
  rw [SectionHilbertModel.wordCoords, SectionHilbertModel.wordCoords, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem specialization_of_frame [FiniteDimensional ℂ V] (H : ExtendedLaws) (K : SectionHilbertModel G Z) {b : Fin r → Completion K.S} (f : K.P.IsAdaptedBasis2 b) {Ω : Z.M → ℂ}
    (t : IsLocallyHolomorphic (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, IsAdEigenvector (selfOpMatrix b K.P.T) (selfOpMatrix b (K.endoAction μ)) (-2)) :
    selfOpMatrix b K.P.σ *ᵥ K.wordCoords b l Ω = (-1 : ℂ) ^ l.length • K.wordCoords b l Ω := by
  obtain ⟨-, -, hPartSpec2, -, hLinearCoords, hValuationBound5, -⟩ := H.filtrationModule K.S K.P ((H.modelsExist n V G Z).2 K).1 r b f
  rw [hValuationBound5]
  induction l with
  | nil =>
    have h1 := (hPartSpec2 _ (HolomorphicFrameData.T_mem K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.HolomorphicFrameSmoothness n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, HolomorphicFrameData.coords_smul] at h1
    rw [wordCoords_nil]
    exact ((H.A1 _ n (selfOpMatrix b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [sl2Weight]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (selfOpMatrix b K.P.T)).2.2.1 hLinearCoords).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [wordCoords_cons, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end Specialization9

open Specialization9 in
theorem metric_change_volume_comparison : ExtendedLaws → PerturbedDeterminantContinuous → MetricChangeVolumeComparison := by
  intro H hAux n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (hAux n Z g fun x => ⟨_, Z.holomorphic x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.auxInput10 n V G (Z.withMetric g h)).2.2.1 _ (Z.holomorphic x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have hContinuous16 : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have hIntegrandCont : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, hCover⟩ := harmonicTransfer.exists_finite_compact_chart_cover H.toChartAnalysisLaws Z
    have v₀ := K'.exists_measure_of_chart_densities.1
    have v₁ := K.exists_measure_of_chart_densities.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine harmonicTransfer.integral_eq_of_local_setIntegral_eq (X := (Z.withMetric g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (hCover z).imp fun l h => h.1) hContinuous16 hIntegrandCont fun l B hB hBSub => ?_
    refine (K'.exists_measure_of_chart_densities.2.2 (c l) (hA l).1 _ hContinuous16 B hB hBSub).trans (Eq.trans ?_ (K.exists_measure_of_chart_densities.2.2 (c l) (hA l).1 _ hIntegrandCont B hB hBSub).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.hGNonneg8 n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, hDetPos, -⟩ := (H.hGNonneg8 n).2.1 _ (h.1 ((c l).symm y))
    have hDetNeZero : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← hDetPos, ← p2]
    rw [← p2] at hDetNeZero
    field_simp
  · let Φ : Z.M ≃ₜ (Z.withMetric g h).M := Homeomorph.refl Z.M
    have hReflTrans : ∀ c, pullbackChart Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have hIdentity : PullbackChartsSmooth Φ := fun z => by
      rw [hReflTrans]
      exact ((H.D1 n Z).1 _ (Z.holomorphic z)).1
    obtain ⟨e, he, -⟩ := H.harmonicTransfer n V G _ K' Z K Φ hIdentity
    obtain ⟨e', hEquiv, -⟩ := H.harmonicTransfer n V G Z K _ K' Φ.symm ((H.seriesInput n Z _ Φ).1 hIdentity).1
    have iso := (H.EstimateFacts n V G _ K' Z K Φ hIdentity e e' he hEquiv).1
    have p := ((H.modelsExist n V G Z).2 K).1
    have p' := ((H.modelsExist n V G _).2 K').1
    have hIota : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.holomorphic x)).1 s _ (mem_chart_target _ x)
      rw [hReflTrans] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have hIndexEq : ∀ X' X a, K'.IntertwinesPointwise X' a → K.IntertwinesPointwise X a → conjugateOp e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (hIota (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((hIota _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have hKProp : ∀ (Z : KahlerManifold n) (K : SectionHilbertModel G Z), K.IntertwinesPointwise K.P.N fun _ => G.N := fun Z K =>
      (H.PointwiseActionOperators n V G Z K).1 (fun _ => G.N) ((H.auxInput10 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, hSumTripleZero, hTransfer, -⟩ := H.FrameHeight K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, hContinuous16, -⟩ := H.frameHeightBounds K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (hIndexEq _ _ _ (hKProp _ K') (hKProp Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, IsLocallyDbarExact μ) → opMatrix b' b e' *ᵥ K.wordCoords b l Ω = K'.wordCoords b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.HolomorphicFrameSmoothness n V G Z K Ω t
        have o' := H.HolomorphicFrameSmoothness n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (hIota _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [wordCoords_nil, wordCoords_nil K', ← q, hContinuous16 _ o'.2.2.1, mulVec_mulVec, hSumTripleZero, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [hIndexEq _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [wordCoords_cons, wordCoords_cons K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSumTripleZero, Matrix.one_mul]
    obtain ⟨-, -, -, hPartSpec, hLinearCoords, hValuationBound5, -⟩ := H.filtrationModule K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) hTransfer ?_ (specialization_of_frame H K f t l fun μ m => (w μ m).2)
    rw [← hPartSpec _ _ (H.kaehlerIds _ _ p'.1).2.2.2.1, hValuationBound5]
    exact ((H.A1 _ _ _).2.2.1 hLinearCoords).2.2.2.2.1

end ProjectiveVarieties2.OperatorModel
