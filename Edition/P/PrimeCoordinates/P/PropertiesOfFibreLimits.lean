/- Reading edition
Passes chart interpolation identities to the limit, proving that fibre limits are
monotone, translation and GL2 equivariant, respect Gram bounds and first moments, and
reduce to boxes for few points.
-/

module

public import P.PrimeCoordinates.F.FrobeniusRescaledFibreLimits
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k k' : ℕ}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
local notation "Λ" => FrobeniusData.iterateFrobenius2 K p
variable (nd : Fin k ↪ OnePoint K) (y y' : Fin k → TriBits M) (s : OnePoint K)

theorem fibreLimit_eq_chartInterp_of_grid {R : ℕ} (h : ∀ v, IsIntegerStep (y v) R) : fibreLimit p nd y s = chartInterp nd y R s := by
  have hQZero : (Λ).Q 0 = 1 := by rw [frobeniusScale_eq_pow, pow_zero]
  rw [fibreLimit_eq_scaledInterp (p := p) (f := 0) (R := R) nd s (by simpa [ExtendedGridPoint, hQZero] using h), binaryEquiv, hQZero, inv_one, one_smul,
    FrobeniusData.down_zero]
  exact chartInterp_extend_zero _ _ _ _ (.refl _) (fun v => FrobeniusData.down_zero _ _) (fun v => one_smul _ _)
    fun w hw => (hw ⟨w, rfl⟩).elim

theorem fibreLimit_extend_zero {targetNodes : Fin k' ↪ OnePoint K} {y' : Fin k' → TriBits M} (e : Fin k ↪ Fin k') (hn : ∀ v, targetNodes (e v) = nd v)
    (hy : ∀ v, y' (e v) = y v) (h0 : ∀ w ∉ Set.range e, y' w = 0) : fibreLimit p targetNodes y' s = fibreLimit p nd y s := by
  have level : approxFibre Λ targetNodes y' s = approxFibre Λ nd y s := funext fun f => congrArg _ <|
    chartInterp_extend_zero _ _ _ _ e (fun v => congrArg ((Λ).exists_root_of_pow_eq f) (hn v)) (fun v => by rw [hy])
      fun w hw => by rw [h0 w hw, MetricCone.smul_zero2]
  rw [fibreLimit, level, fibreLimit]

theorem sum_gram_le_fibreLimit (u : TriBits M) : ∑ v, pairing2 (y v) u ≤ pairing2 (fibreLimit p nd y s) u := by
  have cont : Continuous fun x : TriBits M => pairing2 x u := continuous_inner2.comp (continuous_id.prodMk continuous_const)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun v _ => (cont.tendsto _).comp (tendsto_rescaled_truncation p (y v)))
    ((cont.tendsto _).comp (tendsto_fibreLimit p nd y s)) fun f => ?_
  simp only [Function.comp_apply, component2, approxFibre, binaryEquiv, inner_smul_left2, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_gram_le_chartInterp ..) (by positivity)

theorem firstMoment_fibreLimit : (fibreLimit p nd y s).mean2 = ∑ v, (y v).mean2 := by
  refine tendsto_nhds_unique ((Filtration2.continuous_degree.tendsto _).comp (tendsto_fibreLimit p nd y s))
    ((tendsto_finsetSum _ fun v _ => (Filtration2.continuous_degree.tendsto _).comp (tendsto_rescaled_truncation p (y v))).congr fun f => ?_)
  simp only [Function.comp_apply, component2, approxFibre, binaryEquiv, Filtration2.degree_smul, firstMoment_chartInterp, Finset.mul_sum]

theorem groupLaw_fibreLimit_indep (s' : OnePoint K) : (fibreLimit p nd y s).extendedGroupLaw = (fibreLimit p nd y s').extendedGroupLaw :=
  Filtration2.extendedGroupLaw_eq_of_tendsto (tendsto_fibreLimit p nd y s) (tendsto_fibreLimit p nd y s') fun f a => by
    simp only [approxFibre, binaryEquiv, Filtration2.smul_step_of_ne_zero (inv_ne_zero (frobeniusScale_ne_zero Λ f))]
    exact chartInterp_step_val_indep ..

theorem fibreLimit_mono (h : ∀ v, y v ≤ y' v) : fibreLimit p nd y s ≤ fibreLimit p nd y' s :=
  Filtration2.isClosed_le2.mem_of_tendsto ((tendsto_fibreLimit p nd y s).prodMk_nhds (tendsto_fibreLimit p nd y' s))
    (.of_forall fun _ => Filtration2.smul_mono2 _ (chartInterp_mono _ _ _ _ _ fun v => Filtration2.smul_mono2 _ (h v)))

theorem fibreLimit_translate_rational {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (q : Fin k → ℤ) :
    fibreLimit p nd (fun v => (w v).translate2 (q v / (Λ).Q f)) s = (fibreLimit p nd w s).translate2 (∑ v, q v / (Λ).Q f) := by
  have ne : ((Λ).Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (frobeniusScale_ne_zero Λ f)
  have scale : ∀ v, (Λ).Q f • (w v).translate2 (q v / (Λ).Q f) = ((Λ).Q f • w v).translate2 (q v) := fun v => by
    rw [Filtration2.smul_translate (frobeniusScale_ne_zero Λ f), mul_div_cancel₀ _ ne]
  have exists_bounded_coeffs_det_ne_zero : ExtendedGridPoint Λ f (fun v => (w v).translate2 (q v / (Λ).Q f)) (R + ∑ v, (q v).natAbs) := fun v => by
    rw [scale]
    exact ((h v).translate2 (q v)).mono (Nat.add_le_add_left
      (Finset.single_le_sum (f := fun v => (q v).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)) R)
  rw [fibreLimit_eq_scaledInterp nd s exists_bounded_coeffs_det_ne_zero, fibreLimit_eq_scaledInterp nd s h, binaryEquiv, binaryEquiv, chartInterp_translate _ (fun v => (Λ).Q f • w v) _ R _ _ q
    fun v => by rw [(exists_bounded_coeffs_det_ne_zero v).normalizeTrunc, (h v).normalizeTrunc, scale], Filtration2.smul_translate (inv_ne_zero (frobeniusScale_ne_zero Λ f)),
    ← Finset.sum_div, NNReal.coe_inv, inv_mul_eq_div, Int.cast_sum]

private theorem tendsto_floor_mul_div (c : ℝ) : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ) / x) atTop (𝓝 c) := by
  have low : Tendsto (fun x : ℝ => c - x⁻¹) atTop (𝓝 c) := by simpa using tendsto_inv_atTop_zero.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals filter_upwards [eventually_gt_atTop 0] with x hx
  · rw [le_div_iff₀ hx, sub_mul, inv_mul_cancel₀ hx.ne']
    exact (Int.sub_one_lt_floor _).le
  · exact (div_le_iff₀ hx).2 (Int.floor_le _)

theorem fibreLimit_translate (c : Fin k → ℝ) :
    fibreLimit p nd (fun v => (y v).translate2 (c v)) s = (fibreLimit p nd y s).translate2 (∑ v, c v) := by
  have lim : ∀ v, Tendsto (fun f => (⌊c v * (Λ).Q f⌋ : ℝ) / (Λ).Q f) atTop (𝓝 (c v)) := fun v =>
    (tendsto_floor_mul_div (c v)).comp (tendsto_frobeniusScale_atTop p)
  refine tendsto_nhds_unique
    (tendsto_fibreLimit_of_tendsto p nd s fun v => Filtration2.tendsto_translate (tendsto_rescaled_truncation p (y v)) (lim v))
    ((Filtration2.tendsto_translate (tendsto_fibreLimit_of_tendsto p nd s fun v => tendsto_rescaled_truncation p (y v))
      (tendsto_finsetSum _ fun v _ => lim v)).congr fun f => ?_)
  exact (fibreLimit_translate_rational p nd s (gridPoint_shiftedStep Λ f y) _).symm

theorem fibreLimit_two (nd : Fin 2 ↪ OnePoint K) (y : Fin 2 → TriBits M) : fibreLimit p nd y s = y 0 ⊞₂ y 1 := by
  refine tendsto_nhds_unique (tendsto_fibreLimit p nd y s) (((continuous_box.tendsto (y 0, y 1)).comp
    ((tendsto_rescaled_truncation p (y 0)).prodMk_nhds (tendsto_rescaled_truncation p (y 1)))).congr fun f => ?_)
  simp only [Function.comp_apply, component2, approxFibre, binaryEquiv, chartInterp_two, smul_box]

theorem fibreLimit_one (nd : Fin 1 ↪ OnePoint K) (y : Fin 1 → TriBits M) : fibreLimit p nd y s = y 0 :=
  tendsto_nhds_unique (tendsto_fibreLimit p nd y s) ((tendsto_rescaled_truncation p (y 0)).congr fun f => by
    simp only [component2, approxFibre, binaryEquiv, chartInterp_one])

theorem fibreLimit_zero (nd : Fin 0 ↪ OnePoint K) (y : Fin 0 → TriBits M) : fibreLimit p nd y s = 0 := by
  rw [fibreLimit_eq_chartInterp_of_grid p nd y s (R := 0) (fun v => v.elim0), chartInterp_zero]

theorem fibreLimit_frob_scale_of_grid {f R : ℕ} {w : Fin k → TriBits M} (h : ExtendedGridPoint Λ f w R) (e : ℕ) :
    fibreLimit p (nd.trans (frobIterEmbedding Λ e)) (fun v => (Λ).Q e • w v) ((Λ).exists_root_of_pow_eq e s) = (Λ).Q e • fibreLimit p nd w s := by
  have scale : ∀ v, (Λ).Q f • (Λ).Q e • w v = (Λ).Q (f + e) • w v := fun v => by rw [← mul_smul, mul_comm, frobeniusScale_add]
  have exists_bounded_coeffs_det_ne_zero : ExtendedGridPoint Λ f (fun v => (Λ).Q e • w v) (p ^ e * R) := fun v => scale v ▸ h.lift e v
  rw [fibreLimit_eq_scaledInterp _ _ exists_bounded_coeffs_det_ne_zero, fibreLimit_eq_scaledInterp nd s h, ← scaledInterp_lift nd s h e, binaryEquiv, binaryEquiv, frobeniusScale_add, mul_inv, mul_smul, scale_smul_inv_smul,
    ← frobIter_add]
  exact congrArg _ (chartInterp_extend_zero _ _ _ _ (.refl _) (fun v => (frobIter_add Λ f e _).symm)
    (fun v => (scale v).trans (by rw [frobeniusScale_add])) fun w hw => (hw ⟨w, rfl⟩).elim)

theorem fibreLimit_frob_scale (e : ℕ) :
    fibreLimit p (nd.trans (frobIterEmbedding Λ e)) (fun v => (Λ).Q e • y v) ((Λ).exists_root_of_pow_eq e s) = (Λ).Q e • fibreLimit p nd y s := by
  have cont : Continuous fun x : TriBits M => (Λ).Q e • x :=
    MetricCone.continuous_smul2.comp (continuous_const.prodMk continuous_id)
  exact tendsto_nhds_unique (tendsto_fibreLimit_of_tendsto p _ _ fun v => (cont.tendsto _).comp (tendsto_rescaled_truncation p (y v)))
    (((cont.tendsto _).comp (tendsto_fibreLimit_of_tendsto p nd s fun v => tendsto_rescaled_truncation p (y v))).congr fun f =>
      (fibreLimit_frob_scale_of_grid p nd s (gridPoint_shiftedStep Λ f y) e).symm)

omit [Infinite K] in
theorem frobIter_eq_map_pow (f : ℕ) : (Λ).exists_root_of_pow_eq f = OnePoint.map (((Λ).φ.symm : K →+* K) ^ f) := by
  rw [FrobeniusData.exists_root_of_pow_eq, RingHom.coe_pow]
  rfl

theorem fibreLimit_gl_smul [DecidableEq K] (γ : GL (Fin 2) K) {targetNodes : Fin k ↪ OnePoint K} (h : ∀ v, targetNodes v = γ • nd v) :
    fibreLimit p targetNodes y (γ • s) = fibreLimit p nd y s := by
  have level : approxFibre Λ targetNodes y (γ • s) = approxFibre Λ nd y s := funext fun f => by
    have root : ∀ t, (Λ).exists_root_of_pow_eq f (γ • t) = γ.map (((Λ).φ.symm : K →+* K) ^ f) • (Λ).exists_root_of_pow_eq f t := fun t => by
      rw [frobIter_eq_map_pow, OnePoint.map_smul]
    rw [approxFibre, approxFibre, binaryEquiv, binaryEquiv, root, chartInterp_gl_smul (nd.trans (frobIterEmbedding Λ f)) _ _ _ _
      fun v => (congrArg ((Λ).exists_root_of_pow_eq f) (h v)).trans (root _)]
  rw [fibreLimit, level, fibreLimit]

theorem fibreLimit_hom_map {M' : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A) :
    fibreLimit p nd (fun v => FiniteRankModel.mapFiltration φ hφ (y v)) s = FiniteRankModel.mapFiltration φ hφ (fibreLimit p nd y s) := by
  refine tendsto_nhds_unique (tendsto_fibreLimit p nd _ s)
    ((((FiniteRankModel.isometry_isoTransfer φ hφ).continuous.tendsto _).comp (tendsto_fibreLimit p nd y s)).congr fun f => ?_)
  simp only [Function.comp_apply, approxFibre, binaryEquiv, FiniteRankModel.isoTransfer_smul, ← chartInterp_hom_map]

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
