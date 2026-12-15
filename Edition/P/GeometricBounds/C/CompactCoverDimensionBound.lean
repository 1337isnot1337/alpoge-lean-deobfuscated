/- Reading edition
Covers a compact set avoiding the discriminant by finitely many small balls and uses a
finite-dimensional peak bound to control the dimension of a section space by pointwise
values.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

private theorem exists_finite_ball_cover_avoiding_zeros {n : ℕ} {Δ : MvPolynomial (Fin n) ℂ} {K : Set (ComplexVec n)} (hK : IsCompactAwayFromZeros Δ K) :
    ∃ ε > 0, ∃ t : Finset (ComplexVec n), (∀ c ∈ t, c ∈ K) ∧ K ⊆ (⋃ c ∈ t, ball c ε) ∧
      IsCompactAwayFromZeros Δ (cthickening (2 * ε) K) ∧ ∀ c ∈ t, ∀ ξ ∈ ball c (3 * ε), MvPolynomial.eval ξ Δ ≠ 0 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.1.exists_cthickening_subset_open (t := {ξ | MvPolynomial.eval ξ Δ ≠ 0})
    (isOpen_ne_fun (MvPolynomial.continuous_eval Δ) continuous_const) hK.2
  refine ⟨δ / 4, by positivity, ?_⟩
  obtain ⟨t, htSub, hcov⟩ := hK.1.elim_nhds_subcover (fun c => ball c (δ / 4))
    fun c _ => ball_mem_nhds c (by positivity)
  refine ⟨t, htSub, hcov, ⟨hK.1.cthickening, fun ξ hξ => hsub (cthickening_mono (by linarith) K hξ)⟩, ?_⟩
  intro c hc ξ hξ
  exact hsub (mem_cthickening_of_dist_le ξ c δ K (htSub c hc) (by have := mem_ball.1 hξ; linarith))

private theorem finrank_le_peak_count (hExtract2 : FiniteDimensionalL2PeakBound) {n d : ℕ} {X : Type} {ε : ℝ} (hε : 0 < ε)
    (t : Finset (ComplexVec n)) (σ : t → Fin d → ComplexVec n → X) (V : Submodule ℂ (X → ℂ))
    (hfin : Module.Finite ℂ V) (hV : V ≠ ⊥)
    (hcont : ∀ f ∈ V, ∀ (c : t) i, ContinuousOn (f ∘ σ c i) (ball (c : ComplexVec n) (3 * ε)))
    (hLocalBound35 : ∀ f ∈ V, ∀ (c : t) i, ∀ ξ ∈ ball (c : ComplexVec n) ε, ENNReal.ofReal (‖f (σ c i ξ)‖ ^ 2) * volume (ball ξ ε) ≤
      ∫⁻ z in ball ξ ε, ENNReal.ofReal (‖f (σ c i z)‖ ^ 2))
    (hVanish57 : ∀ f ∈ V, (∀ (c : t) i, ∀ ζ ∈ ball (c : ComplexVec n) (2 * ε), f (σ c i ζ) = 0) → f = 0) :
    ∃ f ∈ V, (∀ c : t, ∀ ξ ∈ ball (c : ComplexVec n) ε, ∑ i, ‖f (σ c i ξ)‖ ^ 2 ≤ 1) ∧
      ∃ (c : t) (i : Fin d), ∃ ζ ∈ closedBall (c : ComplexVec n) (2 * ε),
        (Module.finrank ℂ V : ℝ) ≤ t.card * (volume (closedBall (0 : ComplexVec n) (2 * ε))).toReal /
          (volume (ball (0 : ComplexVec n) ε)).toReal * d * ‖f (σ c i ζ)‖ ^ 2 := by
  classical
  set ballVolume := (volume (ball (0 : ComplexVec n) ε)).toReal with hValB
  set closedBallVolume := (volume (closedBall (0 : ComplexVec n) (2 * ε))).toReal with hVolumeEq4
  have hBallVolumePos : 0 < ballVolume := ENNReal.toReal_pos (measure_ball_pos _ _ hε).ne' measure_ball_lt_top.ne
  have hsq : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) = ‖z‖ₑ ^ 2 := fun z => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcb : ∀ c : t, closedBall (c : ComplexVec n) (2 * ε) ⊆ ball (c : ComplexVec n) (3 * ε) := fun c =>
    closedBall_subset_ball (by linarith)
  let g : (t × Fin d) × ComplexVec n → X := fun y => σ y.1.1 y.1.2 y.2
  let μ : Measure ((t × Fin d) × ComplexVec n) := Measure.sum fun a : t × Fin d =>
    (volume.restrict (closedBall (a.1 : ComplexVec n) (2 * ε))).map (Prod.mk a)
  let A : Set ((t × Fin d) × ComplexVec n) := {y | y.2 ∈ closedBall (y.1.1 : ComplexVec n) (2 * ε)}
  let L := LinearMap.funLeft ℂ ℂ g
  have hLEval : ∀ (f : X → ℂ) y, L f y = f (σ y.1.1 y.1.2 y.2) := fun _ _ => rfl
  have hMeasureUniv : μ univ = ((t.card * d : ℕ) : ℝ≥0∞) * volume (closedBall (0 : ComplexVec n) (2 * ε)) := by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Measure.addHaar_closedBall_center, tsum_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
  have : IsFiniteMeasure μ := ⟨by
    rw [hMeasureUniv]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_closedBall_lt_top⟩
  have hA : μ Aᶜ = 0 := by
    simp only [μ, Measure.sum_apply_of_countable, (measurableEmbedding_prodMk_left _).map_apply]
    refine ENNReal.tsum_eq_zero.2 fun a => ?_
    rw [Measure.restrict_apply' measurableSet_closedBall]
    convert measure_empty (μ := (volume : Measure (ComplexVec n)))
    ext ζ
    simp [A]
  have hae : ∀ (P : (t × Fin d) × ComplexVec n → Prop) a, (∀ᵐ y ∂μ, P y) →
      ∀ᵐ ζ ∂volume.restrict (closedBall (a.1 : ComplexVec n) (2 * ε)), P (a, ζ) := fun P a h =>
    ae_of_ae_map measurable_prodMk_left.aemeasurable (ae_mono (Measure.le_sum _ a) h)
  have hinj : ∀ f ∈ V, (∀ᵐ y ∂μ, L f y = 0) → f = 0 := fun f hf h => hVanish57 f hf fun c i => by
    have h1 := ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall (hae _ (c, i) h)
    exact Measure.eqOn_open_of_ae_eq (f := f ∘ σ c i) (g := 0) h1 isOpen_ball
      ((hcont f hf c i).mono (ball_subset_ball (by linarith))) continuousOn_const
  let φ := L.domRestrict V
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun v hvZero =>
    Subtype.ext (hinj v v.2 (Eventually.of_forall fun y => congr_fun hvZero y))
  have hrange : φ.range = V.map L := LinearMap.range_domRestrict V L
  have hrank : Module.finrank ℂ (V.map L) = Module.finrank ℂ V := by
    rw [← hrange, LinearMap.finrank_range_of_inj hφ]
  have := hfin
  have hFinite : Module.Finite ℂ (V.map L) := Module.Finite.map V L
  have hW : V.map L ≠ ⊥ := by
    obtain ⟨f, hf, hfNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
    refine (Submodule.ne_bot_iff _).2 ⟨L f, Submodule.mem_map_of_mem hf, fun h => hfNe ?_⟩
    exact hinj f hf (Eventually.of_forall fun y => congr_fun h y)

  have hmem : ∀ F ∈ V.map L, MemLp F 2 μ ∧ (F =ᵐ[μ] 0 → F = 0) := by
    rintro F hF
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hF
    refine ⟨?_, fun h => by rw [hinj f hf h, map_zero]⟩
    have hLocalBound : ∀ a : t × Fin d, ∃ C, ∀ ζ ∈ closedBall (a.1 : ComplexVec n) (2 * ε), ‖f (σ a.1 a.2 ζ)‖ ≤ C := fun a =>
      (isCompact_closedBall _ _).exists_bound_of_continuousOn ((hcont f hf a.1 a.2).mono (hcb a.1))
    choose C hC using hLocalBound
    refine MemLp.of_bound ?_ (∑ a, |C a|) ((show ∀ᵐ y ∂μ, y ∈ A from mem_ae_iff.2 hA).mono fun y hy => ?_)
    · refine aestronglyMeasurable_sum_measure_iff.2 fun a =>
        (measurableEmbedding_prodMk_left (β := ComplexVec n) a).aestronglyMeasurable_map_iff.2 ?_
      exact ((hcont f hf a.1 a.2).mono (hcb a.1)).aestronglyMeasurable measurableSet_closedBall
    · rw [hLEval]
      exact (hC y.1 y.2 hy).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y.1)))
  obtain ⟨F, hFSpec, hint, y, hyA, hdim⟩ := hExtract2 _ μ A (V.map L) hFinite hW hA hmem
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hFSpec
  have hint' : ∑ a : t × Fin d, ∫⁻ ζ in closedBall (a.1 : ComplexVec n) (2 * ε), ‖f (σ a.1 a.2 ζ)‖ₑ ^ 2 ≤ 1 := by
    rw [lintegral_sum_measure, tsum_fintype] at hint
    refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) hint
    rw [(measurableEmbedding_prodMk_left (β := ComplexVec n) a).lintegral_map]
    rfl
  refine ⟨(Real.sqrt ballVolume : ℂ) • f, V.smul_mem _ hf, fun c ξ hξ => ?_, y.1.1, y.1.2, y.2, hyA, ?_⟩
  · have hle : ∑ i, ENNReal.ofReal (‖f (σ c i ξ)‖ ^ 2) * volume (ball ξ ε) ≤ 1 := by
      refine le_trans (b := ∑ i : Fin d, ∫⁻ ζ in closedBall (c : ComplexVec n) (2 * ε), ‖f (σ c i ζ)‖ₑ ^ 2) ?_
        (le_trans ?_ hint')
      · exact Finset.sum_le_sum fun i _ => (hLocalBound35 f hf c i ξ hξ).trans (by
          simp_rw [hsq]
          exact lintegral_mono_set (ball_subset_closedBall.trans' (ball_subset_ball' (by
            have := mem_ball.1 hξ; linarith))))
      · rw [Fintype.sum_prod_type]
        exact Finset.single_le_sum (f := fun c' : t => ∑ i : Fin d,
          ∫⁻ ζ in closedBall (c' : ComplexVec n) (2 * ε), ‖f (σ c' i ζ)‖ₑ ^ 2) (fun _ _ => bot_le) (Finset.mem_univ c)
    have hball : volume (ball ξ ε) = ENNReal.ofReal ballVolume := by
      rw [Measure.addHaar_ball_center, hValB, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    simp_rw [hball, ← ENNReal.ofReal_mul (sq_nonneg _)] at hle
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) hBallVolumePos.le, ENNReal.ofReal_le_one] at hle
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) hle
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hBallVolumePos.le, mul_comm]
  · rw [← hrank]
    refine hdim.trans (le_of_eq ?_)
    rw [measureReal_def, hMeasureUniv, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← hVolumeEq4, hLEval, Pi.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hBallVolumePos.le]
    field_simp
    push_cast
    ring

theorem finite_dim_section_bound : FiberPeakBoundFromL2PeakBound := by
  intro hCover hExtract2 n Δ K hK
  obtain ⟨ε, hε, t, htSub, hcov, hK', hΔ⟩ := exists_finite_ball_cover_avoiding_zeros hK
  refine ⟨cthickening (2 * ε) K, t.card * (volume (closedBall (0 : ComplexVec n) (2 * ε))).toReal /
    (volume (ball (0 : ComplexVec n) ε)).toReal, hK', ?_⟩
  intro X _ U V hU hVSub hfin hV hVK
  obtain ⟨-, -, hsplit, -⟩ := hCover.hAddition3 n X U hU
  have hs : ∀ c : t, ∃ σ : Fin U.indexWeight → ComplexVec n → X, (∀ i, U.IsLocalSection (ball (c : ComplexVec n) (3 * ε)) (σ i)) ∧
      ∀ ξ ∈ ball (c : ComplexVec n) (3 * ε), BijOn (fun i => σ i ξ) univ (U.stableLead ξ) := fun c =>
    hsplit _ isOpen_ball (convex_ball _ _) fun ξ hξ => hVSub ▸ hΔ c c.2 ξ hξ
  choose σ hσ hbij using hs
  have hdiff : ∀ f ∈ V, ∀ (c : t) i, DifferentiableOn ℂ (f ∘ σ c i) (ball (c : ComplexVec n) (3 * ε)) :=
    fun f hf c i => (hVK f hf).1 _ _ (hσ c i)
  have hsub : ∀ (c : ComplexVec n) ξ, ξ ∈ ball c ε → ball ξ ε ⊆ ball c (3 * ε) := fun c ξ hξ =>
    ball_subset_ball' (by have := mem_ball.1 hξ; linarith)
  obtain ⟨f, hfMem, hbound, c, i, ζ, hζ, hrank⟩ := finrank_le_peak_count hExtract2 hε t σ V hfin hV
    (fun f hf c i => (hdiff f hf c i).continuousOn)
    (fun f hf c i ξ hξ =>
      ((hCover.hyperbolic_inputs_hold.holomorphicDiscAlgebra n _ isOpen_ball).1 _ (hdiff f hf c i)).2 ξ ε hε (hsub c ξ hξ))
    (fun f hf h0 => (hVK f hf).2 fun x hx hxK => by
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hxK)
      obtain ⟨i, -, hi⟩ := (hbij ⟨c, hc⟩ (U.p x) (ball_subset_ball (by linarith) hxc)).surjOn ⟨hx, rfl⟩
      rw [← hi]
      exact h0 ⟨c, hc⟩ i _ (ball_subset_ball (by linarith) hxc))
  have hZetaBall : ζ ∈ ball (c : ComplexVec n) (3 * ε) := closedBall_subset_ball (by linarith) hζ
  obtain ⟨hSigmaMem3, hZetaSpec⟩ := (hσ c i).2.2 ζ hZetaBall
  refine ⟨f, hfMem, fun ξ hξ => ?_, σ c i ζ, hSigmaMem3, ?_, hrank⟩
  · obtain ⟨c', hc', hXiBall⟩ := mem_iUnion₂.1 (hcov hξ)
    have hb := hbij ⟨c', hc'⟩ ξ (ball_subset_ball (by linarith) hXiBall)
    rw [← hb.image_eq, finsum_mem_image hb.injOn, finsum_mem_univ, finsum_eq_sum_of_fintype]
    exact hbound ⟨c', hc'⟩ ξ hXiBall
  · rw [hZetaSpec]
    exact mem_cthickening_of_dist_le ζ c (2 * ε) K (htSub c c.2) (mem_closedBall.1 hζ)

end ArithmeticCore.MilnorWood2.Order
