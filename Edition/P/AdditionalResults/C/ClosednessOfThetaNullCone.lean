/- Reading edition
Proves theta null vectors depend continuously on the period matrix. Uses compactness of
reduced matrices to show that closure points of the cone with enough nonzero coordinates
remain in the cone.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.F.FundamentalDomainReductionForTheta
import P.AdditionalResults.C.CompactnessOfReducedPeriodMatrices
import P.AdditionalResults.A.AnalyticParametrizationOfThetaNulls

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem continuousOn_thetaNullVector (g r : ℕ) : ContinuousOn (thetaNullVector r) {Ω : Matrix (Fin g) (Fin g) ℂ | CellAssignment Ω} := by
  let p : Matrix (Fin g) (Fin g) ℂ → SymParamSpace g := fun Ω => (0, fun s => Ω (Quot.out s).1 (Quot.out s).2)
  have c : Continuous p := continuous_const.prodMk (continuous_pi fun s => by fun_prop)
  have e : ∀ Ω, CellAssignment Ω → toMatrix3 (p Ω) = Ω := fun Ω h => by
    ext i j
    have : s((Quot.out s(i, j)).1, (Quot.out s(i, j)).2) = s(i, j) := Quot.out_eq _
    simp only [toMatrix3, p, of_apply]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b]
      exact h.1.apply _ _
  refine ((analyticOnNhd_thetaNullMap (g := g) (r := r)).continuousOn.comp c.continuousOn fun Ω h => ?_).congr fun Ω h => ?_
  · show CellAssignment (toMatrix3 (p Ω))
    rwa [e Ω h]
  · simp only [Function.comp_apply, scaledThetaVector, e Ω h, p, Complex.exp_zero, one_smul]

theorem mem_cone_of_mem_closure_reduced (d : 8 ∣ r) (z : r ≠ 0) {w : LayeredIndex (Fin g) r → ℂ}
    (h : w ∈ closure {y | ∃ (Ω : _) (c : ℂ), IsSiegelReduced Ω ∧ y = c • thetaNullVector r Ω}) (k : HoldsOnEveryCoset (w · ≠ 0)) : w ∈ thetaNullCone g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  obtain ⟨δ, δ₀, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
    have : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ b, w b ≠ 0 → 2 * δ ≤ ‖w b‖ := by
      refine Filter.eventually_all.2 fun b => ?_
      by_cases q : w b = 0
      · simp [q]
      · have : ∀ᶠ δ : ℝ in nhds 0, δ ≤ ‖w b‖ / 2 := eventually_le_nhds (half_pos (norm_pos_iff.2 q))
        filter_upwards [nhdsWithin_le_nhds this] with δ a _
        linarith
    exact (eventually_mem_nhdsWithin.and this).exists
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ g * (‖w‖ + δ) := ⟨_, rfl⟩
  have A₀ : 0 < A := by rw [hA]; positivity
  obtain ⟨C, hCPos, hCBound, hC⟩ := hCompact2 g d z (div_pos δ₀ A₀)
  have K : IsCompact ((fun q : ℂ × Matrix (Fin g) (Fin g) ℂ => q.1 • thetaNullVector r q.2) '' Metric.closedBall 0 A ×ˢ C) :=
    ((isCompact_closedBall 0 A).prod hCPos).image_of_continuousOn (continuous_fst.continuousOn.smul
      ((continuousOn_thetaNullVector g r).comp continuous_snd.continuousOn fun q a => hCBound _ a.2))
  have m := closure_minimal (s := Metric.ball w δ ∩ {y | ∃ (Ω : _) (c : ℂ), IsSiegelReduced Ω ∧ y = c • thetaNullVector r Ω}) ?_ K.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self δ₀, h⟩)
  · obtain ⟨⟨c, Ω⟩, a, rfl⟩ := m
    refine ⟨Ω, c, hCBound _ a.2, ?_, rfl⟩
    rintro rfl
    obtain ⟨b, -, n⟩ := k (fun _ => ⟨0, Nat.pos_of_ne_zero z⟩, fun _ => ⟨0, Nat.pos_of_ne_zero z⟩)
    simp at n
  rintro _ ⟨n, Ω, c, a, rfl⟩
  rw [mem_ball_iff_norm] at n
  have u : ‖c‖ * ‖thetaNullVector r Ω‖ ≤ ‖w‖ + δ := by
    rw [← norm_smul]
    linarith [norm_sub_norm_le (c • thetaNullVector r Ω) w]
  have v : ‖c‖ ≤ A := by
    have := mul_le_mul_of_nonneg_left (low d₂ z a.1.1) (norm_nonneg c)
    have := mul_le_mul_of_nonneg_left u (by positivity : (0 : ℝ) ≤ 2 ^ g)
    nlinarith
  refine ⟨(c, Ω), ⟨mem_closedBall_zero_iff.2 v, hC Ω a fun b => ?_⟩, rfl⟩
  obtain ⟨b', x, y⟩ := k b
  refine ⟨b', x, ?_⟩
  have a₁ := hδ b' y
  have a₂ := norm_le_pi_norm (c • thetaNullVector r Ω - w) b'
  have a₃ := norm_sub_norm_le (w b') ((c • thetaNullVector r Ω) b')
  rw [norm_sub_rev] at a₃
  rw [Pi.sub_apply] at a₂
  have a₄ : ‖(c • thetaNullVector r Ω) b'‖ ≤ A * ‖thetaNullVector r Ω b'‖ := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_right v (norm_nonneg _)
  exact (div_le_iff₀' A₀).2 (by linarith)

theorem closure_subset2 (d : 8 ∣ r) (z : r ≠ 0) {v} (h : v ∈ closure (thetaNullCone g r)) (k : HoldsOnEveryCoset (v · ≠ 0)) : v ∈ thetaNullCone g r := by
  have d₂ : 2 ∣ r := Dvd.dvd.trans (by norm_num) d
  have s : thetaNullCone g r ⊆ ⋃ M ∈ {M : End ℂ (LayeredIndex (Fin g) r → ℂ) | IsThetaMonomialAction M},
      M '' {y | ∃ (Ω : _) (c : ℂ), IsSiegelReduced Ω ∧ y = c • thetaNullVector r Ω} := by
    rintro _ ⟨Ω, c, a, -, rfl⟩
    obtain ⟨Ω', c', M, b, m, -, e⟩ := reduce d₂ z a
    exact Set.mem_biUnion m ⟨_, ⟨Ω', c * c', b, rfl⟩, by rw [e, map_smul, mul_smul]⟩
  have t := closure_mono s h
  rw [(finite_monomial_symmetries_card_le z).1.closure_biUnion] at t
  obtain ⟨M, m, t⟩ := Set.mem_iUnion₂.1 t
  obtain ⟨M', -, e⟩ := IsThetaMonomialAction.inv2 z m
  have e' : M (M' v) = v := by
    rw [← End.mul_apply, mul_eq_one_comm.1 e, End.one_apply]
  have q := image_closure_subset_closure_image M'.continuous_of_finiteDimensional ⟨v, t, rfl⟩
  rw [Set.image_image] at q
  simp only [← End.mul_apply, e, End.one_apply, Set.image_id'] at q
  exact e' ▸ IsThetaMonomialAction.map m _ (mem_cone_of_mem_closure_reduced d z q (IsThetaMonomialAction.denseNonvanishing_of_map m (by rwa [e'])))

end diagonalEqualizer.K.IsFormulaDefinable

end
