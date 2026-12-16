/- Reading edition
Shows the quadratic forms at nearby chart points are comparable up to a factor 1+2η,
eventually and definably, and deduces a comparison bound along holomorphic discs at the
iterated scale.
-/

import P.SpecialPoints.L.LocalHolomorphicCharts

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.LocalChart
open PureShimura2 PureShimura2.Datum2 Matrix Complex Metric Filter Topology K FinitenessEstimates.encodedChartWitness
open FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2} (c : ThetaCoordinateChange D) {R b : ℕ}

def paddedTensor (u : ℝ) : Prop := ∀ v₀ v y, G c v₀ D.y₀ → G c v y → ‖v - v₀‖ ≤ u ∧ ∀ η : ℝ, u * ‖v - v₀‖ ≤ η → 2 * η ≤ 1 → ∀ x,
  x ⬝ᵥ D.twistedKillingForm y *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ x) ∧ x ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ x ≤ (1 + 2 * η) * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x)
theorem eventually_chart_bound : ∀ᶠ u in atTop, paddedTensor c u := by
  obtain ⟨K, -, h⟩ := compare_of_coordinate_dependence c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop (C + C)] with u l l' v₀ v y m m'
  refine ⟨(norm_sub_le _ _).trans ((add_le_add (hC _ m'.mem_hom_iff_intertwines) (hC _ m.mem_hom_iff_intertwines)).trans l'), fun η k k' => ?_⟩
  exact m'.point2 ▸ h v η (m.lexKey ▸ (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans k) (by linarith)
theorem map_four_eq_zero {s : Sc} [CompatibleData realOrder s] [DomainSizeBound s D 0] [K.smallCols ℝ s c.B 1] : PointedDifferentialAlgebra (s.affineLineGrading 99) (paddedTensor c) := by
  unfold paddedTensor
  exact predicate_bound_of_prod_unit s 99

theorem eqv_of_analyticOnNhd_ball {K : ℝ} (K0 : 0 < K) (h : paddedTensor c K) (β : ℂ → Vec2 D.n ℝ) (z : ℂ) (R : ℝ) (m : Set.MapsTo β (ball z R) D.X)
    (hAnalytic2 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R)) (t : ℂ) (ht : t ∈ ball z R) (l : K * K * (‖t - z‖ / R) ≤ 1 / 2) :
    H.Eqv D (1 + 2 * (K * K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  obtain ⟨a, ha, e⟩ := translateWitt (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := EntrywiseAnalyticAt.P.inv_of_admissible ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (inv_mulVec_mulVec_cancel ha.1 _).1
  have k := fun u hu => h _ _ _ (graph_of_mem FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem) (graph_of_mem (ha'.2 (β u) (m hu)))
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((LinearGroup.Ab.biquadratic_eval_difference_bounds c L.cayley_param_bijection L.lie_domain_chart_structure ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends F _).comp (hAnalytic2 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := K) d (fun u hu => by
    beta_reduce; rw [e']; exact mem_closedBall_iff_norm.2 (k u hu).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := eqv_automorphism_mulVec ha.1 (y := D.y₀) (y' := a⁻¹ *ᵥ β t) (κ := 1 + 2 * (K * K * (‖t - z‖ / R)))
    ((k t ht).2 _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) (by linarith))
  rwa [e, (inv_mulVec_mulVec_cancel ha.1 _).2] at this

open H (Eqv) in
theorem chain_of_normal {K : ℝ} (K0 : 0 < K) (h : ∀ (β : ℂ → Vec2 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      H.Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t)) {c : ℕ} (hc : 2 * K ≤ c) : AnalyticDiscComparison D c := fun β z R m hAnalytic2 t ht => by
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have hStepNorm : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [hStepNorm] at l hn ⊢
  have hNormWNonneg := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → H.Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact eqv_refl3
  | succ k ih =>
    have hSuccMulNormLe := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) hNormWNonneg
    have hKMulNormNonneg : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have hRadiusPos : 0 < r := by linarith
    have hOuterRadiusPos : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, hStepNorm]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (hAnalytic2.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ hRadiusPos]; linarith)
    rw [add_sub_cancel_left] at this
    have := eqv_trans2 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (eqv_of_le (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self hRadiusPos))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div hRadiusPos.ne', div_le_div_iff₀ hRadiusPos r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ hRadiusPos.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]


theorem comparison_of_size (h : isBoundedDatum D R) (l : A 208 R ≤ b) : AnalyticDiscComparison D b := by
  obtain ⟨c, a⟩ := small h
  have h' := bounded_datum_mono2 h (Setup6.standardProductBasis le_rfl (j := 106))
  have := everyAtom.real_equivalence_extension.hcLe3 h'.1
  have : DomainSizeBound (hcLe3 h'.1) D 0 := ⟨h'⟩
  have := coords_of_bounded_basis (s := hcLe3 h'.1) (j := 0) a
  have K0 : (0 : ℝ) < A 206 R := Nat.cast_pos.2 (Setup6.constantLift h.1 (a := 1) (by omega))
  refine chain_of_normal (mul_pos K0 K0) (eqv_of_analyticOnNhd_ball c K0 (real_eventual_of_bound (Setup6.hundred_le_lam h'.1 (j := 99)) (map_four_eq_zero c (s := hcLe3 h'.1)) (eventually_chart_bound c) (by rw [Setup6.A_comp_eq_add, Setup6.A_comp_eq_add]))) ?_
  exact_mod_cast (le_affineLineGrading_of_le (hcLe3 h.1) (2 * ((hcLe3 h.1).affineLineGrading 206 * (hcLe3 h.1).affineLineGrading 206)) 208).trans l
theorem comparisonBound_scale {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : AnalyticDiscDistortionBound (hxPolar F) := fun _ R _ h l => comparison_of_size h ((aLeM g (n := 99) (by omega) R).trans l)

end PureShimuraBounds2.ValuationMatrixBounds.LocalChart
