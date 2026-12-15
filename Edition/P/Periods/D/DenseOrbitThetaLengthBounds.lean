/- Reading edition
Shows dense theta orbits contain points of large height, derives lower length bounds from
origin height bounds built from matrix height estimates, and assembles computable theta
length bounds.
-/

import P.Periods.D.DiscriminantBoundFromSmallHeights
import P.Periods.C.ComputableThetaBoundComponents
import P.Periods.T.ThetaRatioDescentAndBoundTransfer
import P.Periods.E.ExplicitThetaTangentHeightComparison

namespace PeriodLatticeRealization

open Transcendence.K Bound3 HeightFunctions MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem DenseThetaOrbit.exists_large_height_in_dense_orbit {L : Type} [Field L] [NumberField L] (o : DenseThetaOrbit g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < thetaSectionDimBound g N (1 + boundedListsTotalLength (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := exists_finset_roots (boundedIntLists ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := exists_independent_theta_coordinates o.siegelProof N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.hEvalZero7 hN N₀ hom.rename_isHomogeneous (k := 1 + boundedListsTotalLength B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.hMatchesClass j
  obtain ⟨l, hl, l₀, root⟩ := exists_bounded_annihilating_list (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((mul_height_ratio_le (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_le_three_pow_of_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem ThetaOriginHeightBound.lower_length_bound (h : ThetaOriginHeightBound g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    LogHeightBoundedByThetaHeight g N d (thetaSupportAdjustedBound g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.exists_large_height_in_dense_orbit g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.logHeight_le_quadratic_orbit_bound N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have hNonneg52 := k.nonneg2
  unfold thetaSupportAdjustedBound
  generalize thetaSectionDimBound g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem origin_height_bound_of_matrix_bounds {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, MatrixHeightBound k (e k) (C k))
    (theta_height_bound : ThetaTangentHeightBound g N (thetaLogHeightComparisonBound g N)) (N₀ : N ≠ 0) (hN : Even N) : ThetaOriginHeightBound g N d (thetaSamplingSumBound e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (thetaHeightBoundInput g N (thetaSamplingHeightFactor g N d))) := (le_sum_map_range (C k) hn.le).trans
    (le_sum_map_range (fun k => ((List.range (bound (e k) (thetaHeightBoundInput g N (thetaSamplingHeightFactor g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := le_sum_map_range (fun k => thetaSamplingDegree (e k) g N (thetaSamplingHeightFactor g N d)) hk
  have hr : thetaSamplingHeightFactor g N d = d * (thetaHeightMultiplier g N + fieldDegreeHeightOverhead d) + 1 := rfl
  unfold thetaSamplingSumBound
  generalize (List.map (fun k => thetaSamplingDegree (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize thetaSamplingHeightFactor g N d = r at hS hW hr ⊢
  generalize thetaLogHeightComparisonBound g N = c at theta_height_bound ⊢
  have hNonneg52 := k.nonneg2
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.logHeight_le_quadratic_orbit_bound N₀ hN hd (m := thetaSectionDimBound g N W)
  obtain ⟨F, _, _, f, x, hF, hFData, hx⟩ := exists_small_discr_field_of_heights hd (by positivity) low
  generalize fieldDegreeHeightOverhead d = A at hFData hr
  have rep (j) : LatticeDescription (o.i.comp f) (x j) (trivialAbelianVariety N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, hKappa, q⟩ := o.hMatchesClass j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero hKappa ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.shiftConsistent_nsmul hN N₀ (hW hF)).height_bound_of_dense
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add hFData (Nat.cast_le.2 (hS hF hn))) theta_height_bound o.siegelProof N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.zero_smul_eq_thetaNull ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (thetaSectionDimBound g N W) = m at this ⊢
  generalize thetaHeightMultiplier g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

theorem computable_theta_length_bounds : ComputableThetaLengthBounds := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, MatrixHeightBound k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (origin_height_bound_of_matrix_bounds h (theta_tangent_height_bound hN four) N₀ even).lower_length_bound g₀ N₀ even
    exact ⟨main d, fun hN2 h => (main _ (.trans (by decide) hN2) h).denseThetaOrbitBound_of_lower N₀ hN2 rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨computable_lower_length_bound .fst hN he hC hd, computable_extension_adjusted_bound .fst hN he hC hd⟩

end PeriodLatticeRealization
