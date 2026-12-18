/- Reading edition
Establishes computability of the many auxiliary numeric bounds in the theta height
pipeline, such as discriminant overheads, orbit indices, sampling degrees and length
bounds, by unfolding definitions and composing computable arithmetic.
-/

import P.Periods.C.ComputableThetaLengthBoundFormulas

namespace PeriodLatticeRealization

open Bound3 Computable2.tailComplementSum

open private computable_combinedSystemBound_of_dimension from P.Periods.R.RootsOfUnityHeightRescaling

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem computable_corrected_bound (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => exists_power_series_correction (e k) n := by
    obtain ⟨f, hf, hFEq⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, exists_power_series_correction, hFEq]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => exists_power_series_correction (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem computable_logNumeratorSupport : Computable boundedListsTotalLength := list_nat_sum (map computable_height_coefficient_lists (list_length2 .snd))

theorem computable_field_degree_overhead : Computable fieldDegreeHeightOverhead := by
  unfold fieldDegreeHeightOverhead
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem computable_orbit_index_bound (hk : Computable k) : Computable fun x => thetaSectionDimBound (g x) (N x) (k x) := by
  unfold thetaSectionDimBound
  fun_prop

theorem computable_admissible_parameter (hk : Computable k) : Computable fun x => jetCountBound (k x) (g x) (N x) := by
  unfold jetCountBound
  fun_prop

theorem computable_extension_degree_bound (hd : Computable d) : Computable fun x => thetaExtensionDegreeBound (g x) (N x) (d x) := by
  unfold thetaExtensionDegreeBound
  fun_prop

theorem computable_sampling_height_factor (hd : Computable d) : Computable fun x => thetaSamplingHeightFactor (g x) (N x) (d x) := by
  have hk := computable_projectionBound.comp hg hN
  unfold thetaSamplingHeightFactor thetaHeightMultiplier
  exact add (mul hd (add (add (mul (add (computable_admissible_parameter hg hN hk) (.const 1)) hk) (.const 1))
    (computable_field_degree_overhead.comp hd))) (.const 1)

theorem computable_height_bound_input (hr : Computable r) : Computable fun x => thetaHeightBoundInput (g x) (N x) (r x) := by
  have hk := computable_projectionBound.comp hg hN
  unfold thetaHeightBoundInput
  exact add (add (add (add (computable_admissible_parameter hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem computable_sampling_degree (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => thetaSamplingDegree (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * relationDegree2 (g x) (N x) := by
    unfold relationDegree2
    fun_prop
  unfold thetaSamplingDegree
  exact add ((computable_corrected_bound he).comp hk (computable_height_bound_input hg hN hr)) this

theorem computable_support_adjusted_bound (hd : Computable d) (hk : Computable k) :
    Computable fun x => thetaSupportAdjustedBound (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold thetaSupportAdjustedBound
  exact add hk (mul (add (.const 1) hk)
    (pow (computable_orbit_index_bound hg hN (add (.const 1) (computable_logNumeratorSupport.comp this))) (.const 2)))

theorem computable_lower_length_bound (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => thetaLowerLengthBound e C (g x) (N x) (d x) := by
  refine computable_support_adjusted_bound hg hN hd ?_
  obtain ⟨r, hr, hREq⟩ : ∃ r, Computable r ∧ ∀ x, thetaSamplingHeightFactor (g x) (N x) (d x) = r x :=
    ⟨_, computable_sampling_height_factor hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, hcSpec⟩ : ∃ c, Computable c ∧ ∀ x, thetaLogHeightComparisonBound (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := thetaLogHeightComparisonBound) (HeightConstants.computable_log_height_comparison.comp computable_combinedSystemBound_of_dimension) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, hDEq⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, thetaSamplingDegree (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_sampling_degree (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (thetaHeightBoundInput (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_corrected_bound he).comp .snd ((computable_height_bound_input hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      thetaSectionDimBound (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_orbit_index_bound hg hN (list_nat_sum (map (computable_list_range4 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, hSEq⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, list_nat_sum (map (h := fun x n => C x.2 n) (computable_list_range4 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [thetaSamplingSumBound, hREq, hcSpec, hDEq, eT, em, hSEq]
  fun_prop

theorem computable_extension_adjusted_bound (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => thetaExtensionAdjustedBound e C (g x) (N x) (d x) := by
  have level := computable_extension_degree_bound hg hN hd
  unfold thetaExtensionAdjustedBound
  exact add (computable_lower_length_bound hg hN he hC level) level

end PeriodLatticeRealization
