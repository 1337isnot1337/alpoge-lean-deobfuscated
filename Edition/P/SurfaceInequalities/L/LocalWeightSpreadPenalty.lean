/- Reading edition
Relates local model witnesses to defect bounds, shows defects are nonnegative, bounds the
spread penalty between zero and three times its input, and assembles local weight and
degree-difference estimates.
-/

import P.SurfaceInequalities.G.GoodReductionAtAlmostAllPlaces
import P.SurfaceInequalities.L.LocalSpreadWeightDegreeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.IsAdmissible8

open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurveData

theorem defect_bound_of_regular_model {F : Type} [Field F] {C : SmoothCurveData F} {O : ValuationSubring F} {ν : ℕ}
    (h : HasBoundedNodalModel C O ν) : HasModelWithSingularMass C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, ‹_›, t, i, fun _ => 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => Or.inl rfl⟩
  · have := (Set.encard_le_encard (s := (T : Set _)) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem defect_bound_nonneg {F : Type} [Field F] {C : SmoothCurveData F} {O : ValuationSubring F} {s : ℝ}
    (h : HasModelWithSingularMass C O s) : 0 ≤ s := by
  obtain ⟨_, 𝒳, _, t, i, m, -, -, -, h⟩ := h
  simpa using h F (Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem spread_penalty_bounds {g : ℕ} (hg : 2 ≤ g) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ rescalingBound g s ∧ rescalingBound g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold rescalingBound
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · have h0 : 0 < 12 * s := by linarith
    rw [sub_nonneg, div_le_iff₀ h0, sub_le_comm, le_div_iff₀ h0]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]⟩

theorem local_weight_bounds2 : LocalSpreadWeightBounds := fun F _ _ C l hg => by
  have : (2 : ℝ) ≤ C.genus2 := by exact_mod_cast hg
  have b : ∀ x ∈ insert (2 * C.genus2 - 2 : ℝ)
      (rescalingBound C.genus2 '' {s | HasModelWithSingularMass C (l.valuation F).valuationSubring s}), 0 ≤ x := by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    exacts [by linarith, (spread_penalty_bounds hg (defect_bound_nonneg hs)).1]
  have h1 : localSpreadWeight C l ≤ (2 * C.genus2 - 2 : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    exact csInf_le ⟨0, b⟩ (Or.inl rfl)
  have h2 : ∀ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s → localSpreadWeight C l ≤ rescalingBound C.genus2 s := fun s hs =>
    csInf_le ⟨0, b⟩ (Or.inr ⟨s, hs, rfl⟩)
  refine ⟨Real.sInf_nonneg b, ?_, h2⟩
  obtain t | ⟨ν, hν, t⟩ := weight_eq_top_or_exists_witness C l
  · rwa [cappedLocalBound, t, ENat.mul_top (by simp), min_eq_left le_top, ENat.toNat_coe]
  · rw [show cappedLocalBound C l = min (2 * C.genus2 - 2) (3 * ν) by
      rw [cappedLocalBound, t, ← ENat.toNat_coe (min _ _), Nat.mono_cast.map_min, Nat.cast_mul, Nat.cast_ofNat], Nat.cast_min]
    exact le_min h1 ((h2 ν (defect_bound_of_regular_model hν)).trans (by exact_mod_cast (spread_penalty_bounds hg ν.cast_nonneg).2))

theorem degree_difference_discriminant_bound (f : ReductionIndexSupportAndVanishing) (h : DegreeGapBoundOfLocalWeights) : DegreeGapLocalWeightBound := fun g d ε hg hε => by
  obtain ⟨A, hA⟩ := h g d 2 (ε / 2) hg le_rfl (half_pos hε)
  refine ⟨A, fun F _ _ C hd e => ?_⟩
  obtain ⟨f1, f2⟩ := f F C
  choose r hr hr' using fun l : HeightOneSpectrum (𝓞 F) => Real.lt_sInf_add_pos (Set.insert_nonempty
    (2 * C.genus2 - 2 : ℝ) (rescalingBound C.genus2 '' {s | HasModelWithSingularMass C (l.valuation F).valuationSubring s})) (half_pos hε)
  have h1 := hA F C f1.toFinset r hd e (fun l hl => (f2 l).1 (by simpa using hl)) fun l _ =>
    e ▸ (hr l).imp Eq.ge fun ⟨s, hs, t⟩ => ⟨s, hs, t.le⟩
  have h2 : ∑ l ∈ f1.toFinset, (r l + ε / 2) * Real.log (Ideal.absNorm l.asIdeal) ≤
      ∑ l ∈ f1.toFinset, (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (by linarith [show r l < localSpreadWeight C l + ε / 2 from hr' l]) (Real.log_natCast_nonneg _)
  have h3 : 0 ≤ ε * Real.log |(discr F : ℝ)| :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  rw [← finsum_mem_eq_finite_toFinset_sum (fun l => (localSpreadWeight C l + ε) * Real.log (Ideal.absNorm l.asIdeal)) f1] at h2
  push_cast at h1
  change _ ≤ _ + ∑ᶠ l ∈ {l | nodeSupport2 C l ≠ 0}, _ + _
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.IsAdmissible8
