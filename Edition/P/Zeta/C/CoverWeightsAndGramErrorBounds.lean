/- Reading edition
Establishes bounds for height parameters, restricted schemes, weighted sums and Gram
perturbations, and proves compatibility of matrix combinations with reduction to smaller
exponents.
-/

module

public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.G.GatheredRowAndSumNormBounds
public import P.Zeta.T.TopModulusProfileSizeBounds
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CoverEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem height_approximation_of_le (E : ZeroDensityData2 L) {m r r' q : ℕ} (h : E.AdmissibleModulus m r q) (hr : r' ≤ r) : E.AdmissibleModulus m r' q :=
  ⟨h.1, le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right E.p.1.P.prop.pos hr)) h.2.1, h.2.2⟩

theorem modulus_le_top (E : ZeroDensityData2 L) {m r q : ℕ} (h : E.AdmissibleModulus m r q) : (q : ℝ) ≤ E.top := by
  have hUpsilonPos : 0 < E.Υ := pow_pos E.p.1.P.prop.pos _
  rcases h.2.2 with h' | h'
  · exact_mod_cast (Nat.le_mul_of_pos_right q hUpsilonPos).trans h'
  · exact_mod_cast h'.le

open Classical in
theorem fibre_sum_le_total_size (E : ZeroDensityData2 L) (f : DepthProfile L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.classMass f V ≤ E.total_layout_size_le f := by
  unfold classMass total_layout_size_le
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

def levelIndicator3 (f : DepthProfile L) : WeightProfile L := fun τ j k => if k < f τ j then 1 else 0

theorem weight_level_indicator (E : ZeroDensityData2 L) (f : DepthProfile L) : E.weight3 (levelIndicator3 f) = E.weightLevelSet f := by
  funext τ k μ
  unfold weight3 weightLevelSet levelIndicator3
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem norm_from_zero_finset_box_sum_le2 {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (ZeroEstimates.PrimeDivisors.normFromZero_boxAdd_le _ _).trans (add_le_add le_rfl ih)

theorem norm_transfer_gather_sum_le : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, Uniform2 (X i)) →
      norm2 (E.S.reduce2 (E.combinedOutput a q X)) ≤ Fintype.card ν * (2 * E.Z ^ 2) := by
  obtain ⟨c₁, h₁⟩ := ExistenceBounds.norm_rows_sq_le_self_pairing_add (L := L)
  obtain ⟨c₂, h₂⟩ := ExistenceBounds.profile_self_pairing_le_cube (L := L)
  refine ⟨c₁ + c₂, fun E hE ν _ _ m a q _ X ha hX => ?_⟩
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hT : (E.sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [E.sc.hundred_le_T])
  have hi : ∀ i, norm2 (E.ℛ.evalOrZero (a i) (q i) (X i)) ≤ 2 * E.Z ^ 2 := by
    intro i
    rw [← ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
    have hsq := h₁ E (hE.mono (by omega)) m (q i) (a i) (X i) (ha i) (hX i)
    have hg := h₂ E (hE.mono (by omega)) m (a i) (ha i).2.2.2.1 (ha i).2.2.1
    have h0 := normOf_nonneg (E.restrictedGather (a i) (q i) (X i))
    have hZCubeAddOneLe : E.Z ^ 3 + 1 ≤ (2 * E.Z ^ 2) ^ 2 := by nlinarith
    nlinarith
  rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]
  unfold combinedOutput
  refine (norm_from_zero_finset_box_sum_le2 _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hi i).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ]

theorem matrix_companion_eq_of_le (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {r r' : ℕ} (hr : r' ≤ r) {q' : ℕ}
    (W : SampleDomain → ResidueVector E.w.D q') {q : ι → ℕ} (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (i : ι) (o : SampleDomain)
    (h : E.upper_companion r W o = E.matrixCombine G r X i o) : E.upper_companion r' W o = E.matrixCombine G r' X i o := by
  funext d
  have hd := congrArg (ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r'))) (congrFun h d)
  simpa [upper_companion, matrixCombine, coordReduce, Finset.sum_apply, map_sum, map_zsmul, map_intCast,
    ZMod.cast_mul (pow_dvd_pow E.P hr), ZMod.cast_intCast (pow_dvd_pow E.P hr)] using hd

theorem matrix_companion_congr (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q q' : ι → ℕ}
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (X' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)) (i : ι) (o : SampleDomain)
    (h : ∀ j, G i j ≠ 0 → E.upper_companion r (X j) o = E.upper_companion r (X' j) o) : E.matrixCombine G r X i o = E.matrixCombine G r X' i o := by
  unfold matrixCombine
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : G i j = 0
  · simp [hj]
  · rw [h j hj]

theorem col_eq_row_or_none_of_ne_zero {μ : Type} [DecidableEq μ] {G : Matrix (Option μ) (Option μ) ℤ} (hG : G = 1 ∨ G = augmentedMatrix6 μ)
    (i j : Option μ) (h : G i j ≠ 0) : j = i ∨ j = none := by
  rcases hG with rfl | rfl
  · by_contra hc
    push_neg at hc
    exact h (Matrix.one_apply_ne (Ne.symm hc.1))
  · unfold augmentedMatrix6 at h
    split_ifs at h with h'
    · rcases h' with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'.2
    · exact absurd rfl h

theorem singleton_identity_companion (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (i : Option Empty) (ω : SampleDomain) :
    E.matrixCombine 1 r (fun _ : Option Empty => X) i ω = E.upper_companion r X ω := by
  cases i with
  | some e => exact e.elim
  | none =>
    have hd : (default : Option Empty) = none := rfl
    simp [matrixCombine, Fintype.sum_option, hd]

theorem gram_le_of_close_approximants (E : ZeroDensityData2 L) {κ k : ℕ} {N : ℝ} (hN : N ≤ E.Z ^ κ) (x y x' y' : E.S.R.F)
    (hx : dist x x' ≤ (E.Z ^ (k + κ + 4))⁻¹) (hy : dist y y' ≤ (E.Z ^ (k + κ + 4))⁻¹)
    (hnx : norm2 x ≤ N * (2 * E.Z ^ 2)) (hny : norm2 y' ≤ N * (2 * E.Z ^ 2))
    (h : pairing2 x' y' ≤ (E.Z ^ (k + κ + 4))⁻¹) : pairing2 x y ≤ (E.Z ^ k)⁻¹ := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  set ε := (E.Z ^ (k + κ + 4))⁻¹
  set C := N * (2 * E.Z ^ 2)
  have e1 : pairing2 x y ≤ pairing2 x y' + C * ε := by
    have := abs_le.1 (abs_inner_sub_le_norm_mul_dist x y y')
    nlinarith [normOf_nonneg x, dist_nonneg (x := y) (y := y')]
  have e2 : pairing2 x y' ≤ pairing2 x' y' + C * ε := by
    have h' := abs_inner_sub_le_norm_mul_dist y' x x'
    rw [inner_comm y' x, inner_comm y' x'] at h'
    have := abs_le.1 h'
    nlinarith [normOf_nonneg y', dist_nonneg (x := x) (y := x')]
  have hC : 1 + 2 * C ≤ E.Z ^ κ * E.Z ^ 4 := by
    have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    have : C ≤ E.Z ^ κ * (2 * E.Z ^ 2) := mul_le_mul_of_nonneg_right hN (by positivity)
    have h4 : 1 + 4 * E.Z ^ 2 ≤ E.Z ^ 4 := by
      have hz2 : 10000 ≤ E.Z ^ 2 := by nlinarith
      rw [show E.Z ^ 4 = E.Z ^ 2 * E.Z ^ 2 by ring]
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ E.Z ^ κ)
    nlinarith
  have hε : ε = (E.Z ^ k)⁻¹ / (E.Z ^ κ * E.Z ^ 4) := by
    simp only [ε]
    rw [pow_add, pow_add]
    ring
  calc pairing2 x y ≤ pairing2 x' y' + 2 * C * ε := by linarith
    _ ≤ ε + 2 * C * ε := by linarith
    _ = (E.Z ^ k)⁻¹ * (1 + 2 * C) / (E.Z ^ κ          * E.Z ^ 4) := by rw [hε]; ring
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hC (by        positivity)

theorem scaled_error_le_beta_inv_pow (E : ZeroDensityData2 L) (k : ℕ) (hcR : k + 8 ≤ E.depth6) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hOneLeBeta : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) E.width_params_exist.1.2.2.2.1
  have he0 := E.sc.tPowInvPos
  have hScaledErrorLeOne : E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ 1 := by
    have h1 : E.Z ^ (k + 6) ≤ E.sc.T ^ (k + 6) := pow_le_pow_left₀ (by linarith) hZT _
    have h2 : E.sc.T ^ (k + 8) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ (by linarith) hcR
    have h3 : E.sc.e * E.sc.T ^ E.depth6 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ (k + 6) ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ (k + 6) := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 8) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.depth6 := by gcongr
      _ ≤ 1 := h3
  have hInvPowEq3 : (E.Z ^ (k + 3))⁻¹ = E.Z ^ 3 / E.Z ^ (k + 6) := by
    rw [show k + 6 = (k + 3) + 3 by omega, pow_add E.Z (k + 3) 3,
      div_mul_cancel_right₀ (by positivity : E.Z ^ 3 ≠ 0)]
  rw [hInvPowEq3]
  have hpos : 0 < E.Z ^ (k + 6) := by positivity
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ 1 / E.Z ^ (k + 6) := by
    rw [le_div_iff₀ hpos]; linarith [hScaledErrorLeOne]
  calc E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ 1 / E.Z ^ (k + 6) * (E.g.β * E.Z ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (by positivity))
    _ = E.g.β * (E.Z ^ 3 / E.Z ^ (k + 6)) := by ring

theorem card_mul_error_le_beta_inv_pow (E : ZeroDensityData2 L) (k : ℕ) (hβ : 1 ≤ E.g.β) :
    (E.siteImage.card : ℝ) * (2 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hcard := SliceDecomposition.reps_card_le_Z_sq E
  have hInvPowEq3 : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ k)⁻¹ / E.Z ^ 3 := by rw [pow_add, mul_inv, div_eq_mul_inv]
  rw [hInvPowEq3]
  have h1 : (E.siteImage.card : ℝ) * 2 ≤ E.Z ^ 3 := by nlinarith
  have hInvZPowPos : 0 < (E.Z ^ k)⁻¹ := by positivity
  rw [show (E.siteImage.card : ℝ) * (2 * (E.g.β * ((E.Z ^ k)⁻¹ / E.Z ^ 3))) =
    E.g.β * (E.Z ^ k)⁻¹ * ((E.siteImage.card : ℝ) * 2 / E.Z ^ 3) by ring]
  have h2 : (E.siteImage.card : ℝ) * 2 / E.Z ^ 3 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  exact le_trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) hInvZPowPos.le)) (le_of_eq (mul_one _))

theorem restricted_scheme_le (E : ZeroDensityData2 L) (f : DepthProfile L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    SliceDecomposition.restrictScheme E f A τ j ≤ f τ j := by
  simp only [SliceDecomposition.restrictScheme]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem restricted_scheme_eq_zero_of_le (E : ZeroDensityData2 L) (f : DepthProfile L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    (hj : E.index7 ≤ j) : SliceDecomposition.restrictScheme E f A τ j = 0 := by
  simp only [SliceDecomposition.restrictScheme]
  rw [if_neg (fun h => absurd h.1 (by omega))]

end ZetaTheory.ZeroDensityData2.CoverEstimates

end
