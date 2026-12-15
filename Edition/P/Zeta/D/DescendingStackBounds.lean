/- Reading edition
Computes the sum of r − l as a binomial coefficient, bounds distances of box sums, and
shows descending weighted stacks preserve Witt-type input bounds with (r+1)² growth and
unselected factor at most √(r³) times.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.P.PathApproximationStability
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums
public import P.ZeroEstimates.I.IndependentFiltrationBoxSums

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.DescendingStackBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.Filter ZetaTheory.GradedFlag ZetaTheory.DefectVanishesOn

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem sum_sub_index_eq_choose_two (r : ℕ) :
    ∑ l : Fin (r + 1), ((r - (l : ℕ) : ℕ) : ℝ) = (((r + 1).choose 2 : ℕ) : ℝ) := by
  have h : ∑ l : Fin (r + 1), (r - (l : ℕ)) = (r + 1).choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => r - l) (r + 1)]
    have h1 := Finset.sum_range_reflect (fun l => l) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.choose_two_right]
  exact_mod_cast h

private theorem choose_two_mul_two_eq (r : ℕ) : (((r + 1).choose 2 : ℕ) : ℝ) * 2 = r * (r + 1) := by
  have h1 : (r + 1).choose 2 = ∑ i ∈ Finset.range (r + 1), i := by
    rw [Finset.sum_range_id, Nat.choose_two_right]
  have h2 : (r + 1).choose 2 * 2 = (r + 1) * r := by
    rw [h1, Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  have h3 : ((((r + 1).choose 2 * 2 : ℕ)) : ℝ) = (((r + 1) * r : ℕ) : ℝ) := by rw [h2]
  push_cast at h3
  linarith

private theorem dist_finset_box_sum_le_sum_dist8 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem fixed_and_first_moment_zero_smul {Γ : Type} {Z : SampleDomain → Γ} {a : w.A.M.F} (h : PrimeCoordinates.Invariant2 Z a ∧ a.mean2 = 0) (c : ℝ≥0) :
    PrimeCoordinates.Invariant2 Z (c • a) ∧ (c • a).mean2 = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [Filtration2.degree_smul, h.2, mul_zero]

private theorem finset_box_sum_zero7 {ι : Type} (s : Finset ι) : coneSum s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact MetricCone.box_zero 0

theorem descendingStack_wittInputs {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) {r : ℕ} (hr1 : 1 ≤ r) {q : ℕ} [NeZero q]
    {y : StructuralData w (Box fun _ : σ => q)} {R D o : ℝ} (hSizePos2 : 0 ≤ R) (hD0 : 0 ≤ D) (hONonneg : 0 ≤ o)
    (hR : ((r : ℝ) + 1) ^ 2 * (R + 1) ≤ S₁)
    (hD : ((r : ℝ) + 1) ^ 2 * (D + S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (descendingWeightedStack r y) (((r : ℝ) + 1) ^ 2 * (R + δ))
      (((r + 1).choose 2 : ℕ) * D + ((r : ℝ) + 1) ^ 2 * S₁ ^ 6 * Real.log S) (((r : ℝ) + 1) ^ 2 * (o + δ)) := by
  have hS := hr.hHundredLe7
  have hS₁ := hr.hBase3
  have hRCondition := hr.hScaleLe10
  have hδ1 := hr.hInvLeOne
  have hSOnePos : (0 : ℝ) < S₁ := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans (one_div_nonneg.2 hSOnePos.le) hr.lo_le2
  have hOneDivSLeDelta : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le hSOnePos hRCondition) hr.lo_le2
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hSOnePowMulLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogSNonneg
  have hOneLeR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  set n : ℝ := (r : ℝ) + 1 with hn
  set C : ℝ := (((r + 1).choose 2 : ℕ) : ℝ) with hTensorRewrite
  have hTwiceCEqRN : C * 2 = r * n := choose_two_mul_two_eq r
  have hCNonneg : 0 ≤ C := Nat.cast_nonneg _
  have hNNonneg : 0 ≤ n := by linarith
  have hrn : (r : ℝ) ≤ n := by linarith
  have hCLeNSq : C ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hrn hNNonneg]
  have hn2 : n + 1 ≤ n ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ n by linarith) hNNonneg]
  have hn1 : 1 ≤ n ^ 2 := by linarith
  have hrLeNSq : (r : ℝ) ≤ n ^ 2 := by linarith
  have hR' : n ^ 2 * R + n ^ 2 ≤ S₁ := by linarith [hR]
  have hD' : n ^ 2 * D + n ^ 2 * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by linarith [hD]
  have hNSqLeS : n ^ 2 ≤ S₁ := by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) hSizePos2]
  set c : Fin (r + 1) → ℝ≥0 := fun l => (((r - (l : ℕ) : ℕ)) : ℝ≥0) with hc
  have hcR : ∀ l, (c l : ℝ) = ((r - (l : ℕ) : ℕ) : ℝ) := fun l => NNReal.coe_natCast _
  have hc0 : ∀ l, (0 : ℝ) ≤ c l := fun l => (c l).2
  have hLeR2 : ∀ l, (c l : ℝ) ≤ r := fun l => by rw [hcR]; exact_mod_cast Nat.sub_le _ _
  have hcs : ∑ l, (c l : ℝ) = C := by simp only [hcR]; exact sum_sub_index_eq_choose_two r
  have hcard : ((Finset.univ : Finset (Fin (r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hnR := mul_le_mul_of_nonneg_right hn1 hSizePos2
  have hNMulDBound := mul_le_mul_of_nonneg_right hn1 hD0
  have hNMulAuxBound := mul_le_mul_of_nonneg_right hn1 hSOnePowMulLogNonneg
  have hRLeS : R ≤ S₁ := by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n ^ 2) hSizePos2]
  have hDLeSDivBillion : D ≤ S / 10 ^ 9 := by linarith
  have hSDivBillionLeS : S / 10 ^ 9 ≤ S := by linarith
  have hSmulBounds : ∀ l, HasUniformPathApproximation (y.smul (c l)) (c l * R + δ) (c l * D + S₁ ^ 6 * Real.log S) (c l * o + δ) :=
    fun l => smul_compatibility hr (c l) (by linarith [hLeR2 l]) hRLeS hDLeSDivBillion h
  show HasUniformPathApproximation (comap2 (stageBoxEquiv σ r q) (TransferCertificate.uniform_fibers_equiv _) (StructuralData.stack fun l : Fin (r + 1) => StructuralData.smul (c l) y)) _ _ _
  apply pathApprox_comap
  intro X hX
  have hU := (nondegenerate_family_iff (E := fun l ω => X ω l)).1 hX
  choose u hu hdu using fun l => hSmulBounds l _ (hU.1 l)
  obtain ⟨ω, hΛ⟩ := hr.output
  have hSPowSeventyLeLambda : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, hVCondition, hVBound, -⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hS hOneDivSLeDelta hδ1 Finset.univ (by rw [hcard]; linarith)
    (u := u) (R := fun l => (c l : ℝ) * R + δ) (B := fun l => (c l : ℝ) * D + S₁ ^ 6 * Real.log S)
    (fun l _ => hu l)
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((hLeR2 l).trans hrLeNSq) hSizePos2])
    (fun l _ => by linarith [mul_le_mul_of_nonneg_right ((hLeR2 l).trans hrLeNSq) hD0]) hSPowSeventyLeLambda
  have hSumScaledREq : ∑ l, ((c l : ℝ) * R + δ) = C * R + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hsB : ∑ l, ((c l : ℝ) * D + S₁ ^ 6 * Real.log S) = C * D + n * (S₁ ^ 6 * Real.log S) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  have hso : ∑ l, ((c l : ℝ) * o + δ) = C * o + n * δ := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hcs, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hSumScaledREq, hsB, hcard] at hVCondition
  refine ⟨v, hVCondition.mono ?_ ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hCLeNSq hSizePos2, mul_le_mul_of_nonneg_right hn2 hDeltaNonneg]
  · have h5 : (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 6 := by
      have hTwoHundredThousandLePow : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
      calc (2 * 10 ^ 5 : ℝ) * S₁ ≤ S₁ ^ 5 * S₁ := mul_le_mul_of_nonneg_right hTwoHundredThousandLePow hSOnePos.le
        _ = S₁ ^ 6 := by ring
    have hCRAddNDeltaAddOneLeSOne : C * R + n * δ + 1 ≤ S₁ := by
      linarith [mul_le_mul_of_nonneg_right hCLeNSq hSizePos2, mul_le_mul_of_nonneg_left hδ1 hNNonneg]
    have hk : 2 * 10 ^ 5 * (C * R + n * δ + 1) ≤ r * S₁ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right hOneLeR (by positivity : (0 : ℝ) ≤ S₁ ^ 6)]
    have hk' := mul_le_mul_of_nonneg_left hk (mul_nonneg hNNonneg hLogSNonneg)
    have e : n ^ 2 * S₁ ^ 6 * Real.log S = n * (S₁ ^ 6 * Real.log S) + n * Real.log S * (r * S₁ ^ 6) := by
      rw [hn]; ring
    linarith
  · change dist v (coneSum Finset.univ fun l => (StructuralData.smul (c l) y).Y fun o => X o l) ≤ _
    have hd := dist_finset_box_sum_le_sum_dist8 Finset.univ u fun l => (StructuralData.smul (c l) y).Y fun o => X o l
    have hd' : ∑ l, dist (u l) ((StructuralData.smul (c l) y).Y fun o => X o l) ≤ C * o + n * δ := by
      rw [← hso]; exact Finset.sum_le_sum fun l _ => hdu l
    calc _ ≤ dist v (coneSum Finset.univ u) + dist (coneSum Finset.univ u)
          (coneSum Finset.univ fun l => (StructuralData.smul (c l) y).Y fun o => X o l) := dist_triangle _ _ _
      _ ≤ δ + (C * o + n * δ) := add_le_add hVBound (hd.trans hd')
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hCLeNSq hONonneg, mul_le_mul_of_nonneg_right hn2 hDeltaNonneg]

theorem unselectedFactor_descendingStack_le (r : ℕ) {q : ℕ} [NeZero q] (y : StructuralData w (Box fun _ : σ => q)) :
    familyNorm (descendingWeightedStack r y) ≤ Real.sqrt ((r : ℝ) ^ 3) * familyNorm y := by
  have hy0 : 0 ≤ familyNorm y := by
    unfold familyNorm
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : SampleDomain → Box (fun _ : σ × Fin (r + 1) => q), Uniform2 X
  · obtain ⟨X, hX⟩ := hex
    have hX' : Uniform2 fun ω => stageBoxEquiv σ r q (X ω) :=
      nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv _) X hX
    have hU := (nondegenerate_family_iff (E := fun l ω => stageBoxEquiv σ r q (X ω) l)).1 hX'
    have hx : ∀ l : Fin (r + 1),
        PrimeCoordinates.Invariant2 (fun ω => stageBoxEquiv σ r q (X ω) l)
          ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l) ∧
        ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l).mean2 = 0 :=
      fun l => fixed_and_first_moment_zero_smul ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (r + 1),
        PrimeCoordinates.Invariant2 (fun ω => stageBoxEquiv σ r q (X ω) l) (0 : w.A.M.F) ∧ (0 : w.A.M.F).mean2 = 0 :=
      fun l => ⟨fun g _ => action_zero g, Filtration2.first_moment_eq_zero2⟩
    have hb := (independent_boxSum_identities w.A hU.2 hx hx0).1
    rw [finset_box_sum_zero7] at hb
    rw [unselectedFactor_eq_normFromZero _ X hX]
    change norm2 (coneSum Finset.univ fun l : Fin (r + 1) =>
      (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l) ≤ _
    have hScaledDistSqLe : ∀ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l) 0 ^ 2 ≤
          (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) * familyNorm y ^ 2 := by
      intro l
      have e1 : dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l) 0 =
          ((r - (l : ℕ) : ℕ) : ℝ) * familyNorm y := by
        have hs := MetricCone.normOf_smul (((r - (l : ℕ) : ℕ) : ℝ≥0)) (y.Y fun ω => stageBoxEquiv σ r q (X ω) l)
        rw [NNReal.coe_natCast] at hs
        rw [unselectedFactor_eq_normFromZero y _ (hU.1 l)]
        exact hs
      rw [e1]
      have hc0 : (0 : ℝ) ≤ ((r - (l : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hLeR2 : ((r - (l : ℕ) : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le _ _
      have hn2 : 0 ≤ familyNorm y ^ 2 := sq_nonneg _
      have : ((r - (l : ℕ) : ℕ) : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) ≤ (r : ℝ) * ((r - (l : ℕ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLeR2 hc0
      nlinarith
    have hsum : ∑ l : Fin (r + 1),
        dist ((((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l) 0 ^ 2 ≤
        (r : ℝ) ^ 3 * familyNorm y ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => hScaledDistSqLe l).trans ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sub_index_eq_choose_two]
      have hC := choose_two_mul_two_eq r
      have hn2 : 0 ≤ familyNorm y ^ 2 := sq_nonneg _
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have key : (r : ℝ) * (((r + 1).choose 2 : ℕ) : ℝ) ≤ (r : ℝ) ^ 3 := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; simp
        · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
          have e : (r : ℝ) * ((((r + 1).choose 2 : ℕ) : ℝ) * 2) = (r : ℝ) * ((r : ℝ) * (r + 1)) := by rw [hC]
          have hp : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
          nlinarith
      exact mul_le_mul_of_nonneg_right key hn2
    have hRCubeNonneg : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
    calc norm2 (coneSum Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l)
        ≤ |dist (coneSum Finset.univ fun l : Fin (r + 1) =>
          (((r - (l : ℕ) : ℕ) : ℝ≥0)) • y.Y fun ω => stageBoxEquiv σ r q (X ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt ((r : ℝ) ^ 3 * familyNorm y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((r : ℝ) ^ 3) * familyNorm y := by rw [Real.sqrt_mul hRCubeNonneg, Real.sqrt_sq hy0]
  · have h0 : familyNorm (descendingWeightedStack r y) = 0 := by
      unfold familyNorm
      simp [hex]
    rw [h0]
    positivity

end ZetaTheory.DefectVanishesOn.DescendingStackBounds
