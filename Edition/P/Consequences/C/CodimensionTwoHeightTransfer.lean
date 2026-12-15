/- Reading edition
Shows that a valuation derivative witness forces some polynomial to have nonzero
evaluation and combines the supplied hypotheses to establish the codimension two height
transfer.
-/

module
public import P.Consequences.G.GenericFramesAndBaseLocusDimension
public import P.Consequences.S.SpecializationWithInvertedDenominator
public import P.Consequences.L.LocalDecompositionOfHeightDefect
public import P.Consequences.A.ArithmeticSmallnessClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial

namespace CodimensionTwoHeightTransfer
variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

theorem exists_aeval_ne_zero_of_witness (ω : importedLogForms ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} {ι' : Type} {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hno : ω.HasValuationDerivativeWitness o ξ σ)
    (hXiOne5 : ξ o = 1) : ∃ i, aeval ξ (σ i) ≠ 0 := by
  obtain ⟨i, w, -, hw⟩ := hno ⊤ o (fun _ => ValuationSubring.mem_top _) (by rw [hXiOne5]; exact one_ne_zero)
    (fun _ => ValuationSubring.mem_top _)
  refine ⟨i, fun h0 => ?_⟩
  have hx : (fun l => ξ l / ξ o) = ξ := by
    funext l
    rw [hXiOne5, div_one]
  have hFoldZero : ∀ w : List (Derivation k K K), w.foldr (fun D f => D f) (0 : K) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons D w ih => simp [List.foldr, ih]
  rw [hx, h0, hFoldZero, Valuation.map_zero] at hw
  exact absurd hw (not_le.2 zero_lt_one)

end CodimensionTwoHeightTransfer

open CodimensionTwoHeightTransfer in
theorem codimension_two_height_transfer : CodimensionTwoHeightTransfer := by
  intro hReductionInput hMainEstimate hInt hCos k _ _ r ι _ ρ hρ ω G hHomogeneousSpan hSchemeCriterion K _ _ o ξ hg ι' _ σ e hσ hKey hno ε hε
  classical
  obtain ⟨Φ⟩ := hReductionInput k r ι ρ hρ ω G hHomogeneousSpan hSchemeCriterion K o ξ hg
  obtain ⟨N, hPs⟩ := hMainEstimate k r ι ρ hρ ω K o ξ Φ ι' σ e hσ hno
  let goodIndices : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ ξ b ≠ 0
  have hIs : ∀ b ∈ goodIndices, ω.Small2 ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (σ i)))) := fun b hb => by
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.1 hb).2
    exact hInt k r ι ρ hρ ω K o ξ Φ hHomogeneousSpan b hb1 hb2 ι' σ (trdeg_add_two_le_frame_size ω hρ hg.1 Φ hKey hb1 hb2)
  obtain ⟨A₀, hA₀⟩ := hPs.add (importedLogForms.Small2.sum2 goodIndices hIs)
  obtain ⟨𝒢, h𝒢⟩ := hA₀ ε hε
  choose constOfDeg hC using h𝒢
  obtain ⟨i₀, hi₀⟩ := exists_aeval_ne_zero_of_witness ω hno hg.1.2.1
  choose denomPoly5 numerPoly homDegree hHomog31 hDenomNeZero6 hRatEq4 using fun g : K => exists_int_matrix_multiple (k := k) hg.2.1 hg.1.2.1 g
  let q : MvPolynomial (Fin (r + 1)) k := X o * (∏ b ∈ goodIndices, X b) * σ i₀ * ∏ g ∈ 𝒢, denomPoly5 g
  have hqhom : q.IsHomogeneous (1 + ∑ b ∈ goodIndices, 1 + e + ∑ g ∈ 𝒢, homDegree g) :=
    (((isHomogeneous_X k o).mul (IsHomogeneous.prod _ _ _ fun b _ => isHomogeneous_X k b)).mul (hσ i₀)).mul
      (IsHomogeneous.prod _ _ _ fun g _ => hHomog31 g)
  have hqNe : aeval ξ q ≠ 0 := by
    simp only [q, map_mul, map_prod, aeval_X, hg.1.2.1, one_mul]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b hb => (Finset.mem_filter.1 hb).2.2) hi₀)
      (Finset.prod_ne_zero_iff.2 fun g _ => hDenomNeZero6 g)
  obtain ⟨constA, boundFun, hc⟩ := hCos k r ι Unit ρ hρ ω G hHomogeneousSpan hSchemeCriterion (fun _ => q) (fun _ => ⟨_, hqhom⟩)
  refine ⟨q, _, |A₀| + N + e * |constA|, fun d => |constOfDeg d| + e * |boundFun d|, hqhom, hqNe, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  have hbc := ω.boundaryCount_nonneg z
  have hD := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hh := logHeight_nonneg z
  have hLogHeightNonneg := logHeight_nonneg fun i => aeval z (σ i)
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hAbsMulLe : A₀ * ω.boundaryCount2 z ≤ |A₀| * ω.boundaryCount2 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
  have hC' : constOfDeg (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      |constOfDeg (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have hErrNonneg : 0 ≤ (e : ℝ) * |constA| * ω.boundaryCount2 z := mul_nonneg (mul_nonneg e0 (abs_nonneg _)) hbc
  have hDiscTermNonneg : 0 ≤ (e : ℝ) * |boundFun (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (mul_nonneg e0 (abs_nonneg _)) (by linarith)
  have hAbsMulNonneg : 0 ≤ |A₀| * ω.boundaryCount2 z := mul_nonneg (abs_nonneg _) hbc
  have hNMulNonneg : 0 ≤ (N : ℝ) * ω.boundaryCount2 z := mul_nonneg (Nat.cast_nonneg _) hbc
  have hFieldTermNonneg : 0 ≤ |constOfDeg (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_nonneg (abs_nonneg _) (by linarith)
  have hEpsHeightNonneg : 0 ≤ ε * logHeight z := mul_nonneg hε.le hh
  by_cases hqz : aeval z q = 0
  · have hon : P.On2 fun _ : Unit => q := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hc F E z P hP hon with h | h
    · exact Or.inl h
    · right
      have h1 : constA * ω.boundaryCount2 z ≤ |constA| * ω.boundaryCount2 z := mul_le_mul_of_nonneg_right (le_abs_self _) hbc
      have h2 : boundFun (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
          |boundFun (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      have h3 : (e : ℝ) * logHeight z ≤
          e * (|constA| * ω.boundaryCount2 z + |boundFun (finrank ℚ F)| * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (by linarith) e0
      nlinarith
  · right
    have hzoNe : z o ≠ 0 := fun h0 => hqz (by simp only [q, map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (importedLogForms.RationalPoint2.Has2.satisfies_equations hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self hzoNe
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact aeval_normalized_eq_zero_of_generic ω hρ hg z hzρ hzoNe
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, aeval_smul_of_isHomogeneous7 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzoNe)) hqz
    obtain ⟨specialization, hSpecProp, hSpecEval⟩ := exists_point_of_specialization_ne ξ x hspec q hxq
    have hXiSpec : ∀ l, ξ l ∈ specialization.A ∧ specialization.val (ξ l) = x l := fun l => by simpa using hSpecEval (X l)
    have hk : ∀ c : k, algebraMap k K c ∈ specialization.A ∧ specialization.val (algebraMap k K c) = algebraMap k F c := fun c => by
      simpa using hSpecEval (C c)
    have hA : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p ∈ specialization.A := fun p => (hSpecEval p).1
    have hdvd : ∀ a, a ∣ q → (aeval ξ a)⁻¹ ∈ specialization.A := fun a ha => inv_aeval_mem_of_dvd specialization ξ hA hSpecProp ha hqNe
    have hScaledSpec : ∀ b ∈ goodIndices, ∀ p : MvPolynomial (Fin (r + 1)) k, aeval (fun l => ξ l / ξ b) p ∈ specialization.A ∧
        specialization.val (aeval (fun l => ξ l / ξ b) p) = aeval (fun l => x l / x b) p := by
      intro b hb p
      have hXibNe := (Finset.mem_filter.1 hb).2.2
      have hinv : (ξ b)⁻¹ ∈ specialization.A := by
        have := hdvd (X b) ((((Finset.dvd_prod_of_mem X hb).mul_left (X o)).mul_right (σ i₀)).mul_right _)
        simpa using this
      have hValInv : specialization.val (ξ b)⁻¹ = (x b)⁻¹ := by rw [val_inv6 specialization (hXiSpec b).1 hinv hXibNe, (hXiSpec b).2]
      have hy : ∀ l, ξ l / ξ b ∈ specialization.A ∧ specialization.val (ξ l / ξ b) = x l / x b := fun l => by
        refine ⟨by rw [div_eq_mul_inv]; exact specialization.A.mul_mem (hXiSpec l).1 hinv, ?_⟩
        rw [div_eq_mul_inv, mem_and_val_mul specialization (hXiSpec l).1 hinv, (hXiSpec l).2, hValInv, div_eq_mul_inv]
      obtain ⟨h1, h2⟩ := aeval_mem_and_val_aeval3 specialization hk _ (fun l => (hy l).1) p
      refine ⟨h1, ?_⟩
      rw [h2]
      exact congrArg (fun y => aeval y p) (funext fun l => (hy l).2)
    have hGensIn : ∀ g ∈ 𝒢, g ∈ specialization.A := fun g hg' => by
      have hinv := hdvd (denomPoly5 g) ((Finset.dvd_prod_of_mem denomPoly5 hg').mul_left _)
      have : g = aeval ξ (numerPoly g) * (aeval ξ (denomPoly5 g))⁻¹ := by rw [← hRatEq4 g, mul_inv_cancel_right₀ (hDenomNeZero6 g)]
      rw [this]
      exact specialization.A.mul_mem (hA _) hinv
    have hEvalNe : aeval x (σ i₀) ≠ 0 := fun h0 => hxq (by simp only [q, map_mul, h0, mul_zero, zero_mul])
    obtain ⟨T₀, S, c, hT₀, hS, hsplit⟩ := logHeight_eq_sum_local_terms ω σ hσ x hxo i₀ hEvalNe
    have hcMem : ∀ w ∈ S, c w ∈ goodIndices := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h0 => h2 ?_⟩
      simpa using hspec (X (c w)) (by simpa using h0)
    have hValLeOne : ∀ b ∈ goodIndices, ∀ w ∈ S.filter (fun w => c w = b), ∀ l, w (specialization.val (ξ l / ξ b)) ≤ 1 := by
      intro b hb w hw l
      obtain ⟨hwS, hFilterProp3⟩ := Finset.mem_filter.1 hw
      have := (hScaledSpec b hb (X l)).2
      simp only [aeval_X] at this
      rw [this, ← hFilterProp3]
      exact (hS w hwS).2.2.1 l
    have hValXi : ∀ l, specialization.val (ξ l) = x l := fun l => (hXiSpec l).2
    have hValEval : ∀ i, specialization.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => (hSpecEval (σ i)).2
    have ht₁ : (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (aeval x (σ i))) +
        ∑ w ∈ T₀, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (aeval x (σ i))) -
        N * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) =
        ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (specialization.val (ξ l))) ^ e / ⨆ i, v (specialization.val (aeval ξ (σ i)))) +
          ∑ w ∈ T₀, (Real.log ((⨆ l, w (specialization.val (ξ l))) ^ e / ⨆ i, w (specialization.val (aeval ξ (σ i)))) -
            N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      simp only [hValXi, hValEval, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    let localSums : Fin (r + 1) → ℝ := fun b =>
      ∑ w ∈ S.filter (fun w => c w = b), -Real.log (⨆ i, w (specialization.val (aeval (fun l => ξ l / ξ b) (σ i))))
    have ht₂ : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (c w)) (σ i))) = ∑ b ∈ goodIndices, localSums b := by
      rw [← Finset.sum_fiberwise_of_maps_to hcMem]
      refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun w hw => ?_
      have hFilterProp3 := (Finset.mem_filter.1 hw).2
      have hcb := fun p => (hScaledSpec b hb p).2
      rw [hFilterProp3]
      simp only [hcb]
    have hBound := hC (finrank ℚ F) F rfl specialization hGensIn (fun c => (hk c).1) _
      ⟨_, _, ⟨T₀, ht₁⟩, ⟨localSums, fun b hb => ⟨_, hValLeOne b hb, rfl⟩, ht₂.le⟩, le_rfl⟩
    have hValEqX : (fun l => specialization.val (ξ l)) = x := funext hValXi
    rw [hValEqX] at hBound
    have hLogNormLe : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.boundaryCount2 x := by
      have h := LocalHeightEstimates.sum_log_norm_le_boundary_count ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      exact e1.symm.le.trans (by convert h)
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hzoNe)
    have hLogHeightEq : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, aeval_smul_of_isHomogeneous7 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero hzoNe))
    have hCountEq : ω.boundaryCount2 x = ω.boundaryCount2 z := by
      rw [hxs]
      exact boundaryCount_smul ω z (inv_ne_zero hzoNe)
    rw [hhx, hCountEq] at hBound
    rw [hhx, hLogHeightEq] at hsplit
    rw [hCountEq] at hLogNormLe
    have hNLogNormLe : (N : ℝ) * ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ N * ω.boundaryCount2 z :=
      mul_le_mul_of_nonneg_left hLogNormLe (Nat.cast_nonneg _)
    nlinarith

end ArithmeticResults.LogCotangent2
