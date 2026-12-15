/- Reading edition
Proves that harmonic theta pairings separate nonzero polynomials of bounded degree at a
sufficiently large level, using linear substitutions of variables and transfer along
symplectic reduction steps.
-/

import P.AbelianHeights.T.ThetaSectionSumDefinitions
import P.AbelianHeights.W.WeightedSectionSumVanishing
import P.AbelianHeights.G.GridToGlobalPolynomialBound
import P.AbelianHeights.T.ThetaTailEstimate
import P.AbelianHeights.M.ModularThetaFormInterfaces
import P.Periods.T.ThetaNormBoundsAndSiegelReduction
import P.Periods.T.ThetaChangesAlongPeriodTransformations
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial Complex
open scoped Nat

def separationLevel (g n : ℕ) : ℕ :=
  4 * (HarmonicSeparation.thetaLevelThreshold4 g ((g + g) * n) + HarmonicSeparation.degreePowerBound (g + g) n + n + 1)

open ArithmeticCore.V.Vojta in
theorem separationLevel_le_iterate {G : ℕ → ℕ} (h : Good G) (g n : ℕ) : separationLevel g n ≤ G^[50] (g + n) := by
  set b := g + n
  have hg : ∀ i, g ≤ G^[i] b := fun i => (Nat.le_add_right g n).trans (h.le_growth_iterate i b)
  have hn : ∀ i, n ≤ G^[i] b := fun i => (Nat.le_add_left n g).trans (h.le_growth_iterate i b)
  have hc : ∀ i c, c ≤ 1000 → c ≤ G^[i + 2] b := fun i c hc =>
    hc.trans ((h.thousand_le_iterate b).trans (h.iterate_growth_le_tower (by omega) le_rfl))
  have h1 : g + g ≤ G^[3] b := h.val_add_le (hg 2) (hg 2)
  have h2 : (g + g) * n ≤ G^[4] b := h.val_prod_le_add (h.up h1 le_rfl) (hn 3)
  have h3 : g + (g + g) * n ≤ G^[5] b := h.val_add_le (hg 4) h2
  have h4 : g + (g + g) * n + 4 ≤ G^[6] b := h.val_add_le h3 (hc 3 4 (by norm_num))
  have h5 : 4 * (g + (g + g) * n + 4) ≤ G^[7] b := h.val_prod_le_add (hc 4 4 (by norm_num)) h4
  have hEight : 2 ^ (4 * (g + (g + g) * n + 4)) ≤ G^[8] b := h.two_pow_le_growth h5
  have h7 : (g + 1)! ≤ G^[4] b := h.factorial_le_growth (h.val_add_le (hg 2) (hc 0 1 (by norm_num)))
  have hCutoffLe : HarmonicSeparation.thetaLevelThreshold4 g ((g + g) * n) ≤ G^[9] b := by
    unfold HarmonicSeparation.thetaLevelThreshold4
    exact h.val_prod_le_add hEight (h.up h7 (by omega))
  have hThree : n + 1 ≤ G^[3] b := h.val_add_le (hn 2) (hc 0 1 (by norm_num))
  have hFourLe : (n + 1) * (g + g) ≤ G^[4] b := h.val_prod_le_add hThree h1
  have hGridLe : HarmonicSeparation.degreePowerBound (g + g) n ≤ G^[5] b := by
    unfold HarmonicSeparation.degreePowerBound
    exact h.twice_pow_le (h.up hThree (by omega)) hFourLe
  have h12 := h.val_add_le hCutoffLe (h.up hGridLe (by omega))
  have h13 := h.val_add_le h12 (hn 10)
  have hFour := h.val_add_le h13 (hc 9 1 (by norm_num))
  have hPowLe := h.val_prod_le_add (hc 10 4 (by norm_num)) hFour
  unfold separationLevel
  exact h.up hPowLe (by norm_num)

namespace HarmonicSeparation

variable {g : ℕ}

def SeparatesPolynomialsOfDegreeLE (n M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : ThetaCharacteristic g M × ThetaCharacteristic g M, harmonicPairing τ c P ≠ 0

theorem total_degree_aeval_le_of_degree_le_one12 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial σ ℂ) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (d i) (hf i)

theorem eval_aeval8 {σ ι : Type} (f : σ → MvPolynomial ι ℂ) (x : ι → ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem aeval_aeval9 {σ ι κ : Type} (f : σ → MvPolynomial ι ℂ) (h : ι → MvPolynomial κ ℂ) (P : MvPolynomial σ ℂ) :
    aeval h (aeval f P) = aeval (fun i => aeval h (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

def linearSubstitution4 (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  aeval (fun j => ∑ i, X i * C (A i j)) P

theorem specializeLeft_mul (A B : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    linearSubstitution4 B (linearSubstitution4 A P) = linearSubstitution4 (B * A) P := by
  rw [linearSubstitution4, linearSubstitution4, linearSubstitution4, aeval_aeval9]
  refine congrArg (fun f => aeval f P) (funext fun j => ?_)
  simp only [map_sum, map_mul, aeval_X, aeval_C, algebraMap_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem specializeLeft_one (P : MvPolynomial (Fin g) ℂ) : linearSubstitution4 1 P = P := by
  rw [linearSubstitution4]
  convert aeval_X_left_apply P
  simp [Matrix.one_apply]

theorem totalDegree_specializeLeft_le (A : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Fin g) ℂ) :
    (linearSubstitution4 A P).totalDegree ≤ P.totalDegree := by
  refine total_degree_aeval_le_of_degree_le_one12 _ (fun j => ?_) P
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

theorem separates_of_step (hL : ThetaTransformationExists) {n M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M)
    {Ω W : Matrix (Fin g) (Fin g) ℂ} (hPos22 : sourceSiegel Ω) (st : PeriodLatticeRealization.ForwardStep Ω W) (hW : SeparatesPolynomialsOfDegreeLE n M W) :
    SeparatesPolynomialsOfDegreeLE n M Ω := by
  obtain ⟨T, f, rfl, hf⟩ := st.exists_correspondence
  obtain ⟨hOmegaProp, -, κ, hκ⟩ := hf Ω hPos22
  obtain ⟨s, -, -, hs⟩ := hL g M hM h4 T
  obtain ⟨A, hA⟩ := hs Ω (f Ω) κ hPos22 hOmegaProp hκ
  have hKappaNe : κ ≠ 0 := hκ.1
  have hDetNeZero : A.det ≠ 0 := by
    intro h
    have h' := hA.det
    rw [h, zero_pow (by norm_num)] at h'
    exact hKappaNe (pow_eq_zero_iff (by norm_num) |>.mp h'.symm)
  intro P hP hIndexWeightEq
  have hP' : linearSubstitution4 A P ≠ 0 := by
    intro h0
    apply hP
    have := congrArg (linearSubstitution4 A⁻¹) h0
    rwa [specializeLeft_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDetNeZero), specializeLeft_one,
      linearSubstitution4, map_zero] at this
  obtain ⟨c', hc'⟩ := hW _ hP' ((totalDegree_specializeLeft_le A P).trans hIndexWeightEq)
  obtain ⟨c₁, e₁⟩ := s.surjective c'.1
  obtain ⟨c₂, e₂⟩ := s.surjective c'.2
  have hph : ∀ b, s.phase b ≠ 0 := fun b h0 => by
    have := s.hPhasePow b
    rw [h0, zero_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne'))] at this
    exact zero_ne_one this
  refine ⟨(c₁, c₂), ?_⟩
  rw [hA.harmonic]
  show κ ^ 2 * s.phase c₁ * s.phase c₂ * harmonicPairing (f Ω) (s.map c₁, s.map c₂) (linearSubstitution4 A P) ≠ 0
  have hc : (s.map c₁, s.map c₂) = c' := by rw [e₁, e₂]
  rw [hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hKappaNe) (hph _)) (hph _)) hc'

theorem separates_of_reduced (hI : WeightedSumVanishes) (hG : GridToGlobalBound) (hT : ThetaTailBound) {n M : ℕ} (hM : 0 < M)
    (hSizeLe25 : separationLevel g n ≤ M) {W : Matrix (Fin g) (Fin g) ℂ} (hWs : sourceSiegel W) (hW : PeriodLatticeRealization.IsSiegelReduced3 W) :
    SeparatesPolynomialsOfDegreeLE n M W := by
  intro P hP hIndexWeightEq
  by_contra imported_bound_spec
  push_neg at imported_bound_spec
  have hMNeR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMNeC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMLarge : HarmonicSeparation.thetaLevelThreshold4 g ((g + g) * n) + HarmonicSeparation.degreePowerBound (g + g) n + n + 1 ≤ M := by
    unfold separationLevel at hSizeLe25
    omega
  set Q : MvPolynomial (Fin g ⊕ Fin g) ℂ :=
    aeval (fun j : Fin g => C ((M : ℂ)⁻¹) * (X (Sum.inl j) + C I * X (Sum.inr j))) P with hQ
  have hEvalQ : ∀ y : Fin g ⊕ Fin g → ℝ, eval (fun i => (y i : ℂ)) Q =
      polyAtComplexPoint P (fun j => y (Sum.inl j) / M) (fun j => y (Sum.inr j) / M) := fun y => by
    rw [hQ, eval_aeval8, polyAtComplexPoint]
    refine congrArg (fun x => eval x P) (funext fun j => ?_)
    simp only [map_mul, map_add, eval_C, eval_X, ofReal_div, ofReal_natCast]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hQDeg : Q.totalDegree ≤ n := by
    refine (total_degree_aeval_le_of_degree_le_one12 _ (fun j => ?_) P).trans hIndexWeightEq
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by simp)
  obtain ⟨j, hj⟩ := Finite.exists_max fun j : Fin g ⊕ Fin g → Fin (n + 1) =>
    ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖
  set m := ‖eval (fun i => ((j i : ℕ) : ℂ)) Q‖ with hm
  set gb : ℝ := (HarmonicSeparation.degreePowerBound (g + g) n : ℝ) with hRewrite20
  have hbound := hG (Fin g ⊕ Fin g) n Q m hQDeg hj
  simp only [Fintype.card_sum, Fintype.card_fin] at hbound
  have hF : ∀ x x' : Fin g → ℝ, ‖polyAtComplexPoint P x x'‖ ≤ m * gb * (1 + M * (∑ i, |x i| + ∑ i, |x' i|)) ^ ((g + g) * n) :=
    fun x x' => by
      have h := hbound (Sum.elim (fun i => M * x i) fun i => M * x' i)
      rw [hEvalQ] at h
      simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_sum_type, abs_mul, Nat.abs_cast] at h
      have e1 : (fun i => (M : ℝ) * x i / M) = x := funext fun i => by field_simp
      have e2 : (fun i => (M : ℝ) * x' i / M) = x' := funext fun i => by field_simp
      rw [e1, e2, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at h
      exact h
  have hjLt : ∀ i, (j i : ℕ) < M := fun i => by have := (j i).isLt; omega
  set a : Fin g → Fin M := fun i => ⟨j (Sum.inl i), hjLt _⟩
  set a' : Fin g → Fin M := fun i => ⟨j (Sum.inr i), hjLt _⟩
  set v : Fin g → ℝ := fun i => ((a i : ℕ) : ℝ) / M
  set v' : Fin g → ℝ := fun i => ((a' i : ℕ) : ℝ) / M
  have hRatioAbs : ∀ b : Fin g → Fin M, (∀ i, (b i : ℕ) ≤ n) → ∀ i, |((b i : ℕ) : ℝ) / M| ≤ 1 := fun b hb i => by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hM)]
    have := hb i
    exact_mod_cast (by omega : (b i : ℕ) ≤ M)
  have hAuxJ := hRatioAbs a fun i => Nat.lt_succ_iff.mp (j (Sum.inl i)).isLt
  have hv' := hRatioAbs a' fun i => Nat.lt_succ_iff.mp (j (Sum.inr i)).isLt
  obtain ⟨hsum, htail⟩ := hT g ((g + g) * n) M W (polyAtComplexPoint P) (m * gb) v v' hW (by omega) hAuxJ hv' hF
  have h0 : weightedThetaSeries3 M W (polyAtComplexPoint P) v v' = 0 := hI g M W P hM hWs imported_bound_spec a a'
  rw [weightedThetaSeries3, hsum.tsum_eq_add_tsum_ite 0] at h0
  have hlead : weightedSectionTerm M W (polyAtComplexPoint P) v v' 0 =
      eval (fun i => ((j i : ℕ) : ℂ)) Q * (thetaExpTerm W 0 v * thetaExpTerm W 0 v') := by
    have := hEvalQ fun i => ((j i : ℕ) : ℝ)
    simp only [ofReal_natCast] at this
    simp [weightedSectionTerm, v, v', a, a', this, mul_assoc]
  rw [hlead, add_eq_zero_iff_eq_neg] at h0
  have hθ : 0 < ‖thetaExpTerm W 0 v * thetaExpTerm W 0 v'‖ := by
    rw [norm_pos_iff, thetaExpTerm, thetaExpTerm]
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hle : m * ‖thetaExpTerm W 0 v * thetaExpTerm W 0 v'‖ ≤ m * gb * Real.exp (-M) * ‖thetaExpTerm W 0 v * thetaExpTerm W 0 v'‖ := by
    have := congrArg norm h0
    rw [norm_mul, norm_neg] at this
    rw [hm, this]
    exact htail
  have hgb : gb * Real.exp (-M) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h1 : (gb : ℝ) + 1 ≤ M := by
      have : HarmonicSeparation.degreePowerBound (g + g) n + 1 ≤ M := by omega
      rw [hRewrite20]
      exact_mod_cast this
    linarith [Real.add_one_le_exp (M : ℝ)]
  have hm0 : m = 0 := by
    have hmn : 0 ≤ m := norm_nonneg _
    by_contra hNonzero
    have hmPos : 0 < m := lt_of_le_of_ne hmn (Ne.symm hNonzero)
    have h2 : m ≤ m * gb * Real.exp (-M) := le_of_mul_le_mul_right hle hθ
    have h3 := mul_lt_mul_of_pos_left hgb hmPos
    linarith
  apply hP
  refine MvPolynomial.funext fun z => ?_
  have h := hbound (Sum.elim (fun i => M * (z i).re) fun i => M * (z i).im)
  rw [hm0, zero_mul, zero_mul, norm_le_zero_iff, hEvalQ] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [map_zero, ← h, polyAtComplexPoint]
  refine congrArg (fun x => eval x P) (funext fun i => ?_)
  have e1 : (M : ℝ) * (z i).re / M = (z i).re := by field_simp
  have e2 : (M : ℝ) * (z i).im / M = (z i).im := by field_simp
  rw [e1, e2, mul_comm I, Complex.re_add_im]

theorem harmonic_separation_of_inputs (hL : ThetaTransformationExists) (hI : WeightedSumVanishes) (hG : GridToGlobalBound) (hT : ThetaTailBound) :
    HarmonicSeparation separationLevel := by
  intro g n _
  refine ⟨by unfold separationLevel; positivity, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
  have hle : separationLevel g n ≤ M := Nat.le_of_dvd hM hdvd
  have h4 : 4 ∣ M := (dvd_mul_right 4 _).trans hdvd
  obtain ⟨W, hWr, hchain⟩ := PeriodLatticeRealization.exists_reduced_reachable hτ
  clear hy
  revert hτ
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hWs => separates_of_reduced hI hG hT hM hle hWs hWr
  | head st _ ih => exact fun hPos22 => separates_of_step hL hM h4 hPos22 st (ih (st.siegelProof hPos22))

end HarmonicSeparation

open HarmonicSeparation in
theorem harmonic_separation (hL : ThetaTransformationExists) : HarmonicSeparation separationLevel :=
  harmonic_separation_of_inputs hL weightedSectionSum_vanishes_holds gridToGlobalBound_holds thetaTailBound_holds

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
