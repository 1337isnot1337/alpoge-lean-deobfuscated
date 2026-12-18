/- Reading edition
Assumes prime selection, presentation, discriminant, bounded presentation, and null
membership inputs. From them it proves a bounded weight normal height bound, then the
integral normal height bound, and a version from integer vanishing inputs. The name
`importedKappa29` is defined in this module, not imported. The name `hOperator` holds a
prime selection result in one proof and a prime selection input in another.
-/

module
public import P.Roth.S.SpecializedArithmeticRelationSystem
public import P.Roth.U.UniformPrimeSelectionConditions
public import P.Arithmetic.H.HeightConductorBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore

def importedKappa29 (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * totalSize N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem arithmetic_bound_of_prime_selection {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : UniformPrimeSelectionBound B) (hW : PrimeSelectionTransferFiveMulSq)
    (hP : MultiIndexPresentationBounds) (hD : MatrixDiscriminantHeightLowerBound) (hF : BoundedPresentationExistence cF) (hA : MultiIndexFinalNullMembership) : BoundedWeightNormalHeightBound (importedKappa29 B cF) := by
  intro N q d t u hN F _ _ hd matrixScaleBound hB T fI fF y hy c a J hc hSchemeCrit hHeightReindex haAux hLogLt hLogBound hLogHeightLe hValEq hvol hBound ξ hξ hOrth
  by_contra hcon
  push_neg at hcon
  have hOneLeD : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hCLarge, hcR, hdk, hKAux, hgk, hWeight⟩ := hP N q d t u hN hOneLeD
  obtain ⟨hD0, hD1⟩ := hD F q N matrixScaleBound
  have hTotalSizePos : 0 < totalSize N q d t u := by omega
  have hTotalSizeLeFiveSq : totalSize N q d t u ≤ 5 * totalSize N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B (5 * totalSize N q d t u ^ 2) := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * matrixDiscriminantHeight matrixScaleBound := ⟨_, rfl⟩
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have hOneLeFactor : (1 : ℝ) ≤ matrixDiscriminantHeight matrixScaleBound := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * matrixDiscriminantHeight matrixScaleBound ≤ J := by
    rw [importedKappa29, ← hQ] at hBound
    push_cast at hBound
    exact hBound
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * matrixDiscriminantHeight matrixScaleBound =
      Q * o + Q * matrixDiscriminantHeight matrixScaleBound + o + matrixDiscriminantHeight matrixScaleBound := by rw [ho]; ring
  have hONonneg : 0 ≤ o := by rw [ho]; positivity
  have hQLeQMulFactor : (Q : ℝ) ≤ Q * matrixDiscriminantHeight matrixScaleBound := le_mul_of_one_le_right hQNonneg hOneLeFactor
  have hDiscBound : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * matrixDiscriminantHeight matrixScaleBound := mul_le_mul_of_nonneg_left hD1 hQNonneg
  have hsum : (Q : ℝ) * o + Q * matrixDiscriminantHeight matrixScaleBound + o + matrixDiscriminantHeight matrixScaleBound ≤ J := e1 ▸ hJ'
  have hQMulFactorNonneg : 0 ≤ (Q : ℝ) * matrixDiscriminantHeight matrixScaleBound := mul_nonneg hQNonneg (by linarith only [hOneLeFactor])
  have hQONonneg : 0 ≤ (Q : ℝ) * o := mul_nonneg hQNonneg hONonneg
  have hQOLeJ : (Q : ℝ) * o ≤ J := by linarith only [hsum, hQMulFactorNonneg, hONonneg, hOneLeFactor]
  have hQLeJ : (Q : ℝ) ≤ J := by linarith only [hsum, hQLeQMulFactor, hQONonneg, hONonneg, hOneLeFactor]
  have hDiscLeJ : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by linarith only [hsum, hDiscBound, hQONonneg, hONonneg, hOneLeFactor]
  have hOLeJ : o ≤ J := by linarith only [hsum, hQONonneg, hQMulFactorNonneg, hOneLeFactor]
  obtain ⟨z, hZ, M, M₀, hMAux, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd matrixScaleBound hB T fI fF y hy c a J hc hSchemeCrit hHeightReindex haAux hLogLt hLogBound hLogHeightLe hValEq hvol (ho ▸ hOLeJ) ξ hξ hOrth hcon
  rw [← ho] at fd
  have hOperator := hO d (VariableIndex2 N q d (rankBound2 N t)) (RelationIndex2 N q d (rankBound2 N t)) (wittLength N q t + 1) (d + 1) (5 * totalSize N q d t u ^ 2) (hCLarge.trans hTotalSizeLeFiveSq)
    (hcR.trans hTotalSizeLeFiveSq) ((Nat.le_succ d).trans (hdk.trans hTotalSizeLeFiveSq)) (Nat.succ_pos _) (hKAux.trans hTotalSizeLeFiveSq) (hdk.trans hTotalSizeLeFiveSq)
  rw [← hQ] at hOperator
  obtain ⟨p, hp, σ, hSigmaSpec, hkp, hσ, hWBound⟩ := hW d (VariableIndex2 N q d (rankBound2 N t)) (RelationIndex2 N q d (rankBound2 N t)) (wittLength N q t + 1) (d + 1) (totalSize N q d t u) Q Q
    hTotalSizePos hOperator F hd J z (presentationRelations N q d t (𝓞 F) matrixScaleBound hZ M M₀ hMAux j₁ j₂) alternatingVariable2 (shiftedSlotDegree N q d t u)
    (variableWeightBound N q d t c' h') (slotHeightSeq N q d t u h') (presentationNormProduct2 z matrixScaleBound M M₀) hQLeJ hDiscLeJ (fun l => ⟨fd.size l, fd.weight l⟩)
    (fun i => ⟨hWeight _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hQNonneg).trans hQOLeJ, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.sum_product_of_injective_placement j (by omega)).1, (fd.sum_product_of_injective_placement j (by omega)).2.1,
      (fd.sum_product_of_injective_placement j (by omega)).2.2⟩) fd.ne fd.small
  have hNoDivisor : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ presentationNormProduct2 z matrixScaleBound M M₀) → False := fun h1 h2 => hSigmaSpec (h1.trans h2)
  have hPNotDvdM : ¬ (p : ℤ) ∣ M := fun h => hNoDivisor h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hPNotDvdMZero : ¬ (p : ℤ) ∣ M₀ := fun h => hNoDivisor h ((dvd_mul_left _ _).mul_right _)
  have hDetConstCoeffNeZero : ∀ i f, (σ i (matrixScaleBound f).det).coeff 0 ≠ 0 := fun i f =>
    HeightElimination.coeff_ne_zero2 (hσ (matrixScaleBound f).det) (fun h => hNoDivisor h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hOneLeD p hkp (𝓞 F) σ matrixScaleBound hZ M M₀ hMAux j₁ j₂ fd.hCountLe5 fd.hjNe6 hPNotDvdM hPNotDvdMZero hDetConstCoeffNeZero
    c' h' fd.hcRange fd.hb
  have hz := hWBound _ hmem
  have up := HeightElimination.coeff_ne_zero2 (hσ (z VariableIndex2.energy)) (fun h => hNoDivisor h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hGCoeffNeZero := HeightElimination.coeff_ne_zero2 (hσ (z VariableIndex2.g)) (fun h => hNoDivisor h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hOneFourCoeffNeZero := HeightElimination.coeff_ne_zero2 (hσ (z VariableIndex2.oneFour)) (fun h => hNoDivisor h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, HeightElimination.ev_frobenius_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (hGCoeffNeZero i)))) (pow_ne_zero _ (pow_ne_zero _ (hOneFourCoeffNeZero i)))) hz

theorem annihilator_bound_of_prime_selection {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : UniformPrimeSelectionBound B) (hW : PrimeSelectionTransferFiveMulSq)
    (hP : MultiIndexPresentationBounds) (hD : MatrixDiscriminantHeightLowerBound) (hF : BoundedPresentationExistence cF) (hA : MultiIndexFinalNullMembership) (hR : NormalHeightFromBoundedWeights) :
    IntegralNormalHeightBound (kappa30_2 (importedKappa29 B cF)) :=
  hR _ (arithmetic_bound_of_prime_selection hO hW hP hD hF hA)

theorem annihilator_bound_of_integer_vanishing {B importedBlockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : uniformIntegerVanishing B) (hO : numberFieldVanishingReduction importedBlockSize)
    (hOperator : PrimeSelectionOfIntegerVanishing) (hW : PrimeSelectionTransferFiveMulSq) (hP : MultiIndexPresentationBounds) (hD : MatrixDiscriminantHeightLowerBound) (hF : BoundedPresentationExistence cF)
    (hA : MultiIndexFinalNullMembership) (hR : NormalHeightFromBoundedWeights) : IntegralNormalHeightBound (kappa30_2 (importedKappa29 (blockPrimeSelectionBound B importedBlockSize) cF)) :=
  annihilator_bound_of_prime_selection (hOperator B importedBlockSize hB hO) hW hP hD hF hA hR

end ArithmeticCore.Roth2.Subspace2
