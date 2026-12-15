/- Reading edition
Combines pair local sum inequalities, local logarithmic Jacobian bounds, chart descent
hypotheses, and elementary linear error-absorption lemmas to prove the atlas height
inequality with explicit growth and error parameters.
-/

module
public import P.Arithmetic.A.AtlasLocalLogJacobianBounds
public import P.Arithmetic.B.BigSectionValuationFacts
public import P.Arithmetic.A.AtlasPlaceSumAndHeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

private theorem sub_sub_le_sub_add {X J B B' c N : ℝ} (h : X ≤ J + B) (hc : c ≤ N) (hB : 0 ≤ B') :
    X - N - B ≤ J - c + B' := by
  linarith

private theorem sub_le_sub_add_of_nonneg {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - B ≤ J - c + B' := by
  linarith

private theorem add_le_add_of_bounds {S A B C Y E₀ D total5 : ℝ} (hS : S = A + B - C) (hSLe18 : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ total5) : A + B ≤ Y + total5 := by
  linarith

theorem atlas_height_inequality_of_pair_sum (hPL : ProductFormulaProperties) (hDerivBasis : DualBasisAndAlgebraicRelations) (kaehlerRank : KaehlerRankEqDim)
    (hFE : DetPairingExists) (hCF : AffineCanonicalFormIntegral) {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G)
    (hDescent13 : CoordinateExistence G) (hBC : AtlasCoordinateBound G) (hAtlas2 : AtlasLogDerivFrame G) (hLogJac3 : LogJacobianWitnessTransfer G)
    (placeLogJacobian : PlaceTruncatedLogJacobianBound G) (parameterHeight3 : ParameterHeightFromSections G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (pairLocalSum : PairLocalSumInequality e err)
    {E : ℕ → ℕ → ℕ} {errBound4 : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (combinedGrowth2 G e g d) ≤ E g d)
    (hErrLe19 : ∀ g d (L : ℝ), 0 ≤ L → err (scaledGrowth2 G g) d L +
      (d * G (thirdIterate G g) + 2 * d * Real.log (G (thirdIterate G g)).factorial) ≤ errBound4 g d L) :
    AtlasHeightInequality E errBound4 := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have hGrowthBase := succ_le_growth4 hG
  obtain ⟨h1, hGrowthAux, hpos, hIterLe, hab, hESq, hIterBound⟩ := growth_aux_bounds hG e g (finrank ℚ F)
  have hGoodIter := hGrowthBase (combinedGrowth2 G e g (finrank ℚ F))
  have hEBound := hE g (finrank ℚ F)
  have hGoodThird := hGrowthBase (thirdIterate G g)
  have hgg := hGrowthBase g
  have hGLeThird : G g ≤ thirdIterate G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans hGrowthAux)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, hzSpec, hgen⟩ := hDescent13 k V q s 𝒜 F P (hP 0)
  rcases hgen (combinedGrowth2 G e g (finrank ℚ F)) (size_mono27 (by omega) h𝒜) with hx | hz
  · exact Or.inl (exceptional_mono hEBound hx)
  have hzBound : ∀ b ≤ combinedGrowth2 G e g (finrank ℚ F), ContainsAlgebraicElementsOfSize b 𝒜.τ z := fun b hb =>
    containsBoundedElements_anti hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | hCoprimeBound
  · exact Or.inl (exceptional_mono (by omega) hx)
  obtain ⟨shiftDerivation, hShiftSpec⟩ := (hDerivBasis k V 𝒜.τ 𝒜.independent).2
  have hxc := atlas_pair_coords_eq_tau 𝒜 shiftDerivation
  have hShiftAlg : ∀ b f, AlgOfSize2 b 𝒜.τ f → AlgOfSize2 b ((atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, ContainsAlgebraicElementsOfSize b 𝒜.τ z → ContainsAlgebraicElementsOfSize b ((atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜 = P.value2 ∘ 𝒜.τ := by
    funext i
    rw [← hzSpec]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, Exceptional2 b (z.val ∘ (atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜) →
      Exceptional2 b (P.value2 ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases parameterHeight3 (thirdIterate G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) (q + 1) s m 𝒜.t a σ
      (atlas_pair_bounded h𝒜 h1 shiftDerivation) (by omega) hA.1 (by omega)
      (fun i j => hShiftAlg _ _ <| alg_of_size_mono2 (by omega) (h𝒜.2 i j))
      (fun i => ⟨ne_zero_of_isEquationOn (hU i) (ha i).1,
        hShiftAlg _ _ <| alg_of_size_mono2 (by omega) (ha i).2⟩)
      (fun l => hShiftAlg _ _ <| alg_of_size_mono2 (by omega) (hσ l)) hA.2.1
      (section_ratios_independent hA)
      (fun i O hO l => section_mul_pow_mem_valuation hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (hzBound _ hIterBound)) with hx | hRight18
  · exact Or.inl (exceptional_mono (by omega) (hxe _ hx))
  rcases pairLocalSum (scaledGrowth2 G g) (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜)
      (atlas_pair_bounded h𝒜 (by omega) shiftDerivation) (atlas_pair_admissible 𝒜 shiftDerivation hShiftSpec) F z
      (hxg _ (hzBound _ hESq))
      with hx | hsum
  · exact Or.inl (exceptional_mono (by omega) (hxe _ hx))
  right
  intro c T D h hc hD
  rw [← hzSpec]
  have hb : ∀ (w : IndexSet F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (factorialPNat (thirdIterate G g)) := by
    intro w j
    rw [hzSpec]
    exact (hCoprimeBound w (c w) (hc w) j).trans (factorial_bound_mono hPL w hGLeThird)
  have hzG : ContainsAlgebraicElementsOfSize (G g) 𝒜.τ z := hzBound _ (by omega)
  have hzKappaNe : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzG (hκ i).2 (ne_zero_of_isEquationOn (hU i) (hκ i).1)).2.2.2
  have hPhiNe : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have hzPhiNe : z.val φ ≠ 0 := (val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzG hφ hPhiNe).2.2.2
  have hValNe : ∀ w : T, z.val (h w) ≠ 0 := fun w =>
    (val_inv_of_alg_of_size_ne_zero hG hS 𝒜.independent hzG (hD w).2.2
      (ne_zero_of_isEquationOn (hU _) (hD w).2.1)).2.2.2
  obtain ⟨hfin, hSpec⟩ := finite_support_and_sum_local_terms hPL (fun i => z.val (κ i)) hzKappaNe (z.val φ) hzPhiNe c T
    (fun w => z.val (h w)) hValNe (factorialPNat (G (thirdIterate G g)))
  have hPlace := hPL F
  have hLogBoundNonneg : ∀ (w : IndexSet F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (hPlace.2.1 w N 1).1
  have hBoundLe : ∀ (w : IndexSet F) {ι : Type} (u : ι → F), nonUnitLogNorm w u ≤ w.logNorm2 := by
    intro w ι u
    unfold nonUnitLogNorm
    split
    · exact le_rfl
    · exact (hPlace.2.1 w 1 1).2.2.1
  have key := hsum (placeJacobianDefect (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w))
    (factorialPNat (G (thirdIterate G g)))) hfin (fun w => by
      by_cases hw : w ∈ T
      · obtain ⟨u, hu, hIndexJ, hle⟩ := atlas_log_divisor_jacobian_bound hG hS hAtlas2 hLogJac3 𝒜 h𝒜 shiftDerivation hShiftSpec hK hφ (hκ (c w))
          (hU (c w)) (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2 z (hzBound _ hIterBound) w (hb w)
        refine ⟨u, fun i => hShiftAlg _ _ <| alg_of_size_mono2 (by omega) (hu i), hIndexJ, ?_⟩
        simp only [placeJacobianDefect, hw, ↓reduceDIte, ↓reduceIte]
        exact sub_sub_le_sub_add hle (hBoundLe w _) (hLogBoundNonneg w _)
      · obtain ⟨u, hu, hIndexJ, hle⟩ := atlas_truncated_log_jacobian_bound kaehlerRank hFE hCF hG hS placeLogJacobian 𝒜 h𝒜 shiftDerivation hShiftSpec hK hφ
          (hκ (c w)) (hU (c w)) z (hzBound _ hIterBound) w (hb w)
        refine ⟨u, fun i => hShiftAlg _ _ <| alg_of_size_mono2 (by omega) (hu i), hIndexJ, ?_⟩
        simp only [placeJacobianDefect, hw, ↓reduceDIte, ↓reduceIte, mul_one, sub_zero]
        exact sub_le_sub_add_of_nonneg hle (hLogBoundNonneg w _))
  have hLogHeightNonneg : 0 ≤ logHeight (z.val ∘ (atlasPair 𝒜 shiftDerivation).x) := by
    refine log_height_nonneg_of_coord_one hPL _ 0 ?_
    change z.val ((atlasPair 𝒜 shiftDerivation).x 0) = 1
    rw [(atlasPair 𝒜 shiftDerivation).x_zero]
    simp only [ArithmeticCore.V.RationalPoint2.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have hMain := averaged_height_bound_transfer hLogHeightNonneg hpos hab (hRight18 c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hDiscBound := hErrLe19 g (finrank ℚ F) _ hL
  have hR : (((factorialPNat (G (thirdIterate G g)) : ℕ+) : ℕ) : ℝ) = ((G (thirdIterate G g)).factorial : ℝ) :=
    rfl
  rw [hR] at hSpec
  exact add_le_add_of_bounds hSpec hMain hDiscBound

end ArithmeticCore.Complete2.AtlasInequalityTransfer
