/- Reading edition
Establishes fixed polar closure under finite sums and modular digit dependence, then
bounds the comparison error for composite modulus constructions at two scales.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusScaleSetup
public import P.AuxiliaryBounds.G.GoodCombinedPointAssemblyPart2
public import P.AuxiliaryBounds.G.GaloisApproximantEquivarianceAndNorms
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace DigitReduction

theorem fixed_by_stabilizer_zero5 (w : Setup2 L) {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.W.M.F) := fun g _ => action_zero g

theorem zero_inFixedPolar (w : Setup2 L) : InFixedPolar (0 : w.W.M.F) := by
  have h0 : InFixedPolar (partitionValue w.W (fun _ : SampleDomain => ())) := polar_partitionElement ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.polar_weighted_box).2.2 0 _ h0
  rwa [MetricCone.zero_smul2] at this

theorem inFixedPolar_finset_sum (w : Setup2 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, InFixedPolar (u i)) :
    InFixedPolar (coneSum s u) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact zero_inFixedPolar w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.polar_weighted_box).2.1 _ _ (hu a) ih

theorem cast_val_mod_of_dvd {m0 targetModulus q : ℕ} [NeZero targetModulus] (hd : m0 ∣ targetModulus) (x : ZMod q) :
    ((x.val : ℕ) : ZMod m0) = ((((x.val : ZMod targetModulus)).val : ℕ) : ZMod m0) := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_mod]
  rw [Nat.mod_mod_of_dvd _ hd, ZMod.natCast_mod]

theorem split_digits_determinedBy_reduction {D : Type} [Fintype D] {m0 M v₁ targetModulus q : ℕ} [NeZero targetModulus] (hA : targetModulus = m0 * M * v₁)
    (Y : SampleDomain → ResidueVector D q) :
    determinedBy (fun o => lowOuterResidues m0 M v₁ targetModulus (Y o)) (fun o => reduceCoords targetModulus (Y o)) := by
  intro o o' h
  have h' : reduceCoords targetModulus (Y o) = reduceCoords targetModulus (Y o') := h
  have hd : m0 ∣ targetModulus := ⟨M * v₁, by rw [hA]; ring⟩
  simp only [lowOuterResidues]
  refine Prod.ext (funext fun j => by simp only [h']) (funext fun j => ?_)
  show (((Y o j).val : ℕ) : ZMod m0) = (((Y o' j).val : ℕ) : ZMod m0)
  rw [cast_val_mod_of_dvd (targetModulus := targetModulus) hd (Y o j), cast_val_mod_of_dvd (targetModulus := targetModulus) hd (Y o' j)]
  exact congrArg (fun t : ZMod targetModulus => ((t.val : ℕ) : ZMod m0)) (congrFun h' j)

end DigitReduction

namespace CompositeModulusEstimates

theorem composite_digit_comparison_bound (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {a : ℕ} (ha : 20 ≤ a) {s s₁ sU : InfiniteDepthScaling}
    (hs : isBaseScaleAt D a s) (h₁ : IsDepthOneSpecialization s s₁) (hU : Auxiliary6 w s sU)
    (weightsA : ∀ α, w.VanishingWeights s₁ 1 (targetModulus α) (D.g.bandIndicatorProfile (D.iA α) (D.tA α)))
    (JB : ∀ α, w.VanishingWeights s D.σ commonModulus ((D.hConstants2 α).truncatedDifferenceProfile (D.iA α)))
    (hVanishingWeights : ∀ α, w.VanishingWeights s D.σ (targetModulus α) ((D.hConstants2 α).truncatedDifferenceProfile (D.iA α)))
    (J : ∀ α, w.VanishingWeightsFamily s (D.M α) (fun τ' => (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep))
    (α : κ) (Y : SampleDomain → ResidueVector w.D commonModulus) (hY : Uniform2 Y) :
    dist ((((weightsA α).Y (fun o => reduceCoords (targetModulus α) (Y o))) ⊞₂ ((JB α).Y Y ⊞₂
        partitionValue w.W (fun o => highResidues (targetModulus α) (D.v' α) (Y o)))) ⊞₂ partitionValue w.W (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o)))
      (w.sumVanishingWeights (J α) (fun o => midResidues w.m0 (D.M α) (Y o)) ⊞₂
        partitionValue w.W (fun o => outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))) ≤ 50 * s.e + 50 * sU.e := by
  classical
  have := w.toExt.isDense
  have : NeZero w.m0 := neZero_m0 D
  obtain ⟨-, -, -, -, -, -, -, -, hScaleSpec⟩ := hs
  obtain ⟨hCOne, hCOneAux, hOneLeTPow, hOneAux, hScaleOneTau, hScaleOneTauAux, hScaleOneLo, hScaleOneLoAux⟩ := h₁
  obtain ⟨hUBase, hUBaseAux, hUSpec, hUY, hUT, hUTAux, -, hUBound, hUEstimate, hUControl, hNormBound⟩ := hU
  obtain ⟨⟨-, hW⟩, -, -, hScaleAux⟩ := hScaleSpec
  obtain ⟨-, -, hTPowLeBeta, hBetaAux, -⟩ := hW
  have hHundredLeT : (100 : ℝ) ≤ s.T := s.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ s.T := by linarith
  have hCLeT : w.supportedSet ≤ s.T := by
    by_cases h : w.supportedSet ≤ 1
    · linarith
    · exact (le_self_pow₀ (by linarith) (by norm_num)).trans hScaleAux
  have hOneLeBeta : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hTLeBetaMulT : s.T ≤ D.g.β * s.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
  have hTSqLeBetaTPow : s.T ^ 2 ≤ (D.g.β * s.T) ^ a :=
    (pow_le_pow_right₀ hOneLeT (by omega : 2 ≤ a)).trans (pow_le_pow_left₀ (by linarith) hTLeBetaMulT a)
  have hTLtLo : s.T < s.lo := by nlinarith
  have hlo : 1 < s.lo := by linarith
  have hclo : w.supportedSet < s.lo := lt_of_le_of_lt hCLeT hTLtLo
  have hm0 : (w.m0 : ℝ) ≤ w.supportedSet := w.reduction8.initial_le
  have hA : targetModulus α = w.m0 * D.M α * D.v₁ := by
    rw [D.hModulusProduct α]; simp only [CompositeModulusData.M, CompositeModulusData.N₀]; ring
  have hq : commonModulus = targetModulus α * D.v' α := D.hQFactorization α
  obtain ⟨hNondegLeft, hNondegRight, hlt⟩ := nondegenerate_pair_iff.1 (nondegenerate_low_high_pair hA hq hY)
  obtain ⟨hNondegFst, hNondegInnerPair, hIndepComponents⟩ := (nondegenerate_pair_iff (E := fun o => midResidues w.m0 (D.M α) (Y o))
    (E' := pair2 (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o)) (fun o => highResidues (targetModulus α) (D.v' α) (Y o)))).1
    (nondegenerate_three_way_split hA hq hY)
  obtain ⟨hNondegInnerFst, -, hct⟩ := nondegenerate_pair_iff.1 hNondegInnerPair
  have hAN := (weightsA α).toRationalApproximantFamily.outputNode _ hNondegLeft
  have hAF := (weightsA α).toRationalApproximantFamily.fix _ hNondegLeft
  have hBN := (hVanishingWeights α).toRationalApproximantFamily.outputNode _ hNondegLeft
  have hLimitFixed := (hVanishingWeights α).toRationalApproximantFamily.fix _ hNondegLeft
  have hPolarBox := (w.toExt.polar_weighted_box).2.1 _ _ hAN hBN
  have hBoxPermFixed := (Eqv.box (weightsA α).eqv (hVanishingWeights α).eqv).perm_apply_eq_of_fixes_torsion hNondegLeft
  have hSndFixed := partitionElement_fixedByStabilizer (W := w.W) hNondegRight.1
  have hFstFixed := partitionElement_fixedByStabilizer (W := w.W) hNondegInnerFst.1
  have hPolarPartition := polar_partitionElement (W := w.W) hNondegInnerFst.1
  have hFstFixedMono := hFstFixed.mono (DigitReduction.split_digits_determinedBy_reduction hA Y)
  have hPolarBoxPartition := (w.toExt.polar_weighted_box).2.1 _ _ hPolarBox hPolarPartition
  have hProductWeightsLimit := (indep_product_formulas hlt hAN hBN hPolarBox hAF hLimitFixed (DigitReduction.fixed_by_stabilizer_zero5 w _) hSndFixed).2.2
  simp only [box_zero, zero_box] at hProductWeightsLimit
  have hProductBoxPartition := (indep_product_formulas hlt hPolarBox hPolarPartition hPolarBoxPartition hBoxPermFixed hFstFixedMono hSndFixed (DigitReduction.fixed_by_stabilizer_zero5 w _)).2.2
  simp only [box_zero] at hProductBoxPartition
  have hPermFixed := (GaloisApproximantBounds.eqv_galois_approximant_sum w (J α)).perm_apply_eq_of_fixes_torsion hNondegFst
  have hMN : InFixedPolar (w.sumVanishingWeights (J α) fun o => midResidues w.m0 (D.M α) (Y o)) :=
    DigitReduction.inFixedPolar_finset_sum w _ _ fun τ' => (J α τ').toRationalApproximantFamily.outputNode _ hNondegFst
  have hPairFstFixed := hFstFixed.mono (fun o o' h => congrArg Prod.fst h :
    determinedBy (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o))
      (pair2 (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o)) (fun o => highResidues (targetModulus α) (D.v' α) (Y o))))
  have hPairSndFixed := hSndFixed.mono (fun o o' h => congrArg Prod.snd h :
    determinedBy (fun o => highResidues (targetModulus α) (D.v' α) (Y o))
      (pair2 (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o)) (fun o => highResidues (targetModulus α) (D.v' α) (Y o))))
  have hComponentProduct := (indep_product_formulas hIndepComponents hMN (DigitReduction.zero_inFixedPolar w) (by rwa [box_zero]) hPermFixed
    (DigitReduction.fixed_by_stabilizer_zero5 w _) hPairFstFixed hPairSndFixed).2.2
  simp only [box_zero, zero_box] at hComponentProduct
  have hk := ker_outer_eq_ker_lowOuter_high (D := w.D) (m0 := w.m0) (M := D.M α) (v₁ := D.v₁) (v' := D.v' α) (q := commonModulus) hA hq
  have key : ∀ x y : ResidueVector w.D commonModulus, outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) x = outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) y ↔
      (lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) x, highResidues (targetModulus α) (D.v' α) x) =
        (lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) y, highResidues (targetModulus α) (D.v' α) y) := fun x y =>
    Setoid.ext_iff.mp hk x y
  have hPR : determinedBy (pair2 (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o)) (fun o => highResidues (targetModulus α) (D.v' α) (Y o)))
      (fun o => outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) (Y o)) := fun o o' h => (key _ _).1 h
  have hFactorsThrough : determinedBy (fun o => outerResidues w.m0 (D.M α) (D.v₁ * D.v' α) (Y o))
      (pair2 (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o)) (fun o => highResidues (targetModulus α) (D.v' α) (Y o))) :=
    fun o o' h => (key _ _).2 h
  rw [← (partitionElement_pair_of_indep (W := w.W) hct).1, partitionElement_eq_of_refines hPR hFactorsThrough] at hComponentProduct
  have h1 := w.dist_lowResidue_glue_le s hCLeT hlo (D.hQFactorization α) (JB α) (hVanishingWeights α) Y hY
  have h2 := w.dist_tower_residue_le s s₁ sU D.g hCOne hCOneAux hOneLeTPow hOneAux hScaleOneTau hScaleOneTauAux hScaleOneLo hScaleOneLoAux hCLeT hUT.ge hUBase hUBaseAux hUSpec hUY
    hUTAux.le hUEstimate hUControl (by rw [hUBound, hUT]) hNormBound D.σ (D.hConstants2 α) (D.iA α) (D.tA α) (D.tiles α).2.1 (D.tiles α).2.2
    hA hq hm0 hclo (by rw [hUTAux]; exact (J α 1).hat) (weightsA α) (hVanishingWeights α) (J α) Y hY
  refine (dist_triangle _ ((((weightsA α).Y fun o => reduceCoords (targetModulus α) (Y o)) ⊞₂ ((hVanishingWeights α).Y (fun o => reduceCoords (targetModulus α) (Y o)) ⊞₂
    partitionValue w.W (fun o => highResidues (targetModulus α) (D.v' α) (Y o)))) ⊞₂ partitionValue w.W (fun o => lowOuterResidues w.m0 (D.M α) D.v₁ (targetModulus α) (Y o))) _).trans
    (add_le_add ?_ ?_)
  · refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact h1
  · rw [hProductWeightsLimit, hProductBoxPartition, ← hComponentProduct]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2

end CompositeModulusEstimates
end ZeroEstimates.Field.Quantitative2
