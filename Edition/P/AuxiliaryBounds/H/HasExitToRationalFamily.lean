/- Reading edition
Converts a single-profile approximation property into a rational approximant family, and
shows such families tolerate a larger reduction error at an added cost to e.
-/

module
public import P.AuxiliaryBounds.C.ConeLiesInFixedPolar
public import P.AuxiliaryBounds.R.RenamingEquivariance
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.F.FixedProjectionNormBound
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.AuxiliaryBounds.N.NondegeneratePairToolkit
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.AuxiliaryBounds.G.GridApproximationOfRationalPoints
import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.RenamingEquivariance2

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem Has2.exit {w : Setup2 L} {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.SizeParams ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.RationalApproximantFamily ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (tau2 S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have hSPowLeG : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.Support2 ω := hreg.2.1
  by_cases hExistsND : ∃ X₀ : SampleDomain → ResidueVector w.D q, Uniform2 X₀
  swap
  · have hNoNondegenerate : ∀ X₀ : SampleDomain → ResidueVector w.D q, ¬ Uniform2 X₀ := fun X₀ hX => hExistsND ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (hNoNondegenerate E), fun X hX => absurd hX (hNoNondegenerate X),
      fun X hX => absurd hX (hNoNondegenerate X), fun X hX => absurd hX (hNoNondegenerate X), fun X hX => absurd hX (hNoNondegenerate X)⟩⟩
  obtain ⟨X₀, hExistsND⟩ := hExistsND
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have hGNonneg : 0 ≤ G := le_trans (by positivity) hSPowLeG
  have hU₀ : Uniform2 fun o (_ : Unit) => X₀ o := nondegenerate_unit_family2 hExistsND
  have hat := h (fun _ => X₀) hU₀
  have ht := shift_chain_of_integer_lifts w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, hFixed, hPairingSub, hfd⟩ := hat.exists_rat_point_of_approx hreg ht (by linarith) (by linarith)
  set Z₀ : SampleDomain → Unit → 𝓞 L := fun o _ => w.galoisIntegerLift β X₀ o with hCoeffZero
  set z := stabilizerProj Z₀ y with hz
  have hFixZ : Invariant2 Z₀ z := ForwardStep.fixed_proj Z₀ y
  have hDetermined : determinedBy Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [hCoeffZero, Setup2.galoisIntegerLift, ho]
  have hfix : Invariant2 X₀ z := hFixZ.mono hDetermined
  have hDistYZ : dist y z ≤ 1 / S := hyz
  have hrc := w.polar_part_decomposition z
  have hFixLocal : Invariant2 X₀ (w.normalizedFiltration z) := (w.polar_part_preserves_support z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra hNonzero
    push_neg at hNonzero
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.weightSum3] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (hNonzero P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (hNonzero P hP) hw⟩
    rw [← Finset.sum_mul, ω.weightSum3, one_mul] at hlt
    linarith
  obtain ⟨P₀, hP0Mem2, hP0Prop⟩ := hP₀
  have hP0Family : P₀ ∈ w.SubFamily := hω (Finset.mem_coe.2 hP0Mem2)
  obtain ⟨E₀, hE0Mem⟩ := (ht.2.2 P₀ hP0Mem2).2.2.2
  have hd₀ := hfd P₀ hP0Mem2 E₀ hE0Mem
  rw [cone_unit_family_eq] at hd₀
  have hRule := RenamingEquivariance2.cone_mem_fixedPolar w.toBase5 P₀ ((ha.1 P₀ hP0Mem2).1 ()) (Uniform2.one2 hE0Mem.1 ())
  have hpr : norm2 (fixedProj z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.primePoint P₀ hP0Family) z _ hRule
    have h2 : dist (w.restrictValue (w.primePoint P₀ hP0Family) z) (w.restrictValue (w.primePoint P₀ hP0Family) y) ≤ dist z y :=
      LocalExpansionData.lipschitz_reduce _ _ z y
    have h3 : dist (w.restrictValue (w.primePoint P₀ hP0Family) y) (w.toBase5.cone2 P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← lift_eq_reduce_of_mem w hP0Family]
      exact hd₀
    have h4 := dist_triangle (w.restrictValue (w.primePoint P₀ hP0Family) z) (w.restrictValue (w.primePoint P₀ hP0Family) y)
      (w.toBase5.cone2 P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact hDistYZ
    linarith
  have hDistBound : dist y (w.normalizedFiltration z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.normalizedFiltration z) z = norm2 (fixedProj z) := hrc.2.2
    have h2 := dist_triangle y z (w.normalizedFiltration z)
    rw [dist_comm z (w.normalizedFiltration z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have hPosSum : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 hPosSum
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt hPosSum.le
  have hELeS : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have hMostGood : ω.ForMostGoodPrimes s fun P => f P ≤ s := by
    unfold PrimeWeights2.ForMostGoodPrimes
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (hFixed P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have hLocalBound : w.EncodesPermutation ω n a β X₀ (w.normalizedFiltration z) (3 * (s + 1 / S)) (tau2 S) (3 * (s + 1 / S)) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMostGood (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (bounds_of_nearResidues hE)
    rw [cone_unit_family_eq] at hd
    calc dist (w.reduce2 P (w.normalizedFiltration z)) (w.toBase5.cone2 P n a E)
        ≤ dist (w.reduce2 P (w.normalizedFiltration z)) (w.reduce2 P y) + dist (w.reduce2 P y) (w.toBase5.cone2 P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.normalizedFiltration z) y + f P := add_le_add (w.local_map_dist_le P (w.normalizedFiltration z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have hNondeg := orbit_extension_eqv_and_base hExistsND hFixLocal
  refine ⟨⟨orbitExtension X₀ (w.normalizedFiltration z), hNondeg.1, fun X hX => ?_, fun X hX => hNondeg.1.perm_apply_eq_of_fixes_torsion hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := Uniform2.conj hExistsND hX
    rw [orbit_extension_apply_smul hFixLocal g]
    have hN := (w.polar_part_decomposition (g • z)).1
    rwa [w.centered_smul2 g z] at hN
  · obtain ⟨g, rfl⟩ := Uniform2.conj hExistsND hX
    rw [orbit_extension_apply_smul hFixLocal g]
    refine ⟨g • y, hy.modularAction g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := Uniform2.conj hExistsND hX
    rw [orbit_extension_apply_smul hFixLocal g]
    exact encodesPermutation_rename w hω (fun P hP => (ha.1 P hP).1 ()) hExistsND hLocalBound g

theorem RationalApproximantFamily.mono_tau_of_residue_bounds {w : Setup2 L} {ω : PrimeWeights2} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {ϱ : ℝ≥0} (hGammaLe10 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (hLocal23 : ∀ X : SampleDomain → ResidueVector w.D q, Uniform2 X → ∀ P ∈ ω.S, ∃ E : SampleDomain → ZMod ((P : ℕ) ^ n),
      w.nearResidues P n τ E (w.galoisIntegerLift β X))
    (h : Nonempty (w.RationalApproximantFamily ω β q n a R B e τ ε)) :
    Nonempty (w.RationalApproximantFamily ω β q n a R B (e + 4 * ϱ * hKBound6 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have hNonnegBound : 0 ≤ 4 * (ϱ : ℝ) * hKBound6 (2 * τ') S := by
    unfold hKBound6
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.outputNode, ζ.fix,
    fun X hX => Setup2.PathApproximation.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold Setup2.EncodesPermutation at hN ⊢
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hN le_rfl ?_
  intro P hP hQ E' hEMem
  obtain ⟨E, hE⟩ := hLocal23 X hX P hP
  have d1 := hQ E hE
  have hpr := nearResidues.disagreement_le_add2 hE hEMem
  have hp0 : 0 ≤ τ := (Locality.prob_nonneg _).trans hE.2
  have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := ZeroEstimates.Setup2.dist_conePoint_le_of_prob_ne w.toBase5 P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast hGammaLe10 m μ) (nondegenerate_unit_family2 hE.1) (nondegenerate_unit_family2 hEMem.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [cone_unit_const_eq, cone_unit_const_eq] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : hKBound6 (τ + τ') (n * Real.log P) ≤ hKBound6 (2 * τ') S := by
    unfold hKBound6
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) hNLogNonneg (by linarith)
    linarith
  have hRhoNonneg : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.reduce2 P (ζ.Y X)) (w.toBase5.cone2 P n a E')
      ≤ dist (w.reduce2 P (ζ.Y X)) (w.toBase5.cone2 P n a E) + dist (w.toBase5.cone2 P n a E) (w.toBase5.cone2 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * hKBound6 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * hKBound6 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * hKBound6 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end Setup2

end ZeroEstimates.Field.Quantitative2
