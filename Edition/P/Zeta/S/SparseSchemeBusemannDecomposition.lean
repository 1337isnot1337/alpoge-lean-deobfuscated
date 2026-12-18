/- Reading edition
Proves two results. First, gathered_center_volume_and_dist gives a constant c such
that, for E withinBounds c with E.SizeParams and Uniform2 data X, the gathered
center E.S.nu2 (E.A • E.ℛ.evalOrZero a q X) has volume3 equal to 0 and distance at
most E.A * E.Z ^ 2 from ImportedChain.o. Second,
sum_singleton_busemann_le_of_sparse assumes Quantitative2.BandApproximantExists L.
Under its size, admissibility, uniformity, classMass, volume, and distance
hypotheses, and when frobeniusNormalize has at most one supported index in each
fiber, the sum of singleton Busemann terms over τ and j < E.index7, minus the error
term E.g.β * (E.Z ^ k)⁻¹, is at most the Busemann term for the full profile g.
Warning: hTauLe14 does not state an inequality. It is the case hypothesis
(τ, j) = x₀.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions
public import P.Auxiliary.V.ValuationPairingPrimeSums
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gathered_center_volume_and_dist : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams m a q → Uniform2 X →
      E.S.volume3 (E.S.nu2 (E.A • E.ℛ.evalOrZero a q X)) = 0 ∧ dist (E.S.nu2 (E.A • E.ℛ.evalOrZero a q X)) ImportedChain.o ≤ E.A * E.Z ^ 2 := by
  obtain ⟨c, hc⟩ := norm_gather_sq_le (L := L)
  refine ⟨c, fun E hE m q _ a X hSizeParams hX => ⟨(E.S.stageFactor.center_properties (E.A • E.ℛ.evalOrZero a q X) 0).2.1, ?_⟩⟩
  have h1 := hc E hE m q a X hSizeParams hX
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have h0 := normOf_nonneg (E.ℛ.evalOrZero a q X)
  have hn : norm2 (E.ℛ.evalOrZero a q X) ≤ E.Z := by nlinarith
  have hc' : norm2 (E.ℛ.evalOrZero a q X).center2 ≤ norm2 (E.ℛ.evalOrZero a q X) := by
    have h2 := Filtration2.normOf_truncation_sq (by rw [FiniteRankModel.lattice_unitDim_eq]; exact E.w.W.mass) (E.ℛ.evalOrZero a q X)
    have h3 := normOf_nonneg (E.ℛ.evalOrZero a q X).center2
    nlinarith [sq_nonneg (E.ℛ.evalOrZero a q X).mean2]
  calc dist (E.S.nu2 (E.A • E.ℛ.evalOrZero a q X)) ImportedChain.o = norm2 (E.A • E.ℛ.evalOrZero a q X).center2 :=
        E.S.stageFactor.dist_center_origin _
    _ = E.A * norm2 (E.ℛ.evalOrZero a q X).center2 := by rw [Filtration2.truncation_smul, normOf_smul]
    _ ≤ E.A * E.Z := mul_le_mul_of_nonneg_left (hc'.trans hn) E.A.2
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) E.A.2

theorem sum_singleton_busemann_le_of_sparse (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r₀ q : ℕ) [NeZero q] (g : DepthProfile L) (X : SampleDomain → ResidueVector E.w.D q) (n : E.S.X), 1 ≤ m → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, g τ j ≤ m) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, g x.1 x.2 ≠ 0 → g y.1 y.2 ≠ 0 → E.frobeniusNormalize x = E.frobeniusNormalize y → x = y) →
      (∀ V, E.classMass g V ≤ r₀) → E.SizeParams m (E.weightLevelSet g) q → E.AdmissibleModulus m r₀ q → Uniform2 X → E.S.volume3 n = 0 →
      dist n ImportedChain.o ≤ E.A * E.Z ^ 2 →
      ∑ τ, ∑ j ∈ Finset.range E.index7, E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j (g τ j))) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet g) q X) n := by
  intro k
  obtain ⟨c, hc⟩ := sum_fiber_busemann_le_total hH k
  refine ⟨c, fun E hE m r₀ q _ g X n hm hr hg huniq hCond hSizeParams hSpec hX hvol hdist => ?_⟩
  classical
  have hWeightEqLevelSet : ∀ f : DepthProfile L, E.weight3 (fun τ j k => if k < f τ j then 1 else 0) = E.weightLevelSet f := by
    intro f
    funext τ k μ
    simp only [ZeroDensityData2.weight3, ZeroDensityData2.weightLevelSet]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hZeroOfVanish : ∀ f : DepthProfile L, (∀ τ, ∀ j < E.index7, f τ j = 0) → E.S.b (E.ℛ.evalOrZero (E.weightLevelSet f) q X) n = 0 := by
    intro f hf
    have e : E.weightLevelSet f = 0 := by
      funext τ k μ
      simp only [ZeroDensityData2.weightLevelSet, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hf τ j (Finset.mem_range.1 hj)]
      simp
    rw [e, E.ℛ.zero]
    exact E.S.stageFactor.busemann_zero_left n
  set v : WeightProfile L := fun τ j k => if k < g τ j then 1 else 0 with hWitness
  have hLevelEq : E.weight3 v = E.weightLevelSet g := hWeightEqLevelSet g
  have hu := hc E hE m r₀ q v g X n hm hSizeParams.2.2.1 hSizeParams.2.1 hr hg (by rw [hLevelEq]; exact hSizeParams.2.2.2.1)
    (fun τ j μ => by rw [hLevelEq]) hCond hSizeParams.2.2.2.2 hSpec hX hvol hdist
  rw [hLevelEq] at hu
  refine le_trans (sub_le_sub_right ?_ _) hu
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := E.frobeniusNormalize) (t := E.siteImage)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_le_sum fun V _ => ?_
  set gV : DepthProfile L := fun τ j => if E.frobeniusNormalize (τ, j) = V then g τ j else 0 with hgV
  have hres : E.restrictToClass v V = fun τ j k => if k < gV τ j then 1 else 0 := by
    funext τ j k
    simp only [ZeroDensityData2.restrictToClass, hWitness, hgV]
    by_cases hV : E.frobeniusNormalize (τ, j) = V
    · rw [if_pos hV, if_pos hV]
    · rw [if_neg hV, if_neg hV, if_neg (Nat.not_lt_zero k)]
  rw [hres, hWeightEqLevelSet]
  by_cases hex : ∃ x ∈ (Finset.univ ×ˢ Finset.range E.index7).filter (fun x => E.frobeniusNormalize x = V), g x.1 x.2 ≠ 0
  · obtain ⟨x₀, hx₀, hxSpec⟩ := hex
    have hxEqV : E.frobeniusNormalize x₀ = V := (Finset.mem_filter.1 hx₀).2
    have hEqAtX : gV = singleDepth x₀.1 x₀.2 (g x₀.1 x₀.2) := by
      funext τ j
      simp only [hgV, singleDepth]
      by_cases hTauLe14 : (τ, j) = x₀
      · subst hTauLe14
        simp [hxEqV]
      · have hn : ¬ (τ = x₀.1 ∧ j = x₀.2) := fun h => hTauLe14 (Prod.ext h.1 h.2)
        rw [if_neg hn]
        split_ifs with hV
        · by_contra hNonzero
          exact hTauLe14 (huniq (τ, j) x₀ hNonzero hxSpec (hV.trans hxEqV.symm))
        · rfl
    rw [Finset.sum_eq_single x₀, hEqAtX]
    · intro x hx hNonzero
      have hgx : g x.1 x.2 = 0 := by
        by_contra h
        exact hNonzero (huniq x x₀ h hxSpec ((Finset.mem_filter.1 hx).2.trans hxEqV.symm))
      rw [hgx]
      exact hZeroOfVanish _ fun τ j _ => by simp [singleDepth]
    · intro h
      exact absurd hx₀ h
  · push_neg at hex
    rw [hZeroOfVanish gV ?_]
    · refine Finset.sum_nonpos fun x hx => ?_
      rw [hex x hx]
      exact (hZeroOfVanish _ fun τ j _ => by simp [singleDepth]).le
    · intro τ j hj
      simp only [hgV]
      split_ifs with hV
      · exact hex (τ, j) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩, hV⟩)
      · rfl

end ZetaTheory.ZeroDensityData2

end
