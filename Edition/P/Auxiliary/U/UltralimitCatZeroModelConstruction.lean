/- Reading edition
Constructs a CAT(0) model and a prime-weighted realization from the metric ultralimit of
weighted product spaces. Coordinate-matched sequences are identified with ultralimit
points, with distances and pairings preserved.
-/

module
public import P.Auxiliary.H.HeightFunctionalBasicProperties
import P.Auxiliary.L.LimitConeSatisfiesBoxEstimates
import P.Auxiliary.W.WeightedPrimeProductSpace
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone weightData2
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

section WeightedStepFiberCompatibility
variable (u : ℕ → ℕ)

private abbrev productSpaceAt (i : ℕ) : admissibleDefect S.A := scaledGermValuation S.A (u i)

variable {S u}

private def matchesCoords (q : ∀ i, WeightedProductSpace S.A (u i)) (n : S.LocalSequence) : Prop := ∀ i ℓ, (q i).coord2 ℓ = n i ℓ.1

private theorem eq_sq_scaled_dist_of_matches_coords {q q' : ∀ i, WeightedProductSpace S.A (u i)} {n n' : S.LocalSequence} (h : matchesCoords q n) (h' : matchesCoords q' n')
    (i : ℕ) : S.weightedDistSq u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [weightedDistSq, mul_pow, sq_abs, WeightedProductSpace.dist_sq_eq_integral_shiftOverlap, ← Finset.sum_coe_sort, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, h' i ℓ, logRatio]; ring

private theorem normalized_sum_eq_weighted_product {q : ∀ i, WeightedProductSpace S.A (u i)} {n : S.LocalSequence} (h : matchesCoords q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      WeightedProductSpace.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [WeightedProductSpace.b, ← Finset.sum_coe_sort, div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h i ℓ, logRatio]; ring

private theorem matchesCoords_base : matchesCoords (S := S) (u := u) (fun _ => .base_proof) fun _ _ => ImportedChain.o := fun _ _ => rfl

private theorem exists_extension_volume_zero (q : ∀ i, WeightedProductSpace S.A (u i)) :
    ∃ n : S.LocalSequence, matchesCoords q n ∧ ∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ supportFunction (u i) then (q i).coord2 ⟨ℓ, h⟩ else ImportedChain.o,
    fun i ℓ => by simp [ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [WeightedProductSpace.height_coord (q i) ⟨ℓ, h⟩, (S.A.pl ℓ).height_origin]

private theorem boundedVolumeZero_of_matchesCoords {q : FrameReduction S (S.productSpaceAt u)} {n : S.LocalSequence} (h : matchesCoords q.val n)
    (volume3 : ∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0) : S.IsBoundedVolumeZeroFamily u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨volume3, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [eq_sq_scaled_dist_of_matches_coords h matchesCoords_base]
  exact pow_le_pow_left₀ (by positivity) hi 2

private def IsBoundedVolumeZeroFamily.pre {n : S.LocalSequence} (h : S.IsBoundedVolumeZeroFamily u n) : FrameReduction S (S.productSpaceAt u) where
  val i := WeightedProductSpace.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1
  bdd := by
    obtain ⟨C, hC⟩ := h.2
    refine ⟨√C, hC.mono fun i hi => ?_⟩
    rw [eq_sq_scaled_dist_of_matches_coords (q := fun i => WeightedProductSpace.mk (fun ℓ => n i ℓ.1) fun ℓ => h.1 i ℓ.1) (fun _ _ => rfl)
      matchesCoords_base] at hi
    exact (le_abs_self _).trans (Real.abs_le_sqrt hi)

open Classical in
private def chartUltralimit (n : S.LocalSequence) : HasTaggedMatrixLimit S (S.productSpaceAt u) :=
  if h : S.IsBoundedVolumeZeroFamily u n then MetricUltralimit.mk h.pre else MetricUltralimit.mk FrameReduction.base_proof

private theorem chart_ultralimit_eq_mk {q : FrameReduction S (S.productSpaceAt u)} {n : S.LocalSequence} (h : matchesCoords q.val n) (hn : S.IsBoundedVolumeZeroFamily u n) :
    chartUltralimit n = MetricUltralimit.mk q := by
  simp only [chartUltralimit, hn, ↓reduceDIte]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => WeightedProductSpace.ext fun ℓ => (h i ℓ).symm)

private theorem ultralimit_is_coord_model (H : ∀ᶠ i in (R.U : Filter ℕ), (S.productSpaceAt u i).BoxEstimates) :
    PrimeWeightedRealization u (limitCone H) chartUltralimit where
  surj p := by
    obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 p
    obtain ⟨n, hq, volume3⟩ := exists_extension_volume_zero q.val
    exact ⟨n, boundedVolumeZero_of_matchesCoords hq volume3, chart_ultralimit_eq_mk hq (boundedVolumeZero_of_matchesCoords hq volume3)⟩
  hDistTendsto n n' hn hn' := by
    rw [chart_ultralimit_eq_mk (q := hn.pre) (fun _ _ => rfl) hn, chart_ultralimit_eq_mk (q := hn'.pre) (fun _ _ => rfl) hn']
    exact ((MetricUltralimit.tendsto_dist_ultraproduct hn.pre hn'.pre).pow 2).congr fun i =>
      (eq_sq_scaled_dist_of_matches_coords (q := hn.pre.val) (q' := hn'.pre.val) (fun _ _ => rfl) (fun _ _ => rfl) i).symm
  equivariant g n hn := by
    have hc : matchesCoords (hn.pre.modularAction g).val fun i ℓ => g i • n i ℓ := fun _ _ => rfl
    have hg := boundedVolumeZero_of_matchesCoords hc fun i ℓ => (S.A.height_smul_origin_fixed ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hg, ?_⟩
    change g • chartUltralimit n = chartUltralimit _
    rw [chart_ultralimit_eq_mk (q := hn.pre) (fun _ _ => rfl) hn, chart_ultralimit_eq_mk hc hg]
    exact smul_mk2 g _
  hBounded18 x y hy := by
    obtain ⟨-, hb, hx⟩ := hy
    have hc : matchesCoords (projSeq H ⟨y, hb⟩).val
        fun i ℓ => (S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := boundedVolumeZero_of_matchesCoords hc fun i ℓ => ((S.A.pl ℓ).center_properties _ 0).2.1
    refine ⟨hn, ?_⟩
    change limitProj H x.1 = _
    rw [hx, chart_ultralimit_eq_mk hc hn]
    exact limitProj_mk H _
  hTendsto15 x y n hy hn := by
    obtain ⟨-, hb, hx⟩ := hy
    change Tendsto _ _ (𝓝 (limitPairing x.1 (chartUltralimit n)))
    rw [hx, chart_ultralimit_eq_mk (q := hn.pre) (fun _ _ => rfl) hn]
    exact (tendsto_limitPairing H ⟨y, hb⟩ hn.pre).congr fun i =>
      (normalized_sum_eq_weighted_product (q := hn.pre.val) (fun _ _ => rfl) (y i) i).symm

end WeightedStepFiberCompatibility

theorem exists_finite_place_model (u : ℕ → ℕ) :
    ∃ v : S.CATZeroModel, ∃ pt : S.LocalSequence → v.B, (Place2.fin u).withinBounds R → v.BoxEstimates ∧ PrimeWeightedRealization u v pt := by
  by_cases ok : (Place2.fin u).withinBounds R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.productSpaceAt u i).BoxEstimates :=
      ok.1.mono fun i hi => weighted_product_satisfies_cone_axioms S.A hi
    exact ⟨limitCone H, chartUltralimit, fun _ => ⟨limit_satisfies_cone_axioms H, ultralimit_is_coord_model H⟩⟩
  · exact ⟨limitCone (T := fun _ => scaledGermValuation S.A 2) (.of_forall fun _ => weighted_product_satisfies_cone_axioms S.A le_rfl),
      fun _ => MetricUltralimit.mk FrameReduction.base_proof, fun h => absurd h ok⟩
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
