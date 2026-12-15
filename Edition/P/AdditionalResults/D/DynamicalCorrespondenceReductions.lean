/- Reading edition
Defines correspondences between an endomorphism and an auxiliary torsion map together with
local analytic charts, and states the conditional hypotheses that combine to reduce a
dynamical density statement to these ingredients.
-/

import P.AdditionalResults.T.TangentRecurrenceAndPeriodicVarieties
import P.AdditionalResults.V.ValuativeReductionAndFinalAssembly
import P.AdditionalResults.D.DynamicalModelCaseAnalysis

set_option autoImplicit false
noncomputable section
namespace Bound2.CoordStepRel
open MvPolynomial Filter Topology Coordinates4 Bound2.A
open Function (Injective Surjective Bijective)
abbrev CoordinateFamily (N : ℕ) := Fin (N + 1) → ℂ
abbrev PairedData (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure DynamicalCorrespondence {N d : ℕ} (f : ProjectiveEndomorphism ℂ N d) where
  (j M : ℕ)
  θ : ProjectiveEndomorphism ℂ M (d ^ j)
  B : Set (CoordinateFamily M)
  H : AbelianUniformization θ B
  Γ : Set (PairedData N M)
  hyp : 1 ≤ j ∧ Std H ∧ BiProjectiveVariety Γ ∧ (∀ p ∈ Γ, Sum.elim (f.map_mem2^[j] (p ∘ .inl)) (θ.map_mem2 (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : ProjectiveEndomorphism ℂ N d} (G : DynamicalCorrespondence f)
def DynamicalCorrespondence.X : Set (CoordinateFamily N) := (· ∘ Sum.inl) '' G.Γ
def DynamicalCorrespondence.IsAdmissibleLift (Y : Set (CoordinateFamily N)) (Z : Set (PairedData N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  BiProjectiveVariety Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.Torsion2 S ∧ IsDenseIn (⋃ k, G.θ.map_mem2^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def DynamicalCorrespondence.IsAnalyticParametrization (Y : Set (CoordinateFamily N)) (x : CoordinateFamily N) : Prop := ∃ (σ : E (dim G.X) → CoordinateFamily N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ tangent2 Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def ForAllAdmissibleData6 (P : ∀ {N d : ℕ}, ProjectiveEndomorphism ℂ N d → Set (CoordinateFamily N) → Prop) : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) Y, 2 ≤ d → IsConeVariety Y → P f Y
def SmallPointsCorrespondence : Prop := ∀ A, ForAllAdmissibleData6 fun f Y => hasDenseSmallPoints A f Y → ∃ G : DynamicalCorrespondence f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.IsAdmissibleLift (f.map_mem2^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def HeightBoundsImplyCorrespondence : Prop := ∀ H, (∀ A n, W.SaturationAtDegree H (W.toHeightFunction2 A) n) → W.MaximalPropertySubfieldExists H → W.StandardHomogeneousModelExists H → SmallPointsCorrespondence
def smoothImpliesJacobianCriterion : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)) k, CoordIndex p k → ∃ w ∉ p, ∀ x ∈ zeroLocus6 p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[zeroLocus6 p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def VarietyIterateAndTangentProperties : Prop := ForAllAdmissibleData6 fun f Y => (∀ n, IsConeVariety (f.map_mem2^[n] '' Y) ∧ dim (f.map_mem2^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.map_mem2^[n] x) → fderiv ℂ f.map_mem2^[n] x '' tangent2 Y x = tangent2 (f.map_mem2^[n] '' Y) (f.map_mem2^[n] x)) ∧
  (∀ Y', IsConeVariety Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, IsDenseIn O Y
def PreperiodicTangentPeriodicity : Prop := ForAllAdmissibleData6 fun f Y => ∀ x ∈ f.tangentPreperiodicPoints Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.map_mem2^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.map_mem2^[b + π * k] x = c • f.map_mem2^[b] x ∧ fderiv ℂ f.map_mem2^[b + π * k] x '' tangent2 Y x = fderiv ℂ f.map_mem2^[b] x '' tangent2 Y x
def AnalyticImageProperties : Prop := ∀ N d (f : ProjectiveEndomorphism ℂ N d) (G : DynamicalCorrespondence f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.IsAdmissibleLift Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.IsAnalyticParametrization Y x
def UniformOrbitEstimates : Prop := ∀ N M k (Γ : Set (PairedData N M)) (γ : ℕ → E k → CoordinateFamily N) (η : ℕ → E k → CoordinateFamily M) x, BiProjectiveVariety Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def FrameReductionOfRegularTangentPoint : Prop := ForAllAdmissibleData6 fun f Y => ∀ (G : DynamicalCorrespondence f) x, x ∈ Y → G.IsAnalyticParametrization Y x → x ∈ f.tangentPreperiodicPoints Y → f.Preperiodic Y
def TangentDensityConsequences : Prop := ForAllAdmissibleData6 fun f Y => IsDenseIn (f.tangentPreperiodicPoints Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.map_mem2^[n] x)) ∧ IsDenseIn f.preperiodicPoints Y ∧
  ∀ n, IsDenseIn (f.tangentPreperiodicPoints (f.map_mem2^[n] '' Y)) (f.map_mem2^[n] '' Y)
def FrameReductionDensity : Prop := ForAllAdmissibleData6 fun f Y => f.Preperiodic Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.map_mem2^[n] x)) → IsDenseIn (f.tangentPreperiodicPoints Y) Y
def TorsionFrameReduction : Prop := ForAllHomogeneousData fun {_ _ θ _} H => Std H → ∀ S, H.Torsion2 S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.Preperiodic S
def FrameReductionOfCorrespondence : Prop := ForAllAdmissibleData6 fun f Y => ∀ (G : DynamicalCorrespondence f) Z, G.IsAdmissibleLift Y Z → G.θ.Preperiodic ((· ∘ Sum.inr) '' Z) → f.Preperiodic Y

theorem frame_reduction_of_iterate_image {N d n : ℕ} {f : ProjectiveEndomorphism ℂ N d} {Y} (h : f.Preperiodic (f.map_mem2^[n] '' Y)) : f.Preperiodic Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem tangent_preperiodic_density_criterion (ex : ExistsNormalizedNumberFieldHeight) (scaleChain : P.DenseSpecialisationsImplyDenseSmallPoints) (hCorrespondence : SmallPointsCorrespondence) (pu : VarietyIterateAndTangentProperties) (ch : AnalyticImageProperties) (en : FrameReductionOfRegularTangentPoint) (hDescentVanishing : TangentDensityConsequences) (hFrameDensity : FrameReductionDensity) : TangentPreperiodicDensityCriterion := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => hFrameDensity N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := hDescentVanishing N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := hCorrespondence A N d f Y hd y (scaleChain A N d f Y hd y p)
  obtain ⟨g, hgMem, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g hgMem
  obtain ⟨w, ⟨u, huMem, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨frame_reduction_of_iterate_image (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u huMem)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem triple_support_of_reductions (ex : ExistsNormalizedNumberFieldHeight) (scaleChain : P.DenseSpecialisationsImplyDenseSmallPoints) (hCorrespondence : SmallPointsCorrespondence) (pu : VarietyIterateAndTangentProperties) (sp : TorsionFrameReduction) (hPreperiodicCrit : FrameReductionOfCorrespondence) : DynamicalConjecture := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := hCorrespondence A N d f Y hd y (scaleChain A N d f Y hd y p)
  obtain ⟨j, st, bi, hjSpec, on, hjAux⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => frame_reduction_of_iterate_image (hPreperiodicCrit N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, hjSpec, on, hjAux, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end Bound2.CoordStepRel
