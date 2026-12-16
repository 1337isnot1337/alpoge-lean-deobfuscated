/- Reading edition
Establishes finite coordinate support for basic filtrations, refines rational
approximations to points in the fixed polar and proves invariance of adjusted height under
simultaneous renaming.
-/

module
public import P.AuxiliaryBounds.A.AdaptedPathMassDefectOverField
public import P.AuxiliaryBounds.N.NumberFieldBoxSumApproximation
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.AuxiliaryBounds.R.RationalApproximationLocalSum
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field


namespace RadiusSelection

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem generated_mono4 {R : Type} [CommRing R] {M : SubmoduleModel R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) : SubmoduleModel.Generated 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem finite_basic_has_finite_support (h : Ext L) {y : h.W.M.F} (hy : h.isFiniteBasic y) : ∃ I : Finset CoordSlot, SupportedOn I y := by
  classical
  let f : h.W.M.Sub Unit → Finset CoordSlot := fun S =>
    if hS : h.W.Generated S then (exists_finite_support_generated (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, supported_of_steps_in_approx_closure fun t => FiniteRankModel.generated_mem_approxClosure ?_⟩
  have hw : h.W.Generated (y.step t) := hy.2 t
  have hf : SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (exists_finite_support_generated (W := h.W) hw).choose_spec
  exact generated_mono4 (supported_steps_mono (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem exists_rat_small_fixed_proj (w : Setup2 L) {x : w.W.M.F} (hx : InFixedPolar x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.supportedSet * R) (D + w.supportedSet * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.supportedSet + 1) * ε' + δ ∧ norm2 (fixedProj y₁) ≤ δ := by
  obtain ⟨y₀, hyR, hYZeroAux⟩ := hy
  obtain ⟨I, hI⟩ := finite_basic_has_finite_support w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, hYOneAux, hJAux, hPrimeAux, -⟩ := w.reduction8.hMain23 y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, hYOneAux, ?_, hPrimeAux⟩
  have hc : (0 : ℝ) ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hx0 : fixedProj x = 0 := (AuxiliaryTheory.PrimeCoordinates.fixed_polar_iff_fixed_proj_eq_zero x).1 hx
  have hp : norm2 (fixedProj y₀) ≤ ε' := by
    have h0 := EquivariantPartitions.norm_global_proj_le_add_dist y₀ x
    rw [hx0, normOf_zero, zero_add] at h0
    exact h0.trans hYZeroAux
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.supportedSet * norm2 (fixedProj y₀) + δ) + ε' := add_le_add hJAux hYZeroAux
    _ ≤ (w.supportedSet + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def renameLocalPointData (h : LocalExpansionData L) (ν : h.LocalPointData) (g : finiteRenamingGroup CoordSlot) : h.LocalPointData :=
  ⟨ν.supp, fun p => (h.localAction p).actOnChains g (ν.n p), fun p => ((h.localAction p).volume3 g (ν.n p).pt.2).trans (ν.volume3 p)⟩

theorem adjustedD_rename (h : LocalExpansionData L) (ν : h.LocalPointData) (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} (hy : h.isFiniteBasic y) :
    h.adjustedD (renameLocalPointData h ν g) (h.W.modularAction g y) = h.adjustedD ν y := by
  unfold LocalExpansionData.adjustedD
  rw [Ext.height_modularAction h.toExt g hy]
  refine congrArg (h.negativeDegreeIntegral y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.logPrimeWeight p * ·) (LocalExpansionData.pairing_action_invariant h p g y (ν.n p))

end RadiusSelection

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem exists_rounded_average (hI : AdaptedPathDistanceIdentity w.toLocalExpansionData) {Γ Index11 : Type} [Fintype Γ] [Fintype Index11] (Θ : Place2 L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (Place2 L))
    (evalMap8 : (SampleDomain → Γ) → w.W.M.F) (hEquivariant4 : Eqv evalMap8) (hVanish31 : ∀ X, Uniform2 X → InFixedPolar (evalMap8 X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε') (hζ : ∀ X, Uniform2 X → norm2 (evalMap8 X) ≤ ζ)
    (t : Place2 L → (SampleDomain → Γ × Index11) → w.W.M.F) (ht : ∀ p, EquivariantPolarFamily (t p))
    (htp : ∀ p E, Uniform2 E → InAdaptedPathRange w.toLocalExpansionData (t p E))
    (r : (p : Place2 L) → (SampleDomain → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, Uniform2 G → InFixedPolar (r p G)) (γ ϱ : Place2 L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index11) (G : SampleDomain → Θ p), Uniform2 (pair2 (pair2 X Rx) G) →
      γ p ≤ (w.stageFactor p).b (evalMap8 X) ((w.stageFactor p).nu2 (t p (pair2 X Rx) ⊞₂ r p G)))
    (hGammaLe10 : ∀ p ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index11) (G : SampleDomain → Θ p), Uniform2 (pair2 (pair2 X Rx) G) →
      norm2 (t p (pair2 X Rx) ⊞₂ r p G) ≤ ϱ p ∧ norm2 (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (inputVars : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index11)
    (hU : Uniform2 fun ω i => (inputVars i ω, auxVar2 i ω)) (ν : w.LocalPointData) (hν : ν.supp = Ps)
    (hNuEq8 : ∀ p ∈ Ps, ν.n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun i => t p (pair2 (inputVars i) (auxVar2 i)))) :
    let ε'' : ℝ := (w.supportedSet + 1) * ε' + δ
    let S : ℝ := N * (w.supportedSet * R + 2)
    let exponent_le_vanishing_bound : ℝ := 2 * N * w.supportedSet * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + exponent_le_vanishing_bound) ∧
      dist y (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.adjustedD ν y ≤ N * D - ∑ p ∈ Ps, w.logPrimeWeight p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + exponent_le_vanishing_bound := by
  intro ε'' S exponent_le_vanishing_bound
  have hc : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hR₁ : 1 ≤ w.supportedSet * R := by nlinarith
  have hy₁ : ∀ X, Uniform2 X → ∃ y₁, w.IsRat y₁ (w.supportedSet * R) (D + w.supportedSet * R * Real.log (2 * R / δ)) ∧
      dist y₁ (evalMap8 X) ≤ ε'' ∧ norm2 (fixedProj y₁) ≤ δ :=
    fun X hX => RadiusSelection.exists_rat_small_fixed_proj w (hVanish31 X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨hUFirst, hUSecond⟩ := (nondegenerate_family_iff (E := fun i => pair2 (inputVars i) (auxVar2 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := hUSecond.exists_injective_variable_code
  have hU' : Uniform2 fun ω i => (rename2 g (inputVars i) ω, rename2 g (auxVar2 i) ω) := hU.rename2 g
  have hPrimeExponentEq : ∀ p ∈ Ps, (RadiusSelection.renameLocalPointData w.toLocalExpansionData ν g).n p =
      (w.stageFactor p).nu2 (coneSum Finset.univ fun i => t p (pair2 (rename2 g (inputVars i)) (rename2 g (auxVar2 i)))) := by
    intro p hp
    show (w.localAction p).actOnChains g (ν.n p) = _
    rw [hNuEq8 p hp, ← LocalExpansionData.nu_action, ← EquivariantModel.smul_eq_actOn, smul_finset_box_sum]
    congr 2
    funext i
    exact (ht p).eqv g _ (hUFirst i)
  obtain ⟨y', hYPrimeRat, hYPrimeBound, hYPrimeAux⟩ := local_sum_bound_of_rat_approx w hI Θ Ps evalMap8 hEquivariant4 hVanish31 hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ hGammaLe10 hN (fun i => rename2 g (inputVars i)) (fun i => rename2 g (auxVar2 i)) hU' I hIn hId (RadiusSelection.renameLocalPointData w.toLocalExpansionData ν g) hν hPrimeExponentEq
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.supportedSet * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have hLogRatioNonneg : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hLogRRatioLeLogSRatio : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hLogTermRLeS : N * (w.supportedSet * R * Real.log (2 * R / δ)) ≤ N * w.supportedSet * S * Real.log (2 * S / δ) := by
    have h1 : w.supportedSet * R * Real.log (2 * R / δ) ≤ w.supportedSet * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) hLogRRatioLeLogSRatio hLogRatioNonneg (by nlinarith)
    nlinarith
  have hExponentEq : exponent_le_vanishing_bound = 2 * (N * w.supportedSet * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.supportedSet * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at hLogTermRLeS hExponentEq
  have hYPrimeRatEnlarged : w.IsRat y' (2 * S) (N * D + exponent_le_vanishing_bound) := hYPrimeRat.mono le_rfl (by rw [hExponentEq]; linarith)
  refine ⟨g⁻¹ • y', by rw [EquivariantModel.smul_eq_actOn]; exact hYPrimeRatEnlarged.modularAction g⁻¹, ?_, ?_⟩
  · have hB : g • coneSum Finset.univ (fun i => evalMap8 (inputVars i)) = coneSum Finset.univ fun i => evalMap8 (rename2 g (inputVars i)) := by
      rw [smul_finset_box_sum]
      congr 1
      funext i
      exact hEquivariant4 g (inputVars i) (nondegenerate_pair_iff.mp (hUFirst i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact hYPrimeBound
  · have hfin : w.isFiniteBasic (g⁻¹ • y') := by rw [EquivariantModel.smul_eq_actOn]; exact (hYPrimeRat.modularAction g⁻¹).fin
    have he := RadiusSelection.adjustedD_rename              w.toLocalExpansionData ν g hfin
    rw [← EquivariantModel.smul_eq_actOn, smul_inv_smul]   at he
    change w.toLocalExpansionData.adjustedD ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [hExponentEq]
    linarith

end ZeroEstimates.Field.Quantitative2
