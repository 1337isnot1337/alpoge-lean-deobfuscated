/- Reading edition
Splits weighted mixtures of paired coordinates and proves that replacing the difference
partition sum by the derived-copy sum preserves the combined box expression.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.I.IndependentBoxSumGramAdditivity
public import P.Zeta.M.ModularCascadeMainProperties
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.ZeroEstimates.I.IndependentMixedRowDecomposition
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ExtensionStep

theorem splitPowerCoordinates (w : Quantitative2.Setup2 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : SampleDomain → Γ} {T' : SampleDomain → Δ}
    (hT : Uniform2 (pair2 T T')) {x y z : w.W.M.F} (hx : Invariant2 T x) (hy : Invariant2 T y) (hz : Invariant2 T' z)
    (hXFixedPolar : InFixedPolar x) (hYPolar : InFixedPolar y) (hZPolar : InFixedPolar z) (h0 : InFixedPolar (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have hZeroFixed : Invariant2 T' (0 : w.W.M.F) := fun g _ => action_zero g
  have e1 := (ZetaTheory.PairedSumDecoupling.fixed_box_of_eqv w hT hx hy hz hZeroFixed hXFixedPolar hYPolar hZPolar h0).1
  have e2 := (ZetaTheory.PairedSumDecoupling.fixed_box_of_eqv w hT hx hy hZeroFixed hz hXFixedPolar hYPolar h0 hZPolar).1
  rw [box_zero, box_zero] at e1
  rw [box_zero, zero_box] at e2
  rw [e1, ← e2]

theorem nondegenerate_first_third {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : SampleDomain → A} {b : SampleDomain → B}
    {c : SampleDomain → C} (h : Uniform2 fun ω => (a ω, b ω, c ω)) : Uniform2 (pair2 a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : Uniform2 (pair2 (pair2 a c) b) := h.comp (uniform_fibers_equiv e)
  exact Uniform2.toPaired h2

theorem mix_rows_pair_eq_box (h : LocalExpansionData L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, SampleDomain → Γ j) (Z' : ∀ j, SampleDomain → Δ j)
    (hDataZ : Uniform2 (pair2 (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    ZeroEstimates.mixRows h.W (fun j => pair2 (Z j) (Z' j)) t = ZeroEstimates.mixRows h.W Z t ⊞₂ ZeroEstimates.mixRows h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : Uniform2 fun ω j => pair2 (Z j) (Z' j) ω := hDataZ.comp (uniform_fibers_equiv e)
  have hP' := nondegenerate_family_iff.1 hP
  exact ZeroEstimates.Field.Quantitative2.mixRows_pair_eq_box_add Z Z' hP'.2 (fun j => Uniform2.linear_independent_of_cover (hP'.1 j)) t

end ExtensionStep

namespace ExtensionStep

theorem box_difference_sum_eq_box_copy_sum (E : ZeroDensityData2 L) (F : E.DescentStepData) :
    (hU8 F ⊞₂ differencePartitionSum F) ⊞₂ auxPartitionSum F = (hU8 F ⊞₂ F.profileTower) ⊞₂ auxPartitionSum F := by
  have hfr := F.X.nondegenerate_prefix_suffix F.S.r le_rfl
  have hPairXPrimeUNondeg : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := nondegenerate_first_third hfr
  let κ : (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) → ∀ j : Fin F.S.r, ResidueVector E.w.D (F.S.N j) :=
    fun u j => -Local2.ModularCascade.castMod (F.S.N j) (u j)
  have hZU : Uniform2 (pair2 (fun ω (j : Fin F.S.r) => residualDigit F j ω) F.X.U) := by
    have h := hPairXPrimeUNondeg.pair_add_function_of_snd κ
    have e : (fun ω (j : Fin F.S.r) => residualDigit F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [residualDigit, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have hUZ := hZU.swap
  have hUX := hPairXPrimeUNondeg.swap
  have hUNondeg : ∀ j : Fin F.S.r, Uniform2 fun ω => F.X.U ω j := (nondegenerate_family_iff.1 hUX.toPaired).1
  have hZNondeg : ∀ j : Fin F.S.r, Uniform2 (residualDigit F j) := (nondegenerate_family_iff.1 hZU.toPaired).1
  have hX1 : ∀ j : Fin F.S.r, Uniform2 (F.X.X' j) := (nondegenerate_family_iff.1 hPairXPrimeUNondeg.toPaired).1
  have hFixedPolarClosure := Ext.polar_weighted_box E.w.toExt
  have h0 : InFixedPolar (0 : E.w.W.M.F) := by
    have h := polar_partitionElement (W := E.w.W) (Loc.of_determined hUX.toPaired.1 (Z' := fun _ : SampleDomain => ()) (fun _ _ _ => rfl))
    rwa [partitionElement_const] at h
  have hFixedPolarSubspace : IsBoxCone {x : E.w.W.M.F | InFixedPolar x} :=
    ⟨h0, fun c x hx => hFixedPolarClosure.2.2 c x hx, fun x hx y hy => hFixedPolarClosure.2.1 x y hx hy⟩
  have hFixedUClosed := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) F.X.U).1
  have hFixedFamilyClosed := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => residualDigit F j ω).1
  have hFixedXPrimeClosed := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : Invariant2 F.X.U (auxPartitionSum F) := hFixedUClosed.coneSum fun j _ =>
    hFixedUClosed.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hUNondeg j).1) fun ω ω' h => congrFun h j)
  have hFirstSumInFixedPolar : InFixedPolar (auxPartitionSum F) := hFixedPolarSubspace.coneSum fun j _ => hFixedPolarSubspace.smul _ _ (polar_partitionElement (hUNondeg j).1)
  have hSumFixedByZ : Invariant2 (fun ω (j : Fin F.S.r) => residualDigit F j ω) (differencePartitionSum F) := hFixedFamilyClosed.coneSum fun j _ =>
    hFixedFamilyClosed.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hZNondeg j).1) fun ω ω' h => congrFun h j)
  have hZSumInFixedPolar : InFixedPolar (differencePartitionSum F) := hFixedPolarSubspace.coneSum fun j _ => hFixedPolarSubspace.smul _ _ (polar_partitionElement (hZNondeg j).1)
  have hfX : Invariant2 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.profileTower := hFixedXPrimeClosed.coneSum fun j _ =>
    hFixedXPrimeClosed.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hX1 j).1) fun ω ω' h => congrFun h j)
  have hXSumInFixedPolar : InFixedPolar F.profileTower := hFixedPolarSubspace.coneSum fun j _ => hFixedPolarSubspace.smul _ _ (polar_partitionElement (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.hOneLeM6 F.mLeN
  have hESpec : ∀ j, ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F j⟩
  have hfu : Invariant2 F.X.U (hU8 F) := hFixedUClosed.smul _ _ (hFixedUClosed.coneSum fun j _ =>
    Invariant2.mono (E.ℛ.fix (fun ω => F.X.U ω j) (hESpec j) F.hUpperAdmissible (hUNondeg j)) fun ω ω' h => congrFun h j)
  have hScaledSumInFixedPolar : InFixedPolar (hU8 F) := hFixedPolarSubspace.smul _ _ (hFixedPolarSubspace.coneSum fun j _ =>
    E.ℛ.outputNode (fun ω => F.X.U ω j) (hESpec j) F.hUpperAdmissible (hUNondeg j))
  have eL : (hU8 F ⊞₂ differencePartitionSum F) ⊞₂ auxPartitionSum F = hU8 F ⊞₂ (auxPartitionSum F ⊞₂ differencePartitionSum F) :=
    splitPowerCoordinates E.w hUZ hfu hfU hSumFixedByZ hScaledSumInFixedPolar hFirstSumInFixedPolar hZSumInFixedPolar h0
  have hAddReorder : (hU8 F ⊞₂ F.profileTower) ⊞₂ auxPartitionSum F = hU8 F ⊞₂ (auxPartitionSum F ⊞₂ F.profileTower) :=
    splitPowerCoordinates E.w hUX hfu hfU hfX hScaledSumInFixedPolar hFirstSumInFixedPolar hXSumInFixedPolar h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, partitionValue E.w.W (pair2 (fun ω => F.X.U ω j) (residualDigit F j)) =
      partitionValue E.w.W (pair2 (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold partitionValue
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, pair2, Prod.mk.injEq, residualDigit]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := mix_rows_pair_eq_box E.w.toLocalExpansionData (fun j ω => F.X.U ω j) (residualDigit F) hUZ t
  have hUXPairAux := mix_rows_pair_eq_box E.w.toLocalExpansionData (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have hUZPairEq : ZeroEstimates.mixRows E.w.W (fun j => pair2 (fun ω => F.X.U ω j) (residualDigit F j)) t =
      ZeroEstimates.mixRows E.w.W (fun j : Fin F.S.r => pair2 (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold ZeroEstimates.mixRows
    congr 1
    funext j
    rw [hk j]
  have hSumAddEq : auxPartitionSum F ⊞₂ differencePartitionSum F = auxPartitionSum F ⊞₂ F.profileTower :=
    calc auxPartitionSum F ⊞₂ differencePartitionSum F = ZeroEstimates.mixRows E.w.W (fun j => pair2 (fun ω => F.X.U ω j) (residualDigit F j)) t := mZ.symm
      _ = ZeroEstimates.mixRows E.w.W (fun j : Fin F.S.r => pair2 (fun ω => F.X.U ω j) (F.X.X' j)) t := hUZPairEq
      _ = auxPartitionSum F ⊞₂ F.profileTower := hUXPairAux
  rw [eL, hAddReorder, hSumAddEq]

end ExtensionStep

theorem gram_iterated_coord_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 ((DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F) ⊞₂ DiscretizationSteps.auxPartitionSum F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 ((DiscretizationSteps.hU8 F ⊞₂ F.profileTower) ⊞₂ DiscretizationSteps.auxPartitionSum F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [ExtensionStep.box_difference_sum_eq_box_copy_sum E F]
  have hβ : 0 ≤ E.g.β := E.g.betaPos.le
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
