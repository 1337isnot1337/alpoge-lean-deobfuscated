/- Reading edition
Bounds the distance between transformed common profile sums when their reductions
approximately agree after adding the distinguished coordinate to every other coordinate.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.H.HeightApproximationModulusSelection
public import P.Zeta.R.ResidueFamilyShearTransform
public import P.Zeta.F.FamilyModulusChangeCoupling
public import P.Zeta.S.ShearFamilyTransferStability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ApproximateMatrixComparison

theorem common_profile_dist_le_of_shear : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r : ℕ) (s : GaloisWeightFamily L) (G : Matrix (Option μ) (Option μ) ℤ)
      (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i))
      (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), G = augmentedMatrix6 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.SizeParams m s (q i)) → (∀ i, E.SizeParams m s (q' i)) → E.liftStable m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → E.jointlyNondegenerate X → E.jointlyNondegenerate W →
      (∀ i, prob (fun ω => E.upper_companion r (W i) ω ≠ E.matrixCombine G r X i ω) ≤ E.sc.τ / 16) →
      dist (E.S.reduce2 (E.combinedOutput (fun _ => s) q' W)) (E.S.reduce2 (E.combinedOutput (fun _ => s) q X)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h₁⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := ShearStability.dist_transfer_shearFamily_le (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := StageChainGram.exists_P_pow_height_approx_triple (L := L)
  obtain ⟨c₄, h₄⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  obtain ⟨cFinal, h₅⟩ := ModulusCoupling.exists_modulus_change_coupling (L := L)
  refine ⟨max k₁ k₂, max (max c₁ c₂) (max c₃ (max c₄ cFinal)), fun E hE μ _ _ m r s G q q' _ _ X W hG hcard hr hfX
    hEntryBound7 hBoundedMaps hXBound10 hRankBound6 hjAux4 hInput13 hres => ?_⟩
  subst hG
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hInvPowCondition : ∀ k₀ ≤ max k₁ k₂, E.liftStable m r (E.Z ^ k₀)⁻¹ s := fun k₀ hk =>
    liftStable.mono le_rfl le_rfl (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeZ hk)) hBoundedMaps
  obtain ⟨hm1, hmn, hMoment, hon, -⟩ := hfX none
  obtain ⟨e, heBounds, hEProp, -⟩ := h₃ E (hE.mono (by omega)) m r hm1 hMoment hmn hr
  have hP0 : E.P ≠ 0 := E.p.1.P.prop.ne_zero
  let sizeFamily : Option μ → ℕ := fun i => Option.elim i (E.P ^ e) (fun _ => E.P ^ e * E.Υ ^ 2)
  have hSizeNeZero : ∀ i, NeZero (sizeFamily i) := fun i => ⟨by
    cases i with
    | none => exact pow_ne_zero _ hP0
    | some _ => exact mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (NeZero.ne E.Υ))⟩
  have hSizeValid : ∀ i, E.AdmissibleModulus m r (sizeFamily i) := fun i => by
    cases i with
    | none => exact heBounds
    | some _ => exact hEProp
  have hSizeParams : ∀ i, E.SizeParams m s (sizeFamily i) := fun i =>
    ⟨hm1, hmn, hMoment, hon, h₄ E (hE.mono (by omega)) m r (sizeFamily i) hm1 hMoment hmn hr (hSizeValid i)⟩
  have hrLeE : r ≤ e := by
    have h1 : E.P ^ r * E.Υ ^ 2 ≤ E.P ^ e := heBounds.2.1
    have h2 : E.P ^ r ≤ E.P ^ e :=
      le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) h1
    exact (Nat.pow_le_pow_iff_right (lt_of_lt_of_le (by norm_num) E.primeBound)).1 h2
  have hPowDvdSizeSome : ∀ k : μ, E.P ^ r ∣ sizeFamily (some k) := fun _ =>
    Dvd.dvd.mul_right (pow_dvd_pow _ hrLeE) _
  obtain ⟨V, hVProperty, hV⟩ := h₅ E (hE.mono (by omega)) m r q sizeFamily X hXBound10 hSizeValid hjAux4
  have hτ := E.sc.tauPos
  have d1 := h₁ E (hE.mono (by omega)) m r (fun _ => s) q sizeFamily X V hcard (fun i => hfX i) hSizeParams
    (fun _ => hInvPowCondition k₁ (le_max_left _ _)) hXBound10 hSizeValid hjAux4 hVProperty (fun i => (hV i).trans (by linarith))
  have d2 := h₂ E (hE.mono (by omega)) m r e s sizeFamily V rfl (fun _ => rfl) hcard hr hSizeParams
    (hInvPowCondition k₂ (le_max_right _ _)) hSizeValid hVProperty
  have hCompanionMismatchLe : ∀ i, prob (fun o => E.upper_companion r (ShearTransform.shearFamily2 E V i) o ≠ E.upper_companion r (W i) o) ≤ E.sc.τ / 8 := by
    intro i
    cases i with
    | none =>
      calc _ ≤ prob (fun o => E.upper_companion r (X none) o ≠ E.upper_companion r (V none) o ∨
            E.upper_companion r (W none) o ≠ E.matrixCombine (augmentedMatrix6 μ) r X none o) := by
            apply ShearTransform.prob_mono9
            intro o ho
            rw [ShearTransform.shear_matrix_reduce_none]
            by_contra hc
            push Not at hc
            exact ho (hc.1.symm.trans hc.2.symm)
        _ ≤ _ := (ShearTransform.prob_or_le_add _ _).trans (by linarith [hV none, hres none])
    | some k =>
      calc _ ≤ prob (fun o => (E.upper_companion r (X (some k)) o ≠ E.upper_companion r (V (some k)) o ∨
            E.upper_companion r (X none) o ≠ E.upper_companion r (V none) o) ∨
            E.upper_companion r (W (some k)) o ≠ E.matrixCombine (augmentedMatrix6 μ) r X (some k) o) := by
            apply ShearTransform.prob_mono9
            intro o ho
            rw [ShearTransform.shear_matrix_reduce_some]
            by_contra hc
            push Not at hc
            apply ho
            rw [ShearTransform.reduce_mod_pow_shearFamily_some E V r k (hPowDvdSizeSome k) o, ← hc.1.1, ← hc.1.2, hc.2]
        _ ≤ prob (fun o => E.upper_companion r (X (some k)) o ≠ E.upper_companion r (V (some k)) o ∨
            E.upper_companion r (X none) o ≠ E.upper_companion r (V none) o) +
            prob (fun o => E.upper_companion r (W (some k)) o ≠ E.matrixCombine (augmentedMatrix6 μ) r X (some k) o) :=
          ShearTransform.prob_or_le_add _ _
        _ ≤ (prob (fun o => E.upper_companion r (X (some k)) o ≠ E.upper_companion r (V (some k)) o) +
            prob (fun o => E.upper_companion r (X none) o ≠ E.upper_companion r (V none) o)) +
            prob (fun o => E.upper_companion r (W (some k)) o ≠ E.matrixCombine (augmentedMatrix6 μ) r X (some k) o) := by
          gcongr
          exact ShearTransform.prob_or_le_add _ _
        _ ≤ E.sc.τ / 8 := by linarith [hV (some k), hV none, hres (some k)]
  have d3 := h₁ E (hE.mono (by omega)) m r (fun _ => s) sizeFamily q' (ShearTransform.shearFamily2 E V) W hcard hSizeParams
    (fun i => hEntryBound7 i) (fun _ => hInvPowCondition k₁ (le_max_left _ _)) hSizeValid hRankBound6 (ShearTransform.nondegenerate_shearFamily E hVProperty) hInput13 hCompanionMismatchLe
  have hz : E.Z⁻¹ * 3 ≤ 1 := by
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith [E.hundred_le]
  have hInvZPowNonneg : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
  have hThreeInvSuccPowLe : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    calc 3 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = (E.Z ^ k)⁻¹ * (E.Z⁻¹ * 3) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz hInvZPowNonneg
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have t1 := dist_triangle (E.S.reduce2 (E.combinedOutput (fun _ => s) q' W))
    (E.S.reduce2 (E.combinedOutput (fun _ => s) sizeFamily (ShearTransform.shearFamily2 E V))) (E.S.reduce2 (E.combinedOutput (fun _ => s) q X))
  have t2 := dist_triangle (E.S.reduce2 (E.combinedOutput (fun _ => s) sizeFamily (ShearTransform.shearFamily2 E V)))
    (E.S.reduce2 (E.combinedOutput (fun _ => s) sizeFamily V)) (E.S.reduce2 (E.combinedOutput (fun _ => s) q X))
  rw [dist_comm] at d1 d3
  linarith

end ApproximateMatrixComparison

end ZetaTheory.ZeroDensityData2

end
