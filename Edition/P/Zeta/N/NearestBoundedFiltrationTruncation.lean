/- Reading edition
Shows that truncation preserves finite support and minimizes distance among filtrations
with the prescribed bound, using an almost-everywhere bound on filtration values.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field
open scoped NNReal NumberField

theorem isBoundedBy_truncate {𝔏 : Type*} [CompleteValuedLattice 𝔏] (A : ℝ≥0) (x : Filtration2 𝔏) : IsBoundedBy (x.truncate2 A) A := by
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Filtration2.step_truncate, if_pos le_rfl]
  · have hA : (0 : ℝ) ≤ A := NNReal.coe_nonneg A
    have h1 : ¬ a ≤ -(A : ℝ) := fun h => by linarith
    rw [Filtration2.step_truncate, if_neg h1, if_neg (not_le.2 ha)]

namespace TruncationEstimates

open MeasureTheory

theorem sq_excess_le_sq_sub {A s t : ℝ} (ht : |t| ≤ A) : (max (|s| - A) 0) ^ 2 ≤ (s - t) ^ 2 := by
  have h1 : max (|s| - A) 0 ≤ |s - t| :=
    max_le (by have := abs_sub_abs_le_abs_sub s t; linarith) (abs_nonneg _)
  have h2 : 0 ≤ max (|s| - A) 0 := le_max_right _ _
  calc (max (|s| - A) 0) ^ 2 ≤ |s - t| ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (s - t) ^ 2 := sq_abs _

theorem ae_abs_le_of_bounded {𝔏 : Type*} [CompleteValuedLattice 𝔏] {A : ℝ≥0} {z : Filtration2 𝔏} (hz : IsBoundedBy z A) :
    ∀ᵐ t ∂z.extendedGroupLaw, |t| ≤ (A : ℝ) := by
  have hLowerTailZero : z.extendedGroupLaw (Set.Iio (-(A : ℝ))) = 0 := by
    have h := Filtration2.distribution_Iio z (-(A : ℝ))
    rw [hz.1] at h
    have h0 : z.extendedGroupLaw.real (Set.Iio (-(A : ℝ))) = 0 := by rw [h]; simp [mass2]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hUpperTailZero : z.extendedGroupLaw (Set.Ioi (A : ℝ)) = 0 := by
    have hU : Set.Ioi (A : ℝ) = ⋃ n : ℕ, Set.Ici ((A : ℝ) + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    refine measure_iUnion_null fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h := Filtration2.distribution_Ici z ((A : ℝ) + 1 / ((n : ℝ) + 1))
    rw [hz.2 _ (by linarith), CompleteValuedLattice.val_bot] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
  have hTailsZero : z.extendedGroupLaw (Set.Iio (-(A : ℝ)) ∪ Set.Ioi (A : ℝ)) = 0 := measure_union_null hLowerTailZero hUpperTailZero
  rw [MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht => ?_) hTailsZero
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h | h
  · exact Or.inr h
  · exact Or.inl (by simp only [Set.mem_Iio]; linarith)

end TruncationEstimates

open TruncationEstimates MeasureTheory in
theorem dist_truncate_le_dist_of_bounded {𝔏 : Type*} [CompleteValuedLattice 𝔏] (A : ℝ≥0) (x z : Filtration2 𝔏) (hz : IsBoundedBy z A) :
    dist x (x.truncate2 A) ≤ dist x z := by
  have hae : ∀ᵐ p ∂Filtration2.jointMeasure x z, |p.2| ≤ (A : ℝ) := by
    have h := ae_abs_le_of_bounded hz
    rw [← Filtration2.map_snd_jointMeasure x z] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (Filtration2.jointMeasure x z) :=
    ((Filtration2.memLp_fst_jointMeasure x z).sub (Filtration2.memLp_snd_jointMeasure x z)).integrable_sq
  have hc : Continuous fun a : ℝ => (max (|a| - (A : ℝ)) 0) ^ 2 := by fun_prop
  have key : dist x (x.truncate2 A) ^ 2 ≤ dist x z ^ 2 := by
    rw [Filtration2.dist_truncate_sq A x, Filtration2.dist_sq_eq_integral_shiftOverlap x z, ← Filtration2.map_fst_jointMeasure x z,
      integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable]
    refine integral_mono_ae ?_ hint (hae.mono fun p hp => sq_excess_le_sq_sub hp)
    refine hint.mono' (hc.comp continuous_fst).aestronglyMeasurable (hae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_excess_le_sq_sub hp
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 key

theorem supported_on_truncate {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {I : Finset CoordSlot}
    {x : h.W.M.F} (hx : SupportedOn I x) (A : ℝ≥0) : SupportedOn I (x.truncate2 A) := by
  intro g I' hg hd
  have h1 := hx g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at h1 ⊢
  unfold EquivariantModel.modularAction at h1 ⊢
  rw [FiniteRankModel.isoTransfer_truncate, h1]

end ZetaTheory.ScalarExtensionEquiv
