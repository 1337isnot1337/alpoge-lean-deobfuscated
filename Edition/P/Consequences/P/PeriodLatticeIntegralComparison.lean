/- Reading edition
Computes the volume of a period lattice fundamental domain and converts almost everywhere
bounds on lattice translate sums into integral bounds scaled by the positive covolume.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma period_lattice_fundamental_domain (L : PeriodPair) :
    IsAddFundamentalDomain L.lattice (ZSpan.fundamentalDomain L.basis) volume := by
  have h := ZSpan.isAddFundamentalDomain L.basis (volume : Measure ℂ)
  rwa [← L.lattice_eq_span_range_basis] at h

private lemma volume_one_i_fundamental_domain :
    volume (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
  have h : ZSpan.fundamentalDomain Complex.basisOneI =
      Complex.measurableEquivPi ⁻¹' (Set.univ.pi fun _ => Set.Ico 0 1) := by
    ext z
    simp [ZSpan.mem_fundamentalDomain, Complex.measurableEquivPi, Fin.forall_fin_two]
  rw [h, Complex.volume_preserving_equiv_pi.measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp

private lemma volume_period_domain_eq_covolume (L : PeriodPair) :
    volume (ZSpan.fundamentalDomain L.basis) = ENNReal.ofReal (periodCovolume L) := by
  rw [ZSpan.measure_fundamentalDomain L.basis volume Complex.basisOneI,
    volume_one_i_fundamental_domain, mul_one, Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr, PeriodPair.basis_zero,
    PeriodPair.basis_one, Matrix.cons_val_zero, Matrix.cons_val_one, periodCovolume, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  congr 1
  rw [← abs_neg]
  ring_nf

theorem integral_bounds_of_periodization : LatticePeriodizationIntegralBounds := by
  intro L n k hn
  have hF := period_lattice_fundamental_domain L
  have : VAddInvariantMeasure L.lattice ℂ volume :=
    inferInstanceAs (VAddInvariantMeasure L.lattice.toAddSubgroup ℂ volume)
  have hvol := volume_period_domain_eq_covolume L
  have key : ∫⁻ w, n w =
      ∫⁻ w in ZSpan.fundamentalDomain L.basis, ∑' l : L.lattice, n (w + l) := by
    rw [hF.lintegral_eq_tsum'' n, ← lintegral_tsum]
    · refine lintegral_congr fun w => tsum_congr fun l => ?_
      rw [Submodule.vadd_def, vadd_eq_add, add_comm]
    · intro l
      have hmp := measurePreserving_add_left (volume : Measure ℂ) (l : ℂ)
      have h := hn.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
      refine h.restrict.congr (Filter.Eventually.of_forall fun w => ?_)
      simp [Submodule.vadd_def, vadd_eq_add]
  have hpos : 0 < periodCovolume L := by
    rw [← ENNReal.ofReal_pos, ← hvol]
    exact pos_iff_ne_zero.2 (ZSpan.measure_fundamentalDomain_ne_zero L.basis)
  refine ⟨fun h => ?_, fun h => ?_, hpos⟩
  · rw [key, ← hvol, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae h)
  · rw [key, ← hvol, ← setLIntegral_const]
    exact lintegral_mono_ae (ae_restrict_of_ae h)

end ArithmeticResults
