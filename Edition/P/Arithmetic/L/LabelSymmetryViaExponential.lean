/- Reading edition
Shows constants and images of a power series embedding lie in the generated cone subring,
then uses the exponential series of a derivation to prove flat derivations kill rigid
constants.
-/

import P.Arithmetic.E.ExponentialOperatorSeries
import P.Arithmetic.F.FrameDerivationCommutator
import P.Arithmetic.B.BasisCoefficientPowerSeries
import P.Arithmetic.P.PowerSeriesFractionEmbedding

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace LabelSymmetryViaExponential

open PowerSeries

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem map_powerSeries_mem_cone (φ : F →+* PowerSeries F) (g : PowerSeries Ω) :
    PowerSeries.map (algebraMap Ω F) g ∈ generatedPowerSeriesSubring Ω φ :=
  Subring.subset_closure (Or.inl ⟨g, rfl⟩)

theorem apply_mem_cone (φ : F →+* PowerSeries F) (f : F) : φ f ∈ generatedPowerSeriesSubring Ω φ :=
  Subring.subset_closure (Or.inr ⟨f, rfl⟩)

end LabelSymmetryViaExponential

open PowerSeries LabelSymmetryViaExponential

theorem bounded_block_shear : FlatAnnihilatorImplication := by
  intro hL hComp Ω F _ _ _ _ hReduction hg d hBlockDefect ⟨a, ha, hIntegralLift⟩ μ hμ
  have : CharZero Ω := hReduction.charZero3
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨x, hxt, -⟩ := hReduction.exists_transcendental5
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hxt (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.valMul2 Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  obtain ⟨omegaMap, hOmegaEtale⟩ := hComp Ω d
  obtain ⟨aMap, hEtale⟩ := hComp F a
  let aHom : F →+ F := AddMonoidHom.mk' (fun f => a f) (map_add a)
  let T : F →+ F := AddMonoidHom.mk' (fun q => a q + 3 * q * X.D (a X.x)) fun f g => by
    simp only [map_add]; ring
  have hT : ∀ f g, T (f * g) = aHom f * g + f * T g := fun f g => by
    simp only [T, aHom, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  have hMapEq : ∀ f, aMap f = expSeries3 aHom f := fun f => by
    ext n; rw [hEtale, coeff_expSeries]; rfl
  have hIterAlgebraMap : ∀ (n : ℕ) (c : Ω), a^[n] (algebraMap Ω F c) = algebraMap Ω F (d^[n] c) := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ha, ih]
  have hd : ∀ c, aMap (algebraMap Ω F c) = PowerSeries.map (algebraMap Ω F) (omegaMap c) := fun c => by
    ext n; rw [hEtale, coeff_map, hOmegaEtale, hIterAlgebraMap, map_rat_smul]
  have hC : ∀ z : ℂ, omegaMap (algebraMap ℂ Ω z) = PowerSeries.C (algebraMap ℂ Ω z) := fun z => by
    ext n; rw [hOmegaEtale, coeff_C]
    rcases n with _ | n
    · simp
    · rw [Function.iterate_succ_apply, hBlockDefect, Function.iterate_fixed (map_zero d)]; simp
  let V := X.R 3 0
  have : FiniteDimensional Ω V := hL.finiteDim Ω F _
  let seriesMap : F → PowerSeries F := expSeries3 T
  have hIterMem : ∀ (n : ℕ), ∀ q ∈ V, T^[n] q ∈ V := by
    intro n
    induction n with
    | zero => intro q hq; exact hq
    | succ n ih =>
      intro q hq
      rw [Function.iterate_succ_apply]
      exact ih _ (cubic_space_stable_under_twist hL X ha hIntegralLift hq)
  have hCoeffMem26 : ∀ q ∈ V, ∀ n, coeff n (seriesMap q) ∈ V := fun q hq n => by
    rw [coeff_expSeries, Rat.smul_def, ← map_ratCast (algebraMap Ω F), ← Algebra.smul_def]
    exact V.smul_mem _ (hIterMem n q hq)
  have hChartNonzero : ∀ q, q ≠ 0 → seriesMap q ≠ 0 := fun q hq h => by
    have := constantCoeff_expSeries T q
    rw [show expSeries3 T q = 0 from h, map_zero] at this
    exact hq this.symm
  have hChartMul : ∀ f q, seriesMap (f * q) = aMap f * seriesMap q := fun f q => by
    rw [hMapEq]; exact expSeries_mul aHom T hT f q
  let b := Module.finBasis Ω V
  have hConeMem : ∀ q ∈ V, seriesMap q ∈ generatedPowerSeriesSubring Ω (PowerSeries.C (R := F)) := fun q hq => by
    rw [← sum_basis_coeffSeries_eq b (seriesMap q) (hCoeffMem26 q hq)]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (map_powerSeries_mem_cone _ _) (apply_mem_cone _ _)
  have hgen := hL.weightAux Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  have h1 : ∀ f, ∃ u ∈ generatedPowerSeriesSubring Ω (PowerSeries.C (R := F)), ∃ v ∈ generatedPowerSeriesSubring Ω (PowerSeries.C (R := F)),
      v ≠ 0 ∧ aMap f * v = u := by
    let S := fractionFieldPreimage Ω aMap (generatedPowerSeriesSubring Ω (PowerSeries.C (R := F))) fun c => hd c ▸ map_powerSeries_mem_cone _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', hqNe21, rfl⟩
      refine ⟨seriesMap q, hConeMem q hq, seriesMap q', hConeMem q' hq', hChartNonzero q' hqNe21, ?_⟩
      rw [← hChartMul, div_mul_cancel₀ q hqNe21]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  let M : Matrix _ _ (PowerSeries Ω) := fun k l => coordinatePowerSeries b (seriesMap (b k)) l
  have hM : ∀ k, seriesMap (b k) = ∑ l, PowerSeries.map (algebraMap Ω F) (M k l) * C (b l : F) :=
    fun k => (sum_basis_coeffSeries_eq b _ (hCoeffMem26 _ (b k).2)).symm
  have hConstCoeff : M.map constantCoeff = 1 := by
    ext k l
    rw [Matrix.map_apply, constantCoeff_basis_coeffSeries b _ (b k) (constantCoeff_expSeries T _),
      Module.Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  have hDetUnit : IsUnit M.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, hConstCoeff,
      Matrix.det_one]
    exact isUnit_one
  have hNM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hDetUnit
  have hInvExpand : ∀ l, C (b l : F) =
      ∑ k, PowerSeries.map (algebraMap Ω F) (M⁻¹ l k) * seriesMap (b k) := fun l => by
    simp_rw [hM, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, hNM, Matrix.one_apply]
    simp
  have hβ : ∀ q ∈ V, ∃ β : _ → PowerSeries Ω,
      C q = ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * seriesMap (b k) := fun q hq => by
    refine ⟨fun k => ∑ l, PowerSeries.C (b.repr ⟨q, hq⟩ l) * M⁻¹ l k, ?_⟩
    have hq' := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
    rw [Submodule.coe_sum] at hq'
    change _ = q at hq'
    conv_lhs => rw [← hq']
    simp_rw [map_sum, Submodule.coe_smul, Algebra.smul_def, map_mul, ← map_C, hInvExpand,
      Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∀ f, ∃ u ∈ generatedPowerSeriesSubring Ω aMap, ∃ v ∈ generatedPowerSeriesSubring Ω aMap, v ≠ 0 ∧ PowerSeries.C f * v = u := by
    let S := fractionFieldPreimage Ω (PowerSeries.C (R := F)) (generatedPowerSeriesSubring Ω aMap) fun c => by
      rw [← map_C]; exact map_powerSeries_mem_cone _ _
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      rintro f ⟨q, hq, q', hq', hqNe21, rfl⟩
      obtain ⟨β, hBeta⟩ := hβ q hq
      obtain ⟨β', hBetaPrime4⟩ := hβ q' hq'
      have hb : ∀ k, seriesMap (b k) = aMap ((b k : F) / q') * seriesMap q' := fun k => by
        rw [← hChartMul, div_mul_cancel₀ _ hqNe21]
      set u := ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * aMap ((b k : F) / q')
      set v := ∑ k, PowerSeries.map (algebraMap Ω F) (β' k) * aMap ((b k : F) / q')
      have hu : C q = u * seriesMap q' := by
        rw [hBeta, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hCEq : C q' = v * seriesMap q' := by
        rw [hBetaPrime4, Finset.sum_mul]; simp_rw [hb, mul_assoc]
      have hmem : ∀ β : _ → PowerSeries Ω,
          ∑ k, PowerSeries.map (algebraMap Ω F) (β k) * aMap ((b k : F) / q') ∈ generatedPowerSeriesSubring Ω aMap :=
        fun β => Subring.sum_mem _ fun k _ =>
          Subring.mul_mem _ (map_powerSeries_mem_cone _ _) (apply_mem_cone _ _)
      refine ⟨u, hmem β, v, hmem β', ?_, ?_⟩
      · intro h0
        have h := congrArg constantCoeff hCEq
        rw [h0, zero_mul, constantCoeff_C, map_zero] at h
        exact hqNe21 h
      · refine mul_right_cancel₀ (hChartNonzero q' hqNe21) ?_
        rw [← hu, mul_assoc, ← hCEq, ← map_mul, div_mul_cancel₀ q hqNe21]
    intro f
    exact (show f ∈ S from hS ▸ IntermediateField.mem_top)
  have key := fraction_embedding_of_transcendental omegaMap aMap hd hC x hxt h1 h2 μ hμ
  have h := congrArg (coeff 1) key
  rw [hOmegaEtale, coeff_C] at h
  simpa using h

end ArithmeticCore.ValuedFunctionFields.curve2
