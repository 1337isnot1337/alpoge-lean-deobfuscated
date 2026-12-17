/- Reading edition
Proves integrability of step coefficient profiles against e^(−u), computes the log
prime weight sum over the support at Q as log Q, matches damped masses between the
uniformization and step fibres, and constructs inputs from a disjoint uniform copy.
Names to read with care: `exists_nondegenerate_inputs` is proved from that uniform copy
construction, and `Support2` and `bound5` carry meaningless suffixes.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem intervalIntegrable_firstVariableCoeff_mul_exp (η : ℝ) (ψ : ℕ → ℕ) (s n : ℕ) (hψ : ∀ j, ψ j ≤ n) (a b : ℝ) :
    IntervalIntegrable (fun u => shiftedStepFunction η (fun j => (ψ j : ℝ)) s u * Real.exp (-u)) MeasureTheory.volume a b := by
  have hm : Measurable (shiftedStepFunction η (fun j => (ψ j : ℝ)) s) := by
    unfold shiftedStepFunction
    have hfl : Measurable (fun u : ℝ => ⌊(u - s * η) / η⌋₊) :=
      ((measurable_id.sub_const _).div_const _).nat_floor
    exact Measurable.ite measurableSet_Ici ((measurable_from_nat (f := fun j : ℕ => (ψ j : ℝ))).comp hfl) measurable_const
  have hc : IntervalIntegrable (shiftedStepFunction η (fun j => (ψ j : ℝ)) s) MeasureTheory.volume a b := by
    refine (intervalIntegrable_const (c := (n : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [shiftedStepFunction]
    split_ifs
    · simp only [Real.norm_eq_abs, Nat.abs_cast]
      exact_mod_cast hψ _
    · simp
  exact hc.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem RefinedSetup.sum_logPrimeWeight_suppAtQ_eq_log {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowParameter bound5 upperExponent : ℕ}
    (R : RefinedSetup Support2 K₀ Q cH windowParameter bound5 upperExponent) : ∑ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p = Real.log Q := by
  obtain ⟨primeQ, hQp⟩ : ∃ primeQ : Nat.Primes, (primeQ : ℕ) = Q := ⟨⟨Q, R.hQPrime⟩, rfl⟩
  subst hQp
  have : Fact (primeQ : ℕ).Prime := ⟨primeQ.2⟩
  have hGoodPrime : Good L primeQ := R.hNotDvd5
  have hfin : Finite (𝓞 L →+* algClosureZMod primeQ) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_hom_algClosure_eq_finrank (L := L) (primeQ : ℕ) R.hNotDvd5]
    exact Module.finrank_pos.ne'
  let _ : Fintype (𝓞 L →+* algClosureZMod primeQ) := Fintype.ofFinite _
  have hD : (Fintype.card Support2.w.D : ℝ) ≠ 0 := by
    rw [← Module.finrank_eq_card_basis Support2.w.b]
    exact_mod_cast Module.finrank_pos.ne'
  have hcard : R.suppAtQ.card = Fintype.card Support2.w.D := by
    rw [← Module.finrank_eq_card_basis Support2.w.b, ← card_hom_algClosure_eq_finrank (L := L) (primeQ : ℕ) R.hNotDvd5,
      Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun ι _ => (⟨⟨primeQ, ι⟩, hGoodPrime⟩ : Place2 L)) ?_ ?_ ?_
    · intro ι _
      exact Finset.mem_filter.2 ⟨(R.mem_supp _).2 (Or.inr rfl), rfl⟩
    · intro ι _ ι' _ h
      exact eq_of_heq (Pair.mk.inj (Subtype.mk.inj h)).2
    · intro p hp
      obtain ⟨⟨P, ι⟩, g⟩ := p
      have hP : P = primeQ := Subtype.ext (Finset.mem_filter.1 hp).2
      subst hP
      exact ⟨ι, Finset.mem_univ _, rfl⟩
  have hWeightEq : ∀ p ∈ R.suppAtQ, Support2.w.logPrimeWeight p = Real.log (primeQ : ℕ) / Fintype.card Support2.w.D := by
    intro p hp
    simp only [Ext.logPrimeWeight, (Finset.mem_filter.1 hp).2]
  rw [Finset.sum_congr rfl hWeightEq, Finset.sum_const, hcard, nsmul_eq_mul]
  field_simp

theorem RefinedSetup.sum_dampedMass_inl_eq_uniformization {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B}
    {K₀ Q cH windowParameter bound5 upperExponent : ℕ} (R : RefinedSetup Support2 K₀ Q cH windowParameter bound5 upperExponent) :
    ∑ ν : Fin Support2.N, dampedMass (Real.log Support2.x) (R.S (.inl ν)) = ∑ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b) := by
  have hI : ∀ ν τ, IntervalIntegrable
      (fun u => shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u * Real.exp (-u))
      MeasureTheory.volume 0 (Real.log Support2.x) := fun ν τ =>
    intervalIntegrable_firstVariableCoeff_mul_exp Support2.η (Support2.ψ ν τ) (Support2.start ν) (Support2.num ν) (Support2.psi_le_num ν τ) _ _
  have hb : ∀ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b) =
      ∑ τ, ∑ ν ∈ Finset.univ.filter (fun ν => Support2.matrixBlock ν = b),
        ∫ u in (0 : ℝ)..Real.log Support2.x, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u * Real.exp (-u) := by
    intro b
    unfold dampedMass
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← intervalIntegral.integral_finsetSum fun ν _ => hI ν τ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [ZeroDensityData.stepFiber, bucketWeight, Finset.sum_mul]
  calc ∑ ν : Fin Support2.N, dampedMass (Real.log Support2.x) (R.S (.inl ν))
      = ∑ τ, ∑ ν : Fin Support2.N,
          ∫ u in (0 : ℝ)..Real.log Support2.x, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u * Real.exp (-u) := by
        simp only [dampedMass, RefinedSetup.S]
        exact Finset.sum_comm
    _ = ∑ τ, ∑ b, ∑ ν ∈ Finset.univ.filter (fun ν => Support2.matrixBlock ν = b),
          ∫ u in (0 : ℝ)..Real.log Support2.x, shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u * Real.exp (-u) :=
        Finset.sum_congr rfl fun τ _ => (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (hb b).symm

theorem RefinedSetup.exists_nondegenerate_inputs {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowParameter bound5 upperExponent : ℕ}
    (R : RefinedSetup Support2 K₀ Q cH windowParameter bound5 upperExponent) :
    ∃ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints := by
  have := Support2.qNeZero
  obtain ⟨E, J, -, hE, -⟩ := exists_disjoint_uniform_copy ((R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q')) ∅
  exact ⟨fun k o => (E o).1 k, fun b o => (E o).2 b, hE⟩

end ZetaTheory
