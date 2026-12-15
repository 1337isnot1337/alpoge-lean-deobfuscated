/- Reading edition
Combines distance inequalities for lattice joins and meets with a bound on accumulated
degree errors to establish the reduction lattice laws.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination

private theorem dist_sup_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ a') (b ⊔ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), ValuedLattice.valDist_sup_le a b a']

private theorem dist_inf_le_add {L : Type*} [Lattice L] [ValuedLattice L] (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ a') (b ⊓ b') ≤ ValuedLattice.dist2 a b + ValuedLattice.dist2 a' b' := by
  have right := ValuedLattice.valDist_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [ValuedLattice.valDist_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), ValuedLattice.valDist_inf_le a b a']

private theorem two_mul_div_le_mu {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have hcSum : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.D_pos2
  have hq := hK.prime_pow_real_pos 60
  have hGrowth := hK.hundred_mul_pow_le_pow (i := 9) (j := 20) (by norm_num)
  have hGrowthEstimate2 := (hK.prime_pow_real_pos 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.Q_pow_mul_D_le_eta_mul_mu
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.mu_nonneg
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have e3 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have hEstimate12 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right e3 hq.le).trans e2

theorem reduction_lattice_laws_of_slope : approximationLatticeLawsReduction := by
  intro hSlopeInput A n ι _ _ K dep τ a hK _ T T' U U' ϱ rhoPrime c c' hT
  have primeDensityFilter := hSlopeInput K.S
  obtain ⟨wLift, hTDep, hMeas4⟩ := hT
  have hD := hK.D_pos2
  have hμ := hK.mu_nonneg
  refine ⟨fun hRhoBound hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨wLift, hTDep.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      primeDensityFilter.mono hMeas4 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans hRhoBound⟩
  obtain ⟨hSub2, hSup3, hBoxLe⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, hInfBound⟩ := K.S.additionLawsExistIff.box.sup T T' wLift hSub2
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.prime_pow_real_pos 60
    positivity
  have hX : 4 - A.indexWeight T - A.indexWeight T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have hCount := two_mul_div_le_mu hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.indexWeight T - A.indexWeight T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have hSupEvent := primeDensityFilter.and (primeDensityFilter.and hMeas4 hBoxLe) (primeDensityFilter.of_bound2 bsup hsum hε)
  have hInfEvent := primeDensityFilter.and (primeDensityFilter.and hMeas4 hBoxLe) (primeDensityFilter.of_bound2 hInfBound hsum hε)
  refine ⟨⟨LocalExpansionData.generated_sup wLift hSub2, ?_, primeDensityFilter.mono hSupEvent count fun P _ hP E hE => ?_⟩,
    ⟨LocalExpansionData.generated_inf wLift hSub2, ?_, primeDensityFilter.mono hInfEvent count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [dist_sup_le_add (A.reduce2 P T) (A.reduce2 P T') (U P E) (U' P E),
      ValuedLattice.valDist_triangle (A.reduce2 P (T ⊔ T')) (A.reduce2 P T ⊔ A.reduce2 P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [dist_inf_le_add (A.reduce2 P T) (A.reduce2 P T') (U P E) (U' P E),
      ValuedLattice.valDist_triangle (A.reduce2 P (T ⊓ T')) (A.reduce2 P T ⊓ A.reduce2 P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
