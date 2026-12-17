/- Reading edition
Defines the finite set of shifted indices lying in the exponential band and proves that
the bounded-step profile of the band block weight equals the corresponding full ramp
profile.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.B.BaseGridBandAndWeightIdentities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.FullBandAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.DefectVanishesOn

open Classical in
def activeBandIndices (η : ℝ) (i₀ logTwoSteps : ℕ) : Finset ℕ :=
  (Finset.range (i₀ + logTwoSteps)).filter fun i => insideCentralWindow η ((i : ℤ) - i₀)

theorem bandBlockWeight_step_eq_full_ramp {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) {m : ℕ} (hm : 1 ≤ m) (i₀ logTwoSteps : ℕ)
    (hLogTwoStepsEq : logTwoSteps = ⌈Real.log 2 / η⌉₊) (i : ℕ) :
    (bandBlockWeight η m i).toBoundedStep h η = Full2.linearDecayProfile (baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) (activeBandIndices η i₀ logTwoSteps) m i := by
  rw [subset_ramp_eq_toBoundedStep hh hη eta_le_one_div_fifty i₀ logTwoSteps]
  congr 1
  funext j k
  by_cases hb : insideCentralWindow η k
  · have hKNonneg : 0 ≤ k := by
      by_contra hneg
      have hk : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hneg))
      have hKEtaNonpos : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.mpr hKEtaNonpos
      linarith [hb.1]
    have hKLtKTwo : k < logTwoSteps := by
      have hl := Real.log_le_log (Real.exp_pos _) hb.2
      rw [Real.log_exp] at hl
      have h2 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have h3 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]; linarith
      have h4 : Real.log 2 / η ≤ (logTwoSteps : ℝ) := by
        rw [hLogTwoStepsEq]; exact Nat.le_ceil _
      have h5 : ((k + 1 : ℤ) : ℝ) < ((logTwoSteps : ℤ) : ℝ) := by push_cast; linarith
      have hKAddOneLtKTwo : k + 1 < (logTwoSteps : ℤ) := by exact_mod_cast h5
      omega
    have hU : (k + (i₀ : ℤ)).toNat ∈ activeBandIndices η i₀ logTwoSteps := by
      simp only [activeBandIndices, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
      rw [e]; exact hb
    unfold bandBlockWeight subsetRampWeight
    rw [if_pos hb, if_pos ⟨by omega, by omega, hU⟩]
    exact (ramp_ratio_eq_blockVector hm i j k).symm
  · unfold bandBlockWeight subsetRampWeight
    rw [if_neg hb, if_neg]
    rintro ⟨h0, -, hU⟩
    simp only [activeBandIndices, Finset.mem_filter, Finset.mem_range] at hU
    apply hb
    have e : (((k + (i₀ : ℤ)).toNat : ℕ) : ℤ) - i₀ = k := by omega
    have h3 := hU.2
    rw [e] at h3
    exact h3

end ZetaTheory.Base.FullBandAssembly
