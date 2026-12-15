/- Reading edition
Builds local point data indexed by rational primes from a family of points and bounds its
support weight by log-weighted centered norms.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.MetricCone

variable {A : ArithmeticModel}

def restrictedLocalPointData (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : ArithmeticModel.LocalPointData A where
  supp := Ps
  n := fun P => (A.pl P).nu2 (if P ∈ Ps then x P else 0)
  volume3 := fun P => ((A.pl P).center_properties _ 0).2.1

theorem supp_restricted_local_point_data (Ps : Finset Nat.Primes) (x : Nat.Primes → A.M.F) : (restrictedLocalPointData Ps x).supp = Ps := rfl

theorem restricted_local_point_data_apply_of_mem {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) {P : Nat.Primes} (hP : P ∈ Ps) :
    (restrictedLocalPointData Ps x).n P = (A.pl P).nu2 (x P) := by
  simp [restrictedLocalPointData, hP]

theorem restricted_local_height_le_sum_log_mul {Ps : Finset Nat.Primes} (x : Nat.Primes → A.M.F) (M : Nat.Primes → ℝ)
    (hM : ∀ P ∈ Ps, norm2 (x P).center2 ≤ M P) : supportWeight (restrictedLocalPointData Ps x) ≤ ∑ P ∈ Ps, Real.log P * M P := by
  unfold supportWeight
  rw [supp_restricted_local_point_data]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [restricted_local_point_data_apply_of_mem x hP, (A.pl P).dist_center_origin]
  exact mul_le_mul_of_nonneg_left (hM P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))

end ZeroEstimates
