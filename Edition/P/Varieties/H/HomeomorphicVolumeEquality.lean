/- Reading edition
Deduces that homeomorphic configurations carry equal volumes from the bounded generators
input bundle by invoking its polynomial perturbation reduction.
-/

import P.Varieties.P.PullbackFormDefinitions
import P.Varieties.P.PackageTransferAndVolumeInvariance
namespace ProjectiveVarieties2.OperatorModel
theorem homeomorphic_volume_eq_of_inputs : ExtendedLaws → HomeomorphicVolumeEqual := fun H _ _ _ _ _ _ _ K _ K₀ Φ => VolumeEquality.total_volume_eq H K₀ K Φ
end ProjectiveVarieties2.OperatorModel
