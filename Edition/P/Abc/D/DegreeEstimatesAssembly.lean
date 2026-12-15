/- Reading edition
Assemble the degree estimates once C covers both (3 + 4√(Gaussian fourth moment))π
and 16 · 90 + 416. The discretization and section estimates account for the two bounds.
-/

import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimates
import P.Abc.D.DisjointBlockDegreeEstimate
import P.Abc.N.NodePairingFourPointConstants

section

noncomputable section
namespace ArithBounds.Abc.ExplicitConstants
open AuxiliaryTheory

theorem degree_estimates_of_constants {A : ArithmeticModel} (d : DegreeTheory A) {C : ℝ} (hP : (3 + 4 *
    √gaussianFourthMoment) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.DegreeEstimates C :=
  ⟨by linarith, discretization_bound_holds d hP, box_defect_bound_holds d (by linarith), disjoint_block_bound_holds d (by linarith),
    evaluation_bound_holds d (by linarith), local_bounds_holds d (by linarith), good_reduction_bound_holds d
                              (by linarith),
    node_bound_holds d hC, valuation_pairing_holds d (by linarith), four_point_holds d (by linarith)⟩

end ArithBounds.Abc.ExplicitConstants
