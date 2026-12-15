/- Reading edition
Assembles previously established component results to prove that frame combinations
satisfying the base laws admit approximate coordinate transport under the generation and
completion hypotheses.
-/

module

public import P.Zeta.F.FrameTransportAndSymmetryAssembly
public import P.Zeta.L.LabelSymmetryMonoidLaws
public import P.Zeta.L.LabelSymmetryCongruenceProof
public import P.Zeta.I.IntegralTransvectionSymmetryProof
public import P.Zeta.T.TeichmullerDiagonalSymmetryProof
public import P.Zeta.T.TransportFromDetOneSymmetry

@[expose] public section

namespace ZetaTheory.WittFrameConstruction

theorem frame_transport_of_symmetry : FrameTransportOfMatrixLaws :=
  WittCoordinates2.WittVectors.coordinate_transport_step WittCoordinates2.WittVectors.label_symmetry_one_and_mul WittCoordinates2.WittVectors.label_symmetry_mod_pow_congruence
    WittCoordinates2.WittVectors.int_transvection_label_symmetry WittCoordinates2.WittVectors.teichmuller_diagonal_label_symmetry WittCoordinates2.WittVectors.frame_transport_of_det_one_label_symmetry

end ZetaTheory.WittFrameConstruction
