/- Reading edition
Shows the local admissibility predicate on partition paths is preserved by admissible
renamings of configurations and by adding two paths that both satisfy it.
-/

module

public import P.Auxiliary.S.SchemeTensorsAndDimensionLimitsPart2
public import P.Auxiliary.A.AgreementSetoidsAndRenamings
import P.Auxiliary.A.AdmissiblePartitionPathsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {I : Finset BinaryIndex} {E : Finset ℝ}

theorem local_move {x : PartitionPath BinaryIndex} (hx : Local2 I E x) {g : Equiv.Perm (Config BinaryIndex)}
    (hg : Renaming g I) : Local2 I E (x.move g) := by
  obtain ⟨hc, hi⟩ := IntersectionBounds2.admissible_move ⟨hx.1, hx.2.1⟩ hg
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [PartitionPath.move, hx.2.2.2 s t hs hst hE]

theorem local_add {x x' : PartitionPath BinaryIndex} (hx : Local2 I E x) (hx' : Local2 I E x') :
    Local2 I E (x.add x') := by
  obtain ⟨hc, hi⟩ := Finset.union_self I ▸ IntersectionBounds2.admissible_add_union ⟨hx.1, hx.2.1⟩ ⟨hx'.1, hx'.2.1⟩
  refine ⟨hc, hi, hx.2.2.1, fun s t hs hst hE => ?_⟩
  simp only [PartitionPath.add, not_le.mpr hs, not_le.mpr (hs.trans_le hst), ↓reduceIte,
    hx.2.2.2 s t hs hst hE, hx'.2.2.2 s t hs hst hE]

end AuxiliaryTheory.PlanarValuation
