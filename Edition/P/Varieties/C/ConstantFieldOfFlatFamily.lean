/- Reading edition
Proves that a flat involutive family of derivations has a finitely generated constant
subfield over which suitable coordinates and derivations form a frame.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.C.ConstantFieldOfDerivations
set_option autoImplicit false

namespace ProjectiveVarieties2.K
open Set IntermediateField DerivationConstants2

theorem flatFrameDescent_of_imported : ImportedAssumptions → FlatFrameDescent := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (constants6 η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.latticeInput (constants6 η) E).1 S y).1
  obtain ⟨y, t⟩ := exists_transcendenceBasis_over_constants η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.left_supplement_of_base (constants6 η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨constants6 η, y, D', fun _ m => m, fg_top_iff.2 (sub2 _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (derivationOverConstants4 η i) fun _ => False.elim⟩, rfl⟩, u⟩

end ProjectiveVarieties2.K
