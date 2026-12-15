/- Reading edition
Applies a reduction to the extended group law using the supplied nonvanishing and addition
properties to establish the required conjunction.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.Heights.Z.ZariskiClosureSubgroup
set_option autoImplicit false

theorem CanonicalHeights2.P.extended_group_law_consequences : CanonicalHeights2.SubgroupClosureAndRationality := fun _ _ _ _ _ L h =>
  ⟨CanonicalHeights2.P.ZariskiClosureSubgroup.exists_addSubgroup_eq_zariski_closure (L := L) (lw := CanonicalHeights2.extendedGroupLaw L) (fun _ _ _ => rfl) h.ne h.add, fun k m => CanonicalHeights2.P.ZariskiClosureSubgroup.projective_mem_add_and_sub (L := L) (lw := CanonicalHeights2.extendedGroupLaw L) (fun _ _ _ => rfl) h.ne h.add k m⟩
