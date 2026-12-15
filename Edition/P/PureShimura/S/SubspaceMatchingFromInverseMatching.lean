/- Reading edition
Combines the inverse matching property with a subspace transport hypothesis to derive a
matching statement for subspaces under Galois conjugation.
-/

import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing

set_option autoImplicit false
namespace PureShimura2.LinearGroup
theorem subspace_matching_of_inverse (k : K) (m0 : FrobeniusNorm) : F.FieldEmbeddingTransfer := fun D C σ y y' u U U' m c => by
  obtain ⟨u', w, -⟩ := (m0 D (correspondenceOfDatum C) σ y y' u m).1
  have a := k D u u' w U U' c
  exact ⟨a.1, fun V c' => by simpa using (a.2.1 U V c').1, a.2.2.1, fun r => (k D u' u w.symm U' U (a.2.2.2.2 r).1).2.2.2.1⟩
end PureShimura2.LinearGroup
