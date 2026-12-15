/- Reading edition
Proves the irreducible ideal facts by combining invariance of irreducibility under base
change with an antisymmetry argument identifying a span of a singleton ideal.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.A.AlgClosedPointsAndUnits

set_option autoImplicit false
namespace UniformPoints2.ComputablePointCovers

theorem irreducible_ideal_facts_proof : UniformPoints2.irreducibleIdealFacts := fun _ _ _ _ _ _ _ _ => ⟨fun _ => irreducible_map_iff_of_is_alg_closed, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end UniformPoints2.ComputablePointCovers
