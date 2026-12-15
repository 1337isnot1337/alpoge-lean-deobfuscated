/- Reading edition
Equips complex-valued algebra homomorphisms with the topology of pointwise convergence,
proves evaluation is continuous and characterizes convergence by evaluation at each
element.
-/

import Mathlib

namespace AbelianVarietyArithmetic.ComplexPoints

variable {F R : Type} [Field F] [CommRing R] [Algebra F R] [Algebra F ℂ]

noncomputable scoped instance : TopologicalSpace (R →ₐ[F] ℂ) :=
  .induced (fun (w : R →ₐ[F] ℂ) (a : R) => w a) inferInstance

theorem copyIndex : Topology.IsEmbedding fun (w : R →ₐ[F] ℂ) (a : R) => w a :=
  ⟨⟨rfl⟩, DFunLike.coe_injective⟩

theorem continuous_eval2 (a : R) : Continuous fun w : R →ₐ[F] ℂ => w a :=
  (continuous_apply a).comp copyIndex.continuous

theorem tendsto_iff_rel_add_rel {α : Type} {l : Filter α} {w : α → R →ₐ[F] ℂ} {o : R →ₐ[F] ℂ} :
    Filter.Tendsto w l (nhds o) ↔ ∀ a, Filter.Tendsto (fun t => w t a) l (nhds (o a)) :=
  copyIndex.tendsto_nhds_iff.trans tendsto_pi_nhds

end AbelianVarietyArithmetic.ComplexPoints
