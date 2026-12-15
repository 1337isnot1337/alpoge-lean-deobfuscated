/- Reading edition
Proves that the core interface hypotheses, together with Galois compatibility and paired
subspace bounds for every scheme, imply the uniform intertwiner lifting conclusion.
-/

import P.PureShimura.G.GradedProjectorDecompositions
import P.PureShimura.P.PartnerSubalgebraMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix Set PureShimura2.L PureShimura2.LinearGroup

theorem top : uniformFromCore := fun em hInput hu hKLe hAuxBound ne h => ⟨ne, fun S D ℓ _ y m => by
  obtain ⟨g1, g2, hCoreAux⟩ := (h S).1 D ℓ y m
  refine ⟨(g2 1 one_pos).imp fun s d σ f => ?_, fun s => ?_⟩
  · obtain ⟨u, a, -⟩ := d σ f
    obtain ⟨⟨g, b, -⟩, c⟩ := g1 σ u a
    refine ⟨g, ⟨u, a, b⟩, fun g' ⟨u', a', b'⟩ => ?_⟩
    have := limit_mul_eq_of_congr (A := 1) (B := 1) b b' fun N q => by rw [mul_one, one_mul]; exact sameValueAt_symm (c u' a' N q)
    rwa [padicCast_one, mul_one, one_mul] at this
  obtain ⟨H, e, p⟩ := hCoreAux s
  obtain ⟨j, i⟩ := em ℓ
  have pa := (h S).2 D ℓ y m j i s
  rw [show {b : Vec2 D.n ℚ | ad D.L ℝ y *ᵥ countable_algebraicClosure_rat b = 0} = D.lieCenter (D.partner y) from Set.ext fun _ => (LinearGroup.CoordinateAgreement.mem_partner_subalgebra_iff m).symm]
  rw [e] at pa ⊢
  choose 𝔥 h1 h2 using fun g : {g ∈ H | EntrywiseNormBound2 ℓ 2 (g - 1)} => hu _ D.L (g.1.map j)
    ⟨(p _ g.2.1).1.1.map j.mapMatrix, hasHomogeneousRepresentation_map2 j (p _ g.2.1).1.2⟩ (hInput ℓ j _ _ g.2.2)
  have st : ∀ W, PreservesSubmodule (⋃ g, 𝔥 g) W ↔ PreservesSubmodule ((·.map j) '' {g ∈ H | EntrywiseNormBound2 ℓ 2 (g - 1)}) W := fun W =>
    ⟨fun a => forall_mem_image.2 fun g u => (h2 ⟨g, u⟩ W).1 (fun x t => a x (mem_iUnion.2 ⟨_, t⟩)) _ rfl,
      fun a x t => (mem_iUnion.1 t).elim fun g t => (h2 g W).2 (fun _ o => a _ ⟨g, g.2, o.symm⟩) x t⟩
  have fx : ∀ a : Vec2 D.n ℚ_[ℓ], (∀ g ∈ H, g *ᵥ a = a) → ∀ x ∈ ⋃ g, 𝔥 g, x *ᵥ (j ∘ a) = 0 := fun a f x t => (mem_iUnion.1 t).elim fun g t =>
    (h1 g x t).2 _ ((ringHom_comp_mulVec2 j _ a).symm.trans (congrArg _ (f _ g.2.1)))
  have hd := fun b (u : b ∈ D.lieCenter (D.partner y)) g w => (p g w).2.2.2 b ((LinearGroup.CoordinateAgreement.mem_partner_subalgebra_iff m).1 u)
  have hRatToComplex : (fun x : Vec2 D.n ℚ => permutationTags (countable_algebraicClosure_rat x)) = fun x i => (x i : ℂ) := funext fun x => funext fun i => Complex.ofReal_ratCast (x i)
  obtain ⟨hUnionSpec, hUnionBound⟩ := hKLe D y m (⋃ g, 𝔥 g) (fun x t => ⟨(mem_iUnion.1 t).elim fun g t => (h1 g x t).1,
    (Submodule.span_le (p := LinearMap.ker x.mulVecLin)).2 (forall_mem_image.2 fun b u => (congrArg (x *ᵥ ·)
      ((congrFun hRatToComplex b).trans (funext fun i => (map_ratCast j (b i)).symm))).trans (fx _ (hd b u) x t))⟩) fun T P a f =>
    pa T P a fun g u d => a.forall_filtration_iff_kernels.2 (fun k => (st _).1 (a.forall_filtration_iff_kernels.1 f k)) _ ⟨g, ⟨u, d⟩, rfl⟩
  refine ⟨fun a => ⟨fun f => mem_span_iff_functionals.2 fun ψ => ?_, fun u g w => (Submodule.span_le (p := LinearMap.eqLocus g.mulVecLin .id)).2
    (forall_mem_image.2 fun b t => hd b t g w) u⟩, hAuxBound ℓ j _ H (fun g w => ⟨(p g w).2.1, (p g w).2.2.1⟩) fun W a =>
      (hUnionBound W ((st W).2 a)).imp fun W' b => ⟨b.1, (st W').1 b.2⟩⟩
  obtain ⟨r, t⟩ := j.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have := hUnionSpec _ (fx a f)
  rw [degreeBlock, hRatToComplex] at this
  exact (congrArg (· ∈ _) (funext fun i => congrArg ψ (LinearMap.congr_fun t (a i)))).mp (mem_span_iff_functionals.1 this (ψ ∘ₗ r))⟩

end PureShimura2.baseMultiplicity
