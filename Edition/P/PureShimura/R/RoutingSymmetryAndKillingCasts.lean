/- Reading edition
Shows the equality routing relation is symmetric, characterizes the centralizer of a
single vector by vanishing of the adjoint action, and checks the Killing form commutes
with integer to rational casts.
-/

import P.PureShimura.P.PartnerSubalgebraMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)

variable {D : Datum2}

theorem can_route_symm {u u' : ℕ → SquareMatrix D.n ℤ} (h : LocalCompatibility2 D u u') : LocalCompatibility2 D u' u :=
  ⟨fun N N' a b => (h.action_entry_compatible N N' a b).symm, fun N a x => (h.monoElt N a x).symm, fun N a => (h.inv N a).symm⟩

theorem mem_centralizer_span_singleton_iff {t z : Vec2 D.n ℚ} : z ∈ D.lieCenter (Submodule.span ℚ {t}) ↔ ad D.L ℚ z *ᵥ t = 0 := by
  rw [mem_centralizer_iff2, ad_mul_vec_antisymm, neg_eq_zero]
  refine ⟨fun h => h t (Submodule.mem_span_singleton_self t), fun h x hx => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [ad_smul, smul_mulVec, h, smul_zero]

theorem killing_cast_int (a b : Vec2 D.n ℤ) : bounded_generated_field_properties D (matrixCentralizer a) (matrixCentralizer b) = (bounded_generated_field_properties D a b : ℤ) := by
  simp [bounded_generated_field_properties, matrixCentralizer, killingMatrix2, mulVec, dotProduct]

theorem special_closure_of_analytic_curve (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) (k : K) (hIgnore : Transfer4) (c1 : PointMorphisms) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) (pc : hasSizeBound) (reduction_main2 : ChartVariationExists) (bracket_coroot_sum : SelfCorrespondencePreservesLeafSpace) : hMulLe17 := by
  intro D C σ y u U t y₁ m hW hw p
  obtain ⟨U', -, a1, a2, -, a3⟩ := height_bound_of_offdiag D (correspondenceOfDatum C) σ y y u U (c1 D C) m hW
  obtain ⟨u', hUPrime, -⟩ := (m0 D (correspondenceOfDatum C) σ y y u m).1
  have hRed := bracket_coroot_sum D C σ y u U m hW
  obtain rfl : U = U' := by
    have b := (k D u u' hUPrime _ _ ((k D u u' hUPrime U U' a1).2.1 U U hRed).1).1
    rw [inf_idem] at b
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right b).symm.trans
      (Submodule.eq_of_le_of_finrank_le inf_le_left (a2.trans_le b))
  obtain ⟨x, hx, v, mv, hV⟩ := a3 y₁ hw
  have hUU : IsModularlyIntertwined v U U := fun N hN a ha => by
    obtain ⟨γ, hγ, e1, e2⟩ := hV N hN
    obtain ⟨b, hb, hB⟩ := hRed N hN a ha
    refine ⟨γ.1 *ᵥ b, (c2 D U y γ hγ hW e1).1.le ⟨_, hb, (PrimeFiltrationFamily.int_cast_mulVec_rat _ _).symm⟩, fun i => ?_⟩
    rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
      rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
    refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
    · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
    · exact Finset.dvd_sum fun j _ => (hB j).mul_left _
  obtain ⟨v', hVPrime, -⟩ := (m0 D (correspondenceOfDatum C) σ y₁ x v mv).1
  obtain ⟨l1, hL, -⟩ := hIgnore D v v' hVPrime
  have hd := fun a h => reduction_main2 D (correspondenceOfDatum C) σ y₁ x v a (pc D D C C) mv h
  obtain ⟨s, -, lt⟩ := hd _ (p.2 _ p.1 (ad_mulVec_self _))
  obtain ⟨t', rfl, -⟩ := (l1 _ _ lt).2.2.2.2.2 t rfl
  refine ⟨t', x, v, hx, mv, ⟨(l1 _ _ lt).2.2.2.1 U U hUU p.1, fun a ha e => ?_⟩, ?_⟩
  · have d1 : IsModularlyIntertwined v (Submodule.span ℚ {matrixCentralizer t}) (Submodule.span ℚ {matrixCentralizer t'}) := hL _ _ fun a ha => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
      exact ⟨_, Submodule.mem_span_singleton.2 ⟨c, rfl⟩, (l1 _ _ lt).2.1 c⟩
    have d2 := (k D v' v (can_route_symm hVPrime) _ _ ((k D v' v (can_route_symm hVPrime) U U ((k D v v' hVPrime U U hUU).2.2.2.2 le_rfl).1).2.1 _ _
      (k D v v' hVPrime _ _ d1).2.2.2.1).1).1
    have d3 : IsModularlyIntertwined v (U ⊓ D.lieCenter (Submodule.span ℚ {matrixCentralizer t})) (U ⊓ D.lieCenter (Submodule.span ℚ {matrixCentralizer t'}) ⊓ D.lieCenter (D.partner x)) :=
      hL _ _ fun b hb => by
        have e := mem_centralizer_span_singleton_iff.1 hb.2
        obtain ⟨b', h1, h2⟩ := hd b (p.2 b hb.1 e)
        refine ⟨b', ⟨⟨(l1 _ _ h2).2.2.2.1 U U hUU hb.1, mem_centralizer_span_singleton_iff.2 ?_⟩, (mem_partner_subalgebra_iff hx.1).2 h1⟩, h2⟩
        exact (((l1 _ _ ((l1 _ _ h2).2.2.1 _ _ lt).2.1).2.2.1 _ _ ((l1 _ _ h2).2.1 0)).2.2.2
          (e.trans (zero_smul ℚ b).symm)).trans (zero_smul ℚ b')
    have hInfEqLeft := Submodule.eq_of_le_of_finrank_le inf_le_left (d2.trans (k D v v' hVPrime _ _ d3).1)
    exact (mem_partner_subalgebra_iff hx.1).1 (hInfEqLeft.ge ⟨ha, mem_centralizer_span_singleton_iff.2 e⟩).2
  · have := ((l1 _ _ lt).2.2.1 _ _ lt).2.2.1
    rw [killing_cast_int, killing_cast_int] at this
    exact_mod_cast this.symm

end PureShimura2.LinearGroup.CoordinateAgreement
