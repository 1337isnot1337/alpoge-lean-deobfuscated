/- Reading edition
Proves the operator chain stabilization statement, producing nonvanishing of the operator
on scaled monomials and a right invertible stage in any long enough chain.
-/

import P.AdditionalResults.M.ModPReductionStatementChain
import P.AdditionalResults.S.SemilinearChainStoppingLemma
import P.AdditionalResults.C.CartierOperatorFrameReduction

set_option autoImplicit false
namespace DifferentialHeightBounds.FieldTensorLift
open UniformBounds2
theorem main_holds2 : DifferentialHeightBounds.OperatorChainStabilizes := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c
  refine ⟨fun η hEtaPos => ?_, fun W V K ρ J hFormula r hGeneralAux ch cl => ?_⟩
  · obtain ⟨h, e⟩ := c.gen η
    obtain ⟨β, hβ⟩ : ∃ β, h β ≠ 0 := by
      by_contra! z
      exact hEtaPos (e.trans (Finset.sum_eq_zero fun α _ => by rw [z, zero_pow pp.ne_zero, zero_mul]))
    have := c.scalar_descends h β
    rw [← e] at this
    refine ⟨∏ l, t l ^ (β (.inl l)).rev.1, fun i => (β (.inr i)).rev, fun z => hβ (this.symm.trans (Eq.trans (congrArg C ?_) z))⟩
    simp only [Fintype.prod_sum_type, Algebra.smul_def, map_prod, map_pow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    ring
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := DerivationHeights.Frame2.exists_cartier_operator p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨-, -, h4, h5, hHypRest⟩ := Weierstrass2.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((DerivationHeights.Frame2.J.chain_of_normal f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨n, l, h⟩ := stop c.lin (fun a => D (.inl a)) h4 h5 hHypRest hFormula r hGeneralAux ch cl
  exact ⟨n, l, Weierstrass2.cartierImage c.lin _, fun _ ⟨g, m, e⟩ => e ▸ cl n l g m, fun g m => ⟨g, m, rfl⟩, (Weierstrass2.lead c.lin).2 h⟩
end DifferentialHeightBounds.FieldTensorLift
