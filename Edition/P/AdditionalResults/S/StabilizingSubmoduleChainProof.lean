/- Reading edition
Proves the existence of a submodule chain between E and V stabilizing by step ρ, where an
operator maps power-filtered products into successive terms under finite-generation and
rank hypotheses.
-/

import P.AdditionalResults.M.ModPSpanWitnessesAndAnalyticLifts
import P.AdditionalResults.C.CartierOperatorSubmoduleChains
import P.AdditionalResults.C.CartierOperatorFrameReduction

set_option autoImplicit false
namespace UniformBounds2
theorem perm_apply_eq_of_fixes_torsion : integralFunctionsAlgebraic := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C pp f₀ f c E V K ρ J hApproxFormula r hGeneralAux exponentTuple ch cl ld
  have := Fact.mk pp
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  have := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨C₀, c₀⟩ := DerivationHeights.Frame2.exists_cartier_operator p k Ω τ t D₀ pp f₀
  have := f₀.sep
  have e : ∀ i j, D i (algebraMap Ω R (t j)) = if i = .inl j then 1 else 0 := fun i j => f.dual i (.inl j)
  obtain ⟨h2, h3, h4, h5, hHypLast⟩ := Weierstrass2.hyp rfl rfl c.lin c.mon f.dual c.gen c₀.gen fun a b =>
    ⟨D₀ a b, ((DerivationHeights.Frame2.J.chain_of_normal f₀.dual (IsScalarTower.toAlgHom k Ω R) (D (.inl a)) b).trans (by simp [e])).symm⟩
  obtain ⟨F, n, a, b⟩ := Weierstrass2.perm_apply_eq_of_fixes_torsion c.lin h2 h3 (fun a => D (.inl a)) h4 h5 hHypLast hApproxFormula r hGeneralAux exponentTuple ch cl ((Weierstrass2.lead c.lin).1 ld)
  exact ⟨F, n, a, fun i => ⟨(b i).1, (b i).2.1, (b i).2.2.1, ⟨(b i).2.2.2.1.1, (Weierstrass2.lead c.lin).2 (b i).2.2.2.1.2⟩, (b i).2.2.2.2⟩⟩
end UniformBounds2
