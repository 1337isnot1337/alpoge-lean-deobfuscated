/- Reading edition
Shows that lattice-valued sequences tending to zero are eventually zero, alongside
countability of period lattices.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem lattice_countable2 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.countable_iff.2 inferInstance
  exact Set.to_countable _

theorem eventually_eq_zero_of_tendsto_lattice {ι : Type*} {F : Filter ι} (L : PeriodPair)
    {u : ι → ℂ} (hu : ∀ᶠ i in F, u i ∈ L.lattice) (h : Tendsto u F (𝓝 0)) :
    ∀ᶠ i in F, u i = 0 := by
  have hd : DiscreteTopology (L.lattice : Set ℂ) := inferInstanceAs (DiscreteTopology L.lattice)
  have h0 : (L.lattice : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ) :=
    inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 hd 0 L.lattice.zero_mem)
  filter_upwards [h.eventually (mem_nhdsWithin_iff_eventually.1 h0), hu] with i h1 h2
  by_contra hNonzero
  exact h1 hNonzero h2

end ArithmeticResults
