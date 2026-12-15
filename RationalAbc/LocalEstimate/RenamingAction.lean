import RationalAbc.LocalEstimate.ValuedActions
import RationalAbc.LocalEstimate.RenamingTransport

/-!
# From equivariance of residues to transport of all steps

A renaming may rearrange a whole finite tuple of digits. The group below
specializes archive P.M85227:23–46 to the digit model of P.M27058.
The inverse is local because the restriction to the chosen digits
is itself a permutation.

In P.M35644:27–28 the prime model supplies an action preserving length.
Its induced action on filtrations is computed on steps at lines 46–55.
Here we take those two fields together as a `LengthAction` and assume
the equivariance field of P.M46990:46–47, writing the action on samples
as precomposition by the inverse as in P.M27058:27. That one identity
yields a single order isomorphism that works for every tuple, weight
and threshold. The construction of the equivariant family remains open
in this file.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.ResidueSampling.Coordinates
variable {g h : Equiv.Perm Outcome} {I : Finset Index}

theorem Renaming.mul (hg : Renaming g I) (hh : Renaming h I) : Renaming (g * h) I :=
  ⟨fun ω n hn => (hg.1 (h ω) n hn).trans (hh.1 ω n hn), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩

theorem Renaming.inv (hg : Renaming g I) : Renaming g⁻¹ I := by
  obtain ⟨e, he⟩ := hg.permutation
  constructor
  · intro ω n hn
    change g.symm ω n = ω n
    simpa only [Equiv.apply_symm_apply] using (hg.1 (g.symm ω) n hn).symm
  · intro ω ω' agree
    apply e.injective
    change e (read I (g.symm ω)) = e (read I (g.symm ω'))
    rwa [← he, ← he, g.apply_symm_apply, g.apply_symm_apply]

/-- Each permutation has its own finite support. A product can use their union. -/
def finiteRenamings : Subgroup (Equiv.Perm Outcome) where
  carrier := {g | ∃ I, Renaming g I}
  mul_mem' := fun ⟨I, hg⟩ ⟨J, hh⟩ =>
    ⟨I ∪ J, (hg.mono Finset.subset_union_left).mul (hh.mono Finset.subset_union_right)⟩
  one_mem' := ⟨∅, fun _ _ _ => rfl, fun _ _ e => e⟩
  inv_mem' := fun ⟨I, hg⟩ => ⟨I, hg.inv⟩

end RationalAbcReading.Preliminary.ResidueSampling.Coordinates

namespace RationalAbcReading.LocalGeometry
open Preliminary.ResidueSampling.Coordinates
namespace LinearSystems.Coordinates.GaussianGrid
open Sampling ValuedSpace

theorem respectsRenamings_of_equivariance {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : PrimeModel p} {n : ℕ} {ζ : ResidueGeometry.ResidueFamily W n}
    (A : LengthAction finiteRenamings W.M)
    (equivariant : ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → Sample → ZMod (p ^ n)) a (g : finiteRenamings),
      UniformSample (fun ω α => E α ω) → A.act g (ζ E a) = ζ (fun α => E α ∘ g.1.symm) a) :
    RespectsRenamings ζ := by
  intro g I hg
  let τ : finiteRenamings := ⟨g, I, hg⟩
  refine ⟨A.toGroupAction.orderIso τ Unit, A.length τ Unit, ?_⟩
  intro σ _ _ E hE a c
  exact congrArg (fun x : W.M.UnitFiltration => x.step c) (equivariant E a τ hE)

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
