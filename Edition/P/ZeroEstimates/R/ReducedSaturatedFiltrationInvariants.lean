/- Reading edition
Pushes a saturated filtration forward along a residue reduction and defines its reduced
fiber filtrations, jet-span suprema, pointwise dimension defects, and integrated order
invariants.
-/

module
public import P.ZeroEstimates.S.SaturatedGradedFamilyReduction

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

def reduceSaturatedFiltration (c : SaturatedFiltration M) : SaturatedFiltration R where
  step a := Z.reducedSaturatedFamily (c.step a)
  fin := by
    have : (Set.range fun a => Z.reducedSaturatedFamily (c.step a)) = Z.reducedSaturatedFamily '' Set.range c.step := by
      ext x; simp
    rw [this]; exact c.fin.image _
  deg a := (Z.reduced_saturated_family_spec (c.deg a)).1
  anti _ _ h := Z.reduced_saturated_family_mono (c.anti h)
  left a := by
    obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by simp only [h s hs]⟩
  low := by
    obtain ⟨a, ha⟩ := c.low
    exact ⟨a, by simp only [ha, Z.redFamily_const, Z.red_top]⟩
  high := by
    obtain ⟨a, ha⟩ := c.high
    exact ⟨a, by simp only [ha, Z.redFamily_const, Z.red_bot]⟩

def filtrationFiber (c : SaturatedFiltration M) (p : algClosureZMod P × algClosureZMod P) : R.F := (Z.reduceSaturatedFiltration c).eval2 p

def reducedJetSpace2 (𝔟 : SaturatedFamily M) (x : OnePoint (algClosureZMod P)) (q : ℕ) : R.Sub (Fin q) :=
  ⨆ e, (Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) q e)

def localDefect2 (𝔟 : SaturatedFamily M) (x : OnePoint (algClosureZMod P)) (q : ℕ) : ℝ := q * 𝔟.growthRate - FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q)

def filtrationDefect (c : SaturatedFiltration M) (x : OnePoint (algClosureZMod P)) (q : ℕ) : ℝ := ∫ a, Z.localDefect2 (c.step a) x q

end ReductionData6

end ZeroEstimates.Field
