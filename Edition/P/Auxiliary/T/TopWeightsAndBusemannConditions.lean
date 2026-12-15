/- Reading edition
Defines single-entry and staircase weights, subexponential tail conditions, and Busemann
slope compatibility and additivity predicates for points of a height model.
-/

module

public import P.Auxiliary.F.ForwardStepForAllRanks

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

def levelWeight {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def prefixWeight {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 :=
  if j = o then i else if j < o then 1 else 0

def blockLevelWeights {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 :=
  levelWeight (o p.1) (t p.1) p.2

namespace GrowthScale
variable (R : GrowthScale)

def Small2 (Y : IntegerProcess) : Prop := ∀ ε > 0, R.ImportedBelow Y fun i => Real.exp (ε * R.J i)

end GrowthScale

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)

def levelPoint (o : Fin R.n) (t : ℝ≥0) (Z : IntegerProcess) : W.X :=
  W.K (fun _ : Unit => Z) fun p => levelWeight o t p.2

def InfiniteDepthScaling : Prop := ∀ (u u' : ℕ → ℕ) (ξ compositeMap : ℝ≥0) (x z : W.X), (Place2.inf u).withinBounds R → (Place2.inf u').withinBounds R →
  ξ * (Place2.inf u).depth R = compositeMap * (Place2.inf u').depth R →
  (Place2.inf u).depth R * W.busemannSlope _ x (W.ν (.inf u) (ξ • z)) =
    (Place2.inf u').depth R * W.busemannSlope _ x (W.ν (.inf u') (compositeMap • z))

def Top (𝔭 : Place2) (w : W.X) : Prop := ∀ x, W.busemannSlope 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def PairingBoxLowerBound (𝔭 : Place2) (w Θ : W.X) : Prop :=
  ∀ x, W.busemannSlope 𝔭 x (W.ν 𝔭 w) + pairing2 x Θ ≤ W.busemannSlope 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end HeightModel
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
