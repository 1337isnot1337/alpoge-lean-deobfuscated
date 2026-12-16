/- Reading edition
Defines even and odd coordinate embeddings mod p^(j+1), signedCoordinateSum,
transformedGrowthSum, shear compatibility, and growthMatchingClosure, then constructs
evenCoordinateAction of LinearGroup p j on W.M via rho2 along evenEmbedding.
-/

module

public import P.PrimeCoordinates.D.DigitSumInvarianceAndShiftBounds
public import P.PrimeCoordinates.E.EquivariantAsymptoticUltralimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

def evenEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def oddEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev LevelVector (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev LinearGroup (p j : ℕ) := finitaryLinearGroup (ZMod (p ^ (j + 1)))
abbrev evenLinearForm (a : LevelVector p j) : SampleDomain → ZMod (p ^ (j + 1)) := coordLinearForm _ evenEmbedding a
abbrev basisVector (l : ℕ) : LevelVector p j := Finsupp.single l 1
abbrev basisImage (g : LinearGroup p j) (l : ℕ) : LevelVector p j := g.1 (basisVector l)
def coordinateExpansion (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : CoordBlock := ⟨rho2 _ ι g, {digitIndex (p ^ (j + 1)) (ι l)}⟩
def signedCoordinateSum (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (β : ℕ →₀ ℝ) : W.M.F :=
  coneSum β.support fun l => level2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) (β l)
def transformedGrowthSum (G : LevelFunction W j) (g : LinearGroup p j) (s : Finset ℕ) : W.M.F := coneSum s fun l => G.up (j + 1) (evenLinearForm (basisImage g l))
def truncatedSum (G : LevelFunction W j) (d : ℕ) : W.M.F := transformedGrowthSum G 1 (Finset.range d)
def IsEvenOddShear (p j d : ℕ) (σ : RenamingGroup) : Prop :=
  Renaming σ.1 (initialCoordSet (p ^ (j + 1)) evenEmbedding d ∪ initialCoordSet (p ^ (j + 1)) oddEmbedding d) ∧ ∀ l < d,
    rename2 σ (coord2 (p ^ (j + 1)) (evenEmbedding l)) = (fun ω => coord2 (p ^ (j + 1)) (evenEmbedding l) ω + coord2 (p ^ (j + 1)) (oddEmbedding l) ω) ∧
    rename2 σ (coord2 (p ^ (j + 1)) (oddEmbedding l)) = coord2 (p ^ (j + 1)) (oddEmbedding l)
def AvoidsOddCoordinates (p j : ℕ) (u : W.M.F) : Prop := ∃ I, SupportedOn I u ∧ ∀ l, digitIndex (p ^ (j + 1)) (oddEmbedding l) ∉ I
def AvoidsLevelCoordinates (p j : ℕ) (u : W.M.F) : Prop := ∃ I, SupportedOn I u ∧ ∀ l, digitIndex (p ^ (j + 1)) l ∉ I
def DependsOffLevelCoordinates (p j : ℕ) {Δ : Type} (Z : SampleDomain → Δ) : Prop :=
  ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ ∀ l, digitIndex (p ^ (j + 1)) l ∉ I
def IsShearCompatible (d : ℕ) (g : LinearGroup p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  AvoidsOddCoordinates p j u ∧ Filtration2.CancelsOnSteps ((CoordBlock.ofFinset (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).top W) (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, IsEvenOddShear p j d σ → σ • (u ⊞₂ signedCoordinateSum W oddEmbedding g β) = u ⊞₂ signedCoordinateSum W oddEmbedding g β
def EventuallyMatchesGrowth (G : LevelFunction W j) (g : LinearGroup p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, IsShearCompatible d g β u ∧ pairing2 (truncatedSum G d) u = pairing2 (truncatedSum G d) (signedCoordinateSum W evenEmbedding g β)
def growthMatchingClosure (G : LevelFunction W j) (g : LinearGroup p j) : Set W.M.F := closure {u | ∃ β, EventuallyMatchesGrowth G g β u}
theorem exists_even_coordinate_action (W : ResidueClosureModel p) (j : ℕ) : ∃ a : GroupAction2 (LinearGroup p j) W.M, ∀ g y, a.toFiltration3 g y = rho2 _ evenEmbedding g • y :=
  ⟨GroupAction2.comp ⟨W.act, W.hActDim⟩ (rho2 _ evenEmbedding), fun _ _ => rfl⟩
def evenCoordinateAction (W : ResidueClosureModel p) (j : ℕ) : GroupAction2 (LinearGroup p j) W.M := (exists_even_coordinate_action W j).choose
theorem even_coordinate_action_apply (g : LinearGroup p j) (y : W.M.F) : (evenCoordinateAction W j).toFiltration3 g y = rho2 _ evenEmbedding g • y := (exists_even_coordinate_action W j).choose_spec g y

end AuxiliaryTheory.PrimeCoordinates
