/- Reading edition
Sets up even and odd coordinate embeddings, level vectors, shear-compatible renamings and
growth-matching closures, and shows an action of the auxiliary generator group through
even coordinates exists.
-/

module

public import P.AuxiliaryBounds.M.MatrixInvariantFamilySumApproximations
public import P.PrimeCoordinates.E.EquivariantAsymptoticUltralimitConstruction

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (level2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

def evenEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l, fun _ _ h => by simpa using h⟩
def oddEmbedding : ℕ ↪ ℕ := ⟨fun l => 2 * l + 1, fun _ _ h => by simpa using h⟩
abbrev PrimePowerCoordSpace (p j : ℕ) : Type := ℕ →₀ ZMod (p ^ (j + 1))
abbrev LinearGroup (p j : ℕ) := finitaryLinearGroup (ZMod (p ^ (j + 1)))
abbrev evenForm (a : PrimePowerCoordSpace p j) : SampleDomain → ZMod (p ^ (j + 1)) := tripleForm _ evenEmbedding a
abbrev basisVector (l : ℕ) : PrimePowerCoordSpace p j := Finsupp.single l 1
abbrev basisImage (g : LinearGroup p j) (l : ℕ) : PrimePowerCoordSpace p j := g.1 (basisVector l)
def coordinateExpansion (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : SignedDigitExpansion := ⟨rho2 _ ι g, {digitIndex (p ^ (j + 1)) (ι l)}⟩
def weightedBoxSum (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (β : ℕ →₀ ℝ) : W.M.F :=
  coneSum β.support fun l => level2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) (β l)
def basisLiftSum (G : DigitFamily W j) (g : LinearGroup p j) (s : Finset ℕ) : W.M.F :=
  coneSum s fun l => G.up (j + 1) (evenForm (basisImage g l))
def initialLiftSum (G : DigitFamily W j) (d : ℕ) : W.M.F := basisLiftSum G 1 (Finset.range d)
def IsInitialShear (p j d : ℕ) (σ : RenamingGroup) : Prop :=
  Renaming σ.1 (initialCoordSet (p ^ (j + 1)) evenEmbedding d ∪ initialCoordSet (p ^ (j + 1)) oddEmbedding d) ∧ ∀ l < d,
    rename2 σ (coord2 (p ^ (j + 1)) (evenEmbedding l)) =
      (fun ω => coord2 (p ^ (j + 1)) (evenEmbedding l) ω + coord2 (p ^ (j + 1)) (oddEmbedding l) ω) ∧
    rename2 σ (coord2 (p ^ (j + 1)) (oddEmbedding l)) = coord2 (p ^ (j + 1)) (oddEmbedding l)
def SupportedAwayFromOddDigits (p j : ℕ) (u : W.M.F) : Prop := ∃ I, SupportedOn I u ∧ ∀ l, digitIndex (p ^ (j + 1)) (oddEmbedding l) ∉ I
def SupportedAwayFromDigits (p j : ℕ) (u : W.M.F) : Prop := ∃ I, SupportedOn I u ∧ ∀ l, digitIndex (p ^ (j + 1)) l ∉ I
def DependsAwayFromDigits (p j : ℕ) {Δ : Type} (Z : SampleDomain → Δ) : Prop :=
  ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ ∀ l, digitIndex (p ^ (j + 1)) l ∉ I
def IsShearInvariantLift (d : ℕ) (g : LinearGroup p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  SupportedAwayFromOddDigits p j u ∧
    Filtration2.CancelsOnSteps ((SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).top W) (indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) u ∧
    ∀ σ, IsInitialShear p j d σ → σ • (u ⊞₂ weightedBoxSum W oddEmbedding g β) = u ⊞₂ weightedBoxSum W oddEmbedding g β
def IsEventualGramLift (G : DigitFamily W j) (g : LinearGroup p j) (β : ℕ →₀ ℝ) (u : W.M.F) : Prop :=
  ∀ᶠ d in atTop, IsShearInvariantLift d g β u ∧ pairing2 (initialLiftSum G d) u = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β)
def eventualGramLiftClosure (G : DigitFamily W j) (g : LinearGroup p j) : Set W.M.F := closure {u | ∃ β, IsEventualGramLift G g β u}
theorem exists_even_action (W : ResidueClosureModel p) (j : ℕ) :
    ∃ a : GroupAction2 (LinearGroup p j) W.M, ∀ g y, a.toFiltration3 g y = rho2 _ evenEmbedding g • y :=
  ⟨⟨W.act.comap2 _, fun _ => W.hActDim _⟩, fun _ _ => rfl⟩
def evenAction (W : ResidueClosureModel p) (j : ℕ) : GroupAction2 (LinearGroup p j) W.M := (exists_even_action W j).choose
theorem even_action_to_filtration (g : LinearGroup p j) (y : W.M.F) : (evenAction W j).toFiltration3 g y = rho2 _ evenEmbedding g • y :=
  (exists_even_action W j).choose_spec g y
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
