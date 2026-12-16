/- Reading edition
Chooses representatives for the limit lattice and defines adjusted degree using indicatorPoint,
which represents the shifted indicator when possible and defaults to zero. Defines joinDefect.
-/

module

public import P.Auxiliary.L.LevelWitnessModelInstance
public import P.Auxiliary.G.GramPreservingFiltrationEmbeddings
public import P.Auxiliary.L.LevelWeightsAndLocalPairingConditions

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

namespace AdmissibleModelData
variable {R : GrowthScale} (S : AdmissibleModelData R)

abbrev SubmoduleSequence : Type := ℕ → S.A.M.Sub Unit

theorem exists_ultraproduct_of_bdd : ∃ (N : Type) (_ : CompleteValuedLattice N),
    Nonempty (CompleteValuedLattice.UltraLimit R.U (fun _ => S.A.M.Sub Unit) N) :=
  CompleteValuedLattice.exists_ultraproduct_of_bdd R.U _ 1 fun _ => S.A.mass.le

def LimitLattice : Type := S.exists_ultraproduct_of_bdd.choose

instance : CompleteValuedLattice S.LimitLattice := S.exists_ultraproduct_of_bdd.choose_spec.choose

def latticeUltralimit : CompleteValuedLattice.UltraLimit R.U (fun _ => S.A.M.Sub Unit) S.LimitLattice :=
    S.exists_ultraproduct_of_bdd.choose_spec.choose_spec.some

abbrev limitClass : LatticeHom S.SubmoduleSequence S.LimitLattice := S.latticeUltralimit.cls

theorem class_sup (T T' : S.SubmoduleSequence) : S.limitClass (T ⊔ T') = S.limitClass T ⊔ S.limitClass T' :=
    S.limitClass.map_sup' _ _

theorem class_inf (T T' : S.SubmoduleSequence) : S.limitClass (T ⊓ T') = S.limitClass T ⊓ S.limitClass T' :=
    S.limitClass.map_inf' _ _

def representative (T : S.LimitLattice) : S.SubmoduleSequence := (S.latticeUltralimit.surj T).choose

theorem class_representative (T : S.LimitLattice) : S.limitClass (S.representative T) = T := (S.latticeUltralimit.surj T).choose_spec

def rescaleFiltration (y : ℕ → S.A.M.F) (i : ℕ) : S.A.M.F := (S.lam i : ℝ≥0)⁻¹ • y i

def limitFiltration (x : S.X) : Filtration2 S.LimitLattice := S.latticeUltralimit.ultralimitFiltration (S.rescaleFiltration (S.rep x))

structure AdmissibleSubspaceSequence (T : S.SubmoduleSequence) : Prop where
  word : ∀ i, S.A.Generated (T i)
  deg : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i)

def shiftedIndicator (T : S.SubmoduleSequence) (i : ℕ) : S.A.M.F :=
  ((S.lam i : ℝ≥0) • Filtration2.indicator2 (T i)).translate2 (-(⌊(S.lam i : ℝ) * FiniteRankModel.relativeDimension (T i)⌋ : ℤ))

open Classical in
def indicatorPoint (T : S.SubmoduleSequence) : S.X := if h : ∃ x : S.X, S.IsAdmissibleRep (S.shiftedIndicator T) x.1 then h.choose else 0

def degree4 (T : S.SubmoduleSequence) : ℝ := ultrafilterLimit R.U fun i => S.d.deg (T i) / (S.lam i * R.J i)

abbrev P₀ (R : GrowthScale) : Place2 := .inf (u₀ R)

def basePairing (x z : S.X) : ℝ := S.heightModel.busemannSlope (P₀ R) x (S.heightModel.ν (P₀ R) z)

def adjustedDegree (z : S.X) (T : S.SubmoduleSequence) : ℝ := S.degree4 T + S.basePairing (S.indicatorPoint T) z

def IsFlatAt (z : S.X) (T : S.SubmoduleSequence) : Prop := S.AdmissibleSubspaceSequence T ∧ S.adjustedDegree z T = 0

def joinDefect (T T' : S.SubmoduleSequence) : ℝ :=
  ultrafilterLimit R.U fun i => (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)

def weightedShiftedRelation (m : ℕ) (φ : ℝ) (U U' : S.A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ primeFactorFinset m, Real.log ℓ *
    ((S.A.pl ℓ).T.rel (S.A.placeImage ℓ U) ((S.A.pl ℓ).T.joinShiftedUnit (φ * m.factorization ℓ) (S.A.placeImage ℓ U'))).toReal

def normalizedLocalRelLimit (u : ℕ → ℕ) (g : ℝ) (T T' : S.SubmoduleSequence) : ℝ :=
  ultrafilterLimit R.U fun i => S.weightedShiftedRelation (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)

abbrev ResidueSubspaceFamily : Type := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.Sub Unit

structure RepresentsReduction (T : S.SubmoduleSequence) (V : S.ResidueSubspaceFamily) : Prop where
  tm : S.AdmissibleSubspaceSequence T
  dist_tendsto_zero : Tendsto (fun p : ℕ × Nat.Primes => ValuedLattice.dist2 (S.A.red p.2 (T p.1))
      (V p)) R.indexedPrimeFilter (𝓝 0)

end AdmissibleModelData

def StepsComparable {L : Type*} [CompleteValuedLattice L] (y y' : Filtration2 L) : Prop := ∀ a b, y.step a ≤ y'.step b ∨
    y'.step b ≤ y.step a

end AuxiliaryTheory.GrowthScaleModels
