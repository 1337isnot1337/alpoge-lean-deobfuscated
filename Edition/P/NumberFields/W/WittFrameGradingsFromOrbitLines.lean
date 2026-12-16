/- Reading edition
Constructs Witt frame combinations from realized orbit lines and combines renaming,
congruence, pullback and torus compatibility hypotheses to obtain frame gradings.
-/

import P.NumberFields.C.ColumnTorusCompatibilityUnderRenaming
import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace CoordinateFiltrationRenaming
open PrimeCoordinates LowBlockEstimates MixedLift

variable {p m : ℕ}

theorem hyp_inf_low_succ_eq_low (l : ℕ) : (hyp (1 : LinearGroup p m) l ⊓ low p m (l + 1) : Condition p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, SupportedCoordinates.mem_hyp_iff, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem basis_vector_mem_hyp_one_of_lt {l k : ℕ} (hk : l + 1 ≤ k) : (basisVector k : LevelVector p m) ∈ hyp (1 : LinearGroup p m) l := by
  rw [SupportedCoordinates.mem_hyp_iff]
  simp [Finsupp.single_apply]
  omega

end CoordinateFiltrationRenaming

open PrimeCoordinates LowBlockEstimates MixedLift CoordinateFiltrationRenaming in
theorem coordinate_filtration_renaming : CoordinateFiltrationRenaming := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := coordForm ι (basisVector l : LevelVector p m)
  set I₀ := initialCoordSet (p ^ (m + 1)) ι l
  set B := coneSum (Finset.range l) fun k => S.co (identityIndicatorWeight U) lam (m + 1) (coordForm ι (basisVector k : LevelVector p m))
  have hCoeffMem := co_mem S ok.pf (nondegenerate_basis (ι := ι) (m := m) l) lam
  have hDependsOnSingleton : DependsOn E ({pairIndex p m ι l} : Finset CoordSlot) :=
      basis_form_dependsOn_of_mem (Finset.mem_singleton_self _)
  have hCoeffFamilySpec := box_sum_polar_fixed_initial (fun k => co_mem S ok.pf (nondegenerate_basis (ι := ι) (m := m) k) lam) l
  have hLowSpec := block_element_fixed_initial (ι := ι) S ok.pf (le_refl (low p m l))
  have union : initialCoordSet (p ^ (m + 1)) ι (l + 1) = {pairIndex p m ι l} ∪ I₀ := by
    rw [initial_coord_set_succ, Finset.union_comm]
    simp [pairIndexImage]
    rfl
  have hSingletonDisjoint : Disjoint ({pairIndex p m ι l} : Finset CoordSlot) I₀ := by
    simpa [pairIndexImage] using (initial_disjoint_next_pair (ι := ι) (p ^ (m + 1)) l).symm
  have hInitialSubset : I₀ ⊆ initialCoordSet (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have hFirstSupported := (hLowSpec.supported_on_of_depends_on (restrict_dependsOn _)).mono hInitialSubset
  have hSecondSupported := (hCoeffFamilySpec.2.supported_on_of_depends_on (restrict_dependsOn _)).mono hInitialSubset
  have hInitialSupported := (fixed_initial_of_fixed_basis (Nat.lt_succ_self l) hCoeffMem.2).supported_on_of_depends_on (restrict_dependsOn _)
  have hPartitionSupported := (partitionElement_fixedByStabilizer (W := W) ⟨_, restrict_dependsOn I₀⟩).supported_on_of_depends_on (restrict_dependsOn I₀) |>.mono hInitialSubset
  have swap := (indep_product_formulas (indep_basis_initial (ι := ι) (m := m) l) zero_inFixedPolar hCoeffMem.1
      (by rw [zero_box]; exact hCoeffMem.1)
    ((stabilizer_fixed_closed_subcone _).1.zero) hCoeffMem.2 hLowSpec hCoeffFamilySpec.2).2.2
  rw [zero_box, zero_box] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.extendedRep (identityIndicatorWeight U) lam ι (hyp (1 : LinearGroup p m) l) =
      S.co (identityIndicatorWeight U) lam (m + 1) E ⊞₂ lam • indexElement W {pairIndex p m ι l} := by
    rw [S.extendedRep_eq ok (d := l + 1) fun k hk => basis_vector_mem_hyp_one_of_lt hk, hyp_inf_low_succ_eq_low, WindowWeightScheme.tailPart,
      S.sum_co_split_erase ok (Nat.lt_succ_self l), range,
      box_assoc_smul_index_element hFirstSupported ((supported_on_closed_subcone _).1.box _ hInitialSupported _ hSecondSupported), swap, low_box_complement_eq_partition S ok.pf ok.le l,
      ← box_assoc_smul_index_element hInitialSupported ((supported_on_closed_subcone _).1.smul lam _ hPartitionSupported), ← smul_box, indexElement_eq_box_union hSingletonDisjoint, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (supported_on_closed_subcone _).1.box _ (hCoeffMem.2.supported_on_of_depends_on hDependsOnSingleton) _
      ((supported_on_closed_subcone _).1.smul lam _ (SupportedStabilizerProjections.supported_index_element _))

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

structure OrbitLineRealization (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : FiniteRankModel.{0} (PrimeFieldClosure p)
  X : EquivariantGaussianEmbedding m Ω (logInner p (identityIndicatorWeight U) (identityIndicatorWeight U))
  φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel
  hφ : FiniteRankModel.PreservesDim φ
  val : ∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam (Function.Embedding.refl ℕ) N
  Λ : WittOrbitLines X

def positiveIndex (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def taggedWittRow {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) : WittCoordinates3 p :=
  ∑ k, Finsupp.single (positiveIndex A k) (r k)

open Classical in
def chooseBasisRenaming {A : Type} [Fintype A] (m : ℕ) (Z : A → SampleDomain → ZMod (p ^ (m + 1))) : finiteRenamingGroup :=
  if h : ∃ g : finiteRenamingGroup, ∀ k, rename2 g (coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndex A k) : LevelVector p m)) =
      Z k then h.choose else 1

def orbitFrameCombination {S : WindowWeightScheme D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) :
    WittFrameCombination W (m + 1) :=
  fun {_ _} _ _ Z w a => chooseBasisRenaming m Z • PrimeCoordinates.coneSum Finset.univ fun α =>
      PrimeCoordinates.coneSum Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • mapFilt R.hφ (R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1))

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def OrbitLineRealizationExistence : Prop := (ForAllOddPrimeTorusOrbits fun X => Nonempty (WittOrbitLines X)) →
  ForAllAdmissibleSchemes fun S U lam m => Nonempty (OrbitLineRealization S U lam m)

def TaggedCoordinateRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → SampleDomain → ZMod (p ^ (m + 1))), Uniform2 (fun ω α => Z α ω) →
    ∀ k, rename2 (chooseBasisRenaming m Z) (coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndex A k) : LevelVector p m)) = Z k

def RealizedLineRenamingCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : OrbitLineRealization S U lam m) (h h' : finiteRenamingGroup) (g : LinearGroup p m) (v : WittCoordinates3 p) (j : ℕ), v 0 = 0 →
      v.IsPrimitive3 → j ≤ m + 1 →
    g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → rename2 h' (coordForm (Function.Embedding.refl ℕ) (basisVector l : LevelVector p m)) =
      rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector l)))) →
    h' • mapFilt R.hφ (R.Λ.line v j) = h • mapFilt R.hφ (R.Λ.line (liftedGeneratorAction g v) j)

def RealizedLineRenamingReduction : Prop := OrbitLineRenamingCompatibility → RealizedLineRenamingCompatibility

def TaggedBasisTransport : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → SampleDomain → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : LinearGroup p m, g.1 (basisVector 0) = basisVector 0 ∧ modularAction g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (basisVector (positiveIndex A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (basisVector (positiveIndex A' β) : LevelVector p m)

def DigitShearCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → Uniform2 (fun ω α => E α ω) →
    (∀ k, tailWeight (fun j => a (α, j)) (k + i) ≤ tailWeight (fun j => a (γ, j)) k) →
    S.windowGeneratorSum (identityIndicatorWeight U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.windowGeneratorSum (identityIndicatorWeight U) (m + 1) E a

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def OrbitFrameBaseLaw : Prop := TaggedCoordinateRenaming → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R :
    OrbitLineRealization S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ (m + 1))) a,
      Uniform2 (fun ω α => E α ω) →
    orbitFrameCombination R E 1 a = S.windowGeneratorSum (identityIndicatorWeight U) (m + 1) E a

def FrameCombinationCongruence : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (ResidueClosureWittVectors p)) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
    (∀ α l, (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ w α l - w' α l) → orbitFrameCombination R Z w a = orbitFrameCombination R Z w' a

def FrameCombinationRenaming : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R :
    OrbitLineRealization S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → g • orbitFrameCombination R Z w a =
        orbitFrameCombination R (fun α => rename2 g (Z α)) w a

def OrbitFramePullbackLaw : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → TaggedBasisTransport →
    ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m =>
  ∀ R : OrbitLineRealization S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (ResidueClosureWittVectors p)) a,
        Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame2 w →
    orbitFrameCombination R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      orbitFrameCombination R Z (w * L.map (Int.cast : ℤ → ResidueClosureWittVectors p)) a

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def transportedCoordGrading {S : WindowWeightScheme D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup)
    (g : LinearGroup p m) (a : ℕ) :
    GradingRep W.M :=
  GradingRep.map (R.hφ.comp (W.hActDim h)) (GradingRep.map (R.X.act.hom_preserves_rank g) (R.X.coordGrading a))

def TransportedGradingCancellation : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (h : finiteRenamingGroup) (g : LinearGroup p m)
      (l : A),
    Uniform2 (fun ω α => Z α ω) → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ k, rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndex A k)))) = Z k) →
    ∀ a, (transportedCoordGrading R h g (positiveIndex A l)).CancelsOnSteps (S.windowGeneratorSum (identityIndicatorWeight U) (m + 1) Z a)

def TransportedColumnApproximation : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R :
    OrbitLineRealization S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (h : finiteRenamingGroup) (g : LinearGroup p m)
      (l : A),
    Uniform2 (fun ω α => Z α ω) → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ k, rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndex A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (ResidueClosureWittVectors p)) a (t : (PrimeFieldClosure p)ˣ), IsFrame2 w →
      HasGeometricApproximation p (fun D => unitAction2 ((transportedCoordGrading R h g (positiveIndex A l)).tor p D (inverseFrobeniusUnit D t)) • orbitFrameCombination
          R Z w a)
        (orbitFrameCombination R Z (scaleWittColumn l t w) a)

def CommonCompatibleColumnExtension : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → TransportedGradingCancellation → TransportedColumnApproximation → CoordinateFiltrationRenaming → ColumnTorusRenaming →
  ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → SampleDomain → ZMod (p ^ (m + 1))),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → ∃ V : B → SampleDomain → ZMod (p ^ (m + 1)),
      Uniform2 (fun ω α => Sum.elim Z V α ω) ∧ Uniform2 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, ColumnTorusCompatibility (S.windowGeneratorSum (identityIndicatorWeight U) (m + 1)) (orbitFrameCombination R) (Sum.elim Z V) (.inr b) N ∧
        ColumnTorusCompatibility (S.windowGeneratorSum (identityIndicatorWeight U) (m + 1)) (orbitFrameCombination R) (Sum.elim Z' V) (.inr b) N

def UpdatedCoordinateGradingExistence : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → TransportedGradingCancellation → TransportedColumnApproximation → CoordinateFiltrationRenaming →
    ColumnTorusRenaming →
  ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, ColumnTorusCompatibility (S.windowGeneratorSum (identityIndicatorWeight U) (m + 1)) (orbitFrameCombination R)
        (Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l
            (coordForm ι (∑ k, c k • basisVector (i k) : LevelVector p m))) l N ∧
      N.up = S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (∑ k, c k • basisVector (i k) : LevelVector p m)) ∧
      N.down2 = S.extendedRep (identityIndicatorWeight U) lam ι (hyp (1 : LinearGroup p m) (i l))

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

theorem frame_gradings_of_orbit_line_laws (data : OrbitLineRealizationExistence) (hColumnData : TaggedCoordinateRenaming) (move : RealizedLineRenamingReduction)
    (base : OrbitFrameBaseLaw)
    (congr : FrameCombinationCongruence) (hEquivariant : FrameCombinationRenaming) (names : TaggedBasisTransport) (pull : OrbitFramePullbackLaw) (eval_pairing_cancels : TransportedGradingCancellation)
    (hTransported : TransportedColumnApproximation) (remove_basic_tensor : CommonCompatibleColumnExtension) (shearMatrix : DigitShearCompatibility) (second : UpdatedCoordinateGradingExistence)
    (hZeroInput2 : CoordinateFiltrationRenaming)
    (grading_rep : ColumnTorusRenaming) : FrameGradingsOfOrbitLines := by
  intro _ moveInput lines p _ _ W _ D S U lam m hU hI ok
  have hMoved : RealizedLineRenamingCompatibility := move moveInput
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨orbitFrameCombination R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base hColumnData p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hDataZ hPullInput hw
    exact pull hColumnData hMoved names p W D S U lam m hU hI ok R Z L w a hDataZ hPullInput hw
  · intro A σ _ _ _ Z w a g hDataZ hw
    exact hEquivariant hColumnData hMoved p W D S U lam m hU hI ok R Z w a g hDataZ hw
  · intro A σ _ _ _ Z w w' a hDataZ hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hDataZ hw hc
  · intro A _ _ Z l hDataZ
    have e0 : (1 : LinearGroup p m).1 (basisVector 0) = basisVector 0 := rfl
    have e1 : modularAction (1 : LinearGroup p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, rename2 (chooseBasisRenaming m Z) (coordForm (Function.Embedding.refl ℕ)
        ((1 : LinearGroup p m).1 (basisVector (positiveIndex A k)))) = Z k :=
      hColumnData p m Z hDataZ
    exact ⟨_, eval_pairing_cancels p W D S U lam m hU hI ok R Z _ 1 l hDataZ e0 e1 spec,
      hTransported hColumnData hMoved p W D S U lam m hU hI ok R Z _ 1 l hDataZ e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hDataZ hZ'
    exact remove_basic_tensor hColumnData hMoved eval_pairing_cancels hTransported hZeroInput2 grading_rep p W D S U lam m hU hI ok R Z Z' hDataZ hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact shearMatrix p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second hColumnData hMoved eval_pairing_cancels hTransported hZeroInput2 grading_rep p W D S U lam m hU hI ok R ι i l c hc

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.CoordinateModels

theorem realization_of_orbit_lines : OrbitLineRealizationExistence := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.exists_equivariant_realization hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.seven_le_prime; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace RealizedLineRenamingReduction

theorem rename_mul {Γ : Type} (a b : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 (a * b) Z = rename2 a (rename2 b Z) := by
  rfl

theorem rename_inv_rename {Γ : Type} (a : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 a⁻¹ (rename2 a Z) = Z := by
  rw [← rename_mul, inv_mul_cancel]
  rfl

end RealizedLineRenamingReduction

open RealizedLineRenamingReduction in
theorem realized_line_renaming_of_compat : RealizedLineRenamingReduction := by
  intro hProdAux p _ _ W _ D S U lam m hU hUI hValid R h h' g v j hNz hvu hj hg0 hgh hRename
  have key := hProdAux filtration_approximation_laws p W D S U lam m hU hUI hValid
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hNz hvu hj hg0 hgh (fun l hl => by rw [rename_mul, hRename l hl, rename_inv_rename])
  rw [← key, smul_smul, mul_inv_cancel_left]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem tagged_identity_row_eq_lift {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    taggedWittRow ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α) = liftLevelVector (basisVector (positiveIndex σ α) : LevelVector p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold taggedWittRow liftLevelVector
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, basisVector, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem tagged_basisVector_apply_zero {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (basisVector (positiveIndex σ α) : LevelVector p m) 0 = 0 := by
  simp [positiveIndex]

private theorem tagged_basisVector_primitive {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    IsPrimitive2 (basisVector (positiveIndex σ α) : LevelVector p m) :=
  isPrimitive2_of_coord_eq_one (l := positiveIndex σ α) (by simp)

private theorem smul_extended_rep_linear_combo2 {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense]
    (S : WindowWeightScheme D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : withinBounds p (identityIndicatorWeight U) lam) {m : ℕ} (g : finiteRenamingGroup) {a : LevelVector p m}
    (ha : IsPrimitive2 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.extendedRep (identityIndicatorWeight U) lam (Function.Embedding.refl ℕ) (cyclicSubmodule a i) =
      S.G (identityIndicatorWeight U) (m + 1) i (rename2 g (coordForm (Function.Embedding.refl ℕ) a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a i), S.finiteBlockFiltration_linePoint ok.pf ha hi, (S.up_symmetric ok.pf hi).eqv g _ (nondegenerate_of_primitive ha)]

theorem orbit_frame_base_of_renaming : OrbitFrameBaseLaw := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold orbitFrameCombination WindowWeightScheme.windowGeneratorSum
  rw [PrimeCoordinates.smul_finset_box_sum]
  refine PrimeCoordinates.finsetBoxSum_congr fun α _ => ?_
  rw [PrimeCoordinates.smul_finset_box_sum]
  refine PrimeCoordinates.finsetBoxSum_congr fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, tagged_identity_row_eq_lift m, R.Λ.int _ _ (tagged_basisVector_apply_zero m α) (tagged_basisVector_primitive m α) hj,
    R.val _ (.inl (linePoint_fg _ _)), smul_extended_rep_linear_combo2 S ok _ (tagged_basisVector_primitive m α) hj, hC p m E hE α]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end
