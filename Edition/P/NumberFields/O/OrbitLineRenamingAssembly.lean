/- Reading edition
Constructs coordinate swap generators, proves swapped line laws and renaming compatibility
of extended line representations, and combines thirteen inputs to obtain renaming
compatibility of orbit lines.
-/

import P.NumberFields.O.OrbitLinesFromOrbitPointsPart3
import P.NumberFields.W.WittFrameCompletionAndFiltrationLimits
import P.NumberFields.C.ColumnTorusCompatibilityUnderRenaming

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwapFixesTorusLimit

variable {p m : ℕ}

theorem swap_fixes_other_basis {s : LinearGroup p m} {i a : ℕ} (hs : IsSwapGenerator s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (basisVector a) =
    basisVector a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem modularAction_swap_hyp_zero {s : LinearGroup p m} {i a : ℕ} (hs : IsSwapGenerator s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    modularAction s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [act_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (basisVector _) = basisVector l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ}

theorem limitSmul_swap_coordGrading (X : EquivariantGaussianEmbedding m Ω κ) {s : LinearGroup p m} {i a : ℕ} (hs : IsSwapGenerator s i) (ha0 : a ≠ 0)
    (hai : a ≠ i) :
    X.actGrading s (X.coordGrading a) = X.coordGrading a := by
  refine GradingRep.ext ?_ ?_
  · change X.act.actOnFiltration s (X.coordGrading a).up = (X.coordGrading a).up
    rw [X.coordGrading_up, X.hEquivariant s _ (.inl (Submodule.fg_span_singleton _)), spanSingleton, act_span,
        Set.image_singleton,
      swap_fixes_other_basis hs ha0 hai]
  · change X.act.actOnFiltration s (X.coordGrading a).down2 = (X.coordGrading a).down2
    rw [X.coordGrading_down, X.hEquivariant s _ (.inr (SupportedCoordinates.isCofinite_hyp a)), modularAction_swap_hyp_zero hs ha0 hai]

end SwapFixesTorusLimit

open SwapFixesTorusLimit in
theorem swap_fixes_torus_limit : SwapFixesTorusLimit := by
  intro base p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y =
      unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y := fun D => by
    rw [smul_smul, X.action_mul_torus, limitSmul_swap_coordGrading X hs ha0 hai, mul_smul, hy]
  have hT' : HasGeometricApproximation p (fun D => unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((base p Ω _).2.1 _ _ hT hT').symm

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def SwappedLineLaw : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ)
    (X : EquivariantGaussianEmbedding m Ω κ) (Λ : WittOrbitLines X) (s : LinearGroup p m) (i : ℕ)
  (v : WittCoordinates3 p) (j : ℕ), IsSwapGenerator s i → v 0 = 0 → v i = 0 → v.IsPrimitive3 → j ≤ m + 1 →
  X.Over {N | compatibleAt 1 i N} (Λ.line v j) ∧
    (Λ.line v j ⊞₂ X.ζ (cyclicSubmodule (basisVector i) (m + 1 - j))) ⊞₂ X.ζ (spanSingleton (basisVector i)) =
      X.a s • Λ.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (spanSingleton (basisVector i))

def SwapGeneratorExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (m i : ℕ), ∃ s : LinearGroup p m, IsSwapGenerator s i

def LiftedActionBasicProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g : LinearGroup p m) (v : WittCoordinates3 p) (i : ℕ),
    v 0 = 0 →
  g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 → v.IsPrimitive3 →
  (liftedGeneratorAction g v) 0 = 0 ∧ (liftedGeneratorAction g v).IsPrimitive3 ∧
      ((∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0) → (liftedGeneratorAction g v) i = 0) ∧
    ∀ c : ResidueClosureWittVectors p, liftedGeneratorAction g (c • v) = c • liftedGeneratorAction g v

def FreshCoordinateFixedByRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (m : ℕ) (ι : ℕ ↪ ℕ)
    (h : finiteRenamingGroup) (L : Finset ℕ),
  ∃ i ∉ L, rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) ∧ ∀ x : W.M.F,
      PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x

def BasisLinesSupported : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense]
    (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ), k ≤ m + 1 →
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k)) ∧
      PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (basisVector i : LevelVector p m)))

def RenamingLineCompatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense]
    (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) (a a' : LevelVector p m) (j : ℕ), IsPrimitive2 a → IsPrimitive2 a' → j ≤ m + 1 → rename2 h (coordForm ι a) =
      coordForm ι a' →
    h • S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule a j) = S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule a' j)

def SupportedTeichmullerWords : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittCoordinates3 p),
  ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ l ∈ u, ∃ k, w k ≠ 0 ∧ ∃ c : ℕ, l.1 =
      (p : ZMod (p ^ (m + 1))) ^ c • basisVector k) ∧
    (teichmullerWordSum u).CompatibleOrder (m + 1) w

def SupportedWordApproximation : Prop := teichmullerExpansionModPow → SupportedTeichmullerWords

def SwapRenamingWordCompatibility : Prop := CoordinateFiltrationRenaming → RenamingLineCompatibility → ∀ (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ),
      (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam ι N) →
  ∀ (h : finiteRenamingGroup) (g s : LinearGroup p m) (i E : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)), IsSwapGenerator s i → i ≠ 0 →
    (∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧ rename2 h (coordForm ι l.1) =
        coordForm ι (g.1 l.1)) →
    rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) →
            (∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x) →
    h • mapFilt hφ (X.a s • X.levelOrbitPoint E u) = mapFilt hφ (X.a s • X.levelOrbitPoint E (u.map fun l => (g.1 l.1, l.2)))

def RenamingOrbitPointCompatibility : Prop :=
  FiltrationApproximationLaws → SupportedTeichmullerWords → SwapRenamingWordCompatibility → CoordinateFiltrationRenaming → RenamingLineCompatibility → ∀ (p : ℕ) [Fact p.Prime]
      [NeZero p] (W : ResidueClosureModel p) [W.IsDense] (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ),
      (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam ι N) →
  ∀ (O : WittOrbitPoints X) (h : finiteRenamingGroup) (g s : LinearGroup p m) (i : ℕ) (w : WittCoordinates3 p), IsSwapGenerator s i → i ≠ 0 → w 0 =
      0 → w i = 0 →
    g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ l, w l ≠ 0 → g.1 (basisVector l) i = 0 ∧ rename2 h (coordForm ι (basisVector l : LevelVector p m)) = coordForm ι (g.1 (basisVector l))) →
    rename2 h (coordForm ι (basisVector i : LevelVector p m)) = coordForm ι (basisVector i) →
            (∀ x : W.M.F, PrimeCoordinates.SupportedOn {pairIndex p m ι i} x → h • x = x) →
    h • mapFilt hφ (X.a s • O.pt w) = mapFilt hφ (X.a s • O.pt (liftedGeneratorAction g w))

def SupportedStepCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense]
    (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : EquivariantGaussianEmbedding m Ω κ)
  (φ : Ω.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ),
      (∀ N, isTame N → mapFilt hφ (X.ζ N) = S.extendedRep (identityIndicatorWeight U) lam ι N) →
  ∀ (i : ℕ) (y : Ω.F) (n : GradingRep W.M), X.Over {N | compatibleAt 1 i N} y →
      PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.up →
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.down2 → n.CancelsOnSteps (mapFilt hφ y)

def RenamingPreservesSteps : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (h : finiteRenamingGroup),
  (∀ x y : W.M.F, h • (x ⊞₂ y) = h • x ⊞₂ h • y) ∧
    ∀ (n : GradingRep W.M) (x : W.M.F), h • n.up = n.up → h • n.down2 = n.down2 → n.CancelsOnSteps x → n.CancelsOnSteps (h • x)

def ShiftedLineCancellation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) [W.IsDense]
    (D : WeightedSupportSystem W) (S : WindowWeightScheme D) (U : Set ℝ) (lam : ℝ≥0)
  (m : ℕ), IsOpen U → U ⊆ admissibleWindow p → withinBounds p (identityIndicatorWeight U) lam →
  ∀ (ι : ℕ ↪ ℕ) (i k : ℕ) (x y : W.M.F), k ≤ m + 1 →
    (∀ n : GradingRep W.M, PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.up → PrimeCoordinates.SupportedOn {pairIndex p m ι i} n.down2 →
      n.CancelsOnSteps x ∧ n.CancelsOnSteps y) →
    (x ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k)) ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (spanSingleton (basisVector i : LevelVector p m)) =
      (y ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k)) ⊞₂ S.extendedRep (identityIndicatorWeight U) lam ι
          (spanSingleton (basisVector i : LevelVector p m)) → x = y

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem smul_apply_zero_of_apply_zero {p : ℕ} [Fact p.Prime] {v : WittCoordinates3 p} {l : ℕ} (c : ResidueClosureWittVectors p)
    (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem apply_ne_zero_of_smul_apply_ne_zero {p : ℕ} [Fact p.Prime] {v : WittCoordinates3 p} {l : ℕ} {c : ResidueClosureWittVectors p}
    (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (smul_apply_zero_of_apply_zero c e)

theorem orbitLineRenaming_of_inputs (eventually_low_gap_top : SwappedLineLaw) (hSwapGen : SwapGeneratorExists) (hLiftedAction : LiftedActionBasicProperties) (fname : FreshCoordinateFixedByRenaming)
    (hBasisLines : BasisLinesSupported) (hLimit12 : RenamingLineCompatibility) (cmFieldPropertiesProof : SupportedTeichmullerWords) (hOrbitInput2 : SwapRenamingWordCompatibility)
    (hRenamingCompat : RenamingOrbitPointCompatibility)
    (hz : CoordinateFiltrationRenaming) (hStepCancel : SupportedStepCancellation) (hPreservesSteps : RenamingPreservesSteps) (hShiftedLine : ShiftedLineCancellation) :
        OrbitLineRenamingCompatibility := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh hFinalCondition
  obtain ⟨i, hiNotMem5, hiSpec, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (basisVector l)).support))
  have hiNeZero : i ≠ 0 := fun e => hiNotMem5 (e ▸ Finset.mem_insert_self _ _)
  have hviZero : v i = 0 := by
    by_contra hNonzero
    exact hiNotMem5 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hNonzero)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (basisVector l) i = 0 := fun l hl => by
    by_contra hNonzero
    exact hiNotMem5 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 hNonzero⟩)))
  obtain ⟨s, hs⟩ := hSwapGen p m i
  obtain ⟨hAtZero, hu', hi', hTransformedSpec⟩ := hLiftedAction p m g v i h0 hg0 hgh hu
  obtain ⟨gapThreshold, e1⟩ := eventually_low_gap_top p m Ω κ X Λ s i v j hs h0 hviZero hu hj
  obtain ⟨transformedGapThreshold, e2⟩ := eventually_low_gap_top p m Ω κ X Λ s i (liftedGeneratorAction g v) j hs hAtZero (hi' hgi) hu' hj
  have hLinkedInput := hRenamingCompat lim cmFieldPropertiesProof hOrbitInput2 hz hLimit12 p W D S U lam m hU hI ok ι Ω κ X φ hφ link
      Λ.toWittOrbitPoints h g s i
    ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) hs hiNeZero (smul_apply_zero_of_apply_zero _ h0) (smul_apply_zero_of_apply_zero _ hviZero) hg0 hgh
    (fun l hl => ⟨hgi l (apply_ne_zero_of_smul_apply_ne_zero hl), hFinalCondition l (apply_ne_zero_of_smul_apply_ne_zero hl)⟩) hiSpec hfix
  rw [hTransformedSpec] at hLinkedInput
  have hLevelTame : isTame (cyclicSubmodule (basisVector i : LevelVector p m) (m + 1 - j)) := .inl (linePoint_fg _ _)
  have hBasisSpanTame : isTame (spanSingleton (basisVector i : LevelVector p m)) := .inl (Submodule.fg_span_singleton _)
  have on := hBasisLines p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (mapFilt hφ) e1
  replace e2 := congrArg (mapFilt hφ) e2
  simp only [mapFilt, FiniteRankModel.mapFiltration_add] at e1 e2
  rw [← mapFilt, ← mapFilt, ← mapFilt, ← mapFilt, link _ hLevelTame, link _ hBasisSpanTame] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(hPreservesSteps p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [hLinkedInput] at e1
  refine hShiftedLine p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _)
      (fun n hEq hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (hPreservesSteps p W h).2 n _ (hfix _ hEq) (hfix _ hdn)
      (hStepCancel p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n gapThreshold hEq hdn)
  · exact hStepCancel p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n transformedGapThreshold hEq hdn

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace SwappedLineLaw

variable {p : ℕ} {m : ℕ} {s : LinearGroup p m} {i : ℕ}

theorem survives_swap (hs : IsSwapGenerator s i) (l : ℕ) : PrimeCoordinates.basisImage s l =
    PrimeCoordinates.basisImage 1 (Equiv.swap 0 i l) := by
  simp only [PrimeCoordinates.basisImage, hs l]
  rfl

theorem swap_basisVector_zero (hs : IsSwapGenerator s i) : s.1 (basisVector 0) = basisVector i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_swap_zero (hs : IsSwapGenerator s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (survives_swap hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [survives_swap hs, Equiv.swap_apply_self]

theorem compatibleAt_swap [Fact p.Prime] (hs : IsSwapGenerator s i) {N : Condition p m} (h : compatibleAt 1 0 N) :
    compatibleAt 1 i (modularAction s N) := by
  have hSpec := h.modularAction s
  rw [mul_one] at hSpec
  unfold compatibleAt at hSpec ⊢
  rw [hyp_swap_zero hs, survives_swap hs, Equiv.swap_apply_left] at hSpec
  exact hSpec

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : EquivariantGaussianEmbedding m Ω κ}

theorem mapFilt_act_smul (g : LinearGroup p m) {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim Φ)
    (x : Ω.F) :
    mapFilt h (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp h) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem over_swap_smul (hs : IsSwapGenerator s i) {y : Ω.F} (hy : X.Over {N | compatibleAt 1 0 N} y) :
    X.Over {N | compatibleAt 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [mapFilt_act_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← mapFilt_act_smul, X.action_smul_zeta s (compatibleAt.is_tame hN)]
  exact hn _ (compatibleAt_swap hs hN)

end SwappedLineLaw

open SwappedLineLaw in
theorem swapped_line_law : SwappedLineLaw := by
  intro p _ m Ω κ X Λ s i v j hs hNz hviZero hWitness hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hNz hviZero hWitness hj hs
  refine ⟨fix ▸ over_swap_smul hs (Λ.hSmulSupported v j hNz hWitness hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.val_sup_add_val_inf2 v j hNz hWitness hj)
  simp only [ValPreservingAut.smul_box] at law
  rwa [fix, X.action_smul_zeta s (.inl (linePoint_fg (basisVector 0) (m + 1 - j))),
    X.action_smul_zeta s (.inl (Submodule.fg_span_singleton (basisVector 0 : LevelVector p m))), act_linePoint, act_span,
        Set.image_singleton,
    swap_basisVector_zero hs] at law

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace SwapGeneratorExists

def swapCoordEquiv (p m i : ℕ) : LevelVector p m ≃ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  Finsupp.domLCongr (Equiv.swap 0 i)

theorem swapCoordEquiv_basisVector (p m i l : ℕ) : swapCoordEquiv p m i (basisVector l) = basisVector (Equiv.swap 0 i l) := by
  simp [swapCoordEquiv, basisVector]

theorem swapCoordEquiv_mem (p m i : ℕ) : swapCoordEquiv p m i ∈ LinearGroup p m := by
  show ∀ᶠ n in atTop, swapCoordEquiv p m i (Finsupp.single n 1) = Finsupp.single n 1
  filter_upwards [eventually_gt_atTop (max 0 i)] with n hn
  have h0 : n ≠ 0 := by omega
  have hi : n ≠ i := by omega
  have := swapCoordEquiv_basisVector p m i n
  simpa [basisVector, Equiv.swap_apply_of_ne_of_ne h0 hi] using this

end SwapGeneratorExists

open SwapGeneratorExists in
theorem swap_generator_exists : SwapGeneratorExists := fun p _ m i =>
  ⟨⟨swapCoordEquiv p m i, swapCoordEquiv_mem p m i⟩, fun l => swapCoordEquiv_basisVector p m i l⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace FreshCoordinateFixedByRenaming

theorem exists_doubling_element (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset CoordSlot) :
    ∃ i ∉ L, pairIndex p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => pairIndex p m ι l) ⁻¹' (I : Set CoordSlot)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e =>
        ι.injective (ShearSymmetry.digitIndex_injective_iff.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem rename_eq_self_of_disjoint {Γ : Type} {h : RenamingGroup} {I J : Finset CoordSlot} (hI : Renaming h.1 I)
    (hd : Disjoint J I)
    {Z : SampleDomain → Γ} (hDataZ : DependsOn Z (J : Set CoordSlot)) : rename2 h Z = Z := by
  have symm := (RenamingInvariance.renaming_iff_coord_agreement.1 (ConfigRenaming.renaming_symm hI)).1
  refine funext fun ω => hDataZ fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end FreshCoordinateFixedByRenaming

open FreshCoordinateFixedByRenaming in
theorem exists_fixed_fresh_coordinate : FreshCoordinateFixedByRenaming := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, hiNotMem5, hValueNotMem⟩ := exists_doubling_element p m ι L I
  have hd : Disjoint {pairIndex p m ι i} I := Finset.disjoint_singleton_left.2 hValueNotMem
  refine ⟨i, hiNotMem5, rename_eq_self_of_disjoint hI hd (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _)),
      fun x hx => ?_⟩
  exact hx h I hI hd

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem renaming_smul_extendedRep_line {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    (S : WindowWeightScheme D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : withinBounds p (identityIndicatorWeight U) lam) (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) {a : LevelVector p m}
    (ha : IsPrimitive2 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule a j) = S.G (identityIndicatorWeight U) (m + 1) j (rename2 h (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a j), S.finiteBlockFiltration_linePoint ok.pf ha hj, (S.up_symmetric ok.pf hj).eqv h _ (nondegenerate_of_primitive ha)]

theorem renaming_line_compatibility : RenamingLineCompatibility := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hWitness
  rw [renaming_smul_extendedRep_line S ok ι h ha hj, hWitness]
  exact ((one_smul _ _).symm.trans (renaming_smul_extendedRep_line S ok ι 1 ha' hj)).symm

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex

end

end
