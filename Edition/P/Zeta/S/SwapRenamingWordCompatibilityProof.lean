/- Reading edition
Defines torus word products, proves their functoriality and transport under linear
automorphisms, studies swap generators and additive submonoids of compatible vectors, then
proves swap renaming word compatibility.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.CoordinateModels.S.SupportedCoordinateSubmodules
public import P.CoordinateModels.N.NondegenerateDigitsAndPrimitiveVectors
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.T.TorusOrbitEnergyCocycles
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.CoordinateModels.M.MeasurableFunctionalCalculus
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace TensorPowRenamingOfCoordinateRenaming

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def torusWordProduct {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (L : LevelVector p m → GradingRep M) (D : ℕ) : LevelVector p m → List (LevelVector p m × PrimeFieldClosure p) → (Compatibility M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then torusWordProduct L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * torusWordProduct L D (v + l.1) u

variable {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ)

theorem energy_eq_torus_word_product (D : ℕ) (v : LevelVector p m) (u : List (LevelVector p m × PrimeFieldClosure p)) : X.energy D v u = torusWordProduct X.affineLineGrading D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [TorusOrbits.energy, torusWordProduct, ih]

theorem map_lift_endo_torus_word_product {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} (hΦ : FiniteRankModel.PreservesDim Φ) (L : LevelVector p m → GradingRep M)
    (D : ℕ) (v : LevelVector p m) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    Units.map (liftEndo Φ).toMonoidHom (torusWordProduct L D v u) = torusWordProduct (fun w => GradingRep.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [torusWordProduct]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, GradingRep.map_tor, GradingRep.map_tor, ih]

theorem torus_word_product_eq_of_agree_on_submonoid {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (L L' : LevelVector p m → GradingRep M) (g : LinearGroup p m) (P : AddSubmonoid (LevelVector p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, torusWordProduct L D v u = torusWordProduct L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hWitness
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hWitness (hu l List.mem_cons_self)
    simp only [List.map_cons, torusWordProduct]
    split_ifs
    · exact ih v hWitness
    · rw [hL v hWitness, hL _ hl, ih _ hl, map_add]

theorem upper_stack_map_generator (g : LinearGroup p m) (u : List (LevelVector p m × PrimeFieldClosure p)) : UpperStack (u.map fun l => (g.1 l.1, l.2)) = g.1 (UpperStack u) := by
  rw [UpperStack, UpperStack, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem upper_stack_mem_of_forall_mem {P : AddSubmonoid (LevelVector p m)} {u : List (LevelVector p m × PrimeFieldClosure p)} (h : ∀ l ∈ u, l.1 ∈ P) : UpperStack u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem tensor_pow_eq_energy_smul_up2 (D : ℕ) (u : List (LevelVector p m × PrimeFieldClosure p)) : X.scale2 D u = unitAction2 (X.energy D 0 u) • (X.affineLineGrading (UpperStack u)).up := by
  have h := X.shear_smul_word_filtration D 0 u
  rwa [transvectionElem_zero, map_one, one_smul, zero_add] at h

theorem map_filt_tensor_pow_eq_torus_word_smul_up {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hΦ : FiniteRankModel.PreservesDim Φ) (D : ℕ)
    (u : List (LevelVector p m × PrimeFieldClosure p)) :
    mapFilt hΦ (X.scale2 D u) = unitAction2 (torusWordProduct (fun w => GradingRep.map hΦ (X.affineLineGrading w)) D 0 u) • (GradingRep.map hΦ (X.affineLineGrading (UpperStack u))).up := by
  rw [tensor_pow_eq_energy_smul_up2, mapFilt_unitAction, energy_eq_torus_word_product, map_lift_endo_torus_word_product]
  rfl

theorem map_filt_smul_eq_map_filt_comp3 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hΦ : FiniteRankModel.PreservesDim Φ) (g : LinearGroup p m) (x : Ω.F) :
    mapFilt hΦ (X.a g • x) = mapFilt ((X.act.hom_preserves_rank g).comp hΦ) x :=
  Filtration2.ext (funext fun _ => rfl)

theorem map_filt_comp2 {M M' M'' : FiniteRankModel.{0} (PrimeFieldClosure p)} {Φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel} {Ψ : M'.toSubmoduleModel.Hom M''.toSubmoduleModel}
    (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ) (x : M.F) : mapFilt (hΦ.comp hΨ) x = mapFilt hΨ (mapFilt hΦ x) :=
  Filtration2.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem basis_swap_fixes_of_coords_eq_zero2 {s : LinearGroup p m} {i : ℕ} (hs : IsBasisSwap s i) {w : LevelVector p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hlNeZero : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hlNeZero hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem modular_action_swap_hyp_zero {s : LinearGroup p m} {i : ℕ} (hs : IsBasisSwap s i) : modularAction s (hyp 1 0) = hyp 1 i := by
  rw [act_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (basisVector _) = basisVector l
      rw [hs, Equiv.swap_apply_self]

theorem map_filt_swap_affine_line_grading {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ : Ω.toSubmoduleModel.Hom M.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ) (z : Condition p m → M.F)
    (hz : ∀ N, isTame N → mapFilt hφ (X.ζ N) = z N) {s : LinearGroup p m} {i : ℕ} (hs : IsBasisSwap s i) {w : LevelVector p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    mapFilt ((X.act.hom_preserves_rank s).comp hφ) (X.affineLineGrading w).up = z (toFamily2 (basisVector i + w)) ∧
      mapFilt ((X.act.hom_preserves_rank s).comp hφ) (X.affineLineGrading w).down2 = z (hyp 1 i) := by
  constructor
  · change mapFilt _ (X.ζ (toFamily2 (basisVector 0 + w.erase 0))) = _
    rw [← map_filt_smul_eq_map_filt_comp3, X.action_smul_zeta s (.inl (Submodule.fg_span_singleton _)), act_span, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), basis_swap_fixes_of_coords_eq_zero2 hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change mapFilt _ (X.ζ (hyp 1 0)) = _
    rw [← map_filt_smul_eq_map_filt_comp3, X.action_smul_zeta s (.inr (SupportedCoordinates.hyp_of_cofinite 0)), modular_action_swap_hyp_zero hs]
    exact hz _ (.inr (SupportedCoordinates.hyp_of_cofinite i))

omit [Fact p.Prime] in
theorem coord_form_add (ι : ℕ ↪ ℕ) (a b : LevelVector p m) : coordForm ι (a + b) = coordForm ι a + coordForm ι b := by
  funext ω
  simp [coordForm, PrimeCoordinates.tripleForm, Finsupp.sum_add_index', add_mul]

def renamingCompatibleSubmonoid (h : finiteRenamingGroup) (g : LinearGroup p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (LevelVector p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ rename2 h (coordForm ι w) = coordForm ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, ai, haMiddle, haLast, ha⟩ ⟨bZero, bi, hbMiddle, hbLast, hb⟩
    refine ⟨by simp [a0, bZero], by simp [ai, bi], by simp [haMiddle, hbMiddle], by simp [haLast, hbLast], ?_⟩
    rw [map_add, coord_form_add, coord_form_add, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [coordForm, PrimeCoordinates.tripleForm]

end TensorPowRenamingOfCoordinateRenaming

open TensorPowRenamingOfCoordinateRenaming in
theorem swap_renaming_word_compatibility : TensorPowRenamingOfCoordinateRenaming := by
  intro hHZ hBasisShift p _ _ W _ D S U lam m hU hUI hWithin ι Ω κ X φ hφ hPhiAux h g s i E u hs hiBound hu huAux hfix
  let K := (X.act.hom_preserves_rank s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ renamingCompatibleSubmonoid h g ι i := hu
  have hL : ∀ w ∈ renamingCompatibleSubmonoid h g ι i, GradingRep.map (K.comp (W.hActDim h)) (X.affineLineGrading w) = GradingRep.map K (X.affineLineGrading (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hWitness⟩
    obtain ⟨up, down2⟩ := map_filt_swap_affine_line_grading X hφ _ hPhiAux hs h0 hi
    obtain ⟨up', hUpAux⟩ := map_filt_swap_affine_line_grading X hφ _ hPhiAux hs hg0 hgi
    refine GradingRep.ext ?_ ?_
    · change mapFilt (K.comp (W.hActDim h)) (X.affineLineGrading w).up = mapFilt K (X.affineLineGrading (g.1 w)).up
      rw [map_filt_comp2 K (W.hActDim h), up, up']
      have e := hBasisShift p W D S U lam m hU hUI hWithin ι h (basisVector i + w) (basisVector i + g.1 w) (m + 1)
        (basis_image_of_coord_eq_one (l := i) (by simp [hi])) (basis_image_of_coord_eq_one (l := i) (by simp [hgi])) le_rfl
        (by rw [coord_form_add, coord_form_add, ← hWitness]; exact congrArg (· + rename2 h (coordForm ι w)) huAux)
      rwa [linePoint_full, linePoint_full] at e
    · change mapFilt (K.comp (W.hActDim h)) (X.affineLineGrading w).down2 = mapFilt K (X.affineLineGrading (g.1 w)).down2
      rw [map_filt_comp2 K (W.hActDim h), down2, hUpAux]
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI hWithin).2
  rw [map_filt_smul_eq_map_filt_comp3, map_filt_smul_eq_map_filt_comp3, show h • mapFilt K (X.scale2 E u) = mapFilt (K.comp (W.hActDim h)) (X.scale2 E u) from
    Filtration2.ext (funext fun _ => rfl), map_filt_tensor_pow_eq_torus_word_smul_up, map_filt_tensor_pow_eq_torus_word_smul_up, torus_word_product_eq_of_agree_on_submonoid _ (fun w => GradingRep.map K (X.affineLineGrading w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    upper_stack_map_generator, hL _ (upper_stack_mem_of_forall_mem hu')]

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
