/- Reading edition
Defines truncated and endomorphism-composed Frobenius lifts, verifies saturation, growth,
block sum and comap axioms, and records how composition changes the lub map, retraction
and Busemann functions.
-/

module
public import P.Zeta.R.RebasedLatticeIsometry
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem selectionMatrix_map_int {ι : Type} (f : κ → ι) : selectionMatrix O f = toCoordPolynomial (selectionMatrix ℤ f) := by
  ext k i
  simp [selectionMatrix, toCoordPolynomial, Matrix.map_apply, apply_ite]

theorem iso_pow (U : B.embed6.toSubmoduleModel.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap, SubmoduleModel.Sub.pow_eq_finset_inf_comap, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, selectionMatrix_map_int, B.invIso]

section ScalarExtensionEquiv

variable {Λ : B.T.Sub Unit} (h : IsBoundedLattice B.T Λ)

theorem iso_map_pow_le {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← iso_pow B (κ := κ), ← iso_pow B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact SubmoduleModel.Sub.map_pow_le t U

theorem truncatedFrobenius_monotone : Monotone fun S : M.Sub κ => rebaseSub h (B.placeImage S) := fun S S' hle =>
  rebaseSub_mono h (B.pure2 S).1.1 (B.pure2 S').1.1 (B.placeImage.monotone hle)

def truncatedFrobenius : M.Sub κ →o B.T.Sub κ := ⟨fun S => rebaseSub h (B.placeImage S), truncatedFrobenius_monotone B h⟩

theorem truncatedFrobenius_saturated_growth (S : M.Sub κ) :
    (B.T.absorb_shift Λ h).isIntegralSaturated (truncatedFrobenius B h S) ∧ (B.T.absorb_shift Λ h).growthRate (truncatedFrobenius B h S) = FiniteRankModel.size2 S := by
  obtain ⟨h1, h2⟩ := saturated_rebaseSub_and_growthRate h (B.pure2 S).1
  exact ⟨h1, h2.trans (B.pure2 S).2⟩

theorem truncatedFrobenius_blockSum (S : M.Sub κ) (S' : M.Sub κ') :
    truncatedFrobenius B h (S.blockSum S' : M.Sub (κ ⊕ κ')) = (truncatedFrobenius B h S).blockSum (truncatedFrobenius B h S') := by
  show rebaseSub h (B.placeImage (S.blockSum S')) = (rebaseSub h (B.placeImage S)).blockSum (rebaseSub h (B.placeImage S'))
  rw [B.blockSum3]
  exact rebaseSub_blockSum h (B.pure2 S).1 (B.pure2 S').1

theorem truncatedFrobenius_inf_comap (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    truncatedFrobenius B h (S ⊓ S'.comap2 (toF t)) = truncatedFrobenius B h S ⊓ B.iso κ (((B.iso κ').symm (truncatedFrobenius B h S')).comap2 t) := by
  show rebaseSub h (B.placeImage (S ⊓ S'.comap2 (toF t))) =
    rebaseSub h (B.placeImage S) ⊓ B.iso κ (((B.iso κ').symm (rebaseSub h (B.placeImage S'))).comap2 t)
  have hC := (B.pure2 S).1.1
  have hC' := (B.pure2 S').1.1
  have hPowLeIsoComap : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).comap2 t) := by
    rw [← OrderIso.symm_apply_le, ← SubmoduleModel.Sub.map_le_iff_le_comap2, OrderIso.le_symm_apply]
    exact iso_map_pow_le B t
  simp only [rebaseSub]
  rw [B.frobeniusLift_comap, B.compat8 _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, SubmoduleModel.Sub.comap_inf2]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans hPowLeIsoComap) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem truncatedFrobenius_map_le (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (truncatedFrobenius B h S)).map t) ≤ truncatedFrobenius B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (rebaseSub h (B.placeImage S))).map t) ≤ rebaseSub h (B.placeImage (S.map (toF t)))
  have hC := (B.pure2 S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (SubmoduleModel.Sub.map_mono2 t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact iso_map_pow_le B t
  · refine le_trans ((B.iso κ').monotone (SubmoduleModel.Sub.map_mono2 t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.mapMem3 _ t _ hC]
    exact (B.T.shift_le_shift_iff _ (B.weight5 t _ hC) (B.pure2 _).1.1).mpr (B.map_frobenius_lift2 t S)

end ScalarExtensionEquiv

def _root_.ZeroEstimates.Field.IntegralModelData.absorb_shift (B : IntegralModelData 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : IsBoundedLattice B.T Λ) :
    IntegralModelData 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.absorb_shift Λ h
    lift8 := fun t => iso_map_pow_le B t
    placeImage := truncatedFrobenius B h
    pure2 := truncatedFrobenius_saturated_growth B h
    blockSum3 := truncatedFrobenius_blockSum B h
    frobeniusLift_comap := truncatedFrobenius_inf_comap B h
    map_frobenius_lift2 := truncatedFrobenius_map_le B h }

section Comp

variable (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ)

theorem composedFrobenius_monotone : Monotone fun S : M.Sub κ => B.placeImage (φ.app κ S) := fun _ _ hle =>
  B.placeImage.monotone (OrderHomClass.mono (φ.app κ) hle)

def hPure : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.placeImage (φ.app κ S), composedFrobenius_monotone B φ⟩

include hφ in
theorem composedFrobenius_saturated_growth (S : M.Sub κ) : B.T.isIntegralSaturated (hPure B φ S) ∧ B.T.growthRate (hPure B φ S) = FiniteRankModel.size2 S :=
  ⟨(B.pure2 _).1, (B.pure2 _).2.trans (hφ κ S)⟩

theorem composedFrobenius_blockSum (S : M.Sub κ) (S' : M.Sub κ') :
    hPure B φ (S.blockSum S' : M.Sub (κ ⊕ κ')) = (hPure B φ S).blockSum (hPure B φ S') := by
  show B.placeImage (φ.app _ (S.blockSum S')) = (B.placeImage (φ.app κ S)).blockSum (B.placeImage (φ.app κ' S'))
  rw [SubmoduleModel.Hom.app_prod]
  exact B.blockSum3 _ _

theorem composedFrobenius_inf_comap (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    hPure B φ (S ⊓ S'.comap2 (toF t)) = hPure B φ S ⊓ B.iso κ (((B.iso κ').symm (hPure B φ S')).comap2 t) := by
  show B.placeImage (φ.app κ (S ⊓ S'.comap2 (toF t))) =
    B.placeImage (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.placeImage (φ.app κ' S'))).comap2 t)
  rw [InfHomClass.map_inf, φ.comapComm]
  exact B.frobeniusLift_comap t _ _

theorem composedFrobenius_map_le (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (hPure B φ S)).map t) ≤ hPure B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.placeImage (φ.app κ S))).map t) ≤ B.placeImage (φ.app κ' (S.map (toF t)))
  rw [φ.mapComm]
  exact B.map_frobenius_lift2 t _

end Comp

def _root_.ZeroEstimates.Field.IntegralModelData.comp (B : IntegralModelData 𝔽 O M P 𝔓) (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ) :
    IntegralModelData 𝔽 O M P 𝔓 :=
  { B with
    placeImage := hPure B φ
    pure2 := composedFrobenius_saturated_growth B φ hφ
    blockSum3 := composedFrobenius_blockSum B φ
    frobeniusLift_comap := composedFrobenius_inf_comap B φ
    map_frobenius_lift2 := composedFrobenius_map_le B φ }

variable (φ : M.toSubmoduleModel.Hom M.toSubmoduleModel) (hφ : FiniteRankModel.PreservesDim φ)

theorem comp_lubMap_of_finite (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).stageFactor.lubMap y = B.stageFactor.lubMap (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y) := by
  have hs : (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => FiniteRankModel.isoTransfer_step _ _ y a
  have hy' : (Set.range (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).stageFactor.lubMapSpec y hy
  have h2 := B.stageFactor.lubMapSpec _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact ImportedChain.ext (Subtype.ext (h1.unique h2))

theorem comp_lubMap (y : M.F) :
    (B.comp φ hφ).stageFactor.lubMap y = B.stageFactor.lubMap (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on Filtration2.dense_finite_step_range (B.comp φ hφ).stageFactor.lubContinuous
    (B.stageFactor.lubContinuous.comp (PrimeCoordinates.isometry_mapFiltration φ (fun A => hφ Unit A)).continuous)
    (fun y hy => comp_lubMap_of_finite B φ hφ y hy)
  exact congrFun this y

theorem mapFiltration_centered (y : M.F) :
    FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y.center2 = (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y).center2 := by
  apply Filtration2.ext_of_dense dense_univ
  intro a _
  simp [Filtration2.center2, PrimeCoordinates.firstMoment_mapFiltration]

theorem comp_nu (y : M.F) : (B.comp φ hφ).stageFactor.nu2 y = B.stageFactor.nu2 (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).stageFactor.lubMap y.center2 = B.stageFactor.lubMap (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y).center2
  rw [comp_lubMap, mapFiltration_centered]

theorem comp_b (y : M.F) (n : B.T.toMeasuredLattice.X) :
    (B.comp φ hφ).stageFactor.b y n = B.stageFactor.b (FiniteRankModel.mapFiltration φ (fun A => hφ Unit A) y) n := by
  simp only [IndexSet.b, comp_nu, FiniteRankModel.isoTransfer_smul]
  rfl

end ZetaTheory.ScalarExtensionEquiv
