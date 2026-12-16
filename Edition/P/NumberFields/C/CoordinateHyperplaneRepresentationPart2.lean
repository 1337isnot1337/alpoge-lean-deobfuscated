/- Reading edition
Computes the extended representation of a coordinate hyperplane as a box sum involving its
coordinate form and proves support on the corresponding singleton.
-/

import P.NumberFields.C.CoordinateAndColumnTorusRenamingPart2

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
  simp only [Submodule.mem_inf, SupportedCoordinates.mem_hyp_iff, low, Finsupp.mem_supported', Set.mem_Iio, not_lt]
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
  have hDependsSingle : DependsOn E ({pairIndex p m ι l} : Finset CoordSlot) := basis_form_dependsOn_of_mem (Finset.mem_singleton_self _)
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
  have swap := (indep_product_formulas (indep_basis_initial (ι := ι) (m := m) l) zero_inFixedPolar hCoeffMem.1 (by rw [zero_box]; exact hCoeffMem.1)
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
  exact (supported_on_closed_subcone _).1.box _ (hCoeffMem.2.supported_on_of_depends_on hDependsSingle) _ ((supported_on_closed_subcone _).1.smul lam _ (SupportedStabilizerProjections.supported_index_element _))

end ArithmeticCore.NumberFields.AuxiliaryEstimates
