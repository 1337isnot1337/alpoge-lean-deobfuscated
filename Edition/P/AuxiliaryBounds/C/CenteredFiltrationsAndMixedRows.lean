/- Reading edition
Establishes tangent realization for filtrations with zero first moment and proves
distance, independence and adapted path properties of mixed rows.
-/

module

public import P.AuxiliaryBounds.A.AdaptedPathMassDefect
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.I.IndependenceOfCoordinateFamilies
public import P.AuxiliaryBounds.A.AdaptedPathPairingMonotone

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.MixedRowRealization
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

section

variable {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem tangentRealization_firstMoment_zero : IsBoxCone {x : W.M.F | x.mean2 = 0} where
  zero := Filtration2.first_moment_eq_zero2
  smul c x hx := by
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [Filtration2.degree_smul, hx, mul_zero]
  box x hx y hy := by
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [Filtration2.degree_box, hx, hy, add_zero]

theorem dist_mixRows_le_of_mismatch {Δ : ι → Type} (Z : ∀ j, SampleDomain → Γ j) (Z' : ∀ j, SampleDomain → Δ j) {φ : ℝ}
    (hφ : ∀ j, dist (partitionValue W (Z j)) (partitionValue W (Z' j)) ≤ φ) (t : ι → ℝ≥0) {s₀ : ℝ≥0} (hs : ∀ j, t j ≤ s₀) :
    dist (mixRows W Z t) (mixRows W Z' t) ≤ Fintype.card ι * s₀ * φ := by
  unfold mixRows
  refine (dist_finset_box_sum_le_sum_dist Finset.univ _ _).trans ?_
  have hScaledDistLe : ∀ j, dist (t j • partitionValue W (Z j)) (t j • partitionValue W (Z' j)) ≤ s₀ * φ := by
    intro j
    rw [MetricCone.dist_smul_smul]
    have hDistNonneg : 0 ≤ dist (partitionValue W (Z j)) (partitionValue W (Z' j)) := dist_nonneg
    have hTLe : (t j : ℝ) ≤ s₀ := by exact_mod_cast hs j
    have hTNonneg : (0 : ℝ) ≤ t j := (t j).2
    nlinarith [hφ j]
  calc ∑ j ∈ Finset.univ, dist (t j • partitionValue W (Z j)) (t j • partitionValue W (Z' j))
      ≤ ∑ j ∈ Finset.univ, ((s₀ : ℝ) * φ) := Finset.sum_le_sum fun j _ => hScaledDistLe j
    _ = Fintype.card ι * s₀ * φ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem mixRows_pair_eq_box_add {A : ArithmeticModel} {Δ : ι → Type} (Z : ∀ j, SampleDomain → Γ j) (Z' : ∀ j, SampleDomain → Δ j)
    (hP : mutuallyIndep fun j => pair2 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    mixRows A.toEquivariantModel (fun j => pair2 (Z j) (Z' j)) t = mixRows A.toEquivariantModel Z t ⊞₂ mixRows A.toEquivariantModel Z' t := by
  classical
  let x : ∀ y : ι ⊕ ι, A.M.F := fun y => Sum.rec (motive := fun _ => A.M.F)
    (fun j => t j • partitionValue A.toEquivariantModel (Z j)) (fun j => t j • partitionValue A.toEquivariantModel (Z' j)) y
  have hx : ∀ y, InFixedPolar (x y) ∧ Invariant2 (Sum.rec (motive := fun x => SampleDomain → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      refine ⟨polar_of_firstMoment_eq_zero ?_, (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer (hi j).1)⟩
      rw [Filtration2.degree_smul, show Filtration2.mean2 (partitionValue A.toEquivariantModel (Z j)) = 0 from
        (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hi j).1)).1, mul_zero]
    | inr j =>
      refine ⟨polar_of_firstMoment_eq_zero ?_, (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer (hi j).2.1)⟩
      rw [Filtration2.degree_smul, show Filtration2.mean2 (partitionValue A.toEquivariantModel (Z' j)) = 0 from
        (A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted (hi j).2.1)).1, mul_zero]
  obtain ⟨𝒦, hFlatSubcone, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_split_pairs hP hi) hx
  unfold mixRows
  have hb := hFlatSubcone.finsetBoxSum_box (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine finsetBoxSum_congr fun j _ => ?_
  show t j • partitionValue A.toEquivariantModel (pair2 (Z j) (Z' j)) =
    t j • partitionValue A.toEquivariantModel (Z j) ⊞₂ t j • partitionValue A.toEquivariantModel (Z' j)
  rw [(partitionElement_pair_of_indep (hi j)).1, smul_box]

theorem mixRows_mem_adapted_path_range {A : ArithmeticModel} (Z : ∀ j, SampleDomain → Γ j) (hDataZ : mutuallyIndep Z) (t : ι → ℝ≥0) :
    InAdaptedPathRange A (mixRows A.toEquivariantModel Z t) := by
  classical
  obtain ⟨g, I, hI, hGSpec⟩ := hDataZ.exists_injective_variable_code
  have hSmulMix : g • mixRows A.toEquivariantModel Z t = mixRows A.toEquivariantModel (fun j => rename2 g (Z j)) t := by
    unfold mixRows
    rw [smul_finset_box_sum]
    refine finsetBoxSum_congr fun j _ => ?_
    rw [smul_nnreal_comm, smul_partitionElement g (hDataZ.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : PartitionPath CoordSlot) (J : Finset CoordSlot), p.Adapted2 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      A.F p = (l.map fun j => t j • partitionValue A.toEquivariantModel (rename2 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨PartitionPath.topPath, ∅, PartitionPath.topPath_adapted, fun _ _ => Finset.disjoint_empty_left _, A.toEquivariantModel.embed_base_eq_zero⟩
    | cons a l ih =>
      intro hnd
      obtain ⟨p, J, hp, hJSpec, hListSpec6⟩ := ih (List.nodup_cons.1 hnd).2
      have ha : a ∉ l := (List.nodup_cons.1 hnd).1
      have hJ' : ∀ j, j ∉ a :: l → Disjoint J (I j) := fun j hj => hJSpec j fun h => hj (List.mem_cons_of_mem _ h)
      by_cases h0 : t a = 0
      · refine ⟨p, J, hp, hJ', ?_⟩
        rw [List.map_cons, List.foldr_cons, h0, MetricCone.zero_smul2, zero_box, hListSpec6]
      · have hon : (PartitionPath.F (Setoid.ker (rename2 g (Z a)))).Adapted2 (I a) :=
          PartitionPath.supported_F ((dependsOn_iff_kerOn).1 (hGSpec a))
        have hTaPos : (0 : ℝ) < t a := lt_of_le_of_ne (t a).2 (fun h => h0 (NNReal.coe_eq_zero.1 h.symm))
        have hOnAux := hon.scale_transfer_props hTaPos
        have hd : Disjoint (I a) J := (hJSpec a ha).symm
        refine ⟨((PartitionPath.F (Setoid.ker (rename2 g (Z a)))).scale_transfer_props (t a)).add p, I a ∪ J, hOnAux.add hp hd, ?_, ?_⟩
        · intro j hj
          have hANeJ : a ≠ j := fun h => hj (h ▸ List.mem_cons_self)
          exact Finset.disjoint_union_left.2 ⟨hI hANeJ, hJ' j hj⟩
        · rw [A.toEquivariantModel.add _ _ _ _ hOnAux hp hd, A.toEquivariantModel.scale _ _ h0 ⟨I a, hon⟩, hListSpec6,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, hListSpec6⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have hPSupported : p.IsAdapted2 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, hPSupported.move (g⁻¹).2, ?_⟩
  rw [← smul_F_of_adapted (W := A.toEquivariantModel) g⁻¹ hPSupported, hListSpec6]
  have : mixRows A.toEquivariantModel (fun j => rename2 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • partitionValue A.toEquivariantModel (rename2 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← hSmulMix, inv_smul_smul]

end

variable {A : ArithmeticModel}

end ZeroEstimates.MixedRowRealization
