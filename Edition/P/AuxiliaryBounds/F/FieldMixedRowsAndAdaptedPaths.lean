/- Reading edition
Proves that mixing independent pairs splits into a box sum of mixed rows and that mutually
independent rows yield an adapted path realization.
-/

module
public import P.AuxiliaryBounds.C.CenteredFiltrationsAndMixedRows
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.I.IndependentPartitionPairingMonotonicity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section

variable {ι : Type} [Fintype ι] {Γ : ι → Type}

theorem mixRows_pair_eq_box_add {h : LocalExpansionData L} {Δ : ι → Type} (Z : ∀ j, SampleDomain → Γ j) (Z' : ∀ j, SampleDomain → Δ j)
    (hP : mutuallyIndep fun j => pair2 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) (t : ι → ℝ≥0) :
    mixRows h.W (fun j => pair2 (Z j) (Z' j)) t = mixRows h.W Z t ⊞₂ mixRows h.W Z' t := by
  classical
  haveI := h.toExt.isDense
  have hc := Ext.polar_weighted_box h.toExt
  let x : ∀ y : ι ⊕ ι, h.W.M.F := fun y => Sum.rec (motive := fun _ => h.W.M.F)
    (fun j => t j • partitionValue h.W (Z j)) (fun j => t j • partitionValue h.W (Z' j)) y
  have hx : ∀ y, InFixedPolar (x y) ∧ Invariant2 (Sum.rec (motive := fun x => SampleDomain → Sum.elim Γ Δ x) Z Z' y) (x y) := by
    intro y
    cases y with
    | inl j =>
      exact ⟨hc.2.2 _ _ (polar_of_adapted_path (partitionPath_isAdapted (hi j).1)), (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer (hi j).1)⟩
    | inr j =>
      exact ⟨hc.2.2 _ _ (polar_of_adapted_path (partitionPath_isAdapted (hi j).2.1)), (stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer (hi j).2.1)⟩
  obtain ⟨𝒦, hFlatSubcone, hmem, -⟩ := exists_flatSubcone_of_indep (mutually_indep_split_pairs hP hi) hx
  unfold mixRows
  have hb := hFlatSubcone.finsetBoxSum_box (s := Finset.univ) (fun j _ => hmem (Sum.inl j)) (fun j _ => hmem (Sum.inr j))
  refine Eq.trans ?_ hb
  refine finsetBoxSum_congr fun j _ => ?_
  show t j • partitionValue h.W (pair2 (Z j) (Z' j)) = t j • partitionValue h.W (Z j) ⊞₂ t j • partitionValue h.W (Z' j)
  rw [(partitionElement_pair_of_indep (hi j)).1, smul_box]

theorem mixRows_mem_adapted_path_range {h : LocalExpansionData L} (Z : ∀ j, SampleDomain → Γ j) (hDataZ : mutuallyIndep Z) (t : ι → ℝ≥0) :
    InAdaptedPathRange h (mixRows h.W Z t) := by
  classical
  obtain ⟨g, I, hI, hGSpec⟩ := hDataZ.exists_injective_variable_code
  have hSmulMixRows : g • mixRows h.W Z t = mixRows h.W (fun j => rename2 g (Z j)) t := by
    unfold mixRows
    rw [smul_finset_box_sum]
    refine finsetBoxSum_congr fun j _ => ?_
    rw [smul_nnreal_comm, smul_partitionElement g (hDataZ.1 j)]
  have key : ∀ l : List ι, l.Nodup → ∃ (p : PartitionPath CoordSlot) (J : Finset CoordSlot), p.Adapted2 J ∧
      (∀ j, j ∉ l → Disjoint J (I j)) ∧
      h.W.F p = (l.map fun j => t j • partitionValue h.W (rename2 g (Z j))).foldr (· ⊞₂ ·) 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨PartitionPath.topPath, ∅, PartitionPath.topPath_adapted, fun _ _ => Finset.disjoint_empty_left _, h.W.embed_base_eq_zero⟩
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
        · rw [h.W.add _ _ _ _ hOnAux hp hd, h.W.scale _ _ h0 ⟨I a, hon⟩, hListSpec6,
            List.map_cons, List.foldr_cons]
          rfl
  obtain ⟨p, J, hp, -, hListSpec6⟩ := key Finset.univ.toList (Finset.nodup_toList _)
  have hPSupported : p.IsAdapted2 := ⟨J, hp⟩
  refine ⟨p.move (g⁻¹).1, hPSupported.move (g⁻¹).2, ?_⟩
  rw [← smul_F_of_adapted (W := h.W) g⁻¹ hPSupported, hListSpec6]
  have : mixRows h.W (fun j => rename2 g (Z j)) t =
      (Finset.univ.toList.map fun j => t j • partitionValue h.W (rename2 g (Z j))).foldr (· ⊞₂ ·) 0 := rfl
  rw [← this, ← hSmulMixRows, inv_smul_smul]

end

variable {h : LocalExpansionData L}

end ZeroEstimates.Field.Quantitative2
