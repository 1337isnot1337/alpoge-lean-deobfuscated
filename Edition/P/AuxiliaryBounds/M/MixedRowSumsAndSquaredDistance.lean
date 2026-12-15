/- Reading edition
Identifies partitions of independent subfamilies with mixed rows, proves additivity in the
weights, and bounds squared distance by a weighted sum of coordinate errors.
-/

module
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j}

theorem foldr_box_eq_of_two_support {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := foldr_box_eq_of_two_support u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have hJNeA : j ≠ a := Ne.symm hij
      simp [ha, hJNeA]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, box_zero]
        exact box_comm _ _
      · have hia : i ≠ a := Ne.symm hai
        have hJNeA : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, hJNeA]

theorem finsetBoxSum_mixRows_eq (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    coneSum s (fun i => mixRows W Z (τ i)) = mixRows W Z (∑ i ∈ s, τ i) := by
  have h0 : mixRows W Z 0 = 0 := by simpa using mix_rows_smul W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => mixRows W Z (τ i)).foldr (· ⊞₂ ·) 0 = mixRows W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, mix_rows_add W hK hDataZ hL]
  unfold coneSum
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem partition_pair_eq_mixRows [DecidableEq ι] (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    partitionValue W (pair2 (Z i) (Z j)) = mixRows W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : mixRows W Z (Pi.single i 1 + Pi.single j 1) = partitionValue W (Z i) ⊞₂ partitionValue W (Z j) := by
    unfold mixRows coneSum
    rw [foldr_box_eq_of_two_support _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hDataZ.exists_injective_variable_code
  have key := (partitionElement_pair_of_indep (W := W) (indep_of_disjoint_supports (hCoordinateDependence i) (hCoordinateDependence j) (hd hij))).1
  have hRenamePair : rename2 g (pair2 (Z i) (Z j)) = pair2 (rename2 g (Z i)) (rename2 g (Z j)) := rfl
  rw [← hRenamePair, ← smul_partitionElement g ((hL i).pair2 (hL j)), ← smul_partitionElement g (hL i), ← smul_partitionElement g (hL j), ← smul_box2] at key
  exact MulAction.injective g key

theorem partition_subfamily_eq_mixRows [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hDataZ : mutuallyIndep Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    partitionValue W (fun ω k => Z (e k) ω) = mixRows W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hDataZ.exists_injective_variable_code
  have hLocRename : ∀ j, Loc (rename2 g (Z j)) := fun j => (hL j).rename2 g
  have hY : mutuallyIndep fun j => rename2 g (Z j) := Locality.joint_indep_of_disjoint_supports hCoordinateDependence hd
  have hReindexedIndep : mutuallyIndep fun k => rename2 g (Z (e k)) :=
    Locality.joint_indep_of_disjoint_supports (fun k => hCoordinateDependence (e k)) fun a b hab => hd (he.ne hab)
  have hRenamedPartitionEq : partitionValue W (fun ω k => rename2 g (Z (e k)) ω) =
      mixRows W (fun j => rename2 g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← finsetBoxSum_mixRows_eq W hK hY hLocRename Finset.univ,
      show partitionValue W (fun ω k => rename2 g (Z (e k)) ω) = mixRows W (fun k => rename2 g (Z (e k))) 1 from
        (mix_rows_one_eq_partition_element W hReindexedIndep fun k => hLocRename (e k)).symm]
    simp only [mix_rows_single]
    unfold mixRows
    simp
  have hPartitionRenameSmul : partitionValue W (fun ω k => rename2 g (Z (e k)) ω) = g • partitionValue W (fun ω k => Z (e k) ω) :=
    (smul_partitionElement g (Loc.stack fun k => hL (e k))).symm
  have hMixRename : ∀ t : ι → ℝ≥0, mixRows W (fun j => rename2 g (Z j)) t = g • mixRows W Z t := by
    intro t
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext j
    rw [smul_comm, smul_partitionElement g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← hPartitionRenameSmul, ← hMixRename]
  exact hRenamedPartitionEq

theorem dist_sq_mixRows_le_sum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, SampleDomain → Γ j} (hMutualIndep : mutuallyIndep fun j => pair2 (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (mixRows W Z t) (mixRows W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (partitionValue W (Z j)) (partitionValue W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hMutualIndep.exists_injective_variable_code
  have h1 : ∀ j, DependsOn (rename2 g (Z j)) (I j : Set CoordSlot) := fun j _ _ h => congrArg Prod.fst (hCoordinateDependence j h)
  have h2 : ∀ j, DependsOn (rename2 g (Z' j)) (I j : Set CoordSlot) := fun j _ _ h => congrArg Prod.snd (hCoordinateDependence j h)
  have hLocRename : ∀ j, Loc (rename2 g (Z j)) := fun j => (hL j).rename2 g
  have hRenamedLocalAlt : ∀ j, Loc (rename2 g (Z' j)) := fun j => (hL' j).rename2 g
  have hRenamedIndep : mutuallyIndep fun j => rename2 g (Z j) := Locality.joint_indep_of_disjoint_supports h1 hd
  have hRenamedIndepAlt : mutuallyIndep fun j => rename2 g (Z' j) := Locality.joint_indep_of_disjoint_supports h2 hd
  have hMixRename : ∀ V : ∀ j, SampleDomain → Γ j, (∀ j, Loc (V j)) → mixRows W (fun j => rename2 g (V j)) t = g • mixRows W V t := by
    intro V hV
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext j
    rw [smul_comm, smul_partitionElement g (hV j)]
  have hF : ∀ j, dist (partitionValue W (Z j)) (partitionValue W (Z' j)) = dist (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j))) := by
    intro j
    rw [← smul_partitionElement g (hL j), ← smul_partitionElement g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (mixRows W Z t) (mixRows W Z' t), ← hMixRename Z hL, ← hMixRename Z' hL']
  simp only [hF]
  have hWeightedDistBound : ∀ j, (t j : ℝ) * pairing2 (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j))) ≤
      pairing2 (partitionValue W (rename2 g (Z j))) (mixRows W (fun j => rename2 g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, pairing2 (partitionValue W (rename2 g (Z j))) (t k • partitionValue W (rename2 g (Z' k))) =
        (t j : ℝ) * pairing2 (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right2]
      · intro k _ hkj
        rw [inner_smul_right2, (partitionElement_pair_of_indep (W := W) (indep_of_disjoint_supports (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold mixRows
    exact sum_inner_le_inner_finset_box_sum _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * pairing2 (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j))) ≤
      pairing2 (mixRows W (fun j => rename2 g (Z j)) t) (mixRows W (fun j => rename2 g (Z' j)) t) := by
    have hb : ∑ j, pairing2 (mixRows W (fun j => rename2 g (Z' j)) t) (t j • partitionValue W (rename2 g (Z j))) ≤
        pairing2 (mixRows W (fun j => rename2 g (Z' j)) t) (mixRows W (fun j => rename2 g (Z j)) t) := by
      conv_rhs => rw [show mixRows W (fun j => rename2 g (Z j)) t =
        coneSum Finset.univ (fun j => t j • partitionValue W (rename2 g (Z j))) from rfl]
      exact sum_inner_le_inner_finset_box_sum _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * pairing2 (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * pairing2 (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * pairing2 (partitionValue W (rename2 g (Z j))) (mixRows W (fun j => rename2 g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hWeightedDistBound j) (t j).2
      _ = ∑ j, pairing2 (mixRows W (fun j => rename2 g (Z' j)) t) (t j • partitionValue W (rename2 g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [inner_smul_right2, inner_comm]
      _ ≤ _ := hb
      _ = _ := inner_comm _ _
  have hna : norm2 (mixRows W (fun j => rename2 g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (rename2 g (Z j)) := by
    rw [← inner_self, gram_mixed_rows W hK hRenamedIndep hLocRename]
  have hnb : norm2 (mixRows W (fun j => rename2 g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (rename2 g (Z' j)) := by
    rw [← inner_self, gram_mixed_rows W hK hRenamedIndepAlt hRenamedLocalAlt]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (rename2 g (Z j)) + (t j : ℝ) * t j * H (rename2 g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * pairing2 (partitionValue W (rename2 g (Z j))) (partitionValue W (rename2 g (Z' j)))) := by
    intro j
    rw [dist_sq_eq_norm_sq_sub_inner, normFromZero_partitionElement_sq (hLocRename j), normFromZero_partitionElement_sq (hRenamedLocalAlt j)]
    ring
  rw [dist_sq_eq_norm_sq_sub_inner, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end ZeroEstimates
