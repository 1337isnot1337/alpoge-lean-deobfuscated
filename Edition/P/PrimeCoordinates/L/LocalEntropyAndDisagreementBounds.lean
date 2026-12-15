/- Reading edition
Reduces local entropy to finite configuration entropy and proves monotonicity,
subadditivity, additivity under independence and upper bounds in terms of disagreement
probability.
-/

module

public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ Θ : Type}

namespace Locality

theorem prob_eq_local_prob {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot))
    (P : Γ → Prop) : prob (fun ω => P (Z ω)) = FiniteEntropy.prob fun x : localConfig I => P (Z (extend2 I x)) :=
  prob_eq_local fun _ _ hxy ↦ by simp only [h hxy]

theorem entropy_eq_local_entropy {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) :
    H Z = FiniteEntropy.H fun x : localConfig I => Z (extend2 I x) := by
  classical
  unfold H FiniteEntropy.H
  rw [finsum_congr fun c ↦ congrArg Real.negMulLog (prob_eq_local_prob h (· = c))]
  exact finsum_eq_sum_of_support_subset _ fun _ hc ↦ by_contra fun _ ↦ hc (by simp_all [FiniteEntropy.prob])

theorem pair_dependsOn {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {S : Set CoordSlot} (h : DependsOn Z S)
    (h' : DependsOn Z' S) : DependsOn (pair2 Z Z') S :=
  fun _ _ hxy ↦ Prod.ext (h hxy) (h' hxy)

end Locality

open Locality

theorem entropy_eq_partitionEntropy {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) :
    H Z = partitionEntropy I (Setoid.ker Z) := by
  rw [entropy_eq_local_entropy h, entropy_eq_quotient_entropy]
  exact FiniteEntropy.entropy_eq_of_same_fibers fun _ _ ↦ Quotient.eq

theorem entropy_nonneg (Z : SampleDomain → Γ) : 0 ≤ H Z :=
  finsum_nonneg fun _ ↦ Real.negMulLog_nonneg (prob_nonneg _) (prob_le_one2 _)

theorem Uniform2.H [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) : H E = Real.log (Fintype.card Γ) := by
  obtain ⟨⟨I, hI⟩, hu⟩ := h
  rw [entropy_eq_local_entropy hI]
  exact FiniteEntropy.entropy_eq_log_card_of_uniform fun a ↦ (prob_eq_local_prob hI (· = a)).symm.trans (hu a)

theorem entropy_le_of_measurable {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) : H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [entropy_eq_local_entropy hI, entropy_eq_local_entropy fun x y hxy ↦ h' x y (hI hxy)]
  exact FiniteEntropy.entropy_le_of_determined fun _ _ hxy ↦ h' _ _ hxy

private theorem exists_common_finite_support2 {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z) (hZ' : Loc Z') :
    ∃ K : Finset CoordSlot, DependsOn Z (K : Set CoordSlot) ∧ DependsOn Z' (K : Set CoordSlot) :=
  let ⟨I, hI⟩ := hDataZ; let ⟨J, hIndexJ⟩ := hZ'
  ⟨I ∪ J, hI.mono (by simp), hIndexJ.mono (by simp)⟩

theorem joint_entropy_le_add {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    H (pair2 Z Z') ≤ H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_common_finite_support2 h h'
  rw [entropy_eq_local_entropy (pair_dependsOn hK hK'), entropy_eq_local_entropy hK, entropy_eq_local_entropy hK']
  exact FiniteEntropy.joint_entropy_le_add _ _

theorem Indep.H {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') : H (pair2 Z Z') = H Z + H Z' := by
  obtain ⟨K, hK, hK'⟩ := exists_common_finite_support2 h.1 h.2.1
  have hP := pair_dependsOn hK hK'
  rw [entropy_eq_local_entropy hP, entropy_eq_local_entropy hK, entropy_eq_local_entropy hK']
  refine FiniteEntropy.joint_entropy_eq_add_of_independent fun a b => ?_
  rw [← prob_eq_local_prob hK (· = a), ← prob_eq_local_prob hK' (· = b), ← h.2.2 a b]
  exact (prob_eq_local_prob hP fun p => p.1 = a ∧ p.2 = b).symm

theorem entropy_pair_sub_le_fano {Z Z' : SampleDomain → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) : H (pair2 Z Z') - H Z' ≤
      Real.binEntropy (prob fun ω => Z ω ≠ Z' ω) + (prob fun ω => Z ω ≠ Z' ω) * Real.log N := by
  classical
  obtain ⟨K, hK, hK'⟩ := exists_common_finite_support2 h h'
  set s : Finset Γ := Finset.univ.image fun x => Z (extend2 K x)
  have hR : Set.range (fun x => Z (extend2 K x)) = Set.range Z :=
    (Set.range_subset_iff.2 fun x => Set.mem_range_self _).antisymm
      (Set.range_subset_iff.2 fun ω => ⟨restrictTo K ω, apply_extend_restrict hK ω⟩)
  have hcard : s.card ≤ N := by
    rwa [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ, hR]
  have hLogCard : Real.log s.card ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos s.card with h | h
    · simp [h, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard)
  have hF := FiniteEntropy.prediction_error_bound_on_support (fun x => Z (extend2 K x)) (fun x => Z' (extend2 K x)) id s
    fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)
  have hP := pair_dependsOn hK hK'
  simp only [FiniteEntropy.conditionalEntropy, id] at hF
  rw [entropy_eq_local_entropy hP, entropy_eq_local_entropy hK', prob_eq_local_prob hP fun p => p.1 ≠ p.2]
  linarith [mul_le_mul_of_nonneg_left hLogCard
    (FiniteEntropy.prob_nonneg fun x => Z (extend2 K x) ≠ Z' (extend2 K x))]

theorem entropy_le_fano_const [Fintype Γ] {Z : SampleDomain → Γ} (h : Loc Z) (c₀ : Γ) :
    H Z ≤ Real.binEntropy (prob fun ω => Z ω ≠ c₀) +
      (prob fun ω => Z ω ≠ c₀) * Real.log (Fintype.card Γ) := by
  obtain ⟨K, hK⟩ := h
  have hF := FiniteEntropy.conditionalEntropy_le_error_bound (fun x => Z (extend2 K x)) (fun _ => ()) fun _ => c₀
  have h0 := FiniteEntropy.entropy_le_log_card fun _ : localConfig K => ()
  simp [FiniteEntropy.conditionalEntropy] at hF h0
  rw [entropy_eq_local_entropy hK, prob_eq_local_prob hK fun c => c ≠ c₀]
  linarith [FiniteEntropy.entropy_le_of_determined (Y := fun x => Z (extend2 K x)) (Z := fun x => (Z (extend2 K x), ()))
    fun _ _ => congrArg Prod.fst]

end AuxiliaryTheory.PrimeCoordinates
