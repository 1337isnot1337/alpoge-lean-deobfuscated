/- Reading edition
Bounds the distance between combined lifted filtrations and scaled partition elements by
ρ√(|σ|N), using fixed-by-stabilizer and zero first moment properties of lifts.
-/

module
public import P.AuxiliaryBounds.C.CenteredIndependentBoxSums
public import P.AuxiliaryBounds.M.ModularSplittingResidueQuotient
public import P.AuxiliaryBounds.C.CenteredFixedTangentSets
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem partition_quotient_approx_bound {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {commonModulus : ℕ} [NeZero commonModulus] (targetModulus : σ → ℕ)
    [∀ α, NeZero (targetModulus α)] (hDvd17 : ∀ α, targetModulus α ∣ commonModulus) (Ω : σ → ℕ)
    (localModel2 : ∀ α, (SampleDomain → ZMod (targetModulus α)) → w.A.M.F) (globalModel S : σ → (SampleDomain → ZMod commonModulus) → w.A.M.F)
    (hBaseFix : ∀ α X, Uniform2 X → Invariant2 X (localModel2 α X) ∧ (localModel2 α X).mean2 = 0)
    (hGlobalFix : ∀ α X, Uniform2 X → Invariant2 X (globalModel α X) ∧ (globalModel α X).mean2 = 0)
    (hS : ∀ α X, Uniform2 X → Invariant2 X (S α X) ∧ (S α X).mean2 = 0) (r : ℝ≥0) {ρ : ℝ}
    (hDistBound23 : ∀ α (X : SampleDomain → ZMod commonModulus), Uniform2 X →
      dist ((localModel2 α (residueLow (targetModulus α) X) ⊞₂ r • partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / Ω α)) ⊞₂
          (globalModel α X ⊞₂ r • partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / Ω α)))
        (S α X ⊞₂ (2 * r) • partitionValue w.A.toEquivariantModel (fun ω => (X ω).val / Ω α)) ≤ ρ)
    (L : σ × Fin N → SampleDomain → ZMod commonModulus) (hL : Uniform2 fun ω k => L k ω) :
    dist ((coneSum Finset.univ (fun k : σ × Fin N => localModel2 k.1 (residueLow (targetModulus k.1) (L k))) ⊞₂
          r • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ⊞₂
        (coneSum Finset.univ (fun k : σ × Fin N => globalModel k.1 (L k)) ⊞₂
          r • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)))
      (coneSum Finset.univ (fun k : σ × Fin N => S k.1 (L k)) ⊞₂
          (2 * r) • partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1)) ≤
      ρ * Real.sqrt (Fintype.card σ * N) := by
  classical
  obtain ⟨hNondegL, hLocIndepL⟩ := nondegenerate_family_iff.1 hL
  haveI hWitness : ∀ k : σ × Fin N, NeZero (commonModulus / targetModulus k.1) := fun k =>
    ⟨(Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne commonModulus)) (hDvd17 k.1))
      (Nat.pos_of_ne_zero (NeZero.ne (targetModulus k.1)))).ne'⟩
  have hNondegQuot := (nondegenerate_family_iff.1 (nondegenerate_split2 (fun k : σ × Fin N => targetModulus k.1) (fun k => commonModulus / targetModulus k.1)
    (fun k => Nat.mul_div_cancel' (hDvd17 k.1)) L hL)).1
  have hNondegComp : ∀ k : σ × Fin N, Uniform2 (residueLow (targetModulus k.1) (L k)) := fun k =>
    Locality.nondegenerate_fst_of_pair (hNondegQuot k)
  have hLocQuot : ∀ k : σ × Fin N, Loc (fun ω => (L k ω).val / Ω k.1) := fun k => (hLocIndepL.1 k).comp (fun x : ZMod commonModulus => x.val / Ω k.1)
  have hQuotDet : ∀ k : σ × Fin N, determinedBy (fun ω => (L k ω).val / Ω k.1) (L k) := fun k ω ω' h => by
    simp only [h]
  have hIndepQuot : mutuallyIndep fun k : σ × Fin N => fun ω => (L k ω).val / Ω k.1 := mutuallyIndep.of_determinedBy hLocIndepL hQuotDet
  have hPartitionQuot : partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) =
      coneSum Finset.univ (fun k : σ × Fin N => partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) :=
    (box_sum_partition_element_eq_joint w.A hIndepQuot hLocQuot).symm
  have hcf : ∀ k : σ × Fin N, determinedBy (residueLow (targetModulus k.1) (L k)) (L k) := fun k ω ω' h => by
    simp only [residueLow, h]
  have ha : ∀ k : σ × Fin N, Invariant2 (L k) (localModel2 k.1 (residueLow (targetModulus k.1) (L k))) ∧
      (localModel2 k.1 (residueLow (targetModulus k.1) (L k))).mean2 = 0 := fun k =>
    ⟨((hBaseFix k.1 _ (hNondegComp k)).1).mono (hcf k), (hBaseFix k.1 _ (hNondegComp k)).2⟩
  have hb : ∀ k : σ × Fin N, Invariant2 (L k) (globalModel k.1 (L k)) ∧ (globalModel k.1 (L k)).mean2 = 0 := fun k => hGlobalFix k.1 _ (hNondegL k)
  have hs : ∀ k : σ × Fin N, Invariant2 (L k) (S k.1 (L k)) ∧ (S k.1 (L k)).mean2 = 0 := fun k => hS k.1 _ (hNondegL k)
  have hf : ∀ k : σ × Fin N, Invariant2 (L k) (partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ∧
      (partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)).mean2 = 0 := fun k =>
    ⟨(partitionElement_fixedByStabilizer (W := w.A.toEquivariantModel) (hLocQuot k)).mono (hQuotDet k), firstMoment_partitionElement _ (hLocQuot k)⟩
  rw [hPartitionQuot, box_sum_box_add_smul_pair w.A hLocIndepL _ _ _ ha hb hf r, box_sum_box_add_two_smul w.A hLocIndepL _ _ hs hf r]
  have hcone : ∀ k : σ × Fin N, IsBoxCone (centeredFixedSet w.A (L k)) := fun k => tangentRealization_centeredFixed w.A (L k)
  have hx : ∀ k : σ × Fin N, ((localModel2 k.1 (residueLow (targetModulus k.1) (L k)) ⊞₂
      r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (globalModel k.1 (L k) ⊞₂ r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1))) ∈ centeredFixedSet w.A (L k) := fun k =>
    (hcone k).box _ ((hcone k).box _ (ha k) _ ((hcone k).smul r _ (hf k)))
      _ ((hcone k).box _ (hb k) _ ((hcone k).smul r _ (hf k)))
  have hx' : ∀ k : σ × Fin N, (S k.1 (L k) ⊞₂ (2 * r) • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ∈
      centeredFixedSet w.A (L k) := fun k => (hcone k).box _ (hs k) _ ((hcone k).smul _ _ (hf k))
  have hsq := dist_finset_box_sum_sq_eq_sum_of_indep w.A hLocIndepL _ _ hx hx'
  have hk : ∀ k : σ × Fin N, dist ((localModel2 k.1 (residueLow (targetModulus k.1) (L k)) ⊞₂
      r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ⊞₂
      (globalModel k.1 (L k) ⊞₂ r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)))
      (S k.1 (L k) ⊞₂ (2 * r) • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ≤ ρ := fun k =>
    hDistBound23 k.1 (L k) (hNondegL k)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [← hcard]
  rcases isEmpty_or_nonempty (σ × Fin N) with he | hNonzero
  · have : dist (coneSum Finset.univ fun k : σ × Fin N => ((localModel2 k.1 (residueLow (targetModulus k.1) (L k)) ⊞₂
        r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (globalModel k.1 (L k) ⊞₂ r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1))))
        (coneSum Finset.univ fun k : σ × Fin N =>
          S k.1 (L k) ⊞₂ (2 * r) • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ^ 2 = 0 := by
      rw [hsq]; simp
    have h0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    rw [h0]; simp
  · obtain ⟨k₀⟩ := hNonzero
    have hρ : 0 ≤ ρ := le_trans dist_nonneg (hk k₀)
    have hle : ∑ k : σ × Fin N, dist ((localModel2 k.1 (residueLow (targetModulus k.1) (L k)) ⊞₂
        r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ⊞₂
        (globalModel k.1 (L k) ⊞₂ r • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)))
        (S k.1 (L k) ⊞₂ (2 * r) • partitionValue w.A.toEquivariantModel (fun ω => (L k ω).val / Ω k.1)) ^ 2 ≤
        Fintype.card (σ × Fin N) * ρ ^ 2 := by
      calc _ ≤ ∑ _k : σ × Fin N, ρ ^ 2 := Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hk k) 2
        _ = _ := by simp
    rw [← hsq] at hle
    rw [mul_comm ρ]
    calc _ = Real.sqrt (dist _ _ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (Fintype.card (σ × Fin N) * ρ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (Fintype.card (σ × Fin N)) * ρ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ]

end ZeroEstimates
