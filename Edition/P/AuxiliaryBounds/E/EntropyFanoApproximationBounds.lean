/- Reading edition
Proves Fano-type estimates for paired random variables. The conditional entropy of one
variable given another is bounded by mismatch probability, which controls distances
between their partition elements.
-/

module
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ : Type}

theorem conditional_entropy_le_fano {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z) (hZ' : Loc Z') (f : Δ → Γ) (s : Finset Γ)
    (hs : ∀ o, Z o ∈ s) :
    H (pair2 Z Z') - H Z' ≤ Real.binEntropy (prob fun o => Z o ≠ f (Z' o)) +
      (prob fun o => Z o ≠ f (Z' o)) * Real.log s.card := by
  obtain ⟨I, hI, hI'⟩ := FiniteProbability.exists_common_support hDataZ hZ'
  have hp := Locality.pair_dependsOn hI hI'
  have hpr : (prob fun o => Z o ≠ f (Z' o)) = FiniteEntropy.prob fun x => Z (extend2 I x) ≠ f (Z' (extend2 I x)) :=
    Locality.prob_eq_local_prob hp (fun q => q.1 ≠ f q.2)
  rw [Locality.entropy_eq_local_entropy hp, Locality.entropy_eq_local_entropy hI', hpr]
  exact FiniteEntropy.prediction_error_bound_on_support (fun x => Z (extend2 I x)) (fun x => Z' (extend2 I x)) f s (fun x => hs _)

theorem entropy_pair_comm {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z) (hZ' : Loc Z') : H (pair2 Z Z') = H (pair2 Z' Z) := by
  have h₁ : Loc (pair2 Z Z') := FiniteProbability.loc_comp_binary hDataZ hZ' Prod.mk
  have h₂ : Loc (pair2 Z' Z) := FiniteProbability.loc_comp_binary hZ' hDataZ Prod.mk
  refine le_antisymm (entropy_le_of_measurable h₂ ?_) (entropy_le_of_measurable h₁ ?_)
  · intro o o' h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  · intro o o' h
    simp only [pair2, Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩

theorem log_le_two_log_add_two {k M : ℕ} (hM : 1 ≤ M) (hk : k ≤ 3 * M * M) :
    Real.log k ≤ 2 * Real.log M + 2 := by
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.log_zero]
    linarith
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1 : Real.log k ≤ Real.log ((3 * M * M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hk)
    have h2 : Real.log ((3 * M * M : ℕ) : ℝ) = Real.log 3 + 2 * Real.log M := by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
      ring
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith

theorem conditional_entropy_le_error_sq {X : SampleDomain → Γ} {X' : SampleDomain → Δ} (hX : Loc X) (hX' : Loc X') (φ : Δ → Γ) (t : Finset Γ)
    (ht : ∀ o, X o ∈ t) {τ h : ℝ} (hTauBound7 : 0 ≤ τ) (hπ : (prob fun o => X o ≠ φ (X' o)) ≤ τ)
    (hLogBound28 : Real.log t.card ≤ h) : H (pair2 X X') - H X' ≤ hKBound6 τ h ^ 2 := by
  have hF := conditional_entropy_le_fano hX hX' φ t ht
  have hMismatchProbNonneg : 0 ≤ prob fun o => X o ≠ φ (X' o) := FiniteProbability.prob_nonneg _
  have hMismatchProbLeOne : (prob fun o => X o ≠ φ (X' o)) ≤ 1 := FiniteProbability.prob_le_one2 _
  have hb : Real.binEntropy (prob fun o => X o ≠ φ (X' o)) ≤ 3 * τ ^ ((3 : ℝ) / 4) :=
    (binEntropy_le_three_mul_rpow hMismatchProbNonneg hMismatchProbLeOne).trans (by gcongr)
  have hcard : 0 ≤ Real.log t.card := by
    have zeroPoint : SampleDomain := fun _ => 0
    have : 1 ≤ t.card := Finset.card_pos.mpr ⟨_, ht zeroPoint⟩
    exact Real.log_nonneg (by exact_mod_cast this)
  have hl : (prob fun o => X o ≠ φ (X' o)) * Real.log t.card ≤ τ * h := mul_le_mul hπ hLogBound28 hcard hTauBound7
  have hk : hKBound6 τ h ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * h := by
    unfold hKBound6
    have : 0 ≤ τ * h := mul_nonneg hTauBound7 (hcard.trans hLogBound28)
    rw [Real.sq_sqrt (by positivity)]
  linarith

theorem dist_partition_le_of_mutual_approx {K : Type} [Field K] (W : EquivariantModel K) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z)
    (hZ' : Loc Z') (f : Δ → Γ) (g : Γ → Δ) (s : Finset Γ) (s' : Finset Δ) (hs : ∀ o, Z o ∈ s)
    (hs' : ∀ o, Z' o ∈ s') {τ h : ℝ} (hTauBound7 : 0 ≤ τ) (hf : (prob fun o => Z o ≠ f (Z' o)) ≤ τ)
    (hg : (prob fun o => Z' o ≠ g (Z o)) ≤ τ) (hh : Real.log s.card ≤ h) (hh' : Real.log s'.card ≤ h) :
    dist (partitionValue W Z) (partitionValue W Z') ≤ 2 * hKBound6 τ h := by
  have h1 := conditional_entropy_le_error_sq hDataZ hZ' f s hs hTauBound7 hf hh
  have h2 := conditional_entropy_le_error_sq hZ' hDataZ g s' hs' hTauBound7 hg hh'
  rw [← entropy_pair_comm hDataZ hZ'] at h2
  have hKBoundNonneg : 0 ≤ hKBound6 τ h := Real.sqrt_nonneg _
  have e1 : √(H (pair2 Z Z') - H Z') ≤ hKBound6 τ h :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hKBoundNonneg)
  have e2 : √(H (pair2 Z Z') - H Z) ≤ hKBound6 τ h :=
    (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hKBoundNonneg)
  have hd := dist_partition_element_le (W := W) hDataZ hZ'
  linarith

end ZeroEstimates
