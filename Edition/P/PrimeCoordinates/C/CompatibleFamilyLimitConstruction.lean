/- Reading edition
Passes a chain of finite compatible family extensions to a limit, then builds a fully
compatible family through a prescribed pair meeting every enumerated generator
requirement.
-/

module

public import P.PrimeCoordinates.C.CompatibleFamilyOneStepExtension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Recurrence
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
theorem exists_dimension_preserving_extension (S : ∀ n, HasLocalProductExpansion K p n) (d : ∀ n, EquivariantDimensionMap (S n).O.a (S (n + 1)).O.a)
    (isActiveSlot : ∀ n, ∀ i ≤ n, (d n).AffineCompatible ((S n).G i) ((S (n + 1)).G i)) :
    ∃ (Ω : AdmissibleData K (finitaryGL p)) (l : ∀ n, EquivariantDimensionMap (S n).O.a Ω.a) (Y : ℕ → EquivariantFiltrationPair Ω.a),
      ∀ n, ∀ i ≤ n, (l n).AffineCompatible ((S n).G i) (Y i) := by
  obtain ⟨Ω, l, hl, hip⟩ := exists_maximizing_filtration (fun n ↦ (S n).O) d
  have up : ∀ i n, i ≤ n → norm2 (((S n).G i).f 0) = norm2 (((S i).G i).f 0) ∧
      (l n).toFiltration3 (((S n).G i).f 0) = (l i).toFiltration3 (((S i).G i).f 0) ∧
      (l n).toFiltration3 (((S n).G i).h 0) = (l i).toFiltration3 (((S i).G i).h 0) := fun i n h ↦ by
    induction n, h using Nat.le_induction with
    | base => exact ⟨rfl, rfl, rfl⟩
    | succ n h ih => rw [(isActiveSlot n i h).1, (isActiveSlot n i h).2, hl, hl, EquivariantDimensionMap.toFiltration3, norm_toFiltration]; exact ih
  have keep : ∀ i, (l i).CancelsOnSteps ((S i).G i) := fun i ↦ cancels_on_steps_of_gram_neg_sq _ _ <|
    hip i (fun m ↦ ((S m).G i).f 0) (fun m ↦ ((S m).G i).h 0) _ fun m hm ↦ ⟨(isActiveSlot m i hm).1,
      (isActiveSlot m i hm).2, (norm_inner_dist_of_box_eq_zero ((S m).G i).of_equiv2).2.1.trans (by rw [(up i m hm).1])⟩
  exact ⟨Ω, l, fun i ↦ ((S i).G i).map (l i) (keep i),
    fun n i h ↦ ⟨(up i n h).2.1.symm, (up i n h).2.2.symm⟩⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
theorem ExtensionRequirement.of_affine_compatible {n : ℕ} {S : HasLocalProductExpansion K p (n + 1)} {t : CoordinateGenerator} (h : ExtensionRequirement S.G n t)
    {Ω : AdmissibleData K (finitaryGL p)} {l : EquivariantDimensionMap S.O.a Ω.a} {Y : ℕ → EquivariantFiltrationPair Ω.a}
    (hl : ∀ i ≤ n + 1, l.AffineCompatible (S.G i) (Y i)) : ExtensionRequirement Y n t := by
  cases t
  exacts [fun a b ↦ sum_certificate_of_affine_compat (h a b) ((hl _ a.step).smul _) ((hl _ b.step).smul _)
    (hl _ le_rfl), fun a ↦ (h a).of_affine_compatible S.O.one (hl _ a.step) (hl _ le_rfl)]

theorem exists_compatible_sequence_realizing (O : AdmissibleData K (finitaryGL p)) (X : EquivariantFiltrationPair O.a) (τ : ℕ → CoordinateGenerator) :
    ∃ (Ω : AdmissibleData K (finitaryGL p)) (d : EquivariantDimensionMap O.a Ω.a) (Y : ℕ → EquivariantFiltrationPair Ω.a), d.AffineCompatible X (Y 0) ∧
      (∀ i j, Compatible3 (Y i) (Y j)) ∧ ∀ n, ExtensionRequirement Y n (τ n) := by
  choose T e isActiveSlot done using fun n (S : HasLocalProductExpansion K p n) ↦ S.exists_power_series_correction
  let S : ∀ n, HasLocalProductExpansion K p n := fun n ↦
    Nat.rec ⟨O, fun _ ↦ X, fun _ _ _ _ ↦ X.compatible_refl⟩ (fun n S ↦ T n S (τ n)) n
  obtain ⟨Ω, l, Y, h⟩ := exists_dimension_preserving_extension S (fun n ↦ e n (S n) (τ n)) fun n ↦ isActiveSlot n (S n) (τ n)
  refine ⟨Ω, l 0, Y, h 0 0 le_rfl, fun i j ↦ ?_, fun n ↦ (done n _ _).of_affine_compatible (h (n + 1))⟩
  have a : i ≤ i + j := le_self_add
  exact ((h _ i a).realizations_compatible (h _ j le_add_self) ((S _).compat i a j le_add_self)).1

end AuxiliaryTheory.PrimeCoordinates.Recurrence
