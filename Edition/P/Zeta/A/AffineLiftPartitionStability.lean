/- Reading edition
Bounds changes in gathered points and finite box sums after adding a common partition when
integer lifts approximately satisfy permitted affine relations.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.A.AffineResamplingOfCones

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem dist_gather_scaled_partition_affine_le {m q q' : ℕ} [NeZero q] [NeZero q'] {a : GaloisWeightFamily L} (hc : 1 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') {X : SampleDomain → ResidueVector w.D q}
    {X' : SampleDomain → ResidueVector w.D q'} {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hXZ : Uniform2 (pair2 X Z)) (hX' : Uniform2 X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (has_transfer : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (integerShift : Δ → 𝓞 L)
    (h : prob (fun o => w.galoisIntegerLift 1 X' o ≠ ε * w.galoisIntegerLift 1 X o + integerShift (Z o)) ≤ sc.τ / 8) :
    dist (R.evalOrZero a q' X' ⊞₂ s • partitionValue w.W Z) (R.evalOrZero a q X ⊞₂ s • partitionValue w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, hXZIndep⟩ := nondegenerate_pair_iff.1 hXZ
  have hDataZ : Loc Z := hXZIndep.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, hScaleCond, hExpNonneg3⟩, -, hProfile2⟩ := id ha
  have hn : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds hm1 hmn
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD2.trans w.card_index_le_scale
  have hCLogTNonneg : w.supportedSet ≤ (InfiniteDepthScaling.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans hExpNonneg3
  have hBounds2 : w.Support2 (InfiniteDepthScaling.depth sc m).ω := hScaleCond.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.hundred_le_T]
  have hx' := R.hApproximation8 (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.hApproximation8 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := PrimeBounds2.dist_good_points_le w hCLogTNonneg hBounds2
    (fun i => by rw [hn]; simpa using (hProfile2 i.2).1) hs (fun i μ => by simpa using has_transfer i.2 0 μ) hx' hx hDataZ hH
    (fun _ => ε) (fun _ => hε) (fun _ => integerShift) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.SubFamily := hBounds2 hP
      obtain ⟨hb, hPPowLeQ⟩ := PrimeBounds2.residue_error_le_seven_eighths w hc ha hq hP
      have hPowLeQPrime : (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q := by rw [hn]; exact hPPowLeQ
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, hEZeroFirst, hEZeroSpec⟩ := ZeroEstimates.Field.Quantitative2.GoodPointAssembly.exists_conjugates_near_residues2 w hSp _ hPowLeQPrime hX hDataZ hXZIndep
      exact ⟨E₀, ⟨hEZeroFirst.1, fun α σ => (hEZeroFirst.2 α σ).trans hb'⟩, hEZeroSpec⟩)
  simp only [Finset.univ_unique, finsetBoxSum_singleton, one_smul] at key
  exact key

theorem dist_shift_box_add_partition_le {m q q' : ℕ} [NeZero q] [NeZero q'] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') {X : SampleDomain → ResidueVector w.D q} {X' : SampleDomain → ResidueVector w.D q'} {Δ : Type}
    [Fintype Δ] {Z : SampleDomain → Δ} (hXZ : Uniform2 (pair2 X Z)) (hX' : Uniform2 X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (integerShift : Δ → 𝓞 L)
    (h : prob (fun o => w.galoisIntegerLift 1 X' o ≠ ε * w.galoisIntegerLift 1 X o + integerShift (Z o)) ≤ sc.τ / 8) :
    dist (R.evalOrZero a q' X' ⊞₂ partitionValue w.W Z) (R.evalOrZero a q X ⊞₂ partitionValue w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, hProfile2⟩ := id ha
  have key := dist_gather_scaled_partition_affine_le R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (hProfile2 τ).2.2 k μ) le_rfl
    ε hε integerShift h
  simpa only [one_smul] using key

theorem dist_gather_affine_le_three_mul_error {m q q' : ℕ} [NeZero q] [NeZero q'] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') {X : SampleDomain → ResidueVector w.D q} {X' : SampleDomain → ResidueVector w.D q'} {Δ : Type}
    [Fintype Δ] {Z : SampleDomain → Δ} (hXZ : Uniform2 (pair2 X Z)) (hX' : Uniform2 X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (has_transfer : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (integerShift : Δ → 𝓞 L)
    (h : prob (fun o => w.galoisIntegerLift 1 X' o ≠ ε * w.galoisIntegerLift 1 X o + integerShift (Z o)) ≤ sc.τ / 8) :
    dist (R.evalOrZero a q' X' ⊞₂ s • partitionValue w.W Z) (R.evalOrZero a q X ⊞₂ s • partitionValue w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := dist_gather_scaled_partition_affine_le R hc ha hq hq' hXZ hX' hH has_transfer hs ε hε integerShift h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.tPowInvPos.le (sq_nonneg _)
  linarith

theorem dist_gather_box_sum_affine_le {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → GaloisWeightFamily L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ShiftChainCondition w sc c B m (a i))
    (hq : ∀ i, IsAdmissibleExtension w sc m (q i)) (hq' : ∀ i, IsAdmissibleExtension w sc m (q' i)) {X : ∀ i, SampleDomain → ResidueVector w.D (q i)}
    {X' : ∀ i, SampleDomain → ResidueVector w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ}
    (hXZ : Uniform2 (pair2 (fun o i => X i o) Z)) (hX' : ∀ i, Uniform2 (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (integerShift : ν → Δ → 𝓞 L)
    (h : ∀ i, prob (fun o => w.galoisIntegerLift 1 (X' i) o ≠ ε i * w.galoisIntegerLift 1 (X i) o + integerShift i (Z o)) ≤ sc.τ / 8) :
    dist ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q' i) (X' i)) ⊞₂ partitionValue w.W Z)
      ((coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i)) ⊞₂ partitionValue w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨hX2, -, hXZIndep⟩ := nondegenerate_pair_iff.1 hXZ
  have hDataZ : Loc Z := hXZIndep.2.1
  have hX : ∀ i, Uniform2 (X i) := (nondegenerate_family_iff.1 hX2).1
  rcases isEmpty_or_nonempty ν with hEmpty | ⟨⟨i₀⟩⟩
  · have hb : (coneSum Finset.univ fun i => R.evalOrZero (a i) (q' i) (X' i)) =
        coneSum Finset.univ fun i => R.evalOrZero (a i) (q i) (X i) := finsetBoxSum_congr fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.tPowInvPos.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, hScaleCond, hExpNonneg3⟩, -, -⟩ := id (ha i₀)
  have hn : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds hm1 hmn
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD2.trans w.card_index_le_scale
  have hCLogTNonneg : w.supportedSet ≤ (InfiniteDepthScaling.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans hExpNonneg3
  have hBounds2 : w.Support2 (InfiniteDepthScaling.depth sc m).ω := hScaleCond.2.1
  have hx' := R.hApproximation8 m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.hApproximation8 m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := PrimeBounds2.dist_good_points_le w hCLogTNonneg hBounds2 (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, hProfile2⟩ := id (ha i.1)
      rw [hn]; simpa using (hProfile2 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, hProfile2⟩ := id (ha i.1)
      simpa using (hProfile2 i.2).2.2 0 μ) hx' hx hDataZ hH ε hε integerShift h
    (fun P hP => by
      have hSp : P ∈ w.SubFamily := hBounds2 hP
      have hPowLeQPrime : ∀ α, (P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (PrimeBounds2.residue_error_le_seven_eighths w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (InfiniteDepthScaling.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (PrimeBounds2.residue_error_le_seven_eighths w hc (ha α) (hq α) hP).1
      exact PrimeBounds2.exists_indep_residues_family w hSp _ hPowLeQPrime hX2 hDataZ hXZIndep hb')
  simp only [one_smul] at key
  exact key

end ZetaTheory.RealizationSystem
