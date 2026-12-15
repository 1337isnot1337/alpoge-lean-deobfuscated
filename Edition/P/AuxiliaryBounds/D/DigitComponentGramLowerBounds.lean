/- Reading edition
Establishes independence and stabilizer invariance for digit components and combines Gram
estimates for prime digits and quotient digits to lower bound the reduced Gram pairing
with mixed rows.
-/

module
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.D.DigitQuotientCoordinate
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.I.IndependentCenteredBoxSums
public import P.AuxiliaryBounds.M.MixedRowSumsAndSquaredDistance
public import P.ZeroEstimates.O.OrthogonalBoxSumsUnderReduction
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.AuxiliaryBounds.C.CoordinatePartitionSumEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.CoordinatePartitionSums
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates

theorem logScaleIndex (w : Setup2) (P : Nat.Primes) (a b : w.A.M.F) :
    pairing2 a b ≤ pairing2 (w.A.restrictValue P a) (w.A.restrictValue P b) := by
  have h1 := dist_sq_eq_norm_sq_sub_inner a b
  have h2 := dist_sq_eq_norm_sq_sub_inner (w.A.restrictValue P a) (w.A.restrictValue P b)
  rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at h2
  have h3 := w.reduceFiltration_dist_le P a b
  have h4 := dist_nonneg (x := w.A.restrictValue P a) (y := w.A.restrictValue P b)
  nlinarith

theorem reduce_partitionElement2 (w : Setup2) (P : Nat.Primes) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) :
    w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z) = partitionValue (w.A.res P) Z :=
  w.A.reduce_filtration_of_adapted P (partitionPath_isAdapted h)

theorem fixedByStabilizer_boxAdd {Y : Type} [MulAction (↥RenamingGroup) Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
    [IsIsometricSMul (↥RenamingGroup) Y] [SMulCommClass (↥RenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {x y : Y}
    (hx : PrimeCoordinates.Invariant2 Z x) (hy : PrimeCoordinates.Invariant2 Z y) : PrimeCoordinates.Invariant2 Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_box2, hx g hg, hy g hg]

theorem fixedByStabilizer_smul {Y : Type} [MulAction (↥RenamingGroup) Y] [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y]
    [IsIsometricSMul (↥RenamingGroup) Y] [SMulCommClass (↥RenamingGroup) ℝ≥0 Y] {Γ : Type} {Z : SampleDomain → Γ} {x : Y}
    (hx : PrimeCoordinates.Invariant2 Z x) (c : ℝ≥0) : PrimeCoordinates.Invariant2 Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem rename_inv_rename {Γ : Type} (g : ↥RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := by
  funext ω
  simp [rename2, Equiv.Perm.inv_def]

theorem indep_of_pairwise_family {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, SampleDomain → Γ j} (h : mutuallyIndep Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_injective_variable_code
  have h1 := (indep_of_disjoint_supports (hI a) (hI b) (hd hab)).rename2 g⁻¹
  rwa [rename_inv_rename, rename_inv_rename] at h1

theorem nondegenerate_component_indep {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P}
    (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (α : σ) :
    Uniform2 (X α) ∧ Uniform2 (coordinateColumn colors α) ∧ Indep (X α) (coordinateColumn colors α) := by
  obtain ⟨hX, hW, hi⟩ := nondegenerate_pair_iff.mp hPairNondegenerate4
  have hNondegTransposed : Uniform2 fun ω β => coordinateColumn colors β ω :=
    Locality.nondegenerate_comp_equiv hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(nondegenerate_family_iff.mp hX).1 α, (nondegenerate_family_iff.mp hNondegTransposed).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [coordinateColumn, h]

theorem shifted_digit_nondegenerate_indep {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P}
    (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (α : σ) :
    Uniform2 (fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) ∧
      Indep (X α) (fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) := by
  obtain ⟨_, hNoiseNondegenerate, hi⟩ := nondegenerate_component_indep hPairNondegenerate4 α
  have h := Indep.shearMatrix hNoiseNondegenerate hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem fixed_digitComponent (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, SampleDomain → ZMod (q α)}
    {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (β : σ) :
    PrimeCoordinates.Invariant2 (pair2 (X β) (coordinateColumn colors β)) (coordinatePartitionTerm w Ω v S X colors β) := by
  obtain ⟨hBetaFirst, hBetaSecond, _⟩ := nondegenerate_component_indep hPairNondegenerate4 β
  have hB1 : determinedBy (X β) (pair2 (X β) (coordinateColumn colors β)) := fun ω ω' h => congrArg Prod.fst h
  have hSecondDeterminedByPair : determinedBy (coordinateColumn colors β) (pair2 (X β) (coordinateColumn colors β)) := fun ω ω' h => congrArg Prod.snd h
  have hVBetaDeterminedByPair : determinedBy (digitQuotient (Ω β) (v β) (X β)) (pair2 (X β) (coordinateColumn colors β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [digitQuotient, h1]
  refine fixedByStabilizer_boxAdd (fixedByStabilizer_boxAdd (((hS β).perm_apply_eq_of_fixes_torsion hBetaFirst).mono hB1) (fixedByStabilizer_smul ((partitionElement_fixedByStabilizer ?_).mono hVBetaDeterminedByPair) _))
    ((partitionElement_fixedByStabilizer hBetaSecond.1).mono hSecondDeterminedByPair)
  exact hBetaFirst.1.of_determined fun ω ω' h => by simp only [digitQuotient, h]

omit [∀ α, NeZero (v α)] in
theorem gram_partition_le_total (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P}
    (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (α : σ) {Γ : Type} {Z : SampleDomain → Γ}
    (hDataZ : determinedBy Z (pair2 (X α) (coordinateColumn colors α))) :
    pairing2 (partitionValue w.A.toEquivariantModel Z) (coordinatePartitionTerm w Ω v S X colors α) ≤
      pairing2 (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)) (partitionValue w.A.toEquivariantModel Z) := by
  rw [inner_comm (coneSum Finset.univ _)]
  refine le_trans (le_of_eq ?_) (sum_inner_le_inner_finset_box_sum _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (pair2 (X β) (coordinateColumn colors β)) Z :=
      (indep_of_pairwise_family (mutuallyIndep_coordinate_noise_pairs hPairNondegenerate4) hβ).mono (fun _ _ h => h) hDataZ
    rw [inner_comm]
    exact (gram_partition_pair_of_indep hind (fixed_digitComponent w S hS hPairNondegenerate4 β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem log_prime_le_gram_digit (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, SampleDomain → ZMod (q α)}
    {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      pairing2 (partitionValue w.A.toEquivariantModel fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) (coordinatePartitionTerm w Ω v S X colors α) := by
  obtain ⟨hXNondegenerate, hNoiseNondegenerate, hIndep40⟩ := nondegenerate_component_indep hPairNondegenerate4 α
  obtain ⟨_, hTi⟩ := shifted_digit_nondegenerate_indep hPairNondegenerate4 α
  have hDeterminedByX2 : determinedBy (digitQuotient (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [digitQuotient, h]
  have hReductionDeterminedByX : determinedBy (project2 P (lift2 (X α))) (X α) := fun ω ω' h => by simp only [project2, lift2, h]
  have h1 : pairing2 (partitionValue w.A.toEquivariantModel fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) (S α (X α)) = 0 := by
    rw [inner_comm]
    exact (gram_partition_pair_of_indep hTi ((hS α).perm_apply_eq_of_fixes_torsion hXNondegenerate)).2
  have h2 : pairing2 (partitionValue w.A.toEquivariantModel fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k)
      ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) = 0 := by
    rw [inner_smul_right2, (partitionElement_pair_of_indep (hTi.symm.mono (fun _ _ h => h) hDeterminedByX2)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ pairing2 (partitionValue w.A.toEquivariantModel fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k)
      (partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) := by
    rw [inner_comm]
    exact translated_partition_gram_lower _ hNoiseNondegenerate (hXNondegenerate.1.of_determined hReductionDeterminedByX) (hIndep40.symm.mono (fun _ _ h => h) hReductionDeterminedByX)
  have h4 := inner_box_left_of_compatible (partitionValue w.A.toEquivariantModel fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) (S α (X α))
    ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
  have h5 := inner_box_left_of_compatible (partitionValue w.A.toEquivariantModel fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) (partitionValue w.A.toEquivariantModel (coordinateColumn colors α))
  unfold coordinatePartitionTerm
  linarith

theorem quotient_gram_lower_bound (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P] {colors : SampleDomain → Fin n → σ → ZMod P}
    (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      pairing2 (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) (coordinatePartitionTerm w Ω v S X colors α) := by
  obtain ⟨hXNondegenerate, hNoiseNondegenerate, hIndep40⟩ := nondegenerate_component_indep hPairNondegenerate4 α
  have hDeterminedByX2 : determinedBy (digitQuotient (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [digitQuotient, h]
  have hUniform8 := quotient_digit_nondegenerate (hq α) hXNondegenerate
  have hH : H (digitQuotient (Ω α) (v α) (X α)) = Real.log (v α) := by rw [hUniform8.H, ZMod.card]
  have h1 := inner_comm (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) (S α (X α))
  have h2 : pairing2 (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [inner_smul_right2, inner_self, normFromZero_partitionElement_sq hUniform8.1, hH]
    simp
  have h3 : pairing2 (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) (partitionValue w.A.toEquivariantModel (coordinateColumn colors α)) = 0 :=
    (partitionElement_pair_of_indep (hIndep40.mono hDeterminedByX2 (fun _ _ h => h))).2
  have h4 := inner_box_left_of_compatible (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
  have h5 := inner_box_left_of_compatible (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α))) (partitionValue w.A.toEquivariantModel (coordinateColumn colors α))
  unfold coordinatePartitionTerm
  linarith

omit [∀ α, NeZero (q α)] in
theorem mixRows_eq_finsetBoxSum {K : Type} [Field K] (W : EquivariantModel K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, SampleDomain → ZMod (q α)} {P n : ℕ} [NeZero P]
    {colors : SampleDomain → Fin n → σ → ZMod P} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors)) (weights8 : σ → ℝ≥0) :
    mixRows W (shiftedResiduesAndDigits P n Ω v X colors) (Sum.elim (fun p => 1 - weights8 p.2) fun α => (n : ℝ≥0) * (1 - weights8 α)) =
      coneSum Finset.univ fun α => (1 - weights8 α) • partitionValue W (fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - weights8 α)) • partitionValue W (digitQuotient (Ω α) (v α) (X α)) := by
  obtain ⟨hDataZ, -, -⟩ := shifted_digits_indep_nondegenerate hq hPairNondegenerate4
  have hL := hDataZ.1
  have key : ∀ α, mixRows W (shiftedResiduesAndDigits P n Ω v X colors) ((1 - weights8 α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - weights8 α))) =
      (1 - weights8 α) • partitionValue W (fun ω k => project2 P (lift2 (X α)) ω + coordinateColumn colors α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - weights8 α)) • partitionValue W (digitQuotient (Ω α) (v α) (X α)) := by
    intro α
    rw [mix_rows_add W hK hDataZ hL, mix_rows_smul, mix_rows_single,
      ← partition_subfamily_eq_mixRows W hK hDataZ hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [finsetBoxSum_mixRows_eq W hK hDataZ hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem reduced_gram_mix_lower_bound (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (SampleDomain → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, Uniform2 X → (S α X).mean2 = 0) {X : ∀ α, SampleDomain → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {colors : SampleDomain → Fin n → σ → ZMod (P : ℕ)} (hPairNondegenerate4 : Uniform2 (pair2 (fun ω α => X α ω) colors))
    (weights8 : σ → ℝ≥0) (hsi : ∀ α, weights8 α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : SampleDomain → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ pairing2 (S α (X α)) (partitionValue w.A.toEquivariantModel Z)) :
    ∑ α, (1 - (weights8 α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      pairing2 (w.A.restrictValue P (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)))
        (mixRows (w.A.res P) (shiftedResiduesAndDigits (P : ℕ) n Ω v X colors)
          (Sum.elim (fun p => 1 - weights8 p.2) fun α => (n : ℝ≥0) * (1 - weights8 α))) := by
  classical
  have hK : ∃ a : algClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [mixRows_eq_finsetBoxSum (w.A.res P) hK hq hPairNondegenerate4 weights8]
  refine le_trans ?_ (sum_inner_le_inner_finset_box_sum _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨hXNondegenerate, _, _⟩ := nondegenerate_component_indep hPairNondegenerate4 α
  have hXAlphaSpec := (shifted_digit_nondegenerate_indep hPairNondegenerate4 α).1.1
  have hUniform8 := quotient_digit_nondegenerate (hq α) hXNondegenerate
  have hSumDeterminedByPair : determinedBy (fun ω k => project2 (P : ℕ) (lift2 (X α)) ω + coordinateColumn colors α ω k) (pair2 (X α) (coordinateColumn colors α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : coordinateColumn colors α ω = coordinateColumn colors α ω' := congrArg Prod.snd h
      simp only [project2, lift2, h1, h2]
  have hVAlphaDeterminedByPair : determinedBy (digitQuotient (Ω α) (v α) (X α)) (pair2 (X α) (coordinateColumn colors α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [digitQuotient, h1]
  have hEntropyVLeT : H (digitQuotient (Ω α) (v α) (X α)) ≤ T := by
    rw [hUniform8.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have hOneLeOmega : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ hOneLeOmega
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have hUnivEstimate := logScaleIndex w P (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors))
    (partitionValue w.A.toEquivariantModel fun ω k => project2 (P : ℕ) (lift2 (X α)) ω + coordinateColumn colors α ω k)
  have hUnivEstimate2 := logScaleIndex w P (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors))
    (partitionValue w.A.toEquivariantModel (digitQuotient (Ω α) (v α) (X α)))
  rw [reduce_partitionElement2 w P hXAlphaSpec] at hUnivEstimate
  rw [reduce_partitionElement2 w P hUniform8.1] at hUnivEstimate2
  have hb1 := gram_partition_le_total w (Ω := Ω) (v := v) S hS hPairNondegenerate4 α hSumDeterminedByPair
  have hb2 := gram_partition_le_total w (Ω := Ω) (v := v) S hS hPairNondegenerate4 α hVAlphaDeterminedByPair
  have hc1 := log_prime_le_gram_digit w (Ω := Ω) (v := v) S hS hPairNondegenerate4 α
  have hAlphaEstimate := quotient_gram_lower_bound w hq S hPairNondegenerate4 α (n := n) (colors := colors) (hpos α _ _ hUniform8.1 hEntropyVLeT)
  have hb := inner_box_left_of_compatible (w.A.restrictValue P (coneSum Finset.univ (coordinatePartitionTerm w Ω v S X colors)))
    ((1 - weights8 α) • partitionValue (w.A.res P) fun ω k => project2 (P : ℕ) (lift2 (X α)) ω + coordinateColumn colors α ω k)
    (((n : ℝ≥0) * (1 - weights8 α)) • partitionValue (w.A.res P) (digitQuotient (Ω α) (v α) (X α)))
  rw [inner_smul_right2, inner_smul_right2] at hb
  refine le_trans ?_ hb
  have hs : ((1 - weights8 α : ℝ≥0) : ℝ) = 1 - (weights8 α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have hCastMulOneSub : (((n : ℝ≥0) * (1 - weights8 α) : ℝ≥0) : ℝ) = n * (1 - (weights8 α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, hCastMulOneSub]
  have h0 : 0 ≤ 1 - (weights8 α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have hnCastNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 hUnivEstimate)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans hAlphaEstimate (le_trans hb2 hUnivEstimate2)) (mul_nonneg hnCastNonneg h0)
  have hProductNonneg := mul_nonneg (mul_nonneg h0 hnCastNonneg) hκ₁
  nlinarith

end ZeroEstimates.CoordinatePartitionSums
