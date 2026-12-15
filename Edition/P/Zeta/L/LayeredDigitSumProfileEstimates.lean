/- Reading edition
Bounds distances between layered digit sums of nearby profiles, establishes profile
closure properties, and relates interpolation over a prime field to its algebraic closure.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.I.InterlacedDigitProfileInterpolation
public import P.ZeroEstimates.U.UniformProfileInterpolationTransfer
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.I.IntegerFibreInterpolationEstimate
public import P.ZeroEstimates.L.LogDistanceFromUniformIntervalError
public import P.ZeroEstimates.S.ShearInvarianceAndModelGramEstimates
public import P.ZeroEstimates.F.FrameAtPrimeNondegeneracy
public import P.ZeroEstimates.F.FibreInterpolationNormBounds
public import P.Zeta.L.LogGridStepProfiles
public import P.Zeta.T.TransferredIndicatorWeightBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.LayeredProfileEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

open Classical in
theorem fibreInterp_eq_core_map {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W) {k : ℕ} (ν : Fin k → ℤ)
    (x : OnePoint (ZMod p) → c.W'.M.F) (z : OnePoint (AlgebraicClosure (ZMod p)) → W.M.F)
    (hz : ∀ v, z (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      c.shiftIncrement (x (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))))
    (s : ZMod p) :
    supportFiberLimit p (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p)))) z
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
    c.shiftIncrement (fibreInterp p (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))) x (s : OnePoint (ZMod p))) := by
  classical
  have hr : ∀ u : ZMod p, embed2 (K := AlgebraicClosure (ZMod p)) p (u : OnePoint (ZMod p)) =
      ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) u : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := fun u => rfl
  have hri : ∀ i : ℤ, embed2 (K := AlgebraicClosure (ZMod p)) p ((i : ZMod p) : OnePoint (ZMod p)) =
      ((i : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) := by
    intro i
    rw [hr, map_intCast]
  unfold fibreInterp
  show _ = FiniteRankModel.mapFiltration c.φ (c.size2 Unit) _
  rw [← supportFiberLimit_map (p := p) (φ := c.φ) (hφ := c.size2 Unit), hr s]
  have hN : (Finset.univ.image fun v => (((ν v : ℤ) : ZMod p) : OnePoint (ZMod p))).map
      (embed2 (K := AlgebraicClosure (ZMod p)) p) =
      Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosure (ZMod p)) :
        OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply supportFiberLimit_congr
  intro u hu
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
  rw [hz i]
  have hinv : Function.invFun (embed2 (K := AlgebraicClosure (ZMod p)) p)
      (((ν i : ℤ) : AlgebraicClosure (ZMod p)) : OnePoint (AlgebraicClosure (ZMod p))) =
      (((ν i : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hri (ν i)]
    exact Function.leftInverse_invFun (embed2 (K := AlgebraicClosure (ZMod p)) p).injective _
  rw [hinv]
  rfl


theorem dist_layeredDigitSum_le {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
    {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
    {m : ℕ} {δ A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hδ : 0 ≤ δ)
    (hCoeffBound15 : ∀ i μ, |(a i μ : ℝ) - b i μ| ≤ δ) (hsupp : ∀ i μ, a i μ ≠ b i μ → i < m ∧ μ ∈ Set.Icc A B) :
    dist (layeredDigitSum S n a E) (layeredDigitSum S n b E) ≤ δ * Real.sqrt (m * Real.log (B / A)) := by
  set L := Real.log (B / A) with hL
  have hLNonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hA).mpr hAB)
  have hsq := Cone.dist_sq_layered_digit_sum S ha hb hE
  have hLogDistSqBound : ∀ i ∈ Finset.range n, AuxiliaryTheory.CoordinateModels.logDistSq p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (b i)) ≤
      if i < m then δ ^ 2 * L else 0 := by
    intro i _
    split_ifs with hIndexEq10
    · exact ZeroEstimates.ShavedTentBounds.logDistance_le_sq_mul_log hA hAB hδ (hCoeffBound15 i) (fun μ hMuMem => (hsupp i μ hMuMem).2)
    · have hab : a i = b i := by
        funext μ
        by_contra hMuMem
        exact hIndexEq10 (hsupp i μ hMuMem).1
      rw [hab]
      unfold AuxiliaryTheory.CoordinateModels.logDistSq
      simp
  have hbound : Cone.logDistanceSq p n a b ≤ m * (δ ^ 2 * L) := by
    unfold Cone.logDistanceSq
    refine (Finset.sum_le_sum hLogDistSqBound).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (sq_nonneg δ) hLNonneg)
    have hc : ((Finset.range n).filter fun i => i < m).card ≤ m := by
      calc ((Finset.range n).filter fun i => i < m).card ≤ (Finset.range m).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
            exact hi.2
        _ = m := Finset.card_range m
    exact_mod_cast hc
  have hd : dist (layeredDigitSum S n a E) (layeredDigitSum S n b E) ≤ Real.sqrt (m * (δ ^ 2 * L)) := by
    rw [← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (hsq ▸ hbound)
  have he : Real.sqrt (m * (δ ^ 2 * L)) = δ * Real.sqrt (m * L) := by
    rw [show (m : ℝ) * (δ ^ 2 * L) = δ ^ 2 * (m * L) by ring, Real.sqrt_mul (sq_nonneg δ),
      Real.sqrt_sq hδ]
  rw [he] at hd
  exact hd



theorem is_decreasing_profile_mono9 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile m a) (hmn : m ≤ n) : IsDecreasingProfile n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (le_trans hmn hj)⟩

theorem isDecreasingProfile_smul3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem decreasing_profiles_of_transfer {n k : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i μ, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (hd : ∀ m μ, a m μ = c m μ ∨ (2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)) :
    IsDecreasingProfile n (a - Cone.transferAmount k a c) ∧ IsDecreasingProfile n (c + Cone.transferAmount k a c) ∧
      ∀ i μ, (c + Cone.transferAmount k a c) i μ ≤ (a - Cone.transferAmount k a c) i μ ∧
        (a - Cone.transferAmount k a c) (i + 1) μ ≤ (c + Cone.transferAmount k a c) i μ := by
  have h2 : ∀ i μ, c i μ + Cone.transferAmount k a c i μ + Cone.transferAmount k a c i μ ≤ a i μ := by
    intro i μ
    unfold Cone.transferAmount
    split_ifs with he
    · simp [he]
    · rcases hd i μ with h | ⟨h1, -⟩
      · exact absurd h he
      · rw [← NNReal.coe_le_coe]
        push_cast
        rcases le_or_gt μ 0 with hμ | hμ
        · rw [Real.toNNReal_of_nonpos hμ]; simp; exact_mod_cast (hac i μ).1
        · rw [Real.coe_toNNReal _ hμ.le]
          have : μ / k + μ / k = 2 * μ / k := by ring
          linarith
  have hConeGap : ∀ i μ, c i μ + Cone.transferAmount k a c i μ ≤ a i μ - Cone.transferAmount k a c i μ := by
    intro i μ
    exact le_tsub_of_add_le_right (h2 i μ)
  have hmeas : ∀ m, Measurable (Cone.transferAmount k a c m) := by
    intro m
    unfold Cone.transferAmount
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  obtain ⟨bound, hPointwiseBound⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (hmeas m), ⟨bound, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (hmeas m), ⟨bound, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun i μ => ⟨hConeGap i μ, ?_⟩⟩
  · exact (tsub_le_self).trans (hPointwiseBound m μ)
  · show a (m + 1) μ - _ ≤ a m μ - _
    exact (tsub_le_self.trans (hac m μ).2).trans (le_add_right le_rfl |>.trans (hConeGap m μ))
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    show a m μ - _ = 0
    rw [h0]; simp
  · exact (hConeGap m μ).trans (tsub_le_self.trans (hPointwiseBound m μ))
  · show c (m + 1) μ + _ ≤ c m μ + _
    exact ((hConeGap (m + 1) μ).trans (tsub_le_self.trans (hac m μ).2)).trans le_self_add
  · funext μ
    have h0 : a m μ = 0 := by rw [ha.2.2.2 m hm]; rfl
    have h1 : c m μ = 0 := by rw [hc.2.2.2 m hm]; rfl
    show c m μ + Cone.transferAmount k a c m μ = 0
    simp [Cone.transferAmount, h0, h1]
  · show a (i + 1) μ - _ ≤ c i μ + _
    exact (tsub_le_self.trans (hac i μ).2).trans le_self_add

theorem forMostGoodPrimes_of_seven_le (ω : PrimeWeights2) (ε : ℝ) (hε : 0 ≤ ε) (Q : Nat.Primes → Prop)
    (hQ : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Q P) : ω.ForMostGoodPrimes ε Q := by
  classical
  unfold PrimeWeights2.ForMostGoodPrimes
  rw [Finset.filter_false_of_mem fun P hP => not_not.2 (hQ P (ω.primeGe P hP))]
  simpa using hε

theorem fixedByStabilizer_zero {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} (Z : SampleDomain → Γ) :
    PrimeCoordinates.Invariant2 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.zero_smul2]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.zero_smul2]

end ZetaTheory.LayeredProfileEstimates
