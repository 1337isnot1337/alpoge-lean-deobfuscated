/- Reading edition
Collects spreading, flatness, barycenter-distance and inner-product estimates for gathered
profile vectors under size and scale hypotheses, including a monotonicity lemma in the
parameters of the approximation predicate.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.S.SingleGatheredTermStripBound
public import P.Zeta.G.GatheredPartitionSumFlatness
public import P.Zeta.G.GatheredSumTaggedDecomposition
public import P.Zeta.G.GatheredTermGramOrthogonality
public import P.Zeta.G.GatheredSumCompanionStability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem boundedStrip_gatherAt : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q), E.SizeParams m a q → Uniform2 X →
      NearBoundedPoint E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.evalOrZero a q X) :=
  ZetaTheory.GatheredSumEstimates.boundedStrip_gatherAt

theorem isFlatAt_boxSum_gather_partition : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → GaloisWeightFamily L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, SampleDomain → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, Uniform2 (X i)) → (∀ j, Uniform2 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.IsFlatAt ((coneSum Finset.univ fun i => s i • E.ℛ.evalOrZero (a i) (q i) (X i)) ⊞₂
        coneSum Finset.univ fun j => t j • partitionValue E.w.W (Y j)) :=
  ZetaTheory.GatheredSumEstimates.isFlatAt_boxSum_gather_partition

theorem dist_mapRefl_gatheredSum_tagged_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      E.jointlyNondegenerate X →
      dist (E.S.reduce2 (E.combinedOutput a q X)) (coneSum Finset.univ fun i => E.restrictedGather (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  ZetaTheory.GatheredSumEstimates.dist_mapRefl_gatheredSum_tagged_le

theorem gatheredSum_b_lower_bound : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      E.jointlyNondegenerate X → ∀ n : E.S.X, E.S.volume3 n = 0 → dist n ImportedChain.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.evalOrZero (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.combinedOutput a q X) n :=
  ZetaTheory.GatheredSumEstimates.gatheredSum_b_lower_bound

theorem gram_box_gather_le_gram_add_inv_pow : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q) {Γ : Type} [Fintype Γ] (T' : SampleDomain → Γ)
      (z v : E.w.W.M.F), E.SizeParams m a q → Uniform2 (fun ω => (X ω, T' ω)) → Invariant2 T' z → Invariant2 T' v → E.IsFlatAt z →
      E.IsFlatAt v → pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a q X ⊞₂ z)) (E.S.reduce2 v) ≤ pairing2 (E.S.reduce2 z) (E.S.reduce2 v) + (E.Z ^ k)⁻¹ :=
  ZetaTheory.GatheredSumEstimates.gram_box_gather_le_gram_add_inv_pow

theorem gram_mapRefl_gatherAt_add_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q) {Γ : Type} [Fintype Γ] (T' : SampleDomain → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.SizeParams m a q → Uniform2 (fun ω => (X ω, T' ω)) → Invariant2 T' z → Invariant2 T' v →
      z.mean2 = 0 → norm2 z ≤ E.Z ^ κ → NearBoundedPoint E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a q X ⊞₂ z)) v ≤ pairing2 (E.S.reduce2 z) v + norm2 v * (E.Z ^ k)⁻¹ :=
  ZetaTheory.GatheredSumEstimates.gram_mapRefl_gatherAt_add_le

theorem dist_mapRefl_gatheredSum_of_agree : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → GaloisWeightFamily L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i))
      (X' : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m (a i) (q' i)) → (∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.AdmissibleModulus m r (q i)) → (∀ i, E.AdmissibleModulus m r (q' i)) → E.jointlyNondegenerate X → E.jointlyNondegenerate X' →
      (∀ i, prob (fun o => E.upper_companion r (X i) o ≠ E.upper_companion r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  ZetaTheory.GatheredSumEstimates.dist_mapRefl_gatheredSum_of_agree

theorem liftStable.mono {E : ZeroDensityData2 L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : GaloisWeightFamily L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.liftStable m r δ a) : E.liftStable m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have hSNonempty : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.weightSum3
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := hSNonempty
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.primeGe P hP
    linarith [(E.sc.bounded2 P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hParamMono : ∀ q, E.AdmissibleModulus m' r' q → E.AdmissibleModulus m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain),
      E.upper_companion r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.upper_companion r' X o j) := by
    intro q X o
    funext j
    simp [ZeroDensityData2.upper_companion, coordReduce]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (hParamMono q hq) (hParamMono q' hq') hX hX' (le_trans ?_ hpr)
  unfold prob
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end ZetaTheory.ZeroDensityData2

end
