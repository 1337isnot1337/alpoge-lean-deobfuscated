/- Reading edition
Reindexes sums over scheme families by fibers and establishes admissibility, height
approximation, zero identities and cardinality bounds for the resulting profiles.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.F.FiberProfileGeometry
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Auxiliary.B.BusemannSlopesOfGeodesicRays
public import P.ZeroEstimates.R.ReductionAtPrimeProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L)

theorem family_sum_eq_fiber_sum {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → DepthProfile L} {n m F : ℕ} {Λ : ℝ}
    (h : E.IsSeparatedFamily f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.index7, ∑ l ∈ Finset.range (f a τ j), g (E.frobeniusNormalize (τ, j)) (E.shiftCount j) l =
      ∑ V ∈ E.siteImage, ∑ k ∈ Finset.range (E.chainLength3 V), ∑ l ∈ Finset.range (E.chainDepth (sumDepths f) V k), g V k l := by
  classical
  have hDoubleSumEq : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.frobeniusNormalize x) (E.shiftCount x.2) l =
        ∑ l ∈ Finset.range (sumDepths f x.1 x.2), g (E.frobeniusNormalize x) (E.shiftCount x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [sumDepths, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : sumDepths f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.index7, ∑ l ∈ Finset.range (f a τ j), g (E.frobeniusNormalize (τ, j)) (E.shiftCount j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.index7,
        ∑ l ∈ Finset.range (sumDepths f x.1 x.2), g (E.frobeniusNormalize x) (E.shiftCount x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hDoubleSumEq (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.frobeniusNormalize x, E.shiftCount x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.shiftSite p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.index7 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.fiber_coordinates_inverse x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.fiber_point_properties hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.index7 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.fiber_coordinates_inverse x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.fiber_point_properties hp.1 hp.2
    have h2 := E.fiber_coordinates_inverse (E.shiftSite V k) hlt
    rw [hT] at h2
    obtain ⟨hFirstBound, h2b⟩ := h2
    have hKMulMOneLeV : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.hFiberBound2])).1
      (Nat.lt_succ_iff.1 hp.2)
    have hIndexMulMOneLeV : E.shiftCount (E.shiftSite V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.hFiberBound2])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd hFirstBound
    simp only [shiftSite] at hsnd hIndexMulMOneLeV
    have hmul : E.shiftCount (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.shiftCount (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.hFiberBound2]) hmul
    simp only [shiftSite, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.index7 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.fiber_coordinates_inverse x hx2
    simp only [chainDepth, if_pos h2, h1]

theorem size_params_of_level_bound (g : DepthProfile L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : IsAdmissibleExtension E.w E.sc m q) : E.SizeParams m (E.weightLevelSet g) q := ⟨h1, h2, h3, SliceDecomposition.hMapLevels E hg, hq⟩

theorem height_approx_of_strong_double {m F q : ℕ} (h : E.IsAdmissibleModulus3 m (2 * F) q) : E.AdmissibleModulus m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneLeUpsilon : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hOneLeUpsilon2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeUpsilon
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hQNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ hOneLeUpsilon2 (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right hOneLeUpsilon (by norm_num))
      _ ≤ q := h2

theorem fiber_size_mono2 {g g' : DepthProfile L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.classMass g V ≤ E.classMass g' V := by
  unfold classMass
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem gather_zero_singleton_eq_zero (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector E.w.D q) :
    E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ j 0)) q X = 0 := by
  have h0 : E.weightLevelSet (singleDepth τ j 0) = 0 := by
    funext τ' k μ
    simp [weightLevelSet, singleDepth]
  rw [h0]
  exact E.ℛ.zero q X

theorem norm_from_zero_zero2 : norm2 (0 : E.w.W.M.F) = 0 := dist_self _

theorem busemann_zero_left3 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [ImportedHeightTransferSite.b, ImportedHeightTransferSite.stageFactor, IndexSet.b, MetricCone.smul_zero2]
  exact AuxiliaryTheory.CompleteCATZeroSpace.rayPairing_const _ _

theorem family_card_and_scale_bounds {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 ≤ E.Z ^ (κ + 2) ∧
      (E.siteImage.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.bandWidth ∧ E.bandWidth ≤ 1 := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hAutCardLeZ : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.card_index_eq_finrank2, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.primeBound)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hFieldParamLeZ : (E.index7 : ℝ) ≤ E.Z := by
    have hK : (E.index7 : ℝ) ≤ E.g.K := by
      rw [E.primeField]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.hFiberCondition)
      nlinarith [(Nat.cast_nonneg E.index7 : (0 : ℝ) ≤ E.index7)]
    exact hK.trans E.hKLe12
  have hη := E.g.etaPos
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hFiberCondition
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.index7 ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.siteImage.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.index7 : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold siteImage
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.index7 := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold bandWidth
    nlinarith
  · unfold bandWidth
    nlinarith [E.hFiberEstimate]

end ZetaTheory.ZeroDensityData2

end
