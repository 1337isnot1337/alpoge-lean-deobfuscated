/- Reading edition
Establishes metric and Gram estimates for reduction and uses quantitative independence to
bound the contribution of a filtration with disjoint support.
-/

module

public import P.Zeta.D.DisjointCopyAveragingConstruction
public import P.Zeta.R.ReductionAndSectionDefectBounds
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite.ReductionIndependence
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt} {p : Place2 L}
  (S : ImportedHeightTransferSite h c p)

theorem reduction_smul3 (t : ℝ≥0) (x : h.W.M.F) : S.reduce2 (t • x) = t • S.reduce2 x := S.res.reduce_smul t x

theorem norm_from_zero_restrict (x : h.W.M.F) : norm2 (S.reduce2 x) = norm2 x := (S.res.degree_reduce x).2

theorem dist_reduce_le (x x' : h.W.M.F) : dist (S.reduce2 x) (S.reduce2 x') ≤ dist x x' := S.res.reduceFiltration_dist_le x x'

theorem dist_sq_reduce_box_le_gram_gap (x x' : h.W.M.F) :
    dist (S.reduce2 (x ⊞₂ x')) (S.reduce2 x ⊞₂ S.reduce2 x') ^ 2 ≤ 2 * (pairing2 (S.reduce2 x) (S.reduce2 x') - pairing2 x x') := by
  have := dist_reduce_boxAdd_sq_le S.res x x'
  rwa [Filtration2.inner_truncation (FiniteRankModel.lattice_unitDim_eq.trans S.res.residueMass), Filtration2.inner_truncation (FiniteRankModel.lattice_unitDim_eq.trans h.W.mass),
    (S.res.degree_reduce x).1, (S.res.degree_reduce x').1, sub_sub_sub_cancel_right] at this

theorem normFromZero_boxAdd_le (x y : h.W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have := dist_box_eq_of_compatible x y 0 0
  rwa [box_zero] at this

theorem gram_reduce_smul_of_fixed {v : S.R.F} {g : RenamingGroup} (hWitness : g • v = v) (x : h.W.M.F) :
    pairing2 v (S.reduce2 (g • x)) = pairing2 v (S.reduce2 x) := by
  rw [reduction_smul_renaming S, ← inner_smul_smul2 g v (S.reduce2 x), hWitness]

theorem gram_reduce_box_le_of_indep {𝒢 : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : ∀ (g : finiteRenamingGroup CoordSlot) (y u : h.W.M.F), (y, u) ∈ 𝒢 → (g • y, g • u) ∈ 𝒢) {y u z : h.W.M.F}
    (hMemGraph : (y, u) ∈ 𝒢) (hPolarY2 : InFixedPolar y) {I I' : Finset CoordSlot} (hd : Disjoint I I') (hSupportedY : SupportedOn I y)
    (hIdeal2 : SupportedOn I' z) (v : S.R.F) (hSupportedV : SupportedOn I' v) (hz : z.mean2 = 0)
    (N : ℕ) (hN : 1 ≤ N) (hγ : 0 ≤ γ) (hRhoLower4 : 2 * N * (norm2 y + norm2 z) ≤ ρ)
    (hStripY : NearBoundedPoint h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) y) (hStripZ : NearBoundedPoint h.toExt (ρ / (2 * N)) (γ / (4 * N * ρ)) z) :
    pairing2 (S.reduce2 (y ⊞₂ z)) v ≤ pairing2 (S.reduce2 z) v + norm2 v * (norm2 y / √N + 4 * N * √(N * γ)) := by
  haveI := h.toExt.isDense
  obtain ⟨F⟩ := exists_disjoint_uniform_copy hd hSupportedY
  set o := γ / (4 * N * ρ) with hoDef
  have hNRealPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ norm2 y := dist_nonneg
  have hNormZNonneg : 0 ≤ norm2 z := dist_nonneg
  have hNormVNonneg : 0 ≤ norm2 v := dist_nonneg
  have hρ : 0 ≤ ρ := le_trans (by positivity) hRhoLower4
  have ho : 0 ≤ o := by positivity
  have hRhoMulOLeQuarter : ρ * o ≤ γ / 4 := by
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_mul]; linarith
    · rw [hoDef, show ρ * (γ / (4 * N * ρ)) = γ / (4 * N) by field_simp [hpos.ne'] <;> ring]
      exact div_le_div_of_nonneg_left hγ (by norm_num) (by linarith)
  have hNMulNormYLeHalf : N * norm2 y ≤ ρ / 2 := by nlinarith [mul_nonneg hNRealPos.le hNormZNonneg]
  have hzρ : N * norm2 z ≤ ρ / 2 := by nlinarith [mul_nonneg hNRealPos.le hy0]
  have hZSmall : Small2 h.toExt ρ z := ⟨hz, by nlinarith [mul_le_mul_of_nonneg_right hN1 hNormZNonneg]⟩
  have hr : ρ / (2 * N) ≤ ρ := div_le_self hρ (by linarith)
  have hBoundedStripZ : NearBoundedPoint h.toExt ρ o z := by
    obtain ⟨z₀, h1, h2⟩ := hStripZ
    exact ⟨z₀, h1.mono hr, h2⟩
  have hNormPLe : ∀ n : ℕ, norm2 (F.P n) ≤ n * norm2 y := by
    intro n
    induction n with
    | zero => simp [HasEntropyCost.partial_sum_zero, norm2]
    | succ n ih =>
      rw [HasEntropyCost.P_succ]
      calc norm2 (F.P n ⊞₂ F.c n) ≤ norm2 (F.P n) + norm2 (F.c n) := normFromZero_boxAdd_le _ _
        _ ≤ n * norm2 y + norm2 y := by rw [F.hNormContinuous]; linarith
        _ = ((n + 1 : ℕ) : ℝ) * norm2 y := by push_cast; ring
  have hShiftCoordZero : ∀ (n : ℕ) (t : ℝ≥0), (F.P n ⊞₂ t • z).mean2 = 0 := by
    intro n t
    rw [Filtration2.degree_box, Filtration2.degree_smul, (F.partial_sum_mem_centered_supported_set hPolarY2 n).1.mean2, hz]; simp
  have hShiftSmall : ∀ (n : ℕ) (t : ℝ≥0), n ≤ N → (t : ℝ) ≤ N → Small2 h.toExt ρ (F.P n ⊞₂ t • z) := by
    intro n t hn ht
    refine ⟨hShiftCoordZero n t, ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    calc norm2 (F.P n ⊞₂ t • z) ≤ norm2 (F.P n) + norm2 (t • z) := normFromZero_boxAdd_le _ _
      _ ≤ n * norm2 y + t * norm2 z := by rw [normOf_smul]; linarith [hNormPLe n]
      _ ≤ N * norm2 y + N * norm2 z := by
          nlinarith [mul_le_mul_of_nonneg_right hnN hy0, mul_le_mul_of_nonneg_right ht hNormZNonneg]
      _ ≤ ρ := by linarith
  have hUniformEstimate2 : ∀ n : ℕ, n ≤ N → ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      pairing2 (S.reduce2 (F.P n ⊞₂ t • z)) (S.reduce2 z) ≤ t * norm2 z ^ 2 + n * (γ + 3 * ρ * o) := by
    intro n
    induction n with
    | zero =>
      intro _ t _
      rw [HasEntropyCost.partial_sum_zero, zero_boxAdd, reduction_smul3, inner_smul_left2, inner_self, norm_from_zero_restrict]
      simp
    | succ n ih =>
      intro hn t ht
      rw [F.peel hPolarY2 hIdeal2 n t]
      have hap : IsSeparatedSupport h.toExt {F.c n} {F.P n ⊞₂ t • z, z} := by
        refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjoint_K_J n).symm, F.off n⟩,
          fun x hx => ?_, fun x hx => ?_⟩
        · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.supported3 n
        · rw [one_smul]
          rcases Set.mem_insert_iff.1 hx with rfl | hx
          · exact F.supportedOn_P_boxAdd_smul hPolarY2 hIdeal2 n t
          · rw [Set.mem_singleton_iff] at hx; subst hx; exact hIdeal2.mono Finset.subset_union_right
      have := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ hMemGraph) (F.P n ⊞₂ t • z) z
        (hShiftSmall n t (by omega) ht) hZSmall hap o ho hBoundedStripZ
      have := ih (by omega) t ht
      push_cast
      linarith
  set ε := 2 * γ + 9 * (ρ * o) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hGramSALe : ∀ n : ℕ, 1 ≤ n → n < N →
      pairing2 (S.reduce2 (F.s z n)) (S.reduce2 (F.a z n)) ≤ n * (norm2 z ^ 2 + ε) := by
    intro n hn1 hnN
    have hNNonzero : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    set m := ((n : ℝ≥0)⁻¹) • F.s z n with hm
    have hMSmall : Small2 h.toExt ρ m := by
      refine ⟨?_, ?_⟩
      · rw [hm, Filtration2.degree_smul]; unfold HasEntropyCost.s; rw [hShiftCoordZero]; simp
      · rw [hm, normOf_smul]
        unfold HasEntropyCost.s
        calc (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * norm2 (F.P n ⊞₂ (n : ℝ≥0) • z)
            ≤ (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (n * norm2 y + n * norm2 z) := by
              gcongr
              calc _ ≤ norm2 (F.P n) + norm2 ((n : ℝ≥0) • z) := normFromZero_boxAdd_le _ _
                _ ≤ _ := by rw [normOf_smul]; push_cast; linarith [hNormPLe n]
          _ = norm2 y + norm2 z := by
              push_cast; rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul]
          _ ≤ ρ := by nlinarith
    have hBoundedStripM : NearBoundedPoint h.toExt ρ (2 * o) m := by
      obtain ⟨m₀, h1, h2⟩ := F.boundedStrip_inv_smul_s hStripY hStripZ hn1
      refine ⟨m₀, h1.mono ?_, h2⟩
      rw [show 2 * (ρ / (2 * N)) = ρ / N by field_simp <;> ring]
      exact div_le_self hρ hN1
    have hap : IsSeparatedSupport h.toExt {F.c n} {z, m} := by
      refine ⟨1, F.J n, F.K n ∪ I', Finset.disjoint_union_right.2 ⟨(F.disjoint_K_J n).symm, F.off n⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx; rw [one_smul]; exact F.supported3 n
      · rw [one_smul]
        rcases Set.mem_insert_iff.1 hx with rfl | hx
        · exact hIdeal2.mono Finset.subset_union_right
        · rw [Set.mem_singleton_iff] at hx; subst hx
          exact (supported_on_closed_subcone _).1.smul _ _ (F.supportedOn_P_boxAdd_smul hPolarY2 hIdeal2 n n)
    have h1 := hS.strip (F.c n) (F.σ n • u) (h𝒢 _ _ _ hMemGraph) z m hZSmall hMSmall hap (2 * o) (by positivity) hBoundedStripM
    have h2 := hUniformEstimate2 n hnN.le n (by exact_mod_cast hnN.le)
    rw [hm, reduction_smul3, inner_smul_right2, inner_smul_right2, inner_comm (S.reduce2 z)] at h1
    change pairing2 (S.reduce2 (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.reduce2 z) ≤ _ at h2
    unfold HasEntropyCost.a HasEntropyCost.s
    rw [inner_comm]
    have e : (((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ := by simp
    rw [e] at h1
    unfold HasEntropyCost.s at h1
    push_cast at h2
    have h3 : (n : ℝ)⁻¹ * pairing2 (S.reduce2 (F.c n ⊞₂ z)) (S.reduce2 (F.P n ⊞₂ (n : ℝ≥0) • z)) ≤ norm2 z ^ 2 + ε := by
      have : (n : ℝ)⁻¹ * pairing2 (S.reduce2 (F.P n ⊞₂ (n : ℝ≥0) • z)) (S.reduce2 z) ≤ norm2 z ^ 2 + (γ + 3 * ρ * o) := by
        calc _ ≤ (n : ℝ)⁻¹ * (n * norm2 z ^ 2 + n * (γ + 3 * ρ * o)) := by gcongr
          _ = _ := by rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hnR.ne',    one_mul]
      rw [hε]; linarith
    calc pairing2 (S.reduce2 (F.c n ⊞₂ z)) (S.reduce2 (F.P n ⊞₂ (n : ℝ≥0) • z))
        = n * ((n : ℝ)⁻¹ * pairing2 (S.reduce2 (F.c n ⊞₂ z)) (S.reduce2 (F.P n ⊞₂ (n : ℝ≥0) • z))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul]
      _ ≤ n * (norm2 z ^ 2 + ε) := by gcongr
  set gramYAddZ := pairing2 v (S.reduce2 (y ⊞₂ z)) with hErrorNonneg19
  have hGramAConst : ∀ n : ℕ, pairing2 v (S.reduce2 (F.a z n)) = gramYAddZ := by
    intro n
    rw [F.a_eq_smul_box_add hIdeal2 n, gram_reduce_smul_of_fixed S (F.perm_apply_eq_of_fixes_torsion hSupportedV n)]
  set κ := norm2 v * √(ε / 2) with hκ
  have hKappaNonneg : 0 ≤ κ := by positivity
  have hGramSmul : ∀ (q : ℝ≥0) (x : h.W.M.F), pairing2 v (S.reduce2 (q • x)) = q * pairing2 v (S.reduce2 x) := by
    intro q x
    rw [reduction_smul3, inner_smul_right2]
  have hGramStepLower : ∀ n : ℕ, 1 ≤ n → n < N →
      pairing2 v (S.reduce2 (F.s z n)) + gramYAddZ - (n + 1) * κ ≤ pairing2 v (S.reduce2 (F.s z (n + 1))) := by
    intro n hn1 hnN
    set q : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹ with hq
    have hqv : (q : ℝ) = 1 / ((n : ℝ) + 1) := by rw [hq]; push_cast; ring
    have hQMulSuccEqOne : (q : ℝ) * (n + 1) = 1 := by rw [hqv]; field_simp
    have hQNonneg : 0 ≤ (q : ℝ) := q.2
    have hQSqMulNLeQuarter : (q : ℝ) * q * n ≤ 1 / 4 := by
      have e : (q : ℝ) * q * n = n / (((n : ℝ) + 1) ^ 2) := by rw [hqv]; field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    have hsplit : q • F.s z (n + 1) = q • F.s z n ⊞₂ q • F.a z n := by
      rw [F.s_succ hPolarY2 hIdeal2 n, smul_box]
    have hD : dist (S.reduce2 (q • F.s z n ⊞₂ q • F.a z n)) (S.reduce2 (q • F.s z n) ⊞₂ S.reduce2 (q • F.a z n)) ≤
        √(ε / 2) := by
      have h1 := dist_sq_reduce_box_le_gram_gap S (q • F.s z n) (q • F.a z n)
      rw [reduction_smul3, reduction_smul3, inner_smul_smul, inner_smul_smul, F.gram_s_a hPolarY2 hIdeal2 n] at h1
      have h2 := hGramSALe n hn1 hnN
      rw [reduction_smul3 S q (F.s z n), reduction_smul3 S q (F.a z n)]
      have h3 : dist (S.reduce2 (q • F.s z n ⊞₂ q • F.a z n)) (q • S.reduce2 (F.s z n) ⊞₂ q • S.reduce2 (F.a z n)) ^ 2 ≤
          ε / 2 := by
        calc _ ≤ 2 * (q * q * pairing2 (S.reduce2 (F.s z n)) (S.reduce2 (F.a z n)) - q * q * (n * norm2 z ^ 2)) := h1
          _ ≤ 2 * (q * q * (n * (norm2 z ^ 2 + ε)) - q * q * (n * norm2 z ^ 2)) := by gcongr
          _ = 2 * ((q : ℝ) * q * n) * ε := by ring
          _ ≤ 2 * (1 / 4) * ε := by gcongr
          _ = ε / 2 := by ring
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt h3)
    have hA : pairing2 v (S.reduce2 (q • F.s z n) ⊞₂ S.reduce2 (q • F.a z n)) - κ ≤ pairing2 v (S.reduce2 (q • F.s z (n + 1))) := by
      rw [hsplit]
      have h1 := abs_le.1 (abs_inner_sub_le_norm_mul_dist v (S.reduce2 (q • F.s z n ⊞₂ q • F.a z n))
        (S.reduce2 (q • F.s z n) ⊞₂ S.reduce2 (q • F.a z n)))
      have h2 : norm2 v * dist (S.reduce2 (q • F.s z n ⊞₂ q • F.a z n)) (S.reduce2 (q • F.s z n) ⊞₂ S.reduce2 (q • F.a z n)) ≤ κ :=
        mul_le_mul_of_nonneg_left hD hNormVNonneg
      linarith [h1.1]
    have hB := inner_box_left_of_compatible v (S.reduce2 (q • F.s z n)) (S.reduce2 (q • F.a z n))
    rw [hGramSmul, hGramSmul, hGramAConst] at hB
    rw [hGramSmul] at hA
    have H : (q : ℝ) * pairing2 v (S.reduce2 (F.s z n)) + q * gramYAddZ - κ ≤ q * pairing2 v (S.reduce2 (F.s z (n + 1))) := by linarith
    have H2 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have e1 : ((n : ℝ) + 1) * (q * pairing2 v (S.reduce2 (F.s z (n + 1)))) = pairing2 v (S.reduce2 (F.s z (n + 1))) := by
      rw [← mul_assoc, mul_comm ((n : ℝ) + 1), hQMulSuccEqOne, one_mul]
    have e2 : ((n : ℝ) + 1) * (q * pairing2 v (S.reduce2 (F.s z n)) + q * gramYAddZ - κ) =
        pairing2 v (S.reduce2 (F.s z n)) + gramYAddZ - (n + 1) * κ := by
      linear_combination (pairing2 v (S.reduce2 (F.s z n)) + gramYAddZ) * hQMulSuccEqOne
    linarith
  have hGramSLower : ∀ n : ℕ, 1 ≤ n → n ≤ N → (n : ℝ) * gramYAddZ - (n : ℝ) ^ 2 * κ ≤ pairing2 v (S.reduce2 (F.s z n)) := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => intro _; rw [F.s_one_eq_a_zero z, hGramAConst]; push_cast; linarith
    | succ n hn1 ih =>
      intro hn
      have h1 := hGramStepLower n hn1 (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ n * κ := mul_nonneg (Nat.cast_nonneg n) hKappaNonneg
      push_cast
      nlinarith
  have hGramAtNLower := hGramSLower N hN le_rfl
  have hNNeZeroNNReal : (N : ℝ≥0) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNRealNeZero : (N : ℝ) ≠ 0 := hNRealPos.ne'
  set meanSum := ((N : ℝ≥0)⁻¹) • F.s z N with hmN
  have hInvSmulCancel : ((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ hNNeZeroNNReal, one_smul]
  have hdist : dist meanSum z ≤ norm2 y / √N := le_of_eq <| by
    have e := F.dist_s_smul_sq hPolarY2 hIdeal2 N
    have e2 : dist (F.s z N) ((N : ℝ≥0) • z) = √N * norm2 y := by
      rw [← Real.sqrt_sq dist_nonneg, e, Real.sqrt_mul (by positivity), Real.sqrt_sq hy0]
    calc dist meanSum z = dist (((N : ℝ≥0)⁻¹) • F.s z N) (((N : ℝ≥0)⁻¹) • ((N : ℝ≥0) • z)) := by rw [hInvSmulCancel]
      _ = (N : ℝ)⁻¹ * (√N * norm2 y) := by rw [MetricCone.dist_smul_smul, e2]; simp
      _ = √N / N * norm2 y := by ring
      _ = norm2 y / √N := by rw [Real.sqrt_div_self']; ring
  have hMeanGramUpper : pairing2 v (S.reduce2 meanSum) ≤ pairing2 v (S.reduce2 z) + norm2 v * (norm2 y / √N) := by
    have h1 := inner_sub_le_norm_mul_dist v (S.reduce2 meanSum) (S.reduce2 z)
    have h2 : norm2 v * dist (S.reduce2 meanSum) (S.reduce2 z) ≤ norm2 v * (norm2 y / √N) :=
      mul_le_mul_of_nonneg_left ((dist_reduce_le S meanSum z).trans hdist) hNormVNonneg
    linarith
  have hMeanGramLower : gramYAddZ - N * κ ≤ pairing2 v (S.reduce2 meanSum) := by
    rw [hmN, hGramSmul]
    have e : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N : ℝ)⁻¹ := by simp
    rw [e]
    calc gramYAddZ - N * κ = (N : ℝ)⁻¹ * (N * gramYAddZ - N ^ 2 * κ) := by field_simp <;> ring
      _ ≤ (N : ℝ)⁻¹ * pairing2 v (S.reduce2 (F.s z N)) := by gcongr
  have hNMulKappaLe : N * κ ≤ norm2 v * (4 * N * √(N * γ)) := by
    have hs : √(ε / 2) ≤ 4 * √(N * γ) := by
      have h1 : ε / 2 ≤ 16 * (N * γ) := by rw [hε]; nlinarith
      calc √(ε / 2) ≤ √(16 * (N * γ)) := Real.sqrt_le_sqrt h1
        _ = 4 * √(N * γ) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hκ]
    calc (N : ℝ) * (norm2 v * √(ε / 2)) ≤ N * (norm2 v * (4 * √(N * γ))) := by gcongr
      _ = norm2 v * (4 * N * √(N * γ)) := by ring
  rw [inner_comm, inner_comm (S.reduce2 z)]
  linarith

end ZetaTheory.ImportedHeightTransferSite.ReductionIndependence
