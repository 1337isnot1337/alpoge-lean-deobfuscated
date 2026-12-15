/- Reading edition
Shows that combining vanishing-weight approximant families at independent inputs gives a
path approximation at radius S³. The error is controlled by the profile distances r and
the logarithmic prime sizes z.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.C.ConvexCombinationsOfRationalApproximants
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.N.NondegenerateReductionAndConeDistance
public import P.ZeroEstimates.E.ExplicitApproximationErrorEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Setup2
variable (w : Setup2)

theorem combinedApproximant_pathApprox {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] [Nonempty σ] {S B e' r z : ℝ} {s : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a : σ → ℕ → ℝ → ℝ≥0}
    (hHas5 : w.Has2 sc.ω S sc.n s q B e') (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    (hst : ∀ P ∈ sc.ω.S, ∀ α, IsDecreasingProfile sc.n (s P α)) (hs : ∀ P α m μ, s P α m μ ≤ 1) (hr : 0 ≤ r)
    (hd : ∀ P ∈ sc.ω.S, ∑ α, Cone.logDistanceSq2 (P : ℕ) sc.n (s P α) (a α) ≤ r ^ 2)
    (hz : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ z)
    (hτ : sc.τ ≤ tau2 S) (hS : 1 ≤ S) (hR : S ^ 3 ≤ sc.G) (hB : B ^ 2 ≤ sc.ω.Λ) (hOneLeE4 : e' ≤ 1)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T)
    (X : ∀ α, SampleDomain → ZMod (q α)) (hX : Uniform2 (fun o α => X α o)) :
    w.PathApproximation (w.combinedApproximant J X) (S ^ 3) B
      (Real.sqrt (r ^ 2 + 10 ^ 4 * (Fintype.card σ : ℝ) ^ 2 * (e' + sc.e) * z)) := by
  classical
  set N : ℕ := Fintype.card σ
  have hNPos : 0 < N := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNPos
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hELeOneDivT : sc.e ≤ 1 / sc.T := sc.power_bound
  have he1 : sc.e ≤ 1 / 100 := hELeOneDivT.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hELeOneDivT (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hG : 100 ≤ sc.G := hT.trans sc.threshold_le_half
  have hTenNLeG : 10 * (N : ℝ) ≤ sc.G := hN.trans sc.threshold_le_half
  have hτ1 : sc.τ ≤ 1 := by
    have h := sc.tLe
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he0.le (by linarith)
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := h
      _ ≤ 1 := pow_le_one₀ h0 h1
  have hXNondeg : ∀ α, Uniform2 (X α) := nondegenerate_component3 hX
  obtain ⟨y, f, hy, hfNondeg, hfm, hfy⟩ := hHas5 X hX
  have he'0 : 0 ≤ e' :=
    le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (sc.ω.nonneg P) (hfNondeg P)) hfm
  obtain ⟨combiner, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) le_rfl hNPos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hXNondeg α)) (fun α _ => (J α).approx _ (hXNondeg α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he0 (by linarith) (by positivity) rfl
    (log_scale_cost_le_lambda hG he0 he1 hN1 hTenNLeG sc.card_le2)
  simp only [one_smul] at combiner hcomm
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  have hOneLeZ : 1 ≤ z := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.primeGe P₀ hP₀
    have hOneLeLogPZero : 1 ≤ Real.log (P₀ : ℕ) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
    nlinarith [hz P₀ hP₀]
  set r₁ := min r (Real.sqrt (N * z)) with hr₁
  set η := (2 * e' + sc.e) + r₁ + N * sc.e + (20 * N * sc.e + sc.e / 4) with hη
  have hM1 := PrimeWeights2.for_most_le_of_weighted_sum_le sc.ω hfNondeg (K := 2 * e' + sc.e) (by linarith) hfm
  have hM2 := PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) _
    (fun α _ => (J α).names (X α) (hXNondeg α))
  have hErrorBound : sc.ω.ForMostGoodPrimes (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4)
      fun P => dist (w.A.restrictValue P y) (w.A.restrictValue P (w.combinedApproximant J X)) ≤ η := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hM1 hM2) hcomm) le_rfl ?_
    rintro P hP ⟨⟨hfP, hPCond⟩, hPOther⟩
    have hSevenLeP : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have hPowLe : ∀ α, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ * q α / 10 := fun α => by
      have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
      have h2 := (J α).hat
      linarith
    have hQRealPos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h := hPowLe α
      have h' : ((P : ℕ) : ℝ) ^ sc.n ≤ q α := by nlinarith [hQRealPos α, sc.eps_pos]
      exact_mod_cast h'
    obtain ⟨E, hENondeg, hEApprox⟩ := exists_reduction_close hX (m := (P : ℕ) ^ sc.n) hm
    have hMismatchLe : ∀ α, prob (fun o => E α o ≠ project2 _ (lift2 (X α)) o) ≤ sc.τ := fun α => by
      refine (hEApprox α).trans ?_
      rw [div_le_iff₀ (hQRealPos α)]
      push_cast
      nlinarith [hPowLe α, sc.eps_pos, hQRealPos α]
    have hCoupling : Bounds5 (tau2 S) E (fun α => lift2 (X α)) := ⟨hENondeg, fun α => (hMismatchLe α).trans hτ⟩
    have hIs : ∀ α, IsApproximateReduction sc.τ (E α) (lift2 (X α)) := fun α => ⟨nondegenerate_component3 hENondeg α, hMismatchLe α⟩
    have h1 : dist (w.A.restrictValue P y) (w.coneSum2 P sc.n (s P) E) ≤ f P := hfy P hP E hCoupling
    have h2 : dist (w.coneSum2 P sc.n (s P) E) (w.coneSum2 P sc.n a E) ≤ r₁ := by
      have hsq := w.dist_sq_conePoint_eq_sum hSevenLeP (hst P hP) (fun α => (J α).toBoundedStep) hENondeg
      have hdist : dist (w.coneSum2 P sc.n (s P) E) (w.coneSum2 P sc.n a E) =
          Real.sqrt (∑ α, Cone.logDistanceSq2 (P : ℕ) sc.n (s P α) (a α)) := by
        rw [← hsq, Real.sqrt_sq dist_nonneg]
      rw [hdist]
      refine le_min ?_ ?_
      · calc Real.sqrt (∑ α, Cone.logDistanceSq2 (P : ℕ) sc.n (s P α) (a α)) ≤ Real.sqrt (r ^ 2) :=
              Real.sqrt_le_sqrt (hd P hP)
          _ = r := Real.sqrt_sq hr
      · refine Real.sqrt_le_sqrt ?_
        calc ∑ α, Cone.logDistanceSq2 (P : ℕ) sc.n (s P α) (a α) ≤ ∑ _α : σ, (sc.n * Real.log (P : ℕ) : ℝ) :=
              Finset.sum_le_sum fun α _ => Cone.subspaceDistSq_le_n_log _ _ (hs P α) (J α).le_one
          _ = N * (sc.n * Real.log (P : ℕ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * z := mul_le_mul_of_nonneg_left (hz P hP) (by positivity)
    have h3 : dist (w.coneSum2 P sc.n a E) (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α))) ≤ N * sc.e := by
      calc dist (w.coneSum2 P sc.n a E) (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α)))
          ≤ ∑ α ∈ Finset.univ, dist (w.cone2 P sc.n (a α) (E α)) (w.A.restrictValue P ((J α).Y (X α))) :=
            dist_finset_box_sum_le_sum_dist _ _ _
        _ ≤ ∑ _α ∈ (Finset.univ : Finset σ), sc.e := Finset.sum_le_sum fun α _ => by
            rw [dist_comm]; exact hPCond α (Finset.mem_univ α) (E α) (hIs α)
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : dist (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α))) (w.A.restrictValue P (w.combinedApproximant J X)) ≤
        20 * N * sc.e + sc.e / 4 := by
      rw [dist_comm]; exact hPOther
    calc dist (w.A.restrictValue P y) (w.A.restrictValue P (w.combinedApproximant J X))
        ≤ dist (w.A.restrictValue P y) (w.coneSum2 P sc.n (s P) E) + dist (w.coneSum2 P sc.n (s P) E) (w.coneSum2 P sc.n a E) +
            dist (w.coneSum2 P sc.n a E) (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α))) +
            dist (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α))) (w.A.restrictValue P (w.combinedApproximant J X)) := by
          linarith [dist_triangle4 (w.A.restrictValue P y) (w.coneSum2 P sc.n (s P) E) (w.coneSum2 P sc.n a E)
            (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α))),
            dist_triangle (w.A.restrictValue P y) (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α)))
              (w.A.restrictValue P (w.combinedApproximant J X))]
      _ ≤ η := by rw [hη]; linarith
  have hSumConst : ∑ _α : σ, sc.e = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hRatioLeHalf : e' / (2 * e' + sc.e) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hMain := normalized_error_le_one_tenth hG he0 he1 hN1 hTenNLeG sc.card_le2 hB
  have hε : (e' / (2 * e' + sc.e) + ∑ _α : σ, sc.e + sc.e / 4) +
      (B + (N * sc.G + 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e)) +
        2000 * (2 * (N * (sc.G + 2)) + 1) * (2 * (2 * (N * (sc.G + 2)) + 1) / (sc.e / 64))) /
        (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) * sc.ω.Λ) < 1 := by
    rw [hSumConst]; linarith
  have hx : w.PathApproximation y (S ^ 3) B 0 := ⟨y, hy, by simp⟩
  have hCubeBound : S ^ 3 + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by nlinarith
  have hAuxBound : 2 * (N * (sc.G + 2)) + 2 * (sc.e / 64) ≤ 2 * (N * (sc.G + 2)) + 1 := by linarith
  have hK : 0 < sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)) := by positivity
  have key := w.dist_le_of_reductions_close hx combiner (by positivity) hCubeBound hAuxBound hK sc.ω hErrorBound hε
  have hSqrtEq : Real.sqrt (8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1)))) =
      sc.e / 8 := by
    have hpos : (0 : ℝ) < 2 * (N * (sc.G + 2)) + 1 := by positivity
    rw [show 8 * (2 * (N * (sc.G + 2)) + 1) * (sc.e ^ 2 / (512 * (2 * (N * (sc.G + 2)) + 1))) = (sc.e / 8) ^ 2 by
      field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hSqrtEq] at key
  have hROneNonneg : 0 ≤ r₁ := le_min hr (Real.sqrt_nonneg _)
  refine ⟨y, hy, ?_⟩
  calc dist y (w.combinedApproximant J X) ≤ r₁ + (2 * e' + 63 * N * sc.e) := by
        have hk : dist y (w.combinedApproximant J X) ≤ η + 2 * (0 + 20 * N * sc.e + 4 * (sc.e / 64)) + sc.e / 8 := key
        rw [hη] at hk
        have hELeNE : sc.e ≤ N * sc.e := by nlinarith
        linarith
    _ ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * (N : ℝ) ^ 2 * (e' + sc.e) * z) :=
        add_errors_le_sqrt_sq_add hROneNonneg (min_le_left _ _) (min_le_right _ _) hN1 hOneLeZ he0 he1 hNe he'0 hOneLeE4

end Setup2

end ZeroEstimates
