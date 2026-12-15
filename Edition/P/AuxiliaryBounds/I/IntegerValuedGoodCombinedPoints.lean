/- Reading edition
An integer-valued analogue that assembles box sums of approximants into good combined
points, proves invariance under renamings, and bounds distances between good points with
nearly equal labels by 20e.
-/

module
public import P.AuxiliaryBounds.C.ConvexCombinationsOfRationalApproximants
public import P.AuxiliaryBounds.B.BoxSumReindexingLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem Setup2.finset_box_sum_of_injective_family {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, IsDecreasingProfile sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.RationalApproximantFamily sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, SampleDomain → ZMod (q i)) (hDataZ : ∀ i ∈ s, Uniform2 (Z i)) (V : σ → SampleDomain → ℤ)
    (hV : ∀ i ∈ s, V (e i) = lift2 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (hOneLeE4 : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.IsGoodCombinedPoint sc a V (coneSum s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.hundred_le_T
  have hScaleCondition := sc.threshold_le_half
  have hep := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.power_bound.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hOneLeN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hG0Pos : (0 : ℝ) < G₀ := by linarith
  have hE0Le : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, hSEq⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSEq]; positivity
  have hSLe : S ≤ 3 * N * G₀ := by rw [hSEq]; nlinarith
  have hRatioLeSixNG : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [hSEq]; positivity
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, hSEq]; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hLogNLeT : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log hNPos hN'
        _ = sc.T := Real.log_exp _
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hRatioLeSixNG
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) hNPos).ne' (div_pos hG0Pos he₀).ne',
            Real.log_mul (by norm_num) hNPos.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨L, hLDef⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← hLDef] at hLogNonneg hL
  obtain ⟨heightBound, hHeightDef⟩ : ∃ heightBound : ℝ, heightBound = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have hSLLe : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul hSLe hL hLogNonneg (by positivity)
  have hHeightBoundNonneg : 0 ≤ heightBound := by
    rw [hHeightDef]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 hLogNonneg)
    linarith
  have hOneLeNT : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have hHeightLeG : heightBound ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left hSLLe (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left hOneLeNT (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [hHeightDef]
    linarith
  have hTwoSLeG : 2 * S ≤ sc.G := by
    have h6 : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have hNLeG : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul hOneLeNT hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans hScaleCondition
  have hΛ : 8 * S * N ^ 3 * heightBound / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.card_le2
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have hEPowLe : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have hGPow15 : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have hNCubeLeGCube : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) hNLeG 3
    have hSLeG3 : S ≤ sc.G := by linarith
    have hSNCubeLe : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul hSLeG3 hNCubeLeGCube (by positivity) (by linarith)
    have hSNCubeHeightLe : S * N ^ 3 * heightBound ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul hSNCubeLe hHeightLeG hHeightBoundNonneg (by positivity)
    have hX : 0 ≤ S * N ^ 3 * heightBound := mul_nonneg (mul_nonneg hS0 (by positivity)) hHeightBoundNonneg
    have hProdLe : S * N ^ 3 * heightBound * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul hSNCubeHeightLe hEPowLe (by positivity) (by positivity)
    have hGPow5Nonneg : 0 ≤ sc.G ^ 5 := by positivity
    have hScaled := mul_le_mul_of_nonneg_right hGPow15 hGPow5Nonneg
    have e1 : 8 * S * N ^ 3 * heightBound * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * heightBound * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have hPowAdd : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at hProdLe
    rw [hPowAdd] at hScaled
    linarith
  have hLambdaBound : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← hLDef, ← hHeightDef]; exact hΛ
  obtain ⟨hChoice, hChoiceBound⟩ := w.weighted_box_sum_path_approx s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (hDataZ i hi)) (fun i hi => (J i).approx _ (hDataZ i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ hE0Le (by positivity) hSEq hLambdaBound
  simp only [one_smul] at hChoice hChoiceBound
  rw [← hLDef, ← hHeightDef] at hChoice
  refine ⟨w.firstMoment_boxSum_eq_zero s _ fun i hi => (J i).mean _ (hDataZ i hi),
    Setup2.PathApproximation.mono (w := w) hChoice hTwoSLeG hHeightLeG (by nlinarith), ?_⟩
  have hMostOnSet := PrimeWeights2.forMostGoodPrimes_finset_conj (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 (Z i)) →
      dist (w.A.restrictValue P ((J i).Y (Z i))) (w.cone2 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (hDataZ i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at hMostOnSet
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hErrorSmall : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hMostOnSet hChoiceBound) hErrorSmall ?_
  rintro P _ ⟨hn, hm⟩ E hE hESpec16
  have hNondegE := nondegenerate_apply_of_nondegenerate2 hE
  rw [← w.boxSum_cone_reindex_eq_univ P sc.n a ha E hE s e he ha0]
  calc dist (w.A.restrictValue P (coneSum s fun i => (J i).Y (Z i))) (coneSum s fun i => w.cone2 P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.restrictValue P (coneSum s fun i => (J i).Y (Z i))) (coneSum s fun i => w.A.restrictValue P ((J i).Y (Z i))) +
          dist (coneSum s fun i => w.A.restrictValue P ((J i).Y (Z i)))
            (coneSum s fun i => w.cone2 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.restrictValue P ((J i).Y (Z i))) (w.cone2 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_finset_box_sum_le_sum_dist _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨hNondegE (e i), ?_⟩
        rw [← hV i hi]
        exact hESpec16 (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem Setup2.IsGoodCombinedPoint.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ}
    {x : w.A.M.F} (h : w.IsGoodCombinedPoint sc a V x) (ha : ∀ α, IsDecreasingProfile sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : RenamingGroup) :
    w.IsGoodCombinedPoint sc a (fun α => rename2 g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.additionLawsExistIff g, ?_⟩, ?_⟩
  · rw [(smul_preserves_law_moment g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE hESpec16
    have hNondegE : ∀ α, Uniform2 (E α) := nondegenerate_apply_of_nondegenerate2 hE
    set E' : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n) := fun α => rename2 g⁻¹ (E α) with hEDef8
    have hENondeg : Uniform2 fun ω α => E' α ω := hE.rename2 g⁻¹
    have hRenameEq : ∀ α, rename2 g (E' α) = E α := fun α => Locality.rename_rename_inv g (E α)
    have hDisagreeLe : ∀ α, prob (fun ω => E' α ω ≠ project2 _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ project2 _ (V α) ω) :=
        (Loc.pair2 ((hNondegE α).1.rename2 g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← prob_rename g hloc]
      have e1 : rename2 g (fun ω => E' α ω ≠ project2 _ (V α) ω) = fun ω => rename2 g (E' α) ω ≠ project2 _ (rename2 g (V α)) ω := rfl
      rw [e1, hRenameEq α]
      exact hESpec16 α
    have h1 := hQ E' hENondeg hDisagreeLe
    have hcone : ∀ α, w.cone2 P sc.n (a α) (E α) = g • w.cone2 P sc.n (a α) (E' α) := by
      intro α
      simp only [Setup2.cone2]
      split_ifs with h7
      · rw [← (w.core P).shift_increment_renaming_smul2 g, (ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.sys P h7) (ha α)).eqv g (E' α) ((hNondegE α).rename2 g⁻¹), hRenameEq α]
      · exact (action_zero g).symm
    have hSumEq : (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) =
        g • coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E' α) := by
      rw [smul_finset_box_sum]; simp only [hcone]
    rw [reduce_smul_action P g x, hSumEq, _root_.dist_smul]
    exact h1

theorem Setup2.IsGoodCombinedPoint.dist_le2 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → SampleDomain → ℤ} {x x' : w.A.M.F} (h : w.IsGoodCombinedPoint sc a V x) (h' : w.IsGoodCombinedPoint sc a V' x')
    (hDisagreeLe2 : ∀ α, prob (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (hPrimeLift2 : ∀ P ∈ sc.ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) ∧
      ∀ α, prob (fun ω => E α ω ≠ project2 _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.eps_pos
  have he := sc.tPowInvPos
  have key : sc.ω.ForMostGoodPrimes (1 / 10 + 1 / 10) fun P => dist (w.A.restrictValue P x) (w.A.restrictValue P x') ≤ 2 * sc.e := by
    refine PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) (PrimeWeights2.ForMostGoodPrimes.conj2 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, hESpec16⟩ := hPrimeLift2 P hP
    have h1 := hx E hE fun α => (hESpec16 α).trans (by linarith)
    have h2 := hx' E hE fun α => (reduction_mismatch_triangle (E α) (V α) (V' α)).trans (by linarith [hESpec16 α, hDisagreeLe2 α])
    calc dist (w.A.restrictValue P x) (w.A.restrictValue P x')
        ≤ dist (w.A.restrictValue P x) (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) +
            dist (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) (w.A.restrictValue P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.hundred_le_T; have := sc.threshold_le_half; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_le_of_reductions_close hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := scale_ratio_lt_four_fifths sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end ZeroEstimates
