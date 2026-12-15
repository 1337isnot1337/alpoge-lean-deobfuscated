/- Reading edition
Defines uniform barycenters, proves weighted concavity of Busemann slopes and place
functionals at weighted barycenters, shows closed convex sets contain uniform barycenters,
and bounds squared barycenter distance using separating Lipschitz functionals.
-/

module

public import P.Auxiliary.W.WeightedBarycenterPropertiesPart2
public import P.Auxiliary.B.BusemannSlopesOfGeodesicRays
public import P.Auxiliary.P.PlaceLubMapAndBusemannFunctions

@[expose] public section

noncomputable section
open scoped NNReal BigOperators

namespace ZetaTheory.Local2.BarycenterBounds

open AuxiliaryTheory AuxiliaryTheory.CompleteCATZeroSpace
open Filter Topology

variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] [Nonempty X] {ι : Type*}

def mean2 (s : Finset ι) (x : ι → X) : X := weightedBarycenter s (fun _ => ((s.card : ℝ))⁻¹) x

theorem sum_mul_busemannSlope_le_barycenter {γ : ℝ≥0 → X} {c : ℝ} (hγ : isConstSpeedGeodesic γ c) (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * busemannSlope γ (x i) ≤ busemannSlope γ (weightedBarycenter s w x) := by
  have hb : ∀ t : ℝ≥0, ∑ i ∈ s, w i * rayPairingApprox γ (x i) t ≤ rayPairingApprox γ (weightedBarycenter s w x) t := by
    intro t
    have hspec := WeightedAverage.barycenter_variance_le (s := s) (w := w) (x := x) (h0 := h0) (h1 := h1) (γ t)
    have hnn : 0 ≤ ∑ i ∈ s, w i * dist (weightedBarycenter s w x) (x i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) (sq_nonneg _)
    have e : ∑ i ∈ s, w i * rayPairingApprox γ (x i) t =
        (dist (γ 0) (γ t) ^ 2 - ∑ i ∈ s, w i * dist (γ t) (x i) ^ 2) / (2 * t) := by
      simp only [rayPairingApprox]
      simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1,
        one_mul, dist_comm (x _) (γ t)]
    rw [e, rayPairingApprox, dist_comm (weightedBarycenter s w x) (γ t)]
    gcongr
    linarith
  exact le_of_tendsto_of_tendsto' (tendsto_finset_sum s fun i _ => (hγ.tendsto_rayPairingApprox (x i)).const_mul (w i))
    (hγ.tendsto_rayPairingApprox _) hb

theorem sum_mul_place_b_le_barycenter {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) (y : Filtration2 𝔏) (s : Finset ι) (w : ι → ℝ)
    [Nonempty v.T.toMeasuredLattice.X] (x : ι → v.T.toMeasuredLattice.X) (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * v.b y (x i) ≤ v.b y (weightedBarycenter s w x) :=
  sum_mul_busemannSlope_le_barycenter (v.center_properties y y).2.2.1 s w x h0 h1

theorem firstMoment_mem_of_closedConvex {K : Set X} (hK : ClosedConvexSet K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) :
    mean2 s x ∈ K :=
  WeightedAverage.barycenter_mem (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x)
    (h0 := fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (h1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hs.card_pos.ne')]) hK hx

theorem dist_sq_firstMoment_le_sub_sq {K : Set X} (hK : ClosedConvexSet K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {L ε a D : ℝ} (hL : 0 < L)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ L * dist p q)
    (hSumLe24 : ∑ k ∈ s, β k (mean2 s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, a - ε ≤ β k (x k))
    (ha : 2 * ε ≤ a) {x' : X} (hD : ∀ k ∈ s, dist x' (x k) ≤ D) :
    dist (mean2 s x) x' ^ 2 ≤ D ^ 2 - ((a - 2 * ε) / L) ^ 2 := by
  have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h0 : ∀ i ∈ s, (0 : ℝ) ≤ ((s.card : ℝ))⁻¹ := fun _ _ => inv_nonneg.mpr hn.le
  have h1 : ∑ _i ∈ s, ((s.card : ℝ))⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hm : mean2 s x ∈ K :=
    WeightedAverage.barycenter_mem (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) hK hx
  have hd : ∀ k ∈ s, a - ε - β k (mean2 s x) ≤ L * dist (mean2 s x) (x k) := by
    intro k hk
    have h2 := hlip k hk (x k) (hx k hk) (mean2 s x) hm
    have h3 := hβ k hk
    rw [dist_comm] at h2
    linarith [le_abs_self (β k (x k) - β k (mean2 s x))]
  have hsum : (s.card : ℝ) * (a - 2 * ε) ≤ L * ∑ k ∈ s, dist (mean2 s x) (x k) := by
    have h2 := Finset.sum_le_sum hd
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h2
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun k => dist (mean2 s x) (x k))
  have e1 : 0 ≤ (s.card : ℝ) * (a - 2 * ε) := mul_nonneg hn.le (by linarith)
  have e2 := pow_le_pow_left₀ e1 hsum 2
  have hCardMulSqBound : (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) ≤
      (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (mean2 s x) (x k) ^ 2) := by
    calc (s.card : ℝ) * ((s.card : ℝ) * (a - 2 * ε) ^ 2) = ((s.card : ℝ) * (a - 2 * ε)) ^ 2 := by ring
      _ ≤ (L * ∑ k ∈ s, dist (mean2 s x) (x k)) ^ 2 := e2
      _ = L ^ 2 * (∑ k ∈ s, dist (mean2 s x) (x k)) ^ 2 := by ring
      _ ≤ L ^ 2 * ((s.card : ℝ) * ∑ k ∈ s, dist (mean2 s x) (x k) ^ 2) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcs) (sq_nonneg L)
      _ = (s.card : ℝ) * (L ^ 2 * ∑ k ∈ s, dist (mean2 s x) (x k) ^ 2) := by ring
  have hCardSqBound := le_of_mul_le_mul_left hCardMulSqBound hn
  have hMeanSqDistLower : ((a - 2 * ε) / L) ^ 2 ≤ ((s.card : ℝ))⁻¹ * ∑ k ∈ s, dist (mean2 s x) (x k) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hn]
    calc (a - 2 * ε) ^ 2 * (s.card : ℝ) = (s.card : ℝ) * (a - 2 * ε) ^ 2 := mul_comm _ _
      _ ≤ L ^ 2 * ∑ k ∈ s, dist (mean2 s x) (x k) ^ 2 := hCardSqBound
      _ = (∑ k ∈ s, dist (mean2 s x) (x k) ^ 2) * L ^ 2 := mul_comm _ _
  have hspec : dist x' (mean2 s x) ^ 2 + ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist (mean2 s x) (x k) ^ 2 ≤
      ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 :=
    WeightedAverage.barycenter_variance_le (s := s) (w := fun _ => ((s.card : ℝ))⁻¹) (x := x) (h0 := h0) (h1 := h1) x'
  have hQ : ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ D ^ 2 := by
    calc ∑ k ∈ s, ((s.card : ℝ))⁻¹ * dist x' (x k) ^ 2 ≤ ∑ _k ∈ s, ((s.card : ℝ))⁻¹ * D ^ 2 :=
          Finset.sum_le_sum fun k hk => by gcongr; exact hD k hk
      _ = D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [← Finset.mul_sum] at hspec
  rw [dist_comm]
  linarith

end ZetaTheory.Local2.BarycenterBounds
