/- Reading edition
Expansion identities and estimates for pairwise combination in complete nonpositively
curved cones, culminating in a squared distance bound for sums of approximately combined
families.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.F.FlatBoxSumMetricIdentities

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.BoxExpansion
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

theorem gram_add_box_eq_norm_sq {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (a b : X) :
    pairing2 a (a ⊞₂ b) + pairing2 b (a ⊞₂ b) = norm2 (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = norm2 b := MetricCone.dist_self_box a b
  have h2 : dist b (a ⊞₂ b) = norm2 a := by
    rw [MetricCone.box_comm a b]
    exact MetricCone.dist_self_box b a
  unfold MetricCone.pairing2
  rw [h1, h2]
  ring

theorem box_expansion_le_of_approx {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (a b c : X) (K ε : ℝ)
    (ha : norm2 a ≤ K) (hb : norm2 b ≤ K) (hc : norm2 c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    pairing2 a a + pairing2 b b + 2 * pairing2 a b + pairing2 c c - 2 * pairing2 c a - 2 * pairing2 c b ≤ 8 * K * ε := by
  have hPairAux := gram_add_box_eq_norm_sq a b
  have hsq := MetricCone.normOf_box_sq a b
  have e1 := abs_le.mp (MetricCone.abs_inner_sub_le_norm_mul_dist a (a ⊞₂ b) c)
  have e2 := abs_le.mp (MetricCone.abs_inner_sub_le_norm_mul_dist b (a ⊞₂ b) c)
  have hca := MetricCone.inner_comm c a
  have hcb := MetricCone.inner_comm c b
  have hsa := MetricCone.inner_self a
  have hInnerSelfB := MetricCone.inner_self b
  have hInnerSelfC := MetricCone.inner_self c
  have hNormANonneg := MetricCone.normOf_nonneg a
  have nb := MetricCone.normOf_nonneg b
  have hNormCNonneg := MetricCone.normOf_nonneg c
  have hNormPairNonneg := MetricCone.normOf_nonneg (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans hNormANonneg ha
  have hs : norm2 (a ⊞₂ b) ≤ norm2 a + norm2 b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := MetricCone.dist_box_eq_of_compatible a b 0 0
    rw [MetricCone.box_zero] at h
    exact h
  have hcs : norm2 c ≤ norm2 (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : norm2 a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have hNormMulDistLe : norm2 b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (norm2 c - norm2 (a ⊞₂ b))) * (norm2 c + norm2 (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (norm2 c + norm2 (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have hKEpsNonneg : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_box_sum_sq_le (w : Quantitative2.Setup2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, SampleDomain → Γ i) (hX : Uniform2 (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, InFixedPolar (a i)) (hb : ∀ i, InFixedPolar (b i)) (hc : ∀ i, InFixedPolar (c i))
    (hFixedA2 : ∀ i, Invariant2 (X i) (a i)) (hfb : ∀ i, Invariant2 (X i) (b i)) (hfc : ∀ i, Invariant2 (X i) (c i))
    (hna : ∀ i, norm2 (a i) ≤ K) (hnb : ∀ i, norm2 (b i) ≤ K) (hnc : ∀ i, norm2 (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have hGramAA := ZetaTheory.RealizationSystem.gram_finset_box_sum hX a a ha ha hFixedA2 hFixedA2
  have hGramBB := ZetaTheory.RealizationSystem.gram_finset_box_sum hX b b hb hb hfb hfb
  have hGramCC := ZetaTheory.RealizationSystem.gram_finset_box_sum hX c c hc hc hfc hfc
  have hAB := ZetaTheory.RealizationSystem.gram_finset_box_sum hX a b ha hb hFixedA2 hfb
  have hCA := ZetaTheory.RealizationSystem.gram_finset_box_sum hX c a hc ha hfc hFixedA2
  have hCB := ZetaTheory.RealizationSystem.gram_finset_box_sum hX c b hc hb hfc hfb
  have hGramSumCAB := MetricCone.inner_box_left_of_compatible (coneSum Finset.univ c) (coneSum Finset.univ a) (coneSum Finset.univ b)
  have hsplit := MetricCone.dist_sq_eq_norm_sq_sub_inner (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c)
  have hn := MetricCone.normOf_box_sq (coneSum Finset.univ a) (coneSum Finset.univ b)
  have hsA := MetricCone.inner_self (coneSum Finset.univ a)
  have hsB := MetricCone.inner_self (coneSum Finset.univ b)
  have hsC := MetricCone.inner_self (coneSum Finset.univ c)
  have hDistSumC := MetricCone.inner_comm (coneSum Finset.univ a ⊞₂ coneSum Finset.univ b) (coneSum Finset.univ c)
  have hGramSumExpansion : ∑ i, (pairing2 (a i) (a i) + pairing2 (b i) (b i) + 2 * pairing2 (a i) (b i) + pairing2 (c i) (c i) -
      2 * pairing2 (c i) (a i) - 2 * pairing2 (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => box_expansion_le_of_approx (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hGramSumExpansion
  rw [← hGramAA, ← hGramBB, ← hGramCC, ← hAB, ← hCA, ← hCB] at hGramSumExpansion
  nlinarith

end ZetaTheory.ZeroDensityData2.BoxExpansion

end
