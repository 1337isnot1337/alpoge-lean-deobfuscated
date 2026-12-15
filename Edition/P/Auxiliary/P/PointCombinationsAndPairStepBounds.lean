/- Reading edition
Pulls functions on residues back along the embedding into the projective line over the
algebraic closure and forms point combinations. Bounds their norms and Gram pairings,
identifies Gram values of combinations with the bilinear form, and assembles a pair step
lower bound.
-/

module

public import P.Auxiliary.S.ShearUpdatesAndCombinationInvariance
public import P.Auxiliary.T.TailSumsPairWeightsAndTripleForm
public import P.Auxiliary.T.ThreePointNormAndFourVertexInequality

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
open MetricCone PrimeCoordinates Function

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem residue_point_injective : Injective (residueProjectivePoint (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

def threeBranchMatrices (T : Finset (ZMod p)) : Finset (OnePoint (AlgebraicClosure (ZMod p))) := T.map ⟨residueProjectivePoint, residue_point_injective⟩

def liftToClosure {X : Type*} (z : ZMod p → X) (v : OnePoint (AlgebraicClosure (ZMod p))) : X := z (invFun residueProjectivePoint v)

omit [NeZero p] in
@[simp] theorem lift_to_closure_embed {X : Type*} (z : ZMod p → X) (s : ZMod p) : liftToClosure z (residueProjectivePoint s) = z s :=
  congrArg z (leftInverse_invFun residue_point_injective s)

omit [NeZero p] in
theorem sum_projective_points {X : Type*} (T : Finset (ZMod p)) (z : ZMod p → X) (f : _ → X → ℝ) :
    ∑ v ∈ threeBranchMatrices T, f v (liftToClosure z v) = ∑ t ∈ T, f (residueProjectivePoint t) (z t) := by
  rw [threeBranchMatrices, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => congrArg _ (lift_to_closure_embed z t)

variable {W : PrimeCoordinates.ResidueClosureModel p}

def pointCombine (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) : W.M.F := supportFiberLimit p (threeBranchMatrices T) (liftToClosure z) (residueProjectivePoint s)

omit [NeZero p] in
theorem norm_point_combine_le (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) :
    MetricCone.norm2 (pointCombine T z s) ≤ ∑ t ∈ T, MetricCone.norm2 (z t) :=
  (norm_supportFiberLimit_le p _ _ _).trans_eq (sum_projective_points T z fun _ => MetricCone.norm2)

omit [NeZero p] in
theorem sum_gram_le_point_combine (T : Finset (ZMod p)) (z : ZMod p → W.M.F) (s : ZMod p) (u : W.M.F) :
    ∑ t ∈ T, MetricCone.pairing2 (z t) u ≤ MetricCone.pairing2 (pointCombine T z s) u :=
  (sum_projective_points T z fun _ x => MetricCone.pairing2 x u).ge.trans (sum_gram_le_supportFiberLimit p _ _ _ u)

omit [NeZero p] in
theorem combine_fin_eq_point_combine {k : ℕ} {N : Fin k → ZMod p} (hN : Injective N) (z : ZMod p → W.M.F) (s : ZMod p) :
    perfectFieldFiltration p (fun v => residueProjectivePoint (N v)) (fun v => z (N v)) (residueProjectivePoint s) = pointCombine (Finset.univ.map ⟨N, hN⟩) z s := by
  have target_matches : ∀ inst : DecidableEq (OnePoint (AlgebraicClosure (ZMod p))),
      (Finset.univ.image fun v => residueProjectivePoint (N v)) = threeBranchMatrices (Finset.univ.map ⟨N, hN⟩) := by
    intro _
    ext v
    simp [threeBranchMatrices]
  rw [perfectFieldFiltration, target_matches _, pointCombine]
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨_, ht, rfl⟩ := Finset.mem_map.1 hWitness
  obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 ht
  exact ((residue_point_injective.comp hN).extend_apply _ _ t).trans (lift_to_closure_embed z _).symm

omit [NeZero p] in
theorem point_combine_gram_lower_bound {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (a r q : ZMod p → W.M.F)
    (h0 : ∀ v, (a v).mean2 = 0 ∧ (r v).mean2 = 0 ∧ (q v).mean2 = 0) (ξ : ℝ≥0) (hξ : (T'.card : ℝ) - 2 ≤ ξ)
    (s : ZMod p) :
    ∑ v ∈ T, (MetricCone.norm2 (pointCombine T' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • pointCombine T' q v) * MetricCone.norm2 (pointCombine T' q s) +
        ∑ t ∈ T', MetricCone.pairing2 (q t) (r v)) -
      MetricCone.norm2 (pointCombine T' q s) * (∑ t ∈ T', MetricCone.norm2 (q t) - MetricCone.norm2 (pointCombine T' q s)) ≤
    MetricCone.pairing2 (pointCombine T (fun v => a v ⊞₂ r v) s) (pointCombine T' q s) := by
  have := gram_lower_bound_of_disjoint p W.mass (threeBranchMatrices T) (threeBranchMatrices T') ((Finset.disjoint_map _).2 hd) (by rwa [threeBranchMatrices, Finset.card_map])
    (liftToClosure a) (liftToClosure r) (liftToClosure q) (fun v => h0 _) ξ (by rwa [threeBranchMatrices, Finset.card_map]) (residueProjectivePoint s)
  simp only [threeBranchMatrices, Finset.sum_map, Embedding.coeFn_mk, lift_to_closure_embed] at this
  exact this

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
  {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω δ => E δ ω) (hNonzero : α ≠ γ)
include hE

theorem gram_comb_eq_triple_form (w w' : σ × Λ × Fin n → ℝ≥0) : MetricCone.pairing2 (𝒥.comb E w) (𝒥.comb E w') = tripleForm η w w' :=
  𝒥.gram E w w' hE

theorem norm_sq_comb_eq_triple_form (w : σ × Λ × Fin n → ℝ≥0) : MetricCone.norm2 (𝒥.comb E w) ^ 2 = tripleForm η w w := by
  rw [← inner_self, gram_comb_eq_triple_form 𝒥 hE]

theorem norm_comb_le_total_weight (h0 : 0 ≤ dyadicScale η) (h1 : dyadicScale η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    MetricCone.norm2 (𝒥.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (norm_sq_comb_eq_triple_form 𝒥 hE w ▸ triple_form_self_le h0 h1 w) (by positivity)

include hNonzero

theorem constrained_value_eq_comb_pair (l : Λ) (j : Fin n) (s : ZMod p) :
    𝒥.constrainedValue l j (E α) (E γ) s = 𝒥.comb (joinedRays E α γ s) (squareInterp α γ l j) := by
  have inj : Injective ![α, γ] := by
    intro i i' h
    fin_cases i <;> fin_cases i' <;> simp_all [eq_comm]
  rw [𝒥.sub (joinedRays E α γ s) ⟨_, inj⟩ (squareInterp α γ l j) (nondegenerate_shear hE hNonzero s) fun q hq =>
    pair_weight_apply_other (fun h => hq ⟨0, h.symm⟩) (fun h => hq ⟨1, h.symm⟩) _ _ _ _]
  refine congrArg₂ 𝒥.comb (?_ : ![shearValue E α γ s, E γ] = _) ?_
  · funext i
    fin_cases i
    · simp [joinedRays]
    · simp [joinedRays, update_of_ne hNonzero.symm]
  · funext ⟨i, l', j'⟩
    fin_cases i
    · simp [pair_weight_apply_left hNonzero, slotCompression, ite_and]
    · simp [pair_weight_apply_right hNonzero, slotCompression, ite_and]

theorem pair_combine_estimate (hK : 𝒥.SatisfiesFiberIdentity) (l : Λ) (j : Fin n) {T : Finset (ZMod p)} (h3 : 3 ≤ T.card) (s : ZMod p) :
    let q := fun t => (lo η l).toNNReal • 𝒥.comb (joinedRays E α γ t) (squareInterp α γ l j)
    MetricCone.norm2 (pointCombine T q s) ^ 2 = T.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * dyadicScale η -
      2 * T.card * lo η l * (upperWindow η l - lo η l) + (upperWindow η l ^ 2 - lo η l ^ 2) ∧
    dist (pointCombine T q s) ((T.card : ℝ≥0) • q s) ^ 2 = upperWindow η l ^ 2 - lo η l ^ 2 := by
  intro q
  have := hK l j (E α) (E γ) (T.map ⟨(↑), OnePoint.coe_injective⟩) s (nondegenerate_fin_two_iff_pair hE hNonzero) (by rwa [Finset.card_map])
  have target_matches : supportFiberLimit p ((T.map ⟨(↑), OnePoint.coe_injective⟩).map (embed2 p))
      (fun v => (lo η l).toNNReal • 𝒥.constrainedValue l j (E α) (E γ) (invFun (embed2 p) v)) (embed2 p s) = pointCombine T q s := by
    rw [Finset.map_map]
    refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hWitness
    refine Eq.trans ?_ (lift_to_closure_embed q t).symm
    rw [Embedding.trans_apply, leftInverse_invFun (embed2 p).injective]
    exact congrArg _ (constrained_value_eq_comb_pair 𝒥 hE hNonzero l j t)
  simp only [target_matches, Finset.card_map, constrained_value_eq_comb_pair 𝒥 hE hNonzero, mul_smul] at this
  exact this

theorem gram_pair_comb_shear_eq (l : Λ) (j : Fin n) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ importedHeightGapProof α γ R l m)
    (hSizePos2 : importedHeightGapProof α γ R l j = 0) {t v : ZMod p} (h : v ≠ t) :
    MetricCone.pairing2 (𝒥.comb (joinedRays E α γ t) (squareInterp α γ l j)) (𝒥.comb (joinedRays E α γ v) R) = tripleForm η (squareInterp α γ l j) R := by
  rw [comb_shear_eq_double_of_tail_ge hE hNonzero 𝒥 h fun l m => tail_diff_nonneg_iff.1 (hR l m),
    comb_shear_eq_double_swap hE hNonzero 𝒥 h fun l' m => tail_diff_nonneg_iff.1 (by rw [tail_diff_pair_weight hNonzero]; positivity),
    gram_comb_eq_triple_form 𝒥 (nondegenerate_double_shear hE hNonzero h), pair_weight_swap, triple_form_pair_swap, hSizePos2, zero_mul, sub_zero]

omit hE hNonzero in
private theorem algebraic_reduction_ineq {k k' c q ρ A d G H I : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hG : 0 ≤ G) (hH : 0 ≤ H) (hGLe11 : G ≤ k' * q)
    (hTwoGPos : G ^ 2 = k' ^ 2 * q ^ 2 - 2 * k' * A + d ^ 2)
    (test : k * (G ^ 2 / (k' / c) - c / k' * d * G + k' * ρ) - G * (k' * q - G) ≤ k' * I + H * d) :
    k * (c * (c * q ^ 2 + ρ)) - c * A - (k * (2 * A + d * q) + H * d) / k' ≤ c * I := by
  obtain ⟨g, rfl⟩ : ∃ g, G = k' * g := ⟨G / k', by field_simp⟩
  have hg : 0 ≤ g := (mul_nonneg_iff_of_pos_left hk').1 hG
  have hgq : g ≤ q := le_of_mul_le_mul_left hGLe11 hk'
  have low : k' * q ^ 2 - 2 * A ≤ k' * g ^ 2 := le_of_mul_le_mul_left (by nlinarith [sq_nonneg d]) hk'
  have deg : k' * g * (k' * q - k' * g) ≤ k' * A := by nlinarith [sq_nonneg d, sq_nonneg (k' * q - k' * g)]
  have node : c * (k' * q ^ 2) - (2 * A + d * q) ≤ (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) := by
    have e : (k' * g) ^ 2 / (k' / c) - c / k' * d * (k' * g) = c * (k' * g ^ 2) - c * (d * g) := by field_simp
    have h₁ := mul_le_mul_of_nonneg_left low hc
    have h₂ : c * (d * g) ≤ d * q := (mul_le_of_le_one_left (by positivity) hc').trans (by gcongr)
    have h₃ : c * A ≤ A := mul_le_of_le_one_left hA hc'
    linarith
  have err : 0 ≤ k * (2 * A + d * q) + H * d := by have := hg.trans hgq; positivity
  have main : k' * (k * (c * q ^ 2 + ρ) - A - I) ≤ k * (2 * A + d * q) + H * d := by
    nlinarith [mul_le_mul_of_nonneg_left node hk]
  have := (mul_le_mul_of_nonneg_left main hc).trans (mul_le_of_le_one_left err hc')
  rw [sub_le_comm, le_div_iff₀ hk']
  linarith

private theorem pair_step_lower_bound_aux (hK : 𝒥.SatisfiesFiberIdentity) (l : Λ) (j : Fin n) (h0 : 0 < lo η l) (h1 : lo η l ≤ upperWindow η l) {c : ℝ≥0}
    (hc0 : c ≠ 0) (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ importedHeightGapProof α γ R l m)
    (hSizePos2 : importedHeightGapProof α γ R l j = 0) {T T' : Finset (ZMod p)} (hd : Disjoint T T') (h3 : 3 ≤ T'.card) (s : ZMod p) :
    let P := (lo η l).toNNReal • squareInterp α γ l j
    let h := pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) (c • P + R)) s
    T.card * tripleForm η (c • P) (c • P + R) - c * (lo η l * (upperWindow η l - lo η l)) -
      (T.card * (2 * (lo η l * (upperWindow η l - lo η l)) + √(upperWindow η l ^ 2 - lo η l ^ 2) * √(tripleForm η P P)) +
        MetricCone.norm2 h * √(upperWindow η l ^ 2 - lo η l ^ 2)) / T'.card ≤ MetricCone.pairing2 h (𝒥.comb (joinedRays E α γ s) (c • P)) := by
  intro P h
  have hL := nondegenerate_shear hE hNonzero
  have hk' : (0 : ℝ) < T'.card := Nat.cast_pos.2 (by omega)
  have hlo : ((lo η l).toNNReal : ℝ) = lo η l := Real.coe_toNNReal _ h0.le
  set q := fun t => 𝒥.comb (joinedRays E α γ t) P with hq
  have hPointwiseAux := fun t => pair_combine_estimate 𝒥 hE hNonzero hK l j h3 t
  simp only [← 𝒥.weighted_sum_smul _ _ _ (hL _)] at hPointwiseAux
  simp only [𝒥.weighted_sum_smul _ (T'.card : ℝ≥0) _ (hL _)] at hPointwiseAux
  have hDistEqSqrt : ∀ t, dist (pointCombine T' q t) ((T'.card : ℝ≥0) • q t) = √(upperWindow η l ^ 2 - lo η l ^ 2) := fun t => by
    rw [← (hPointwiseAux t).2, Real.sqrt_sq dist_nonneg]
  have size : ∀ t, MetricCone.norm2 (q t) = √(tripleForm η P P) := fun t => by
    rw [← norm_sq_comb_eq_triple_form 𝒥 (hL t), Real.sqrt_sq (normOf_nonneg _)]
  have hSqrtTripleSq : √(tripleForm η P P) ^ 2 = tripleForm η P P := by rw [← size s, norm_sq_comb_eq_triple_form 𝒥 (hL s)]
  have val : tripleForm η P P = lo η l ^ 2 * (2 * j + 1) * dyadicScale η := by
    rw [triple_form_smul_left, triple_form_comm, triple_form_smul_left, triple_form_pair_self hNonzero, hlo]
    ring
  have test := point_combine_gram_lower_bound hd h3 (fun v => c • q v) (fun v => 𝒥.comb (joinedRays E α γ v) R) q
    (fun v => ⟨𝒥.weighted_sum_smul _ c P (hL v) ▸ 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v), 𝒥.mean _ _ (hL v)⟩)
    (T'.card / c) (by
      have : (T'.card : ℝ) ≤ T'.card / c := le_div_self hk'.le (NNReal.coe_pos.2 hc0.pos) hc
      push_cast
      linarith) s
  have hCombSmulAdd : (fun v => c • q v ⊞₂ 𝒥.comb (joinedRays E α γ v) R) = fun v => 𝒥.comb (joinedRays E α γ v) (c • P + R) :=
    funext fun v => by rw [𝒥.weightedGeneratorSum_add _ _ _ (hL v), 𝒥.weighted_sum_smul _ _ _ (hL v)]
  have hScaledDistEq : ∀ v, dist (c • q v) (((T'.card : ℝ≥0) / c)⁻¹ • pointCombine T' q v) =
      c / T'.card * √(upperWindow η l ^ 2 - lo η l ^ 2) := fun v => by
    have : c • q v = (c / T'.card : ℝ≥0) • (T'.card : ℝ≥0) • q v := by
      rw [← mul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))]
    rw [this, inv_div, MetricCone.dist_smul_smul, dist_comm, hDistEqSqrt]
    rfl
  have hGramSumEq : ∀ v ∈ T, ∑ t ∈ T', MetricCone.pairing2 (q t) (𝒥.comb (joinedRays E α γ v) R) = T'.card * tripleForm η P R := by
    intro v hWitness
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hq, triple_form_smul_left, ← gram_pair_comb_shear_eq 𝒥 hE hNonzero l j hR hSizePos2 (hd.forall_ne_finset hWitness ht), ← inner_smul_left2,
      ← 𝒥.weighted_sum_smul _ _ _ (hL t)]
  have back : MetricCone.pairing2 h (pointCombine T' q s) ≤
      T'.card * MetricCone.pairing2 h (q s) + MetricCone.norm2 h * √(upperWindow η l ^ 2 - lo η l ^ 2) := by
    have := inner_sub_le_norm_mul_dist h (pointCombine T' q s) ((T'.card : ℝ≥0) • q s)
    rw [hDistEqSqrt, inner_smul_right2, NNReal.coe_natCast] at this
    linarith
  rw [hCombSmulAdd, Finset.sum_congr rfl fun v hWitness => by rw [hScaledDistEq v, hGramSumEq v hWitness]] at test
  simp only [size, Finset.sum_const, nsmul_eq_mul] at test
  have bound : MetricCone.norm2 (pointCombine T' q s) ≤ T'.card * √(tripleForm η P P) := by simpa [size] using norm_point_combine_le T' q s
  have := algebraic_reduction_ineq (A := lo η l * (upperWindow η l - lo η l)) T.card.cast_nonneg hk' c.2 hc
    (mul_nonneg h0.le (sub_nonneg.2 h1)) (Real.sqrt_nonneg _) (normOf_nonneg _) (normOf_nonneg h) bound
    (by rw [(hPointwiseAux s).1, hSqrtTripleSq, val, Real.sq_sqrt (by nlinarith)]; ring) (test.trans back)
  rw [𝒥.weighted_sum_smul _ _ _ (hL s), inner_smul_right2, triple_form_smul_left, triple_form_comm, triple_form_add_left, triple_form_smul_left,
    triple_form_comm R]
  rwa [hSqrtTripleSq] at this

theorem pair_step_lower_bound (hK : 𝒥.SatisfiesFiberIdentity) (hη : 0 < η) (eta_le_one_div_fifty : η < 1 / 4) (l : Λ) (j : Fin n) {L : ℝ}
    (hl : 0 < l.1 ∧ upperWindow η l ≤ L) {c : ℝ≥0} (hc : c ≤ 1) {R : σ × Λ × Fin n → ℝ≥0} (hR : ∀ l m, 0 ≤ importedHeightGapProof α γ R l m)
    (hSizePos2 : importedHeightGapProof α γ R l j = 0) {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let P := (lo η l).toNNReal • squareInterp α γ l j
    let h := pointCombine T (fun v => 𝒥.comb (joinedRays E α γ v) (c • P + R)) s
    T.card * tripleForm η (c • P) (c • P + R) - c * ((1 + η) * (lo η l ^ 2 * dyadicScale η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / p ≤ MetricCone.pairing2 h (𝒥.comb (joinedRays E α γ s) (c • P)) := by
  intro P h
  have h0 := lo_pos eta_le_one_div_fifty hl.1
  have h1 := lo_le_upper hη hl.1
  have hL : 0 ≤ L := h0.le.trans (h1.trans hl.2)
  have hh := normOf_nonneg h
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [𝒥.weighted_sum_smul _ _ _ (nondegenerate_shear hE hNonzero s), inner_smul_right2, triple_form_smul_left]
    simp only [NNReal.coe_zero, zero_mul, mul_zero, sub_self, zero_sub, neg_nonpos]
    positivity
  have card : Tᶜ.card = p - T.card := by rw [Finset.card_compl, ZMod.card]
  have hPLeTwiceComplCard : (p : ℝ) ≤ 2 * Tᶜ.card := by exact_mod_cast (by omega : p ≤ 2 * Tᶜ.card)
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  refine le_trans ?_ (pair_step_lower_bound_aux 𝒥 hE hNonzero hK l j h0 h1 hc0 hc hR hSizePos2 disjoint_compl_right (by omega) s)
  have deg : lo η l * (upperWindow η l - lo η l) ≤ (1 + η) * (lo η l ^ 2 * dyadicScale η) :=
    (mul_le_mul_of_nonneg_left (upper_sub_lo_le hη eta_le_one_div_fifty hl.1) h0.le).trans_eq (by ring)
  have hA : lo η l * (upperWindow η l - lo η l) ≤ L ^ 2 := by nlinarith [hl.2]
  have hd : √(upperWindow η l ^ 2 - lo η l ^ 2) ≤ L := Real.sqrt_le_iff.2 ⟨hL, by nlinarith [hl.2]⟩
  have hq : √(tripleForm η P P) ≤ n * (L * 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (triple_form_self_le (log_nonneg2 hη eta_le_one_div_fifty) (variance_le_one hη eta_le_one_div_fifty) P).trans ?_⟩
    gcongr
    simp only [P, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, ← Finset.mul_sum, Real.coe_toNNReal _ h0.le]
    exact mul_le_mul (h1.trans hl.2) (pair_weight_total_le_two l j) (by positivity) hL
  have err : T.card * (2 * (lo η l * (upperWindow η l - lo η l)) + √(upperWindow η l ^ 2 - lo η l ^ 2) * √(tripleForm η P P)) +
      MetricCone.norm2 h * √(upperWindow η l ^ 2 - lo η l ^ 2) ≤ T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L :=
    calc _ ≤ T.card * (2 * L ^ 2 + L * (n * (L * 2))) + MetricCone.norm2 h * L := by gcongr
      _ = _ := by ring
  have quot : (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / Tᶜ.card ≤
      2 * (T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L) / p := by
    have num : 0 ≤ T.card * (2 + 2 * n) * L ^ 2 + MetricCone.norm2 h * L := by positivity
    rw [div_le_div_iff₀ (by linarith) hp]
    nlinarith [mul_le_mul_of_nonneg_left hPLeTwiceComplCard num]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left deg c.2) _)
    ((div_le_div_of_nonneg_right err (Nat.cast_nonneg _)).trans quot)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
