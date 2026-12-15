/- Reading edition
Proves sl2 weight data are stable under conjugation, how filtration projectors interact
with lowering elements and adjoints, and constructs near-identity gauge transformations
giving a holomorphic frame for the projector family.
-/

import P.Varieties.S.Sl2WeightsAndHiggsCurvature
import P.Varieties.V.VanishingOrderAndProjectorAlgebra

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace ProjectiveVarieties2.OperatorModel
namespace LinearSubst

theorem sl2_weights_conj {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : HasSl2Weights n T) (a : U * U' = 1) (b : U' * U = 1) :
    HasSl2Weights n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold HasSl2Weights at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem filtration_projector_raising (L : SpectralProjectorFacts) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : HasSl2Weights n T) (w : IsAdEigenvector T X (-2)) (k : ℕ) :
    (1 - partialProjectorSum n (k + 1) T) * X * partialProjectorSum n (k + 1) T = X * prob n k T ∧ prob n k T * X * partialProjectorSum n k T = prob n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (prob n k T) (partialProjectorSum n k T) := orthogonal_partial_sum o k
  have e : partialProjectorSum n (k + 1) T = partialProjectorSum n k T + prob n k T := sum_range_succ _ _
  have a : partialProjectorSum n (k + 1) T * X = X * partialProjectorSum n k T := by
    rw [partialProjectorSum, partialProjectorSum, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (partialProjectorSum n k T + prob n k T) - X * r.FF - X * r.Fp
  · linear_combination (norm := noncomm_ring) -prob n k T * a + r.pF2 * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem star_raising_of_lowering {T X : A} (h : star T = T) (w : IsAdEigenvector T X (-2)) : IsAdEigenvector T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold IsAdEigenvector
  rw [← neg_inj, ← this, neg_sub]

theorem projectors_self_adjoint (L : SpectralProjectorFacts) {T : A} (h : star T = T) : (∀ k, star (prob n k T) = prob n k T) ∧ star (alternatingProjectorSum n T) = alternatingProjectorSum n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem isComplexStructure_normalize (h : ConjugatedSl2VariationDatum VanishesToFirstOrder n O N θ U U') (hs : s ∈ O) :
    ConjugatedSl2VariationDatum VanishesToFirstOrder n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.hasSl2Weights_sumNumberOp, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem conj_hasLabelSymmetry (h : ConjugatedSl2VariationDatum VanishesToFirstOrder n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      Sl2VariationDatum n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have hConjPreserve : ∀ t ∈ O, ∀ (X : A) (c : ℂ), IsAdEigenvector (N t) X c → IsAdEigenvector (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold IsAdEigenvector at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => sl2_weights_conj (h.hasSl2Weights_sumNumberOp t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨hConjPreserve t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := hConjPreserve t ht _ _ (star_raising_of_lowering (h.hasSl2Weights_sumNumberOp t ht).2 (h.wt t ht v))
    change IsAdEigenvector _ (-(U t * star (θ t v) * U' t)) 2
    unfold IsAdEigenvector at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem exists_normalizing_frame_order_three [FiniteDimensional ℂ B] (hGOrderTwo : HolomorphicContDiff) (L : SpectralProjectorFacts) (fd : FiltrationProjectorDeriv) (hIntegrality3 : ProjectorHolomorphicFrame)
    (h : ConjugatedSl2VariationDatum VanishesToFirstOrder n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (hUPrimeOne : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, IsHolomorphicNear (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * prob n 0 (N t) = prob n 0 (N s) * U t * prob n 0 (N t)) ∧
    VanishesToOrder3 s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := conj_hasLabelSymmetry h
  have hMvGraph := fun t ht => (L A n _).2.2.1 (mv.hasSl2Weights_sumNumberOp t ht)
  have hHGraph := fun t ht => (L A n _).2.2.1 (h.hasSl2Weights_sumNumberOp t ht).1
  have hFdSpec := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G hGNonneg8 hOneLe11 G2 using fun k => hIntegrality3 B A O (fun t => partialProjectorSum n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (orthogonal_partial_sum (hMvGraph t ht).1 k).FF) (hFdSpec k) s hs
  have hOrderOne4 := linear_order_one (s := s) (θ s)
  have hFirstOrder : ∀ k, VanishesToOrder3 s 1 fun t => partialProjectorSum n k (U t * N t * U' t) - partialProjectorSum n k (N s) := fun k => by
    have := vanishesToOrder_one_of_isBigO (hFdSpec k s hs).isBigO
    simp only [e1, e2, u1, hUPrimeOne, one_mul, mul_one] at this
    exact (this.add (((hOrderOne4.const_mul8 _).seriesOrderAtLeast_mul_const _).add ((hOrderOne4.star.neg2.const_mul8 _).seriesOrderAtLeast_mul_const _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, hUPrimeOne, one_mul, mul_one] at hGNonneg8 hOneLe11 G2
  have hDiffEventually : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, hWProp, hWOpen, hsMemW⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := hGOrderTwo B A (G k) W hWOpen fun t ht => (hWProp t ht).1.differentiableWithinAt
    exact mem_of_superset (hWOpen.mem_nhds hsMemW) fun t ht => ⟨(hWProp t ht).1,
      ((c.contDiffAt (hWOpen.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have hSecondOrder : ∀ k, VanishesToOrder3 s 2 fun t => G k t - partialProjectorSum n k (N s) - (1 - partialProjectorSum n k (N s)) * θ s (t - s) * partialProjectorSum n k (N s) := fun k =>
    (taylor_remainder_order_two ((hDiffEventually k).mono fun _ a => a.1) (hDiffEventually k).self_of_nhds.2).eq fun t => by rw [hGNonneg8, hOneLe11]
  have sc : ∀ k (T : A), partialProjectorSum n (k + 1) T = partialProjectorSum n k T + prob n k T := fun k T => sum_range_succ _ _
  have hZeroMem2 : ∀ k, Or (prob n k (N s)) (partialProjectorSum n k (N s)) := orthogonal_partial_sum (hHGraph s hs).1
  have hat : ∀ t ∈ O, ∀ k, prob n k (U t * N t * U' t) = U t * prob n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have hDichotomy : ∀ t ∈ O, ∀ k, Or (prob n k (U t * N t * U' t)) (partialProjectorSum n k (U t * N t * U' t)) := fun t ht => orthogonal_partial_sum (hMvGraph t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, RangeKernelCompatible (G k t) (partialProjectorSum n k (U t * N t * U' t)) (partialProjectorSum n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have hEventually := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    compatible_projection_identities (G₁ := G (k + 1) t) (hZeroMem2 k) (hDichotomy t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => hEventually k
  obtain ⟨sp, sσ⟩ := projectors_self_adjoint (n := n) L (h.hasSl2Weights_sumNumberOp s hs).2
  have fl : ∀ t ∈ O, ∀ k, alternatingProjectorSum n (N s) * prob n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * prob n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [hUPrimeOne, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (hHGraph t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * alternatingProjectorSum n (N t) * (h.inv t ht).2 * prob n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, alternatingProjectorSum n (N s) * prob n k (N s) = prob n k (N s) * alternatingProjectorSum n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), prob n k (N t) * (U' t * G (k + 1) t) * prob n k (N s),
    fun t => ∑ k ∈ range (n + 1), prob n k (N s) * ((1 - G k t) * U t) * prob n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (hHGraph s hs).2.2.1
    rw [hUPrimeOne, one_mul, hGNonneg8, sc, mul_add, (hZeroMem2 k).pF2, zero_add, (hZeroMem2 k).pp, (hZeroMem2 k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (hHGraph s hs).2.2.1
    rw [u1, mul_one, hGNonneg8, mul_sub, (hZeroMem2 k).pF2, sub_zero, mul_one, (hZeroMem2 k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), prob n k (N s) * ((1 - G k t) * U t) * prob n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), prob n k (N t) * (U' t * G (k + 1) t) * prob n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          prob n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * prob n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, hAk⟩ := a k hk
      have w := ((hHGraph t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := weighted_sum_mul_idempotent (hHGraph t ht).1 (hHGraph t ht).2.1 (fun k => prob n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (filtration_projector_raising L (mv.hasSl2Weights_sumNumberOp t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := hAk v
      have i := (h.inv t ht).2
      generalize partialProjectorSum n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), prob n k (N s) * ((1 - G k t) * U t) * prob n k (N t)) = Z at *
      have x1 : U t * θ t v * prob n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * prob n k (N t) * U' t * G (k + 1) t
      have hZEq : Z * θ t v * prob n k (N t) = prob n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * prob n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) hZEq * (U' t * G (k + 1) t) * prob n k (N s) +
        prob n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * prob n k (N s) +
        prob n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * prob n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => hDiffEventually (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (weighted_sum_mul_weighted_sum (hHGraph t ht).1 (hHGraph t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (hHGraph s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (weighted_sum_mul_weighted_sum (hHGraph s hs).1 (hHGraph s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (hHGraph t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.PartialHomomorphisms, partialProjectorSum, sum_range_zero, mul_zero]
      rw [weighted_sum_mul_idempotent (hHGraph t ht).1 (hHGraph t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => star_raising_of_lowering (h.hasSl2Weights_sumNumberOp s hs).2 (w t)
    have sF : ∀ k, star (partialProjectorSum n k (N s)) = partialProjectorSum n k (N s) := fun k => by simp only [partialProjectorSum, star_sum, sp]
    have hTermDeriv := fun k => term (s := s) (g := fun t => G (k + 1) t * prob n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => partialProjectorSum n k (U t * N t * U' t)) (hZeroMem2 k) (sp k) (sF k) (hHGraph s hs).2.2.2.2.1 (cp k)
      (by simp only [partialProjectorSum, mul_sum, sum_mul, cp])
      (fun t => ((hHGraph s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((hHGraph s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (filtration_projector_raising L (h.hasSl2Weights_sumNumberOp s hs).1 (w t) k).2) (by
        filter_upwards [hEventually k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (hZeroMem2 k).pp], by rw [← mul_assoc, a.2.1, (hZeroMem2 k).Fp], b.GP, b.PG, (hDichotomy t ht k).FF, ?_⟩
        have : star (alternatingProjectorSum n (N s) * partialProjectorSum n k (U t * N t * U' t)) = alternatingProjectorSum n (N s) * partialProjectorSum n k (U t * N t * U' t) := by
          rw [partialProjectorSum, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (projectors_self_adjoint (n := n) L (h.hasSl2Weights_sumNumberOp t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) hOrderOne4
      (((hSecondOrder (k + 1)).seriesOrderAtLeast_mul_const (prob n k (N s))).eq fun t => by
        rw [(filtration_projector_raising L (h.hasSl2Weights_sumNumberOp s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (hZeroMem2 k).Fp + (hZeroMem2 k).pp + θ s (t - s) * (hZeroMem2 k).pp) (hSecondOrder k) (hFirstOrder k)
    refine (VanishesToOrder3.finset_sum21 (S := range (n + 1)) fun k _ => hTermDeriv k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, prob n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold IsAdEigenvector at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), prob n k (N t) * (U' t * G (k + 1) t) * prob n k (N s)) =
            ∑ k ∈ range (n + 1), prob n k (N s) * (star (G (k + 1) t) * star (U' t)) * prob n k (N t) := by
          simp only [star_sum, star_mul, sp, (projectors_self_adjoint (n := n) L (h.hasSl2Weights_sumNumberOp t ht).2).1, mul_assoc]
        rw [this, weighted_sum_mul_weighted_sum (hHGraph t ht).1 (hHGraph t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : alternatingProjectorSum n (N s) * star (G (k + 1) t * prob n k (N s)) * alternatingProjectorSum n (N s) * (1 - partialProjectorSum n k (U t * N t * U' t)) *
            (G (k + 1) t * prob n k (N s)) = alternatingProjectorSum n (N s) * prob n k (N s) * star (G (k + 1) t) *
              (alternatingProjectorSum n (N s) * prob n k (U t * N t * U' t)) * G (k + 1) t * prob n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(alternatingProjectorSum n (N s) * prob n k (N s) * star (G (k + 1) t) * alternatingProjectorSum n (N s)) * (a k hk).2.2.1 * prob n k (N s)
        rw [x, fl t ht, (hHGraph s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * prob n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), prob n k (N s) = 1 from (hHGraph s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * prob n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (hZeroMem2 k).pp

end LinearSubst

theorem adaptedFrameExistence_of_laws : HolomorphicContDiff → SpectralProjectorFacts → FiltrationProjectorDeriv → ProjectorHolomorphicFrame → AdaptedFrameExistence := by
  intro hGOrderTwo L fd hIntegrality3 B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, hTraceBounds, hXZSpec, e, o⟩ := LinearSubst.exists_normalizing_frame_order_three hGOrderTwo L fd hIntegrality3 (LinearSubst.isComplexStructure_normalize h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have hOrderOne4 := LinearSubst.linear_order_one (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (LinearSubst.inv_expansion_order_three (K := fun t => Z t * star (Z t)) ((hOrderOne4.mul hOrderOne4.star).sub2 (hOrderOne4.star.mul hOrderOne4)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star hTraceBounds).trans (star_one _), by simpa only [star_star] using hXZSpec, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (prob n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end ProjectiveVarieties2.OperatorModel
