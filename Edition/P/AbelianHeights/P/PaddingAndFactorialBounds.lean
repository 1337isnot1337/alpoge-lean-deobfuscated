/- Reading edition
Proves monotonicity of bounds, padding lemmas preserving spans, and factorial divisibility
facts, combining them to derive the main lift-and-pair implication.
-/

module
public import P.AbelianHeights.W.WeightedFrameAndDeterminantPolynomials
public import P.AbelianHeights.T.ThetaProductChartPolynomials
public import P.AbelianHeights.C.CharactersInRadicalsOfFrameIdeals
public import P.AbelianHeights.R.RegularSequenceFromNondegeneracy
public import P.AbelianHeights.H.HomogeneousGeneratorsOfPresentationIdeal
public import P.AbelianHeights.E.EtaleFrameChartsAfterLocalization
public import P.AbelianHeights.J.JacobianBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem bounded_mono190 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem univariateCoefficientBound_mono11 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : UnivariateCoefficientBound a q)
    (hab : a ≤ b) : UnivariateCoefficientBound b q :=
  ⟨h.1.trans hab, fun k => bounded_mono190 (h.2 k) hab⟩

private theorem bounded_zero {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

private theorem bounded_X {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded2 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem sized_comp_injective {K ι κ : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] {s S : ℕ}
    {w : ι → K} (h : IsSizedOverIndependent s w) (e : κ → ι) (he : Function.Injective e) (hsS : s ≤ S) : IsSizedOverIndependent S (w ∘ e) := by
  obtain ⟨τ, hτ, y, hy, h₁, h₂, h₃⟩ := h
  refine ⟨τ, hτ, y, hy, h₁.trans hsS, (Fintype.card_le_of_injective e he).trans (h₂.trans hsS), fun l => ?_⟩
  obtain ⟨H, hH, hb, hz⟩ := h₃ (e l)
  exact ⟨H, hH, bounded_mono190 hb hsS, hz⟩

private def padZero {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (m : ℕ) : Fin m → R :=
  fun j => if h : (j : ℕ) < n then f ⟨j, h⟩ else 0

private theorem padZero_mem {R : Type} [Zero R] {n m : ℕ} {f : Fin n → R} {p : R → Prop} (h0 : p 0)
    (hf : ∀ i, p (f i)) (j : Fin m) : p (padZero f m j) := by
  unfold padZero
  split_ifs
  exacts [hf _, h0]

private theorem range_subset_padded {R : Type} [Zero R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Set.range f ⊆ Set.range (padZero f m) := by
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hnm⟩, by simp [padZero]⟩

private theorem span_padded_eq {R : Type} [CommSemiring R] {n m : ℕ} (f : Fin n → R) (hnm : n ≤ m) :
    Ideal.span (Set.range (padZero f m)) = Ideal.span (Set.range f) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact padZero_mem (p := (· ∈ (Ideal.span (Set.range f) : Set R))) (Ideal.zero_mem _)
      (fun i => Ideal.subset_span ⟨i, rfl⟩) j
  · exact Ideal.span_mono (range_subset_padded f hnm)

private theorem factorial_pow_smul_mem_mono {R : Type} [CommRing R] {I : Ideal R} {a b : ℕ} (hab : a ≤ b) {F : R}
    (h : ∃ k : ℕ, a ! ^ k • F ∈ I) : ∃ k : ℕ, b ! ^ k • F ∈ I := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hab
  refine ⟨k, ?_⟩
  rw [hq, mul_pow, mul_comm, mul_smul]
  exact Submodule.smul_of_tower_mem _ _ hk

private theorem mul_dvd_factorial_of_triple {A S x y z : ℕ} (hx : x ∣ A !) (hy : y ∣ A !) (hz : z ∣ A !)
    (hS : A + A + A ≤ S) : x * y * z ∣ S ! :=
  (mul_dvd_mul (mul_dvd_mul hx hy) hz).trans <|
    ((Nat.mul_dvd_mul (Nat.factorial_mul_factorial_dvd_factorial_add A A) dvd_rfl).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (A + A) A)).trans (Nat.factorial_dvd_factorial hS)

theorem lift_pair_implication : ConeDatumStep := by
  intro G G' hL hT hPairing g M s P hGood hP
  have hG : Good G := hL.1
  have hs : g + M ≤ s := hP.level
  have hg2 : 2 ≤ g := hGood.1
  obtain ⟨-, -, -, -, -, hcard, -⟩ := hP.sized
  have hFrameCard2 : card (Frame g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun f => Sum.inr (Sum.inl (some (Sum.inr (Sum.inl f)))))
      (by intro a b h; simpa using h)
  have hFrameCard : card (ThetaCharacteristic g M) ≤ s := by
    refine le_trans ?_ hcard
    exact Fintype.card_le_of_injective (fun c => Sum.inr (Sum.inr c)) (by intro a b h; simpa using h)
  obtain ⟨σ₀, n₂, hSigmaSpec, hn₂⟩ := hPairing g M s P hGood hP
  obtain ⟨c, hc, hcs, W, hDerivativeSpec, hW, D, hDEstimate, hD⟩ := exists_weighted_frame_determinant_polys hG hT hP hGood
  obtain ⟨r, ch, hr, hCoeffBound, hCLe, hch, hProdEstimate, hCharSpec, k₁, k₂, hk₁, hk₂⟩ :=
    exists_bounded_weighted_charts P n₂ hSigmaSpec.2.1 hSigmaSpec.2.2.2.1 hn₂ σ₀ hSigmaSpec.1 hSigmaSpec.2.2.1
  obtain ⟨f₀, hf₀, hfBase, hf0Spec⟩ := exists_bounded_homogeneous_generators hG hT hP
  have h2g : 2 ^ g ≤ G^[1] s := hG.two_pow_le_growth (i := 0) (by show g ≤ s; omega)
  have h4 : 4 ^ g ≤ G^[2] s := by
    rw [show 4 ^ g = 2 ^ g * 2 ^ g by rw [← mul_pow]; norm_num]
    exact hG.val_prod_le_add h2g h2g
  have hFrameCardTwo : card (ThetaCharacteristic g 2) ≤ G^[2] s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact hG.val_prod_le_add h2g h2g
  have ht : card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) ≤ G^[3] s := by
    rw [Fintype.card_fun]
    exact hG.twice_pow_le (hG.up (i := 0) hFrameCard (by norm_num)) hFrameCardTwo
  have h1 : 1 ≤ G^[1] s := le_trans (by omega) (hG.le_growth_iterate 1 s)
  have hSuccLeIter : G s + 1 ≤ G^[3] s := hG.up (hG.val_add_le (i := 1) le_rfl h1) (by norm_num)
  have hIterateBound2 : 4 ^ g + card (ThetaCharacteristic g 2 → ThetaCharacteristic g M) * (G s + 1) ≤ G^[5] s :=
    hG.val_add_le (hG.up h4 (by norm_num)) (hG.val_prod_le_add ht hSuccLeIter)
  set B := G^[5] s with hBDef
  have hsB : s ≤ B := hG.le_growth_iterate 5 s
  have h2B : G^[2] s ≤ B := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hWBounded : ∀ f, Bounded2 B (W f) := fun f => bounded_mono190 (hDerivativeSpec f).2 h2B
  have hDBounded : ∀ E, Bounded2 B (D E) := fun E => bounded_mono190 (hDEstimate E).2 h2B
  have hCharBound : ∀ k, Bounded2 B (ch k) := fun k => bounded_mono190 (hCoeffBound k) hIterateBound2
  set f := padZero f₀ B with hF4
  have hf : ∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 B (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.lossWeight e :=
    padZero_mem (p := fun F => F ∈ P.relationIdeal2 ∧ Bounded2 B F ∧ ∃ e, F.IsWeightedHomogeneous P.lossWeight e)
      ⟨Ideal.zero_mem _, bounded_zero B, 0, isWeightedHomogeneous_zero _ _ _⟩
      (fun i => ⟨(hf₀ i).1, bounded_mono190 (hf₀ i).2.1 h2B, (hf₀ i).2.2⟩)
  have hSpanPow : ∀ F ∈ P.relationIdeal2, ∃ a : ℕ, B ! ^ a • F ∈ Ideal.span (Set.range f) := by
    intro F hF
    rw [hF4, span_padded_eq f₀ h2B]
    exact factorial_pow_smul_mem_mono h2B (hfBase F hF)
  obtain ⟨N₁, hN₁, hNOneBound2, hN1Spec⟩ :=
    char_scaled_mem_radical hG hT hP hsB hGood hc W hW hWBounded D hD hDBounded ch hch hCharBound
  obtain ⟨Nf, hNfSpec, hNfBound, hNfRegular⟩ := regular_sequence_of_nondegenerate hG hT hP hsB hGood hSigmaSpec hc W hW hWBounded D hD hDBounded ch hch
    hCharBound k₁ k₂ hk₁ hk₂ (hCLe k₁) (hCLe k₂)
  have hIterEq : G^[7] B = G^[12] s := by rw [hBDef, ← Function.iterate_add_apply]
  have hFactDvd : (G^[3] B)! ∣ (G^[7] B)! := Nat.factorial_dvd_factorial (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hIterLeG : G^[3] (G^[7] B) ≤ G' s := by
    rw [hIterEq, ← Function.iterate_add_apply]
    exact hL.le le_rfl (by norm_num)
  obtain ⟨m, chart, eqn, Δ, hm, hVPrimeSq, hFormAux, hDet, hSpan, hcd, hChartSpec, hNonzero⟩ :=
    exists_bounded_jacobian_factor hG hT hP hsB le_rfl hIterLeG hGood f hf hSpanPow hc W hW hWBounded D hD hDBounded ch hch hCharBound
      (fun f => (hDerivativeSpec f).1) (fun E => (hDEstimate E).1) hCLe
  have het := frame_charts_etale_after_inversion hG hT hP hsB hGood hc W hW hWBounded D hD hDBounded ch hch hCharBound
    (fun f => (hDerivativeSpec f).1) (fun E => (hDEstimate E).1) hCLe (G^[7] B)! hFactDvd
  have hsS : s ≤ G' s := hL.le (i := 0) le_rfl (by norm_num)
  have hBS : B ≤ G' s := hL.le (i := 5) le_rfl (by norm_num)
  have hIterTwoLe : G^[2] s ≤ G' s := hL.le (i := 2) le_rfl (by norm_num)
  have hTripleLe : G^[7] B + G^[7] B + G^[7] B ≤ G' s := by
    rw [hIterEq]
    have h13 : G^[12] s + G^[12] s ≤ G^[13] s := hG.val_add_le le_rfl le_rfl
    have hTripleIterLe : G^[12] s + G^[12] s + G^[12] s ≤ G^[14] s := hG.val_add_le h13 (hG.up (i := 12) le_rfl (by norm_num))
    exact hL.le hTripleIterLe (by norm_num)
  have hcyc : (Polynomial.cyclotomic (8 * M ^ 2) ℤ).natDegree ≤ G' s := by
    rw [Polynomial.natDegree_cyclotomic]
    refine (Nat.totient_le _).trans (hL.le (i := 3) (hG.val_prod_le_add (hG.thousand_le_iterate s |>.trans' (by norm_num))
      (hG.up (hG.twice_pow_le (i := 0) (by show M ≤ s; omega) (by show 2 ≤ s; omega)) (by norm_num))) (by norm_num))
  have hrS : r ≤ G' s :=
    hL.le (i := 4) (hr.trans (hG.val_add_le ht (hG.up h1 (by norm_num)))) (by norm_num)
  let d : ChartData2 P :=
    { c := c, hCPos9 := hc, W := W, weightedHomogeneous := fun f => (hDerivativeSpec f).1, wEval := hW,
      D := D, hDSize := fun E => (hDEstimate E).1, dEval := hD,
      r := r, ch := ch, hChHomogeneous := hCLe, hChExpansion := hch, hChEvalNe := hProdEstimate, hExistsChart := hCharSpec,
      k₁ := k₁, k₂ := k₂, a := ((G^[7] B)! : ℤ), a_ne_zero := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _),
      m := m, chart2 := chart, eqn := eqn, Δ := Δ, genMem := hVPrimeSq, homogeneous2 := hFormAux, dvd2 := hDet,
      span := hSpan, hChartNotMem := hcd, hChartRadical := hChartSpec, etale := het,
      N₁ := N₁, hNOnePos2 := hN₁, radicalMem := hN1Spec, Nf := Nf, hNfPos := hNfSpec, fibre := hNfRegular }
  have hd : d.IsBounded4 (G' s) := by
    refine ⟨?_, ?_, fun y => (hP.weight y).trans hsS, ?_, ?_, ?_⟩
    · exact hL.le (i := 1) (hG.val_add_le (i := 0) hs hFrameCard2) (by norm_num)
    · have heq : (Sum.elim (fun l => baseFractionToFiberField g (P.generator4 l)) (thetaGeneratorMap g M) ∘ Sum.map id Sum.inr) =
          Sum.elim (fun l => baseFractionToFiberField g (P.generator4 l)) (fiberTheta M) := by
        funext x
        cases x <;> rfl
      rw [← heq]
      exact sized_comp_injective hP.sized _ (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩) hsS
    · refine ⟨hL.le hcs (by norm_num), hrS, hcyc, hm, ?_⟩
      show ((G^[7] B)! : ℤ).natAbs * N₁ * Nf ∣ (G' s)!
      rw [Int.natAbs_natCast]
      exact mul_dvd_factorial_of_triple dvd_rfl (hNOneBound2.trans hFactDvd) (hNfBound.trans hFactDvd) hTripleLe
    · exact ⟨fun f => bounded_mono190 (hDerivativeSpec f).2 hIterTwoLe, fun E => bounded_mono190 (hDEstimate E).2 hIterTwoLe,
        fun k => bounded_mono190 (hCoeffBound k) (hIterateBound2.trans (hL.le (i := 5) le_rfl (by norm_num))),
        bounded_X (le_trans (by omega) hsS) _⟩
    · refine ⟨padZero f (G' s), padZero_mem (p := fun F => F ∈ P.relationIdeal2 ∧ Bounded2 (G' s) F ∧
          ∃ e, F.IsWeightedHomogeneous P.lossWeight e)
          ⟨Ideal.zero_mem _, bounded_zero _, 0, isWeightedHomogeneous_zero _ _ _⟩
          (fun i => ⟨(hf i).1, bounded_mono190 (hf i).2.1 hBS, (hf i).2.2⟩), ?_, ?_, ?_⟩
      · intro F hF
        rw [span_padded_eq f hBS]
        exact factorial_pow_smul_mem_mono hBS (hSpanPow F hF)
      · intro y
        obtain ⟨q, hq, hqb, hqm⟩ := hf0Spec y
        refine ⟨q, hq, univariateCoefficientBound_mono11 hqb hIterTwoLe, ?_⟩
        rw [span_padded_eq f hBS, hF4, span_padded_eq f₀ h2B]
        exact hqm
      · intro α
        obtain ⟨hBounds, n, Δ', hn, hΔ, hb, hDetSizeLe, hHomogSpan⟩ := hNonzero α
        exact ⟨fun i => range_subset_padded f hBS (hBounds i), n, Δ', hn, hΔ, hb, hDetSizeLe,
          padZero_mem (p := fun F => Δ' * F ∈ Ideal.span (Set.range (eqn α))) (by simp) hHomogSpan⟩
  exact ChartData2.exists_bounded_cone_datum d hd hGood

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
