/- Reading edition
Builds a computable bound for cone parameters using coefficient estimates and
monotonicity, and derives auxiliary height bounds from integrality and archimedean
estimates.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds
public import P.AbelianHeights.H.HeightEstimateToolkit

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

namespace ConeHeightBounds

open MvPolynomial NumberField Height Module

def value2 (P B Z absThetaBound W₁ k l δ d Δ c : ℝ) : ℝ :=
  let expBound3 := absThetaBound + B * W₁
  let logBound9 := l + expBound3 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + logBound9) + Δ + 1) + B + 1
  (P + 1) + (expBound3 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (expBound3 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + logBound9) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def natValue (P B Z absThetaBound W₁ k l δ d Δ c : ℕ) : ℕ :=
  let expBound3 := absThetaBound + B * W₁
  let logBound9 := l + expBound3 * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + logBound9) + Δ + 1) + B + 1
  (P + 1) + (expBound3 + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (expBound3 + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + logBound9) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma nat_value_cast (P B Z absThetaBound W₁ k l δ d Δ c : ℕ) :
    ((natValue P B Z absThetaBound W₁ k l δ d Δ c : ℕ) : ℝ) = value2 P B Z absThetaBound W₁ k l δ d Δ c := by
  simp only [natValue, value2]
  push_cast
  ring

lemma value_mono {P B Z absThetaBound W₁ k l δ d Δ c P' B' Z' lUpper W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (hLogSumAddOneNonneg : 0 ≤ Z) (hLcNonneg : 0 ≤ absThetaBound) (hWOneNonneg : 0 ≤ W₁) (hKNonneg20 : 0 ≤ k)
    (hLNonneg26 : 0 ≤ l) (hDeltaNonneg : 0 ≤ δ) (hdNonneg : 0 ≤ d) (hBigDeltaNonneg : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (hDataZ : Z ≤ Z') (hL : absThetaBound ≤ lUpper) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    value2 P B Z absThetaBound W₁ k l δ d Δ c ≤ value2 P' B' Z' lUpper W₁' k' l' δ' d' Δ' c' := by
  have hPNonneg : 0 ≤ P' := hP0.trans hP
  have hBNonneg : 0 ≤ B' := hB0.trans hB
  have hZNonneg : 0 ≤ Z' := hLogSumAddOneNonneg.trans hDataZ
  have hLNonneg : 0 ≤ lUpper := hLcNonneg.trans hL
  have hWNonneg : 0 ≤ W₁' := hWOneNonneg.trans hW
  have hKNonneg : 0 ≤ k' := hKNonneg20.trans hk
  have hlNonneg : 0 ≤ l' := hLNonneg26.trans hl
  have hDeltaNonneg2 : 0 ≤ δ' := hDeltaNonneg.trans hδ
  have hdNonneg2 : 0 ≤ d' := hdNonneg.trans hd
  have hBigDeltaNonneg2 : 0 ≤ Δ' := hBigDeltaNonneg.trans hΔ
  have hcNonneg : 0 ≤ c' := hc0.trans hc
  simp only [value2]
  gcongr

lemma card_support_le_total_degree_succ_pow3 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma cone_coeff_abs_sum_le (𝒞 : Cone) {N : ℕ} (hs : 𝒞.HasComplexityAtMost N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hsProp, hEtaLe16, hPhiDegreeLt, _, _, _, hSpecBound, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (hSpecBound f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (card_support_le_total_degree_succ_pow3 (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (hSpecBound f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def coneValue (𝒞 : Cone) (P B Z absThetaBound shiftParam d K : ℕ) : ℝ :=
  value2 P B Z absThetaBound (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + shiftParam)) (Fintype.card 𝒞.Φ)

def bound (FP boundFn7 partitionValue boundSeq TranscendenceData : ℕ → ℕ) (N : ℕ) : ℕ :=
  natValue (FP N) (boundFn7 N) (partitionValue N) (boundSeq N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + TranscendenceData N)) N

lemma cone_value_le_bound {FP boundFn7 partitionValue boundSeq TranscendenceData : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.HasComplexityAtMost N) (hd : d ≤ N) (hK : K ≤ N) :
    coneValue 𝒞 (FP N) (boundFn7 N) (partitionValue N) (boundSeq N) (TranscendenceData N) d K ≤ bound FP boundFn7 partitionValue boundSeq TranscendenceData N := by
  have hCertProp := cone_coeff_abs_sum_le 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, hEtaLe16, hPhiDegreeLt, _, hsAux, hsExtra, hSpecBound, _⟩ := hs
  have hCoeffSumNonneg : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => hsAux j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N hEtaLe16
    omega
  have hDegSumLe : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (hSpecBound f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N hPhiDegreeLt)
  have hLogCoeffLe : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, nat_value_cast, coneValue]
  refine value_mono (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast hsExtra) hLogCoeffLe
    (by exact_mod_cast hDegSumLe) (by exact_mod_cast hd) ?_ (by exact_mod_cast hPhiDegreeLt)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma computable_bound {FP boundFn7 partitionValue boundSeq TranscendenceData : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable boundFn7) (hDataZ : Computable partitionValue) (hL : Computable boundSeq) (hD : Computable TranscendenceData) :
    Computable (bound FP boundFn7 partitionValue boundSeq TranscendenceData) := by
  have hAddComputable : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hPowComputable : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP boundFn7 partitionValue boundSeq TranscendenceData N
  simp only [bound, natValue]
  repeat' first
    | apply hAddComputable | apply hmul | apply hPowComputable | exact hP | exact hB | exact hDataZ | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma embedding_bounds_mono {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : AuxiliaryPointData 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.hasArchimedeanBounds C t y) :
    D.hasArchimedeanBounds C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, bMid, b₆, bLast⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (bLast φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, imported_bound_spec⟩ := bMid φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (imported_bound_spec v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, imported_bound_spec⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (imported_bound_spec f).trans h₁⟩

lemma logHeight_one_pair {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma auxiliary_height_bounds {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu baseConst8 : ℝ} (hB' : 0 ≤ B') (hOneLeH3 : B' < H')
    {N : ℕ} (hNPos24 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (hPlaceSpec2 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (hUHeight2 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (hLiouville2 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (baseConst8 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ baseConst8 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|baseConst8| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |baseConst8| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have hNNe : (N : L') ≠ 0 := by exact_mod_cast hNPos24.ne'
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hNPos24
  have hLogNLe : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp hNPos]; exact hN2
  set G : L' := (N : L') / s' with hG
  have hGNe : G ≠ 0 := div_ne_zero hNNe hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have hNormUpper : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := hPlaceSpec2 φ
    rw [hnorm, div_le_iff₀ hNPos]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := norm_le_exp_of_log_le (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have hNormLower : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := hPlaceSpec2 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ hNPos]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := exp_le_norm_of_le_log (by linarith) h1
  obtain ⟨A, hA1, hA2, hAProp⟩ := hLiouville2 (fun f => u f / G) (B' + 1) (fun φ => by simpa using hNormLower φ)
    (fun φ f => (hNormUpper φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (log_height_nat_cast_le_of_ne_zero N hNPos24.ne').trans (mul_le_mul_of_nonneg_left hLogNLe hn)
  have hHeightSU : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine logHeight_le_of_integral_bound (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := hPlaceSpec2 φ
    exact norm_le_exp_of_log_le (h2 f)
  have hHeightQuot : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (hHeightSU f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, hGNe, ?_, fun φ => ⟨hNormLower φ, hNormUpper φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : baseConst8 * (B' + 1 + 1) ≤ |baseConst8| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [logHeight_one_pair]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := hPlaceSpec2 φ₀
    have hSUNe : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul hSUNe
    have hHeightS : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (hHeightSU f) (hUHeight2 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN hHeightS
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [logHeight_one_pair]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => hHeightQuot f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have hSumNonneg : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ baseConst8 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := hAProp f
      _ ≤ |baseConst8| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hSumNonneg
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

end ConeHeightBounds

end ArithmeticCore.AbelianHeights2
