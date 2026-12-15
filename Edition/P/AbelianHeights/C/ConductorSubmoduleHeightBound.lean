/- Reading edition
Shows the form conductor is a submodule over the integers and uses archimedean and
nonarchimedean bounds to derive a logarithmic height bound for the conductor ideal.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions
public import P.AbelianHeights.C.CommonNumberFieldExtensions
public import P.AbelianHeights.F.FractionalIdealNormEstimates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2

open NumberField IsDedekindDomain Module Height

namespace heightBoundOfLocalArchBounds

section Approximation3

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem regular_on_zero (O : Set K) : RegularOn2 L O (0 : ⋀[K]^g Ω[K⁄L]) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

theorem add5 {O : Set K} {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn2 L O ω₁)
    (h₂ : RegularOn2 L O ω₂) : RegularOn2 L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem smul_of_mem {O : Set K} (hO : ∀ x ∈ O, ∀ y ∈ O, x * y ∈ O) {t : K} (ht : t ∈ O)
    {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn2 L O ω) : RegularOn2 L O (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨hO _ ht _ (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem mem_formConductor_iff {R : Type} [CommRing R] [Algebra R L] {ω : ⋀[K]^g Ω[K⁄L]} {c : L} :
    c ∈ smoothMultipliers2 L R ω ↔ ∀ O, IsSmoothPlace2 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
      RegularOn2 L O (algebraMap L K c • ω) :=
  Iff.rfl

end Approximation3

variable (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] {g : ℕ}

def smoothMultiplierSubmodule (ω : ⋀[K']^g Ω[K'⁄L']) : Submodule (𝓞 L') L' where
  carrier := smoothMultipliers2 L' (𝓞 L') ω
  zero_mem' := mem_formConductor_iff.mpr fun O _ _ => by
    rw [map_zero, zero_smul]
    exact regular_on_zero _
  add_mem' := fun {c₁ c₂} h₁ h₂ => mem_formConductor_iff.mpr fun O hO hR => by
    rw [map_add, add_smul]
    exact add5 (mem_formConductor_iff.mp h₁ O hO hR) (mem_formConductor_iff.mp h₂ O hO hR)
  smul_mem' := fun r {c} h => mem_formConductor_iff.mpr fun O hO hR => by
    rw [Algebra.smul_def, map_mul, mul_smul]
    exact smul_of_mem (fun x hx y hy => O.mul_mem hx hy) (hR r) (mem_formConductor_iff.mp h O hO hR)

end heightBoundOfLocalArchBounds

open heightBoundOfLocalArchBounds in
public theorem formIdeal_height_bound : heightBoundOfLocalArchBounds := by
  intro g L K ι _ _ _ _ _ m y a N b hy ha hN hb _ hCondA hCondB hCondC
  classical
  obtain ⟨n, hn, y', hy'⟩ : ∃ n : ℕ, n ≠ 0 ∧ ∃ y' : ι → 𝓞 L, ∀ i, (y' i : L) = n * y i := by
    have halg : ∀ i, IsAlgebraic ℤ (y i) := fun i =>
      (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (.of_finite ℚ (y i))
    have hint : ∀ i, IsIntegral ℤ ((∏ j, Algebra.natDenominator (y j)) • y i) := fun i =>
      Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    exact ⟨_, Finset.prod_ne_zero_iff.mpr fun i _ => (halg i).natDenominator_ne_zero,
      fun i => ⟨_, hint i⟩, fun i => nsmul_eq_mul _ _⟩
  have hnCast : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hNCast : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hyNe : y' ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    refine Function.ne_iff.mpr ⟨i, fun h => hi ?_⟩
    have h' : (n : L) * y i = 0 := by
      rw [← hy' i, h]
      simp
    exact (mul_eq_zero.mp h').resolve_left hnCast
  have hx0 : a * n ^ 2 * N ≠ 0 := mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hnCast)) hNCast
  set D : ℕ := finrank ℚ L with hD
  have hDPos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ∀ t : ℝ, ∑ _s : L →+* ℂ, t = D * t := fun t => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have hH : logHeight (fun i => (y' i : L)) = logHeight y := by
    rw [show (fun i => (y' i : L)) = (n : L) • y from funext fun i => by simp [hy' i],
      logHeight_smul_eq_logHeight y hnCast]
  have hnorm : ∀ (s : L →+* ℂ) (z : L), ‖s (n * z)‖ = n * ‖s z‖ := fun s z => by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have hA : ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y' i : L)‖) =
      D * Real.log n + ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) := by
    rw [← hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hy', hnorm]
    rw [← Real.mul_iSup_of_nonneg (Nat.cast_nonneg n), Real.log_mul (Nat.cast_ne_zero.mpr hn)
      (iSup_norm_pos hy s).ne']
  have hLogNorm : Real.log |((Algebra.norm ℚ (a * n ^ 2 * N) : ℚ) : ℝ)| =
      ∑ s : L →+* ℂ, Real.log ‖s a‖ + 2 * D * Real.log n + D * Real.log N := by
    rw [log_abs_norm_eq_sum_log hx0]
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have e : ∀ s : L →+* ℂ, Real.log ‖s (a * n ^ 2 * N)‖ = Real.log ‖s a‖ + 2 * Real.log n + Real.log N := fun s => by
      have hsa : ‖s a‖ ≠ 0 := (norm_pos_iff.mpr ((map_ne_zero s).mpr ha)).ne'
      rw [map_mul, map_mul, map_pow, map_natCast, map_natCast, norm_mul, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_natCast, Real.log_mul (mul_ne_zero hsa (pow_ne_zero _ hn'.ne')) hN'.ne',
        Real.log_mul hsa (pow_ne_zero _ hn'.ne'), Real.log_pow]
      push_cast
      ring
    simp only [e, Finset.sum_add_distrib, hcard]
    ring
  have hApplied := log_absNorm_span_eq hyNe
  have hLogSumLe : ∑ s : L →+* ℂ, Real.log ‖s a‖ - 2 * ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖) + D * Real.log b ≤
      ∑ s : L →+* ℂ, Real.log (m.archSqNorm2 s).toReal / 2 := by
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hCondC s
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard] at this
    exact this
  obtain ⟨L₁, _, _, a₀, hPQ⟩ := Eventually2.and7 hCondA hCondB
  refine ⟨L₁, inferInstance, inferInstance, a₀, fun L' K' _ _ _ _ _ b₀ hc => ?_⟩
  obtain ⟨⟨c₀, hc₀, hC0Ne⟩, hS⟩ := hPQ L' K' b₀ hc
  letI : Algebra L L' := (b₀.comp a₀).toAlgebra
  have hj : algebraMap L L' = b₀.comp a₀ := rfl
  have hAlgComp : (algebraMap L' K').comp (b₀.comp a₀) = (algebraMap K K').comp (algebraMap L K) := hc.1.symm
  have hNeBot : smoothMultiplierSubmodule L' K' (m.formIn2 L' K') ≠ ⊥ := fun h =>
    hC0Ne ((Submodule.eq_bot_iff _).mp h c₀ hc₀)
  have hM : ∀ c ∈ smoothMultiplierSubmodule L' K' (m.formIn2 L' K'), ∀ w : HeightOneSpectrum (𝓞 L'), ∃ i,
      w.valuation L' (c * algebraMap L L' (a * n ^ 2 * N)) ≤ w.valuation L' (algebraMap L L' (y' i)) ^ 2 := by
    intro c hc w
    obtain ⟨i, hi⟩ := hS c hc (b₀.comp a₀) hAlgComp w
    refine ⟨i, ?_⟩
    have e₁ : c * algebraMap L L' (a * n ^ 2 * N) = c * (b₀.comp a₀) (a * N) * algebraMap L L' n ^ 2 := by
      rw [hj]
      simp only [map_mul, map_pow]
      ring
    have e₂ : algebraMap L L' (y' i) = (b₀.comp a₀) (y i) * algebraMap L L' n := by
      rw [hy' i, map_mul, mul_comm, hj]
    rw [e₁, e₂, map_mul (w.valuation L') (c * _), map_mul (w.valuation L') ((b₀.comp a₀) (y i)), mul_pow,
      map_pow]
    gcongr
  obtain ⟨I, hI0, hIM, hIProp⟩ := exists_ideal_norm_lower_bound hyNe hx0 _ hNeBot hM
  refine ⟨I, hI0, congrArg (fun S : Submodule (𝓞 L') L' => (S : Set L')) hIM, ?_⟩
  have hfin : (finrank ℚ L' : ℝ) = D * finrank L L' := by
    rw [hD, ← Module.finrank_mul_finrank ℚ L L']
    push_cast
    ring
  have hRelRankPos : (0 : ℝ) < finrank L L' := Nat.cast_pos.mpr Module.finrank_pos
  set A := ∑ s : L →+* ℂ, Real.log (⨆ i, ‖s (y i)‖)
  set logNormSum := ∑ s : L →+* ℂ, Real.log ‖s a‖
  have hX : (2 * A - 2 * logHeight y - logNormSum - D * Real.log N) / D ≤
      Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' := by
    rw [hfin, div_le_div_iff₀ hDPos (mul_pos hDPos hRelRankPos)]
    rw [hApplied, hA, hH, hLogNorm] at hIProp
    nlinarith
  have hY : (logNormSum - 2 * A + D * Real.log b) / D ≤ (∑ s : L →+* ℂ, Real.log (m.archSqNorm2 s).toReal / 2) / D :=
    div_le_div_of_nonneg_right hLogSumLe hDPos.le
  have key : (2 * A - 2 * logHeight y - logNormSum - D * Real.log N) / D + (logNormSum - 2 * A + D * Real.log b) / D =
      -(2 * logHeight y / D + Real.log N - Real.log b) := by
    field_simp
    ring
  linarith

end ArithmeticCore.AbelianHeights2.Neron2
