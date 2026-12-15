/- Reading edition
Constructs an additive valuation from a nonarchimedean norm and extends an inertia
automorphism to an algebraically closed field while preserving valuation and acting
trivially on residues.
-/

module
public import P.Consequences.I.InertiaAutomorphismCompletionModelPart3
public import P.Consequences.I.InertiaExtensionFixingRootsOfUnity
public import P.Consequences.S.SpectralNormIsometryInvariance
public import P.Consequences.U.UltrametricRootOfUnityApproximation


@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section FieldExtensions6

variable {Ω : Type} [Field Ω] (N : Ω → ℝ) (c : ℝ)

private noncomputable def negLogAddValuation2 (hc : 1 < c) (h1 : N 1 = 1)
    (hpos : ∀ z, z ≠ 0 → 0 < N z) (hmul : ∀ x y, N (x * y) = N x * N y)
    (hUltrametric3 : ∀ x y, N (x + y) ≤ max (N x) (N y)) : AddValuation Ω (WithTop ℝ) :=
  AddValuation.of (fun z => if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ))
    (by simp) (by simp [h1])
    (by
      intro x y
      by_cases hxy : x + y = 0
      · simp [hxy]
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, hxy, ↓reduceIte]
      rw [← WithTop.coe_min, WithTop.coe_le_coe, min_le_iff]
      rcases le_total (N x) (N y) with h | h
      · right
        have := hUltrametric3 x y
        rw [max_eq_right h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this)
      · left
        have := hUltrametric3 x y
        rw [max_eq_left h] at this
        exact neg_le_neg (Real.logb_le_logb_of_le hc (hpos _ hxy) this))
    (by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      simp only [hx, hy, mul_eq_zero, or_self, ↓reduceIte, hmul]
      rw [Real.logb_mul (hpos x hx).ne' (hpos y hy).ne', neg_add, WithTop.coe_add])

private lemma neg_log_add_valuation_apply2 {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {hUltrametric3 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (z : Ω) :
    negLogAddValuation2 N c hc h1 hpos hmul hUltrametric3 z =
      if z = 0 then ⊤ else ((-Real.logb c (N z) : ℝ) : WithTop ℝ) :=
  rfl

private lemma neg_log_add_valuation_of_ne_zero {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {hUltrametric3 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : z ≠ 0) :
    negLogAddValuation2 N c hc h1 hpos hmul hUltrametric3 z = ((-Real.logb c (N z) : ℝ) : WithTop ℝ) := by
  simp only [neg_log_add_valuation_apply2, hz, ↓reduceIte]

private lemma valuation_pos_of_norm_lt_one {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {hUltrametric3 : ∀ x y, N (x + y) ≤ max (N x) (N y)} {z : Ω} (hz : N z < 1) :
    0 < negLogAddValuation2 N c hc h1 hpos hmul hUltrametric3 z := by
  by_cases h : z = 0
  · simp only [neg_log_add_valuation_apply2, h, ↓reduceIte]
    exact WithTop.coe_lt_top 0
  rw [neg_log_add_valuation_of_ne_zero N c h, ← WithTop.coe_zero, WithTop.coe_lt_coe, neg_pos]
  exact Real.logb_neg hc (hpos z h) hz

private lemma norm_le_one_of_valuation_nonneg {hc : 1 < c} {h1 : N 1 = 1}
    {hpos : ∀ z, z ≠ 0 → 0 < N z} {hmul : ∀ x y, N (x * y) = N x * N y}
    {hUltrametric3 : ∀ x y, N (x + y) ≤ max (N x) (N y)} (h0 : N 0 = 0) {z : Ω}
    (hz : 0 ≤ negLogAddValuation2 N c hc h1 hpos hmul hUltrametric3 z) : N z ≤ 1 := by
  by_cases h : z = 0
  · rw [h, h0]
    exact zero_le_one
  rw [neg_log_add_valuation_of_ne_zero N c h, ← WithTop.coe_zero, WithTop.coe_le_coe, neg_nonneg] at hz
  exact (Real.logb_nonpos_iff hc (hpos z h)).1 hz

end FieldExtensions6

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem exists_alg_closed_inertia_lift {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt2 w σ) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra L Ω)
      (ν : AddValuation Ω (WithTop ℝ)) (σ' : Ω ≃+* Ω),
      (∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((projectiveVanishingOrder w y : ℝ) : WithTop ℝ)) ∧
      (∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y)) ∧
      (∀ z, ν (σ' z) = ν z) ∧ ∀ z, 0 ≤ ν z → 0 < ν (σ' z - z) := by
  obtain ⟨K, _, _, _, _, c, q, restrictHom, hc, hnorm, hSigmaBase, hiso, hBounds, ⟨n, hn, hper⟩, hq, hFrob⟩ :=
    exists_complete_field_inertia_model hσ
  obtain ⟨σ', hσ', hfix⟩ := exists_extension_fixing_unit_roots hiso hBounds hn hper
  let _ : Algebra L (AlgebraicClosure K) :=
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap L K)).toAlgebra
  have h0 : spectralNorm K (AlgebraicClosure K) 0 = 0 := spectralNorm_zero
  have h1 : spectralNorm K (AlgebraicClosure K) 1 = 1 := spectralNorm_one
  have hpos : ∀ z : AlgebraicClosure K, z ≠ 0 → 0 < spectralNorm K (AlgebraicClosure K) z :=
    fun z hz => spectralNorm_zero_lt hz (Algebra.IsAlgebraic.isAlgebraic z)
  have hmul : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x * y) =
      spectralNorm K (AlgebraicClosure K) x * spectralNorm K (AlgebraicClosure K) y :=
    fun x y => spectralAlgNorm_mul x y
  have hUltrametric3 : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x + y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) :=
    isNonarchimedean_spectralNorm
  have hsub : ∀ x y : AlgebraicClosure K, spectralNorm K (AlgebraicClosure K) (x - y) ≤
      max (spectralNorm K (AlgebraicClosure K) x) (spectralNorm K (AlgebraicClosure K) y) := by
    intro x y
    rw [sub_eq_add_neg, ← spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic y)]
    exact hUltrametric3 x (-y)
  have hSpectralNormInvariant : ∀ z, spectralNorm K (AlgebraicClosure K) (σ' z) = spectralNorm K (AlgebraicClosure K) z :=
    spectralNorm_map_of_isometric_lift hiso σ' hσ'
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance,
    negLogAddValuation2 (spectralNorm K (AlgebraicClosure K)) c hc h1 hpos hmul hUltrametric3, σ', ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [neg_log_add_valuation_of_ne_zero _ c ((map_ne_zero _).2 hy)]
    have hy' : spectralNorm K (AlgebraicClosure K) (algebraMap L (AlgebraicClosure K) y) =
        c ^ (-projectiveVanishingOrder w y) := by
      change spectralNorm K (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) = _
      rw [spectralNorm_extends, hnorm y hy]
    rw [hy', ← Real.rpow_intCast, Real.logb_rpow (by linarith) hc.ne', Int.cast_neg, neg_neg]
  · intro y
    change σ' (algebraMap K (AlgebraicClosure K) (algebraMap L K y)) =
      algebraMap K (AlgebraicClosure K) (algebraMap L K (σ y))
    rw [hσ', hSigmaBase]
  · intro z
    by_cases hz : z = 0
    · rw [hz, map_zero]
    rw [neg_log_add_valuation_of_ne_zero _ c hz, neg_log_add_valuation_of_ne_zero _ c ((map_ne_zero σ').2 hz), hSpectralNormInvariant]
  · intro z hz
    have hZBound := norm_le_one_of_valuation_nonneg _ c h0 hz
    apply valuation_pos_of_norm_lt_one
    rcases integral_small_or_close_to_unit_root hq hFrob hZBound with h | ⟨m, ζ, hm, hζ, hNormLt14⟩
    · calc spectralNorm K (AlgebraicClosure K) (σ' z - z)
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' z)) (spectralNorm K (AlgebraicClosure K) z) :=
            hsub _ _
        _ < 1 := by rw [hSpectralNormInvariant, max_self]; exact h
    · have hSigmaSubShift : σ' z - z = σ' (z - ζ) - (z - ζ) := by
        rw [map_sub, hfix m ζ hm hζ]
        ring
      rw [hSigmaSubShift]
      calc spectralNorm K (AlgebraicClosure K) (σ' (z - ζ) - (z - ζ))
          ≤ max (spectralNorm K (AlgebraicClosure K) (σ' (z - ζ)))
              (spectralNorm K (AlgebraicClosure K) (z - ζ)) := hsub _ _
        _ < 1 := by rw [hSpectralNormInvariant, max_self]; exact hNormLt14

end ArithmeticResults
