/- Reading edition
Uses a small primitive algebraic integer and approximation in the mixed embedding to
approximate prescribed nonnegative values at every infinite place.
-/

module
public import P.Roth.D.DiscriminantControlledArithmeticBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Module
open scoped IntermediateField NNReal ENNReal Classical

theorem minkowskiBound_one_le2 (F : Type) [Field F] [NumberField F] :
    minkowskiBound F ↑1 ≤
      ((NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ finrank ℚ F : ℝ≥0) : ℝ≥0∞) := by
  have hK : |discr F| ≤ (((discr F).natAbs : ℕ) : ℤ) := by simp
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank,
    volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt ((discr F).natAbs : ℝ≥0) : ℝ≥0∞) =
      (1 : ℝ≥0∞) * NNReal.sqrt ((discr F).natAbs : ℝ≥0) by rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rwa [← NNReal.coe_le_coe, coe_nnnorm, Int.norm_eq_abs, ← Int.cast_abs,
      NNReal.coe_natCast, ← Int.cast_natCast, Int.cast_le]

theorem exists_small_primitive_integer (F : Type) [Field F] [NumberField F] :
    ∃ a : 𝓞 F, ℚ⟮(a : F)⟯ = ⊤ ∧ ∀ w : InfinitePlace F,
      w (a : F) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
  set B : ℝ≥0 := NNReal.sqrt ((discr F).natAbs : ℝ≥0) * 2 ^ finrank ℚ F + 1 with hB
  have hlt : minkowskiBound F ↑1 < (B : ℝ≥0∞) := by
    refine (minkowskiBound_one_le2 F).trans_lt ?_
    rw [hB, ENNReal.coe_lt_coe]
    exact lt_add_one _
  have hBEq : (B : ℝ) = Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 1 := by
    rw [hB, NNReal.coe_add, NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_pow, NNReal.coe_natCast,
      Nat.cast_natAbs, Int.cast_abs, NNReal.coe_one, NNReal.coe_ofNat]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [hBEq]
    have : 0 ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F := by positivity
    linarith
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨a, ha, hle⟩ := exists_primitive_element_lt_of_isReal F hw₀ (B := B)
      (hlt.trans_le (by
        calc (B : ℝ≥0∞) = 1 * B := by rw [one_mul]
          _ ≤ convexBodyLTFactor F * B := by gcongr; exact_mod_cast one_le_convexBodyLTFactor F))
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hle w).le
    rw [NNReal.coe_max, NNReal.coe_one, max_eq_left hB1, hBEq] at h1
    linarith
  · obtain ⟨a, ha, hle⟩ := exists_primitive_element_lt_of_isComplex F hw₀ (B := B)
      (hlt.trans_le (by
        calc (B : ℝ≥0∞) = 1 * B := by rw [one_mul]
          _ ≤ convexBodyLT'Factor F * B := by gcongr; exact_mod_cast one_le_convexBodyLT'Factor F))
    refine ⟨a, ha, fun w => ?_⟩
    have h1 := (hle w).le
    have hs : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ 1 + B := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith [hBEq]

theorem exists_integer_near_of_primitive (F : Type) [Field F] [NumberField F] (a : 𝓞 F)
    (ha : ℚ⟮(a : F)⟯ = ⊤) (H : ℝ) (hH : 1 ≤ H) (hGeneratorBound : ∀ w : InfinitePlace F, w (a : F) ≤ H)
    (y : mixedSpace F) :
    ∃ θ : 𝓞 F, ‖y - mixedEmbedding F (θ : F)‖ ≤ finrank ℚ F * H ^ (finrank ℚ F - 1) := by
  set n := (minpoly ℚ (a : F)).natDegree with hn
  have hnd : n = finrank ℚ F := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (a : F)).1 ha
  set v : Fin n → mixedSpace F := fun i => mixedEmbedding F ((a : F) ^ (i : ℕ)) with hWitness
  have hLinIndep := linearIndependent_pow (K := ℚ) (a : F)
  have hCardEq : Fintype.card (Fin n) = finrank ℚ F := by simp [hnd]
  have hSpanTop := hLinIndep.span_eq_top_of_card_eq_finrank' hCardEq
  let bQ : Basis (Fin n) ℚ F := Basis.mk hLinIndep hSpanTop.ge
  have hmem : ∀ f : F, mixedEmbedding F f ∈ Submodule.span ℝ (Set.range v) := by
    intro f
    rw [← bQ.sum_repr f, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_⟩)
    simp [bQ, hWitness, Basis.mk_apply]
  have hTopLeSpan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← (latticeBasis F).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [latticeBasis_apply]
    exact hmem _
  have hcard : Fintype.card (Fin n) = finrank ℝ (mixedSpace F) := by
    rw [Fintype.card_fin, mixedEmbedding.finrank, hnd]
  let b : Basis (Fin n) ℝ (mixedSpace F) :=
    Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hTopLeSpan hcard) hTopLeSpan
  have hb : ∀ i, b i = v i := by
    intro i; simp [b, Basis.mk_apply]
  refine ⟨∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ), ?_⟩
  have hθ : mixedEmbedding F ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, (⌊b.repr y i⌋ : ℝ) • v i := by
    have hc : ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
        ∑ i, ⌊b.repr y i⌋ • (a : F) ^ (i : ℕ) := by
      simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, map_pow]
    rw [hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul ℝ]
  have hdiff : y - mixedEmbedding F ((∑ i, ⌊b.repr y i⌋ • a ^ (i : ℕ) : 𝓞 F) : F) =
      ∑ i, Int.fract (b.repr y i) • v i := by
    rw [hθ]
    calc y - ∑ i, (⌊b.repr y i⌋ : ℝ) • v i
        = ∑ i, b.repr y i • b i - ∑ i, (⌊b.repr y i⌋ : ℝ) • v i := by rw [b.sum_repr y]
      _ = ∑ i, Int.fract (b.repr y i) • v i := by
        simp_rw [hb, ← Finset.sum_sub_distrib, ← sub_smul, Int.self_sub_floor]
  rw [hdiff]
  have hNormLe : ∀ i : Fin n, ‖v i‖ ≤ H ^ (finrank ℚ F - 1) := by
    intro i
    rw [hWitness, norm_eq_sup'_normAtPlace]
    refine Finset.sup'_le _ _ fun w _ => ?_
    rw [normAtPlace_apply, map_pow]
    calc w (a : F) ^ (i : ℕ) ≤ H ^ (i : ℕ) := pow_le_pow_left₀ (apply_nonneg _ _) (hGeneratorBound w) _
      _ ≤ H ^ (finrank ℚ F - 1) := pow_le_pow_right₀ hH (by have := i.isLt; omega)
  calc ‖∑ i, Int.fract (b.repr y i) • v i‖ ≤ ∑ i, ‖Int.fract (b.repr y i) • v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, H ^ (finrank ℚ F - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [_root_.norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
        calc Int.fract (b.repr y i) * ‖v i‖ ≤ 1 * ‖v i‖ :=
              mul_le_mul_of_nonneg_right (Int.fract_lt_one _).le (norm_nonneg _)
          _ ≤ H ^ (finrank ℚ F - 1) := by rw [one_mul]; exact hNormLe i
    _ = finrank ℚ F * H ^ (finrank ℚ F - 1) := by simp [hnd]

theorem primitive_bound_le_exp_discLog (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) * (Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) ^ (finrank ℚ F - 1) ≤
      Real.exp (discriminantHeightBound F (finrank ℚ F)) := by
  set d := finrank ℚ F with hd
  have hOneLeD : 1 ≤ d := Module.finrank_pos
  set N : ℝ := |(discr F : ℝ)| with hN
  have hN1 : 1 ≤ N := by
    have h0 : (discr F : ℤ) ≠ 0 := discr_ne_zero F
    rw [hN, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  set E : ℝ := Real.exp 1 * N with hE
  have hTwoLeExp : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hTwoLeE : 2 ≤ E := by rw [hE]; nlinarith
  have hOneLeE : 1 ≤ E := by linarith
  have hExpEq : Real.exp (discriminantHeightBound F d) = E ^ discriminantHeightConstant d := by
    have hNPos : (0 : ℝ) < N := by linarith
    simp only [discriminantHeightBound, Real.exp_nat_mul, Real.exp_add, ← hN, Real.exp_log hNPos, hE]
  rw [hExpEq]
  have hsq : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hPowLe : (2 : ℝ) ^ d ≤ E ^ d := pow_le_pow_left₀ (by norm_num) hTwoLeE d
  have hH : Real.sqrt N * 2 ^ d + 2 ≤ E ^ (d + 2) := by
    have h2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hOneLeD
    have hNLeE : N ≤ E := by rw [hE]; nlinarith
    have hs0 := Real.sqrt_nonneg N
    calc Real.sqrt N * 2 ^ d + 2 ≤ N * 2 ^ d + N * 2 ^ d := by nlinarith
      _ = 2 * (N * 2 ^ d) := by ring
      _ ≤ E * (E * E ^ d) := by
          apply mul_le_mul hTwoLeE _ (by positivity) (by linarith)
          exact mul_le_mul hNLeE hPowLe (by positivity) (by linarith)
      _ = E ^ (d + 2) := by ring
  have hDLePow : (d : ℝ) ≤ E ^ d := by
    have : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hExpLeKappa : d + (d + 2) * (d - 1) ≤ discriminantHeightConstant d := by
    unfold discriminantHeightConstant
    calc d + (d + 2) * (d - 1) ≤ d + (d + 2) * d := by gcongr; exact Nat.sub_le d 1
      _ ≤ 16 * (d + 1) ^ 2 := by nlinarith
  calc (d : ℝ) * (Real.sqrt N * 2 ^ d + 2) ^ (d - 1) ≤ E ^ d * (E ^ (d + 2)) ^ (d - 1) :=
        mul_le_mul hDLePow (pow_le_pow_left₀ (by positivity) hH _) (by positivity) (by positivity)
    _ = E ^ (d + (d + 2) * (d - 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ E ^ discriminantHeightConstant d := pow_le_pow_right₀ hOneLeE hExpLeKappa

theorem infinite_place_magnitude_approximation : InfinitePlaceMagnitudeApproximation := by
  intro d F _ _ hd x hx
  subst hd
  obtain ⟨a, ha, hGeneratorBound⟩ := exists_small_primitive_integer F
  have hOneLeBound : (1 : ℝ) ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2 := by
    have := Real.sqrt_nonneg |(discr F : ℝ)|
    have : (0 : ℝ) ≤ 2 ^ finrank ℚ F := by positivity
    nlinarith
  let y : mixedSpace F := (fun w => x w.1, fun w => (x w.1 : ℂ))
  obtain ⟨θ, hθ⟩ := exists_integer_near_of_primitive F a ha _ hOneLeBound hGeneratorBound y
  refine ⟨θ, fun w => ?_⟩
  have key : |w (θ : F) - x w| ≤ ‖y - mixedEmbedding F (θ : F)‖ := by
    rcases w.isReal_or_isComplex with hw | hw
    · have h1 : ‖(y - mixedEmbedding F (θ : F)).1 ⟨w, hw⟩‖ ≤ ‖y - mixedEmbedding F (θ : F)‖ :=
        (norm_le_pi_norm _ _).trans (norm_fst_le _)
      have h2 : (y - mixedEmbedding F (θ : F)).1 ⟨w, hw⟩ = x w - embedding_of_isReal hw (θ : F) := by
        simp [y]
      rw [h2] at h1
      rw [← norm_embedding_of_isReal hw, ← abs_of_nonneg (hx w), ← Real.norm_eq_abs (x w)]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans h1)
    · have h1 : ‖(y - mixedEmbedding F (θ : F)).2 ⟨w, hw⟩‖ ≤ ‖y - mixedEmbedding F (θ : F)‖ :=
        (norm_le_pi_norm _ _).trans (norm_snd_le _)
      have h2 : (y - mixedEmbedding F (θ : F)).2 ⟨w, hw⟩ = (x w : ℂ) - w.embedding (θ : F) := by
        simp [y]
      rw [h2] at h1
      have h3 : ‖(x w : ℂ)‖ = x w := by rw [Complex.norm_real, Real.norm_of_nonneg (hx w)]
      rw [← norm_embedding_eq w, ← h3]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans h1)
  exact key.trans (hθ.trans (primitive_bound_le_exp_discLog F))

end ArithmeticCore.Roth2.Subspace2
