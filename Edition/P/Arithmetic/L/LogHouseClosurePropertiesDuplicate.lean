/- Reading edition
A second copy of the log house closure development, establishing subadditivity, negation
invariance, nonnegativity, multiplicative log norm and integer evaluations through
embedding-wise bounds on the house.
-/

import P.Arithmetic.A.AbcHeightStatementsSubset
import P.Arithmetic.M.MonomialBoundsAndIntegralNorms

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination

namespace HeightLemmas3
variable {F : Type} [Field F] [NumberField F]

theorem norm_embedding_le_house4 (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem house_le_of_embeddings_le (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem card_algHom_eq_finrank : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem one_le_abs_norm_of_ne_zero2 (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem prod_embedding_norm_eq_abs_norm2 (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem logHouse_mul_le2 (x y : 𝓞 F) : logHouse (x * y) ≤ logHouse x + logHouse y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine house_le_of_embeddings_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (norm_embedding_le_house4 _ φ) (norm_embedding_le_house4 _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold logHouse
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem logHouse_add_le2 (x y : 𝓞 F) : logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine house_le_of_embeddings_le _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (norm_embedding_le_house4 _ φ) (norm_embedding_le_house4 _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤
      max (logHouse x) (logHouse y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc logHouse (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (logHouse x) (logHouse y) + 1 := by linarith

theorem log_house_neg (x : 𝓞 F) : logHouse (-x) = logHouse x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold logHouse
  rw [this]

theorem logHouse_le_of_mul2 (x y : 𝓞 F) (hy : y ≠ 0) :
    logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y := by
  classical
  have hOneLeMaxHouse : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := prod_embedding_norm_eq_abs_norm2 y
  have hN1 := one_le_abs_norm_of_ne_zero2 y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have hProdOtherNormsLe : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (norm_embedding_le_house4 (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              card_algHom_eq_finrank]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (norm_embedding_le_house4 _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ,
          ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' hProdOtherNormsLe (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hOneLeMaxHouse)) (house_le_of_embeddings_le _ hB key)
  have hFinrankPos : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc logHouse x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1
        (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub hFinrankPos,
            Nat.cast_one]
        rfl

theorem logNorm_nonneg_and_le (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ logNorm2 x ∧ logNorm2 x ≤ finrank ℚ F * logHouse x := by
  have h1 := one_le_abs_norm_of_ne_zero2 x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (integer_log_height_norm_le x)⟩
  unfold logNorm2 integerLogHeight
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem logNorm_mul (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : logNorm2 (x * y) =
    logNorm2 x + logNorm2 y := by
  have h1 := one_le_abs_norm_of_ne_zero2 x hx
  have h2 := one_le_abs_norm_of_ne_zero2 y hy
  unfold logNorm2
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem log_house_int_cast (n : ℤ) : logHouse (n : 𝓞 F) = integerLogHeight n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    house_le_of_embeddings_le _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have hEmbeddingsNonempty : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, card_algHom_eq_finrank]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := hEmbeddingsNonempty
  have hAbsCastLeHouse : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := norm_embedding_le_house4 (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold logHouse integerLogHeight
  rw [le_antisymm hle' hAbsCastLeHouse]

theorem logNorm_intCast (n : ℤ) : logNorm2 (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold logNorm2
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end HeightLemmas3

theorem log_house_norm_properties : LogHouseNormProperties := by
  intro F _ _ x y
  exact ⟨HeightLemmas3.logHouse_mul_le2 x y, HeightLemmas3.logHouse_add_le2 x y, HeightLemmas3.log_house_neg x,
      logHouse_nonneg2 x,
    fun hy => HeightLemmas3.logHouse_le_of_mul2 x y hy, fun hx => HeightLemmas3.logNorm_nonneg_and_le x hx,
    fun hx hy => HeightLemmas3.logNorm_mul x y hx hy,
    fun n => ⟨HeightLemmas3.log_house_int_cast n, HeightLemmas3.logNorm_intCast n⟩⟩

end ArithmeticCore.F
