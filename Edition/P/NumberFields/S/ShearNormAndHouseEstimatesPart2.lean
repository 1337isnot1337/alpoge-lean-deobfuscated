/- Reading edition
Bounds each scaled local coordinate by the Euclidean shear norm and controls simultaneous
multiplication of both inputs by the multiplier’s house.
-/

import P.NumberFields.M.MixedEmbeddingPairAndTracePairingPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem mixed_euclidean_norm_sq (m : mixedSpace F) :
    ‖(euclidean.toMixed F).symm m‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, ‖m.1 w‖ ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖m.2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]

private theorem norm_at_place_le_euclidean_norm (m : mixedSpace F) (w : InfinitePlace F) :
    normAtPlace w m ≤ ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (normAtPlace_nonneg w m) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mixed_euclidean_norm_sq]
  by_cases hw : w.IsReal
  · rw [normAtPlace_apply_of_isReal hw]
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsReal} => ‖m.1 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw⟩)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [normAtPlace_apply_of_isComplex hw']
    exact (Finset.single_le_sum (f := fun v : {w : InfinitePlace F // w.IsComplex} => ‖m.2 v‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ ⟨w, hw'⟩)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private theorem mixed_mul_norm_le_of_place_bounds (y m : mixedSpace F) {h : ℝ} (hh : 0 ≤ h)
    (hy : ∀ w, normAtPlace w y ≤ h) :
    ‖(euclidean.toMixed F).symm (y * m)‖ ≤ h * ‖(euclidean.toMixed F).symm m‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, mixed_euclidean_norm_sq, mixed_euclidean_norm_sq, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ => ?_) (Finset.sum_le_sum fun w _ => ?_)
  · rw [Prod.fst_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isReal w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)
  · rw [Prod.snd_mul, Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((normAtPlace_apply_of_isComplex w.2 y).symm.le.trans (hy w.1)) 2) (sq_nonneg _)

private theorem component_norms_le_pair_norm (u v : euclidean.mixedSpace F) :
    ‖u‖ ≤ ‖(WithLp.toLp 2 (u, v) : EuclideanMixedPair F)‖ ∧ ‖v‖ ≤ ‖(WithLp.toLp 2 (u, v) : EuclideanMixedPair F)‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v) : EuclideanMixedPair F)
  change _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 at h
  constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_ <;> rw [h]
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem scaled_place_max_le_shear_norm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (a b : F) (w : InfinitePlace F) :
    max (ε * w a) (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε) ≤ ‖shearedMixedEmbedding F x ε (a, b)‖ := by
  simp only [shearedMixedEmbedding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine max_le ?_ ?_
  · calc ε * w a = normAtPlace w (ε • mixedEmbedding F a) := by
          rw [normAtPlace_smul, normAtPlace_apply, abs_of_pos hε]
      _ ≤ ‖(euclidean.toMixed F).symm (ε • mixedEmbedding F a)‖ := norm_at_place_le_euclidean_norm _ w
      _ ≤ _ := (component_norms_le_pair_norm _ _).1
  · calc normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε
          = normAtPlace w (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a)) := by
          rw [normAtPlace_smul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
      _ ≤ ‖(euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))‖ :=
          norm_at_place_le_euclidean_norm _ w
      _ ≤ _ := (component_norms_le_pair_norm _ _).2

private theorem pair_norm_le_of_component_bounds {u v u' v' : euclidean.mixedSpace F} {h : ℝ} (hh : 0 ≤ h)
    (hu : ‖u'‖ ≤ h * ‖u‖) (hWitness : ‖v'‖ ≤ h * ‖v‖) :
    ‖(WithLp.toLp 2 (u', v') : EuclideanMixedPair F)‖ ≤ h * ‖(WithLp.toLp 2 (u, v) : EuclideanMixedPair F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hh (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u', v')),
    WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))]
  change ‖u'‖ ^ 2 + ‖v'‖ ^ 2 ≤ h ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)
  rw [mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2) (pow_le_pow_left₀ (norm_nonneg _) hWitness 2)

theorem shear_norm_mul_le_house (x : mixedSpace F) (ε : ℝ) (c a b : F) :
    ‖shearedMixedEmbedding F x ε (c * a, c * b)‖ ≤ house c * ‖shearedMixedEmbedding F x ε (a, b)‖ := by
  have hc : ∀ w, normAtPlace w (mixedEmbedding F c) ≤ house c := fun w => by
    rw [normAtPlace_apply, ← w.norm_embedding_eq]
    exact norm_embedding_le_house c _
  simp only [shearedMixedEmbedding, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul]
  refine pair_norm_le_of_component_bounds (house_nonneg c) ?_ ?_
  · rw [← mul_smul_comm]
    exact mixed_mul_norm_le_of_place_bounds _ _ (house_nonneg c) hc
  · rw [mul_left_comm x, ← mul_add, ← mul_smul_comm]
    exact mixed_mul_norm_le_of_place_bounds _ _ (house_nonneg c) hc

end ArithmeticCore.NumberFields
