/- Reading edition
Establishes scalar height bounds for sums, products and integers, proves invariance under
field endomorphisms, and controls complex embedding norms by exponentiating the height.
-/

module

public import P.Roth.T.TorusApproximationAndHeightConditions
public import P.Roth.N.NormalizedNumberFieldLogHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma real_finrank_rat_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

private lemma finrank_mul_scalar_height (x : K) :
    (Module.finrank ℚ K : ℝ) * scalarHeight x = Height.logHeight₁ x := by
  have hd := (real_finrank_rat_pos (K := K)).ne'
  rw [normalized_log_height_identities.1 K x]
  field_simp

private lemma log_nat_le_mul_log_two (n : ℕ) : Real.log n ≤ n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · simp [h0]
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (Nat.lt_two_pow_self).le)

private lemma scalar_height_sum_le (ι : Type) (S : Finset ι) (x : ι → K) :
    scalarHeight (∑ i ∈ S, x i) ≤ ∑ i ∈ S, scalarHeight (x i) + S.card * Real.log 2 := by
  have hd := real_finrank_rat_pos (K := K)
  have h := Height.logHeight₁_sum_le S x
  rw [totalWeight_eq_finrank K] at h
  refine le_of_mul_le_mul_left ?_ hd
  rw [finrank_mul_scalar_height]
  calc Height.logHeight₁ (∑ i ∈ S, x i)
      ≤ (Module.finrank ℚ K : ℝ) * Real.log S.card + ∑ i ∈ S, Height.logHeight₁ (x i) := h
    _ = (Module.finrank ℚ K : ℝ) * (Real.log S.card + ∑ i ∈ S, scalarHeight (x i)) := by
        simp_rw [← finrank_mul_scalar_height, mul_add, Finset.mul_sum]
    _ ≤ _ := by
        have := log_nat_le_mul_log_two S.card
        exact mul_le_mul_of_nonneg_left (by linarith) hd.le

private lemma scalar_height_prod_le (ι : Type) (S : Finset ι) (x : ι → K) :
    scalarHeight (∏ i ∈ S, x i) ≤ ∑ i ∈ S, scalarHeight (x i) := by
  refine le_of_mul_le_mul_left ?_ (real_finrank_rat_pos (K := K))
  rw [finrank_mul_scalar_height, Finset.mul_sum]
  simp_rw [finrank_mul_scalar_height]
  exact Height.logHeight₁_prod_le S x

private lemma scalar_height_nonneg2 (x : K) : 0 ≤ scalarHeight x := by
  rw [normalized_log_height_identities.1 K x]
  exact div_nonneg (Height.zero_le_logHeight₁ x) (real_finrank_rat_pos (K := K)).le

private lemma finite_place_int_cast_le_one6 (v : FinitePlace K) (z : ℤ) : v (z : K) ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_intCast]
  exact IsUltrametricDist.norm_intCast_le_one _ z

private lemma scalar_height_intCast_le (z : ℤ) : scalarHeight (z : K) ≤ Real.log (|(z : ℝ)| + 1) := by
  have hd := real_finrank_rat_pos (K := K)
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (z : K)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _)]
    exact finite_place_int_cast_le_one6 v z
  have hinf : ∀ w : InfinitePlace K, w (z : K) = |(z : ℝ)| := fun w => by
    rw [InfinitePlace.map_intCast, Int.norm_eq_abs]
  refine le_of_mul_le_mul_left ?_ hd
  rw [finrank_mul_scalar_height, logHeight₁_eq, hfin, add_zero]
  simp_rw [hinf]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  rw [add_comm]
  exact Real.posLog_le_log_one_add (abs_nonneg _)

private lemma number_field_endomorphism_bijective (τ : K →+* K) : Function.Bijective τ :=
  Algebra.IsAlgebraic.algHom_bijective τ.toRatAlgHom

omit [NumberField K] in
private lemma comap_equiv_then_symm (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).comap (e.symm : K →+* K) = w := by
  ext x
  simp

omit [NumberField K] in
private lemma comap_symm_then_equiv (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e.symm : K →+* K)).comap (e : K →+* K) = w := by
  ext x
  simp

private def infinitePlaceComapEquiv (e : K ≃+* K) : InfinitePlace K ≃ InfinitePlace K where
  toFun w := w.comap (e : K →+* K)
  invFun w := w.comap (e.symm : K →+* K)
  left_inv w := comap_equiv_then_symm e w
  right_inv w := comap_symm_then_equiv e w

omit [NumberField K] in
private lemma infinite_place_mult_comap_equiv (e : K ≃+* K) (w : InfinitePlace K) :
    (w.comap (e : K →+* K)).mult = w.mult := by
  refine le_antisymm (InfinitePlace.mult_comap_le _ w) ?_
  calc w.mult = ((w.comap (e : K →+* K)).comap (e.symm : K →+* K)).mult := by
        rw [comap_equiv_then_symm]
    _ ≤ _ := InfinitePlace.mult_comap_le _ _

private lemma abs_norm_map_ring_equiv2 (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    (I.map e).absNorm = I.absNorm := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map e) e rfl).toEquiv.symm

private lemma mul_height_mul_abs_norm_eq_infinite_prod (y : Fin 2 → 𝓞 K) (hy : y ≠ 0) :
    Height.mulHeight (fun i => (y i : K)) * ((Ideal.span (Set.range y)).absNorm : ℝ) =
      ∏ w : InfinitePlace K, (⨆ i, w (y i)) ^ w.mult := by
  have hy' : (fun i => (y i : K)) ≠ 0 := fun h =>
    hy (funext fun i => by simpa using congrFun h i)
  rw [mulHeight_eq hy', mul_assoc, mul_comm (∏ᶠ _ : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hy, mul_one]

private lemma mul_height_one_ring_equiv (e : K ≃+* K) (x : K) :
    Height.mulHeight₁ (e x) = Height.mulHeight₁ x := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set mem_integers := RingOfIntegers.mapRingEquiv e with hMemWitt
  set y : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with hyDef2
  have hNCast2 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hyAux : (fun i => (y i : K)) = (n : K) • ![x, 1] := by
    ext i
    fin_cases i <;> simp [y, ha]
  have hAlgebraic : (fun i => ((mem_integers (y i) : 𝓞 K) : K)) = (n : K) • ![e x, 1] := by
    ext i
    fin_cases i <;> simp [y, mem_integers, RingOfIntegers.mapRingEquiv_apply, ← ha]
  have hy : y ≠ 0 := fun h => hNCast2 (by simpa [y] using congrArg (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hz : (fun i => mem_integers (y i)) ≠ 0 := fun h =>
    hNCast2 (by simpa [y, mem_integers, RingOfIntegers.mapRingEquiv_apply] using
      congrArg   (fun f => ((f 1 : 𝓞 K) : K)) h)
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (absNorm_mul_finprod_finitePlace_eq_one hy)
  have hSpan : Ideal.span (Set.range fun i => mem_integers (y i)) = (Ideal.span (Set.range y)).map mem_integers := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [Height.mulHeight₁_eq_mulHeight, Height.mulHeight₁_eq_mulHeight,
    ← Height.mulHeight_smul_eq_mulHeight ![e x, 1] hNCast2,
    ← Height.mulHeight_smul_eq_mulHeight ![x, 1] hNCast2, ← hyAux, ← hAlgebraic]
  refine mul_right_cancel₀ hN ?_
  rw [mul_height_mul_abs_norm_eq_infinite_prod y hy, ← abs_norm_map_ring_equiv2 mem_integers, ← hSpan,
    mul_height_mul_abs_norm_eq_infinite_prod _ hz]
  refine Fintype.prod_equiv (infinitePlaceComapEquiv e) _ _ fun w => ?_
  simp [infinitePlaceComapEquiv, infinite_place_mult_comap_equiv, mem_integers, RingOfIntegers.mapRingEquiv_apply]

private lemma scalar_height_endomorphism (τ : K →+* K) (x : K) : scalarHeight (τ x) = scalarHeight x := by
  set e := RingEquiv.ofBijective τ (number_field_endomorphism_bijective τ)
  have hτ : τ x = e x := rfl
  rw [hτ, normalized_log_height_identities.1 K, normalized_log_height_identities.1 K x, Height.logHeight₁_eq_log_mulHeight₁,
    Height.logHeight₁_eq_log_mulHeight₁, mul_height_one_ring_equiv]

private lemma embedding_norm_le_exp_height (σ : K →+* ℂ) (x : K) :
    ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * scalarHeight x) := by
  rw [finrank_mul_scalar_height, logHeight₁_eq]
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  have h1 : Real.posLog (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) := by
    calc Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
          le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
      _ ≤ _ := Finset.single_le_sum
          (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
          (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h2 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  calc ‖σ x‖ ≤ max 1 ‖σ x‖ := le_max_right _ _
    _ = Real.exp (Real.posLog (w x)) := by
        rw [hw, Real.posLog_eq_log_max_one (norm_nonneg _), Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem scalar_height_basic_facts : BasicScalarHeightBounds := fun _ _ _ =>
  ⟨scalar_height_sum_le, scalar_height_prod_le, scalar_height_nonneg2, scalar_height_intCast_le,
    scalar_height_endomorphism, embedding_norm_le_exp_height⟩

end ArithmeticCore.Roth2.Subspace2
