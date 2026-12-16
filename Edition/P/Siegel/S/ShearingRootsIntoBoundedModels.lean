/- Reading edition
Cancels integer factors from integral closure membership and bounds scaled roots of
polynomials with nonzero leading coefficient, then assembles shearing and height estimates
into a model with normalized generator.
-/

import P.Siegel.C.ConjugateBoundsForIntegralMinimalPolynomials

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial

variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem one_le_two_pow2 (Y : ℕ) : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
theorem Control.add {x y : ℝ} {a : ℕ} (h : Control x a) (h' : Control y a) : Control (x + y) (a + 1) :=
  ⟨add_nonneg h.1 h'.1, by rw [pow_succ]; linarith [h.2, h'.2]⟩
theorem Control.mono {x : ℝ} {a b : ℕ} (h : Control x a) (l : a ≤ b) : Control x b := ⟨h.1, h.le l⟩
theorem Control.of_dist_le2 {m Y : ℕ} (h : m ≤ 2 ^ Y) : Control m Y := ⟨by positivity, by exact_mod_cast h⟩

theorem mem_of_intCast_mul_mem {N : ℤ} (hN : N ≠ 0) {a : L} (h : N * a ∈ integralClosureSubring T) : a ∈ integralClosureSubring T := by
  have := mul_mem (rat_mem_rational_hull T (N : ℚ)⁻¹) h
  rwa [Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this
theorem mem_of_natCast_mul_mem {N : ℕ} (hN : 0 < N) {a : L} (h : N * a ∈ integralClosureSubring T) : a ∈ integralClosureSubring T :=
  mem_of_intCast_mul_mem (N := N) (by omega) (by simpa using h)

theorem norm_val_le_norm_val_natMul {A : Subring L} (φ : A →+* ℂ) {N : ℕ} (hN : 0 < N) {a : L} (ha : a ∈ A) :
    ‖val φ a‖ ≤ ‖val φ (N * a)‖ := by
  rw [val_mul52 φ (natCast_mem _ N) ha, val_natCast2, norm_mul, Complex.norm_natCast]
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hN)

theorem diagonalEqualizer_pow_mul_of_valuation_bound {b : τ → L} {N D E : ℕ} {B W : ℝ} (hN : 0 < N) (hW : 1 ≤ W) (hb : ∀ i, diagonalEqualizer T (N * b i) E W) {a : L}
    (h1 : ∀ (O : ValuationSubring L) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (b i) ≤ γ) → O.valuation a ≤ γ ^ D)
    (h2 : HasRingHomPolyBound (integralClosureSubring T) b a D B) : diagonalEqualizer T ((N ^ D : ℕ) * a) (E * D) (N ^ D * (B * W ^ D)) := by
  have ha : ((N ^ D : ℕ) : L) * a ∈ integralHull T := mem_integral_hull_iff.2 fun O hO => by
    have vp : 0 < O.valuation N := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hN.ne'))
    have := h1 O _ ((one_le_inv₀ vp).2 (valuation_natCast_le_one20 _ N)) fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ vp, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (mem_integral_hull_iff.1 (hb i).1 O hO)
    rw [← O.valuation_le_one_iff, Nat.cast_pow, map_mul, map_pow]
    exact (mul_le_mul' le_rfl this).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ vp.ne', one_pow])
  refine ⟨ha, fun φ ρ r1 r2 => ?_⟩
  have := h2 φ (W * ρ ^ E) (one_le_mul_of_one_le_of_one_le hW (one_le_pow₀ r1)) fun i =>
    (norm_val_le_norm_val_natMul φ hN (mem_of_natCast_mul_mem hN (hb i).mem_adjoin)).trans ((hb i).2 φ ρ r1 r2)
  rw [val_mul52 φ (natCast_mem _ _) (mem_of_natCast_mul_mem (pow_pos hN D) (rational_hull_of_integral ha)), val_natCast2, norm_mul, Complex.norm_natCast,
    Nat.cast_pow, mul_assoc, mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem bounded_lead_mul_root {ν : ℤ} (hν : ν ≠ 0) {V : L} {c : ℕ → L} {d D : ℕ} {B : ℝ} (hB : 1 ≤ B) (hc : ∀ k, diagonalEqualizer T (c k) D B)
    (h : ∑ k ∈ Finset.range d, c k * V ^ k + ν * V ^ d = 0) : diagonalEqualizer T (ν.natAbs * V) D (ν.natAbs * (d * B)) := by
  have n0 : (ν : L) ≠ 0 := Int.cast_ne_zero.2 hν
  have h1 : ν * V ∈ integralHull T := mem_integral_hull_iff.2 fun O hO => by
    rcases O.mem_or_inv_mem V with l | l
    · exact mul_mem (intCast_mem _ _) l
    by_cases hVZero4 : V = 0
    · simp [hVZero4]
    obtain rfl | ⟨m, rfl⟩ := d.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, d = m + 1)
    · simp [hν] at h
    have e : ν * V = -∑ k ∈ Finset.range (m + 1), c k * V⁻¹ ^ (m - k) := by
      apply mul_right_cancel₀ (pow_ne_zero m hVZero4)
      rw [mul_assoc, ← pow_succ', ← neg_eq_of_add_eq_zero_right h, neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      rw [Nat.add_sub_cancel_left, inv_pow]; field_simp; ring
    rw [e]; exact neg_mem (sum_mem fun k _ => mul_mem (mem_integral_hull_iff.1 (hc k).1 O hO) (pow_mem l _))
  have hV := mem_of_intCast_mul_mem hν (rational_hull_of_integral h1)
  refine ⟨?_, fun φ ρ r1 r2 => ?_⟩
  · rw [Nat.cast_natAbs]
    rcases abs_choice ν with e | e <;> rw [e]
    exacts [h1, by simpa using neg_mem h1]
  have n1 : (ν : ℂ) ≠ 0 := Int.cast_ne_zero.2 hν
  have := congrArg (val φ) h
  rw [val_zero2, val_add20 φ (sum_mem fun k _ => mul_mem (hc k).mem_adjoin (pow_mem hV k)) (mul_mem (intCast_mem _ _) (pow_mem hV d)),
    val_sum12 φ _ fun k _ => mul_mem (hc k).mem_adjoin (pow_mem hV k), val_mul52 φ (intCast_mem _ _) (pow_mem hV d)] at this
  simp only [val_mul52 φ (hc _).mem_adjoin (pow_mem hV _), valuation_pow2 φ hV, val_intCast2] at this
  have hb := norm_root_le7 (x := val φ V) (c := fun k => (ν : ℂ)⁻¹ * val φ (c k)) (n := d) hB (one_le_pow₀ r1 (n := D)) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left this]; field_simp; ring) fun k hk => by
      have : (1 : ℝ) ≤ ‖(ν : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hν
      rw [norm_mul, norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ this)).trans (((hc k).2 φ ρ r1 r2).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ r1) (by omega)) (by linarith)))
  rw [val_mul52 φ (natCast_mem _ _) hV, val_natCast2, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem eval_aeval_affine_shift {F : Type} [Field F] (c : τ → ℕ) (P : MvPolynomial τ ℤ) (b : τ → F) (V : F) :
    (MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (c i : ℤ)) * X) P :
      (MvPolynomial τ ℤ)[X]).eval₂ (intPolyEval b) V = MvPolynomial.aeval (fun i => b i + c i * V) P := by
  refine (MvPolynomial.map_aeval _ (eval₂RingHom (intPolyEval b) V) P).trans ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.coe_eval₂Hom]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp

theorem exists_denom_sheared_root_bound (p1 : hMulBound6) [Fintype τ] {b : τ → L} {c : τ → ℕ} {N X d : ℕ} {ν : ℤ} {Q : (MvPolynomial τ ℤ)[X]} {V z : L}
    (hX : 2 ≤ X) (hN : 0 < N) (hN' : N ≤ 2 ^ X) (hb : ∀ i, diagonalEqualizer T (N * b i) X (2 ^ X)) (hc : ∀ i, c i ≤ X) (hν : ν ≠ 0)
    (d0 : 0 < d) (dX : d ≤ X) (hd : Q.natDegree = d) (hl : Q.coeff d = MvPolynomial.C ν)
    (hQ : ∀ k, HasPermutationExpansion (Q.coeff k) X (2 ^ X)) (hz : diagonalEqualizer T z X (2 ^ X)) (e : Q.eval₂ (intPolyEval b) V = z) :
    ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (8 * (X * X)) ∧ ∀ i, diagonalEqualizer T (N' * (b i + c i * V)) (8 * (X * X)) (2 ^ (8 * (X * X))) := by
  have hMulSelf : 2 * X ≤ X * X := Nat.mul_le_mul_right X hX
  have bN := Control.of_dist_le2 hN'
  have hNuBound : Control ν.natAbs X := ⟨by positivity, by
    have := (hl ▸ hQ d) 0 1 le_rfl (by simp)
    simpa [Nat.cast_natAbs] using this⟩
  have s1 : ∀ k, diagonalEqualizer T ((N ^ X : ℕ) * intPolyEval b (Q.coeff k)) (X * X) (2 ^ (3 * (X * X))) := fun k =>
    (diagonalEqualizer_pow_mul_of_valuation_bound hN (one_le_two_pow2 X) hb (fun O γ g1 g2 => valuation_eval_le_pow_totalDegree g1 g2 (p1 _ _ _ _ (hQ k)).1) fun φ ρ r1 r2 => by
      rw [eval_hom_apply, val_aeval6 φ fun i => mem_of_natCast_mul_mem hN (hb i).mem_adjoin]; exact hQ k _ ρ r1 r2).mono le_rfl
      (((bN.pow le_rfl).mul ((Control.htPos2 X).mul ((Control.htPos2 X).pow le_rfl))).le (by omega))
  have s2 : diagonalEqualizer T ((N ^ X : ℕ) * z) (X * X) (2 ^ (3 * (X * X))) := ((diagonalEqualizer.natCast _).mul hz).mono (by omega) (by
    rw [Nat.cast_pow]; exact ((bN.pow le_rfl).mul (Control.htPos2 X)).le (by omega))
  have hApplied := bounded_lead_mul_root (T := T) (ν := ν * (N ^ X : ℕ)) (mul_ne_zero hν (by positivity)) (V := V) (d := d) (D := X * X)
    (c := fun k => (N ^ X : ℕ) * intPolyEval b (Q.coeff k) - if k = 0 then (N ^ X : ℕ) * z else 0) (one_le_two_pow2 (3 * (X * X) + 1))
    (fun k => ((s1 k).sub2 (B' := 2 ^ (3 * (X * X))) (by split_ifs; exacts [s2, diagonalEqualizer.topPath (by positivity)])).mono le_rfl
      ((Control.htPos2 _).add (Control.htPos2 _)).2) (by
      rw [eval₂_eq_sum_range, hd, Finset.sum_range_succ, hl] at e
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, d0, if_true,
        mul_assoc, ← Finset.mul_sum]
      rw [← e]; simp; ring)
  set n := (ν * (N ^ X : ℕ)).natAbs
  have hNBound : Control n (X + X * X) := by
    rw [show n = ν.natAbs * N ^ X by simp [n, Int.natAbs_mul, Int.natAbs_pow], Nat.cast_mul, Nat.cast_pow]
    exact hNuBound.mul (bN.pow le_rfl)
  refine ⟨n * N, Nat.mul_pos (Int.natAbs_pos.2 (mul_ne_zero hν (by positivity))) hN, by
    exact_mod_cast (hNBound.mul bN).le (b := 8 * (X * X)) (by omega), fun i => ?_⟩
  have := ((((diagonalEqualizer.natCast n).mul (hb i)).mono (D' := 0 + 0 + X * X) (by omega) le_rfl).add
    (((diagonalEqualizer.natCast N).mul (diagonalEqualizer.natCast (c i))).mul hApplied)).mono (D' := 8 * (X * X)) (by omega)
    ((((hNBound.mul (Control.htPos2 X)).mono (b := 7 * (X * X)) (by omega)).add (((bN.mul (Control.exists_aux_bound_of_ack_estimates (hc i))).mul
      (hNBound.mul ((Control.exists_aux_bound_of_ack_estimates dX).mul (Control.htPos2 _)))).mono (by omega))).le (b := 8 * (X * X)) (by omega))
  convert this using 1
  push_cast; ring

theorem finrank_adjoin_eq_relfinrank {ξ : τ → L} {A : IntermediateField ℚ L} (h : A ≤ baseKernel ξ) :
    Module.finrank A (IntermediateField.adjoin A (Set.range ξ)) = A.relfinrank (baseKernel ξ) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, IntermediateField.extendScalars_adjoin]

theorem finrank_le_of_bound {ξ b : τ → L} {c : τ → ℕ} {A : IntermediateField ℚ L} (h : A ≤ baseKernel ξ) {V : L} (hV : V ∈ baseKernel ξ)
    (hb : ∀ i, b i ∈ A) (e : ∀ i, ξ i = b i + c i * V) {p : L[X]} (p0 : p ≠ 0) (hp : ∀ k, p.coeff k ∈ A)
    (hr : p.eval V = 0) : A.relfinrank (baseKernel ξ) ≤ p.natDegree := by
  obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap A L) p).1 ((lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hp k⟩, rfl⟩)
  have q0 : q ≠ 0 := by rintro rfl; simp at p0
  rw [eval_map_algebraMap] at hr
  have e' : IntermediateField.extendScalars h = IntermediateField.adjoin A {V} := by
    refine le_antisymm ?_ (IntermediateField.adjoin_simple_le_iff.2 hV)
    rw [IntermediateField.extendScalars_adjoin, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ (⟨_, hb i⟩ : A))
      (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ V))
  rw [IntermediateField.relfinrank_eq_finrank_of_le h, e', natDegree_map,
    IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral ⟨q, q0, hr⟩)]
  exact natDegree_le_of_dvd (minpoly.dvd _ _ hr) q0

theorem baseKernel_le {A : IntermediateField ℚ L} (h : ∀ i, T i ∈ A) : baseKernel T ≤ A :=
  IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 h)

theorem slice_dimension_reduction {A B : IntermediateField ℚ L} [Algebra.IsAlgebraic A L]
    (h : A ≤ (algebraicClosure B L).restrictScalars ℚ) : Algebra.IsAlgebraic B L :=
  ⟨fun a => IsIntegral.isAlgebraic ((mem_all_valuation_iff_integral (algebraMap B L)).2 fun O hO =>
    (mem_all_valuation_iff_integral (algebraMap A L)).1 (Algebra.IsIntegral.isIntegral (R := A) a) O fun x =>
      (mem_all_valuation_iff_integral (algebraMap B L)).1 (mem_algebraicClosure_iff'.1 (h x.2)) O hO)⟩

theorem isTranscendenceBasis_of_mem_integralClosure [Finite σ] {T' : σ → L} (hT : IsTranscendenceBasis ℚ T) (h : ∀ i, T i ∈ integralClosureSubring T') :
    IsTranscendenceBasis ℚ T' := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (baseKernel T') L := slice_dimension_reduction (A := baseKernel T) (baseKernel_le fun i => mem_algebraicClosure_iff'.2
    ((mem_all_valuation_iff_integral (algebraMap (baseKernel T') L)).2 fun O hO => mem_rational_hull_iff.1 (h i) O (fun i => hO ⟨_, var_mem_adjoin T' i⟩)
      fun q => hO ⟨_, SubfieldClass.ratCast_mem _ q⟩))
  have := (IntermediateField.isAlgebraic_adjoin_iff_top).1 this
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ T' hT.cardinalMk_eq_trdeg.le

theorem model_with_generator_of_hypotheses (p1 : hMulBound6) (sh : ShearToMonicLeadingTerm) (h3 : MinpolyLiftBound) (h6 : EqualizerValuationBound) (main_theorem_of_components4 : ModelExistence2) : ModelWithNormalizedGenerator := by
  intro m C
  let chartBound : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let tensorCoordBound : ℕ → ℕ := fun X => 8 * (chartBound X * chartBound X)
  obtain ⟨c, hc⟩ : encodedChartWitness fun X => 4 * (tensorCoordBound X * X) + 4 * (X * chartBound X) + 4 * chartBound X := by
    have hMulSelf := encodedChartWitness.id2.mul encodedChartWitness.id2
    have hEncoded : encodedChartWitness chartBound := (((((hMulSelf.add (encodedChartWitness.const 2)).mul hMulSelf).add ((encodedChartWitness.id2.add (encodedChartWitness.const 1)).mul encodedChartWitness.id2)).add hMulSelf).add
      encodedChartWitness.id2).add (encodedChartWitness.const 3)
    exact (((encodedChartWitness.const 4).mul (((encodedChartWitness.const 8).mul (hEncoded.mul hEncoded)).mul encodedChartWitness.id2)).add ((encodedChartWitness.const 4).mul (encodedChartWitness.id2.mul hEncoded))).add
      ((encodedChartWitness.const 4).mul hEncoded)
  obtain ⟨C', main_theorem_of_components4⟩ := main_theorem_of_components4 m (c * (C + 1))
  refine ⟨C' * c, ?_⟩
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, hNSpec2, hNSpec, hXLePowP, M⟩ := main_theorem_of_components4 F S P hP
  have hc : 4 * (tensorCoordBound X * X) + 4 * (X * chartBound X) + 4 * chartBound X ≤ X ^ c := hc X (by omega)
  have hXPowLe : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left hXLePowP c
  have hA : chartBound X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : tensorCoordBound X = 8 * (chartBound X * chartBound X) := rfl
  generalize chartBound X = A at *
  have := M.basis.isAlgebraic_field
  choose polys3 scaleOfGrowthBound hGEq using M.poly
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => mem_of_natCast_mul_mem M.pos (M.hs i).mem_adjoin
  have : FiniteDimensional (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : indexWeight T (N * ξ i₀) ≤ X := (minpoly_natDegree_le_finrank2 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (baseKernel T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, hpRoot, hOrderAux⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have hOrderAux : ∀ k, HasPermutationExpansion (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (hOrderAux X _ (one_le_two_pow2 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((Control.eq_zero_of_zsmul_eq_zero X).pow dg).2
  have hCoeffZeroNe : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) hpRoot
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.ev_eq_matrix_expression, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), val_zero2])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval polys3 f) = intPolyEval T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [hGEq]; rfl
  have bN := Control.of_dist_le2 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, hQEval⟩ : ∃ Q, HasPermutationExpansion Q (X ^ c) (2 ^ X ^ c) ∧ intPolyEval T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have hConstExpansion : ∀ n : ℤ, n.natAbs = N → HasPermutationExpansion (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (HasPermutationExpansion.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval polys3 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((hConstExpansion _ (by simp)).mul (HasPermutationExpansion.sum2 _ fun k hk =>
        ((hOrderAux (k + 1)).comp (one_le_two_pow2 X) scaleOfGrowthBound).mul ((((hConstExpansion _ (by simp)).mul (HasPermutationExpansion.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((Control.htPos2 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((Control.htPos2 X).mul ((Control.exists_aux_bound_of_ack_estimates (Finset.card_range X).le).mul (((Control.htPos2 _).mul ((Control.htPos2 X).pow le_rfl)).mul
        (Control.htPos2 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (intPolyEval T) (N * ξ i₀) = 0 := by rw [← eval_map, hpRoot, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have hCoeffZeroSpec := hOrderAux 0
  generalize p.coeff 0 = G at hCoeffZeroNe hQEval hCoeffZeroSpec
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => hCoeffZeroNe (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ hCoeffZeroSpec : HasPermutationExpansion (MvPolynomial.C g) _ _).mono le_rfl ((Control.htPos2 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) hQEval
      rw [hg, val_mul52 ev (hXiMem _) (aeval_mem _ hXiMem Q), val_aeval6 ev hXiMem] at this
      simpa [M.ev_eq_matrix_expression] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, hNeTwo, he, hBoundedDefinable, hExistsScalars, hEvalAdEqNeg⟩ := sh _ G hCoeffZeroNe
  have hFirstPart := (p1 _ _ _ _ hCoeffZeroSpec).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have hHExpansion : ∀ j, HasPermutationExpansion (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), HasPermutationExpansion (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((HasPermutationExpansion.C _).mul (HasPermutationExpansion.X k)).mono (by omega) (by simpa using (Control.exists_aux_bound_of_ack_estimates ((he i).2.trans (Nat.succ_le_succ hFirstPart))).2)
    exact Fin.cases (hCoeffZeroSpec.mono (by omega) ((Control.htPos2 _).le (by omega))) fun j =>
      ((this _ _).sub2 (this _ _)).mono le_rfl (((Control.htPos2 _).add (Control.htPos2 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => intPolyEval T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have hScaled := eval_aeval_affine_shift e G b (T 0 / e 0)
  simp only [← eT] at hScaled
  change _ = T' 0 at hScaled
  obtain ⟨N', n0, n1, hReduction⟩ := exists_denom_sheared_root_bound (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using diagonalEqualizer.topPath (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (diagonalEqualizer.coord3 (T := T') j.succ).mono (by omega) (one_le_two_pow2 A))
    (fun i => (he i).2.trans (by omega)) hNeTwo (Nat.pos_of_ne_zero d0) (by omega) hBoundedDefinable hExistsScalars (fun k => (hEvalAdEqNeg _ _ hCoeffZeroSpec k).mono
      (by omega) (by
        have := (((Control.exists_aux_bound_of_ack_estimates (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (Control.htPos2 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((diagonalEqualizer.coord3 0).mono (by omega) (one_le_two_pow2 A)) hScaled
  simp only [← eT, ← hB] at n1 hReduction
  have hTMem : ∀ i, T i ∈ integralClosureSubring T' := fun i => mem_of_natCast_mul_mem n0 (hReduction i).mem_adjoin
  have eA : integralClosureSubring T' = integralClosureSubring T := le_antisymm
    (fun a ha => mem_rational_hull_iff.2 fun O h1 h2 => mem_rational_hull_iff.1 ha O (fun j => aeval_mem O h1 _) h2)
    fun a ha => mem_rational_hull_iff.2 fun O h1 h2 => mem_rational_hull_iff.1 ha O (fun j => mem_rational_hull_iff.1 (hTMem j) O h1 h2) h2
  have bs := isTranscendenceBasis_of_mem_integralClosure M.basis hTMem
  obtain ⟨evalHom, hEvalHomEq⟩ : ∃ evalHom : integralClosureSubring T' →+* F, ∀ a, val evalHom a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have hBaseKernelLe : baseKernel T' ≤ baseKernel T := baseKernel_le fun j => aeval_mem _ (var_mem_adjoin T) _
  have hKernelLeXi : baseKernel T ≤ baseKernel ξ := baseKernel_le fun j => hGEq j ▸ aeval_mem _ (var_mem_adjoin ξ) _
  have hBMem : ∀ i, b i ∈ baseKernel T' := Fin.cases (zero_mem _) fun j => div_mem (var_mem_adjoin T' _) (natCast_mem _ _)
  have bN' := Control.of_dist_le2 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, evalHom, N' ^ X * N, hNSpec2, by omega, hXPowLe, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (hEvalHomEq _).trans (M.ev_eq_matrix_expression i), fun j => ⟨_, ((hHExpansion j).comp (one_le_two_pow2 X) scaleOfGrowthBound).mono (by omega)
      (((Control.htPos2 A).mul ((Control.htPos2 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, hQEval⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (diagonalEqualizer_pow_mul_of_valuation_bound n0 (one_le_two_pow2 _) hReduction ((h6 _ L T M.basis _ X _ (one_le_two_pow2 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((Control.htPos2 X).mul ((Control.htPos2 _).pow le_rfl))).le (by omega))
  · have r1 := finrank_le_of_bound hBaseKernelLe (div_mem (var_mem_adjoin T 0) (natCast_mem _ (e 0))) hBMem eT (p := map (intPolyEval b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, hExistsScalars, coeff_C_of_ne_zero d0] at this
        simp [hNeTwo] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_mem _ hBMem _) (by split_ifs; exacts [var_mem_adjoin T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans hScaled).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [finrank_adjoin_eq_relfinrank hKernelLeXi] at r2
    rw [finrank_adjoin_eq_relfinrank (hBaseKernelLe.trans hKernelLeXi), ← IntermediateField.relfinrank_mul_relfinrank hBaseKernelLe hKernelLeXi, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (hBoundedDefinable.trans_le hFirstPart)))).trans (by omega)
  · have hPowBound : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hPowBound
    have := M.indep _ ((sf.comp (one_le_two_pow2 A) hHExpansion).mono (by omega) (((Control.htPos2 _).mul ((Control.htPos2 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [hEvalHomEq]
      simp only [T', eval_hom_apply, val_aeval6 ev (var_mem_rational_hull T)])
    refine eval_hom_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)

end Siegel2.FrobeniusProjectiveFiltration
