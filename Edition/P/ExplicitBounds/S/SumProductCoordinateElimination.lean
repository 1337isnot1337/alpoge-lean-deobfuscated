/- Reading edition
Combines bounded shears, specialization, root lifting and minimal polynomial estimates to
eliminate one restricted coordinate under a relation hypothesis with explicit growth
bounds.
-/

import P.ExplicitBounds.I.IntegralAndQuotientSizeArithmetic
import P.ExplicitBounds.I.IntegralEvaluationAndShearInverses
import P.ExplicitBounds.B.BoundedPolynomialShear
import P.ExplicitBounds.I.IntegralClosureSizeFramework
section

namespace ArithBounds.Construction6.SumProductStateReduction2
open MvPolynomial IntermediateField FieldOperationSizeBounds

def shearBound (b : ℕ) : ℕ := b + b * (b + 1)

def integralRootBound (b : ℕ) : ℕ := shearBound b + b * shearBound b + 1

def scaledEvaluationBound (b : ℕ) : ℕ := (b * b + 1) * integralRootBound b + (b * b + 1) + 1

def scaledCoefficientBound (b : ℕ) : ℕ := shearBound b * b + b + integralRootBound b

def stateReductionBound (b : ℕ) : ℕ :=
  b * (b * b * (scaledCoefficientBound b + scaledEvaluationBound b) + b * b) + 3 * b + (shearBound b * b + b)

private theorem shear_bound_le_integral_root_bound (b : ℕ) : shearBound b ≤ integralRootBound b := by
  unfold integralRootBound
  omega

private theorem nat_abs_sub_mul_le {X b e : ℕ} {x y : ℤ} (hX : 2 ≤ X) (he : e ≤ b)
    (hx : x.natAbs ≤ X ^ b) (hy : y.natAbs ≤ X ^ b) : (x - e * y).natAbs ≤ X ^ (2 * b) := by
  have h1 : (x - e * y).natAbs ≤ x.natAbs + e * y.natAbs := by
    simpa [Int.natAbs_mul] using Int.natAbs_sub_le x (e * y)
  have h2 : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have h3 := Nat.mul_le_mul he hy
  rw [two_mul, pow_add]
  nlinarith

private theorem nat_abs_add_sum_mul_le {X b s : ℕ} {x : ℤ} {e : Fin s → ℕ} {y : Fin s → ℤ}
    (hX : 2 ≤ X) (hs : s ≤ b) (he : ∀ i, e i ≤ b) (hx : x.natAbs ≤ X ^ b)
    (hy : ∀ i, (y i).natAbs ≤ X ^ b) : (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ (3 * b) := by
  have hsum : (∑ i, (e i : ℤ) * y i).natAbs ≤ s * (b * X ^ b) := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    simpa [Int.natAbs_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Nat.mul_le_mul (he i) (hy i)
  have hb : b + 1 ≤ X ^ b := Nat.lt_pow_self (by omega)
  have hMulLe := Nat.mul_le_mul_right (b * X ^ b) hs
  calc (x + ∑ i, (e i : ℤ) * y i).natAbs ≤ X ^ b + s * (b * X ^ b) :=
        (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hsum)
    _ ≤ (b + 1) * (b + 1) * X ^ b := by nlinarith
    _ ≤ X ^ b * X ^ b * X ^ b := by gcongr
    _ = X ^ (3 * b) := by ring

private theorem nat_abs_pow_mul_le {X B m b : ℕ} {h c : ℤ} (hX : 2 ≤ X) (hh : h.natAbs ≤ X ^ B)
    (hc : c.natAbs ≤ X ^ b) (hm : m ≤ b) : (h ^ m * c).natAbs ≤ X ^ (B * b + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, pow_add, pow_mul]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hh m).trans (Nat.pow_le_pow_right (by positivity) hm))
    hc

private theorem eval_minpoly_eq_zero_of_specialization {s : ℕ} (χ : IntegralClosureRing s →+* ℂ) (t' : Fin s → ℚ)
    (hχ : χ.comp intPolyEmbed = (algebraMap ℚ ℂ).comp (aeval t').toRingHom) (y : IntegralClosureRing s) (v : ℚ)
    (hy : χ y = algebraMap ℚ ℂ v) : (minpoly (IntPoly s) y).eval₂ (aeval t').toRingHom v = 0 := by
  apply (algebraMap ℚ ℂ).injective
  rw [map_zero, Polynomial.hom_eval₂, ← hχ, ← hy, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
    minpoly.aeval, map_zero]

theorem coeff_x_pow_add_sum_range {R : Type} [CommRing R] (n : ℕ) (z : ℕ → R) (j : ℕ) :
    (Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k).coeff j =
      if j = n then 1 else if j < n then z j else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem nonempty_reduced_state_of_small_relation (hSC : SmallPolyClosure) (hPolynomialBounds : IntegralSizeClosure) (hExistsCharacter : SpecializationExists)
    (hSpecialization6 : RootSizeBound)
    (hRootLift : RootLifts) (hIntegralSizeBound : MinpolyTraceNormBounds) {G : ℕ → ℕ} (hG : ∀ b, stateReductionBound b ≤ G b)
    {X b s r d : ℕ}
    {a : Fin d → ℚ} (S : SumProductState X b (s + 1) r a) (hd : s + 1 + r = d) (hX : 2 ≤ X) (hdb : d ≤ b)
    (hrel : HasSmallRelation2 X b S.leftCoordinates) : Nonempty (SumProductState X (G b) s (r + 1) a) := by
  obtain ⟨H, hRelSpec, hHs, hHeightBound⟩ := hrel
  have hb : 1 ≤ b := by omega
  have hX1 : 1 ≤ X := by omega
  have hCoeffBound := hG b
  have hThreeLe : 3 * b ≤ G b := ((Nat.le_add_left (3 * b) _).trans (Nat.le_add_right _ _)).trans hCoeffBound
  have hMulAddLe : shearBound b * b + b ≤ G b := (Nat.le_add_left _ _).trans hCoeffBound
  have hbound : ∀ β, β ≤ scaledCoefficientBound b + scaledEvaluationBound b → (s + 1) * (b * b * β + b * b) ≤ G b :=
    fun β hβ =>
      (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hβ) _)).trans
        (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hCoeffBound)
  obtain ⟨e, h₀, he, hh₀, hlc⟩ := exists_bounded_shear_leading_coeff_const H hRelSpec
  have heLe : ∀ i, e i ≤ b := fun i => (he i).trans hHs.1
  obtain ⟨hPolyBounds, hHeadCoeff⟩ := small_shear_matrix_and_nat_degree_le hSC e H hX heLe hHs
  have hShearEq := eval_shear_matrix_eq_aeval e H S.leftCoordinates
  rw [hHeightBound] at hShearEq
  set t' : Fin s → ℚ := fun i => S.leftCoordinates i.succ - e i * S.leftCoordinates 0 with ht'
  have hConstLe : h₀.natAbs ≤ X ^ shearBound b := by
    have h := hPolyBounds.2 (shearMatrix e H).natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact nat_abs_le_of_small_const h
  have hD : 1 ≤ (shearMatrix e H).natDegree := by
    by_contra h0
    have hNatDegZero : (shearMatrix e H).natDegree = 0 := by omega
    have hc0 : (shearMatrix e H).coeff 0 = C h₀ := by rw [← hNatDegZero, Polynomial.coeff_natDegree, hlc]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hNatDegZero, hc0, Polynomial.eval₂_C] at hShearEq
    exact hh₀ (by simpa using hShearEq)
  obtain ⟨χ, hChiSpec⟩ := hExistsCharacter s fun i => algebraMap ℚ ℂ (t' i)
  have hχ : χ.comp intPolyEmbed = (algebraMap ℚ ℂ).comp (aeval t').toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((χ.comp intPolyEmbed).comp C)
        (((algebraMap ℚ ℂ).comp (aeval t').toRingHom).comp C)) c
    · simp [hChiSpec]
  have hChiInt : ∀ c : ℤ, χ (intPolyEmbed (C c)) = (c : ℂ) := fun c => by
    rw [← RingHom.comp_apply, hχ]
    simp
  have hShearNe : shearMatrix e H ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  have hqm : ((Polynomial.integralNormalization (shearMatrix e H)).map intPolyEmbed).Monic :=
    (Polynomial.monic_integralNormalization hShearNe).map _
  have hLeadCoeff : (χ.comp intPolyEmbed) (shearMatrix e H).leadingCoeff = (h₀ : ℂ) := by
    rw [hlc, RingHom.comp_apply, hChiInt]
  have hNormRoot : (((Polynomial.integralNormalization (shearMatrix e H)).map intPolyEmbed).map χ).IsRoot
      ((h₀ : ℂ) * algebraMap ℚ ℂ (S.leftCoordinates 0)) := by
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map, ← hLeadCoeff,
      Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD, hχ, ← Polynomial.hom_eval₂,
      hShearEq, map_zero, mul_zero]
  obtain ⟨τ, hTauRoot, hTauSpec⟩ := hRootLift s _ χ _ hqm hNormRoot
  have hTauBound : HasEvaluationBound X (integralRootBound b) τ := by
    refine hSpecialization6 X (shearBound b + b * shearBound b) s _ τ hX hqm (fun j => ?_) hTauRoot
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff]
    split_ifs
    · rw [map_one]
      exact evaluation_bound_one hX _
    · rw [hlc, map_mul, map_pow]
      refine evaluation_bound_mono hPolynomialBounds hX (evaluation_bound_mul hPolynomialBounds hX (integral_size_int_poly_embed hPolynomialBounds hX (hPolyBounds.2 j))
        (evaluation_bound_pow hPolynomialBounds hX (integral_size_int_poly_embed hPolynomialBounds hX (small_const_of_nat_abs_le (σ := Fin s) hConstLe)) _)) ?_
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hNormRootEq : (((Polynomial.integralNormalization (shearMatrix e H)).map intPolyEmbed).map
      (IntegralClosureRing s).val.toRingHom).natDegree ≤ b :=
    (Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le).trans
      (Polynomial.natDegree_integralNormalization.trans_le hHeadCoeff)
  have hValEq : ∀ y : IntegralClosureRing s, (IntegralClosureRing s).val.toRingHom y = (y : FracClosure s) := fun _ => rfl
  obtain ⟨intermediateField, -, hE2, hFieldSpec, hEFamily⟩ := exists_extension_finrank_le_of_monic_root
    (⊥ : IntermediateField (IntPolyFrac s) (FracClosure s)) b (τ : FracClosure s) _ (hqm.map _) hNormRootEq
    (fun j => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, hValEq, coe_polynomial_eq_algebra_map]
      exact IntermediateField.algebraMap_mem _ _)
    (Polynomial.IsRoot.map hTauRoot)
  rw [IntermediateField.finrank_bot, one_mul] at hEFamily
  have hScaledBound : HasEvaluationBound X (scaledCoefficientBound b) (intPolyEmbed (C (h₀ ^ (b - 1) * S.scale)) * τ) :=
    evaluation_bound_mul hPolynomialBounds hX (integral_size_int_poly_embed hPolynomialBounds hX
      (small_const_of_nat_abs_le (nat_abs_pow_mul_le hX hConstLe S.hDenom3.2 (by omega)))) hTauBound
  have hMemField : ((intPolyEmbed (C (h₀ ^ (b - 1) * S.scale)) * τ : IntegralClosureRing s) : FracClosure s) ∈ intermediateField := by
    rw [MulMemClass.coe_mul, coe_polynomial_eq_algebra_map]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) hE2
  have hChiScaled : χ (intPolyEmbed (C (h₀ ^ (b - 1) * S.scale)) * τ) =
      algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * S.leftCoordinates 0) := by
    have hPowSplit : (h₀ : ℂ) ^ b = (h₀ : ℂ) ^ (b - 1) * h₀ := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    rw [map_mul, hChiInt, hTauSpec, map_mul, map_mul, map_pow, map_intCast, map_intCast, hPowSplit]
    push_cast
    ring
  have hExistsY : ∀ j : Fin r, ∃ y : IntegralClosureRing s, HasEvaluationBound X (scaledEvaluationBound b) y ∧
      (∃ E : IntermediateField (IntPolyFrac s) (FracClosure s), (y : FracClosure s) ∈ E ∧
        FiniteDimensional (IntPolyFrac s) E ∧ Module.finrank (IntPolyFrac s) E ≤ b * b) ∧
      χ y = algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l) := by
    intro j
    obtain ⟨hMLe, hMs, hMAux⟩ := S.hEntries2 j
    generalize S.eqn j = M at hMLe hMs hMAux
    generalize ∑ l, (S.left (Sum.inr j) l : ℚ) * a l = u at hMAux ⊢
    have hEvalZero : M.eval₂ (aeval S.leftCoordinates).toRingHom (S.scale * u) = 0 := hMAux
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hMLe.coeff_natDegree, map_one,
      one_mul] at hEvalZero
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hEvalZero
    have hz : ∀ k : ℕ, ∃ z : IntegralClosureRing s,
        HasEvaluationBound X ((b * (M.natDegree - k) + 1) * integralRootBound b + (b * (M.natDegree - k) + 1)) z ∧
        (z : FracClosure s) ∈ (IntPolyFrac s)⟮(τ : FracClosure s)⟯ ∧
        ∀ (χ' : IntegralClosureRing s →+* ℂ) (c : ℂ), χ' τ = h₀ * c →
          χ' z = h₀ ^ (b * (M.natDegree - k)) * (shearMatrix e (M.coeff k)).eval₂ (χ'.comp intPolyEmbed) c := by
      intro k
      obtain ⟨hCoeffBounds, hCoeffSpec⟩ := small_shear_matrix_and_nat_degree_le hSC e (M.coeff k) hX heLe (hMs.2 k)
      refine exists_bounded_scaled_eval_mem_adjoin hPolynomialBounds hX _ (hCoeffBounds.mono hX1 le_rfl (shear_bound_le_integral_root_bound b)) ?_ h₀
        (hConstLe.trans (Nat.pow_le_pow_right hX1 (shear_bound_le_integral_root_bound b))) τ hTauBound
      rcases lt_or_ge k M.natDegree with hk | hk
      · exact hCoeffSpec.trans (Nat.le_mul_of_pos_right b (by omega))
      · rcases eq_or_lt_of_le hk with hk' | hk'
        · rw [← hk', hMLe.coeff_natDegree]
          simp [shearMatrix]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk']
          simp [shearMatrix]
    choose z hZBound6 hAlgebraic hChi2 using hz
    have hnb : M.natDegree ≤ b := hMs.1
    generalize M.natDegree = n at hEvalZero hZBound6 hChi2 hnb
    have hChiZ : ∀ k, χ (z k) =
        algebraMap ℚ ℂ ((h₀ : ℚ) ^ (b * (n - k)) * aeval S.leftCoordinates (M.coeff k)) := by
      intro k
      rw [hChi2 k χ _ hTauSpec, hχ, ← Polynomial.hom_eval₂, ht', eval_shear_matrix_eq_aeval, map_mul, map_pow,
        map_intCast]
    have key : ((h₀ : ℚ) ^ b * S.scale * u) ^ n + ∑ k ∈ Finset.range n,
        (h₀ : ℚ) ^ (b * (n - k)) * aeval S.leftCoordinates (M.coeff k) * ((h₀ : ℚ) ^ b * S.scale * u) ^ k
        = 0 := by
      have e1 : ∀ k ∈ Finset.range n, (h₀ : ℚ) ^ (b * (n - k)) * aeval S.leftCoordinates (M.coeff k) *
          ((h₀ : ℚ) ^ b * S.scale * u) ^ k =
            (h₀ : ℚ) ^ (b * n) * (aeval S.leftCoordinates (M.coeff k) * (S.scale * u) ^ k) := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hk)
        rw [show k + m + 1 - k = m + 1 by omega]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, mul_pow, mul_pow, ← pow_mul, mul_comm b n,
        mul_assoc, ← mul_add, add_comm, ← mul_pow, hEvalZero, mul_zero]
    set Q : Polynomial (IntegralClosureRing s) :=
      Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (z k) * Polynomial.X ^ k with hQ
    have hQCoeff : ∀ j, Q.coeff j = if j = n then 1 else if j < n then z j else 0 :=
      coeff_x_pow_add_sum_range n z
    have hQDeg : Q.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
      rw [hQCoeff, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hQMonic : Q.Monic :=
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hQDeg (by rw [hQCoeff, ite_eq_left rfl])
    have hQRoot : (Q.map χ).IsRoot (algebraMap ℚ ℂ ((h₀ : ℚ) ^ b * S.scale * u)) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, hQ]
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, hChiZ]
      rw [← map_zero (algebraMap ℚ ℂ), ← key]
      simp only [map_add, map_sum, map_mul, map_pow]
    obtain ⟨y, hYBound, hYSpec⟩ := hRootLift s Q χ _ hQMonic hQRoot
    refine ⟨y, ?_, ?_, hYSpec⟩
    · refine hSpecialization6 X ((b * b + 1) * integralRootBound b + (b * b + 1)) s Q y hX hQMonic (fun k => ?_) hYBound
      rw [hQCoeff]
      split_ifs
      · exact evaluation_bound_one hX _
      · have hm : b * (n - k) ≤ b * b := Nat.mul_le_mul_left b (by omega)
        exact evaluation_bound_mono hPolynomialBounds hX (hZBound6 k)
          (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)) (Nat.succ_le_succ hm))
      · exact evaluation_bound_zero hX _
    · have hle : (IntPolyFrac s)⟮(τ : FracClosure s)⟯ ≤ intermediateField := IntermediateField.adjoin_simple_le_iff.mpr hE2
      obtain ⟨E, -, hEntryMem3, hFieldStructure, hE⟩ := exists_extension_finrank_le_of_monic_root intermediateField n (y : FracClosure s)
        (Q.map (IntegralClosureRing s).val.toRingHom) (hQMonic.map _) (Polynomial.natDegree_map_le.trans hQDeg)
        (fun k => by
          rw [Polynomial.coeff_map, hQCoeff]
          split_ifs
          · rw [map_one]
            exact one_mem _
          · rw [hValEq]
            exact hle (hAlgebraic k)
          · rw [map_zero]
            exact zero_mem _)
        (Polynomial.IsRoot.map hYBound)
      exact ⟨E, hEntryMem3, hFieldStructure, hE.trans (Nat.mul_le_mul hEFamily hnb)⟩
  choose entries hEntryBound2 hEntryField hEntryEval using hExistsY
  have hLeftEq : (fun j : Fin s =>
      ∑ l, (((reductionMatrix (r := r) e * S.left) (Sum.inl j) l : ℤ) : ℚ) * a l) = t' := by
    funext j
    simp only [reduction_matrix_mul_apply_inl, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rfl
  have hInrZero : ∑ l, (((reductionMatrix (r := r) e * S.left) (Sum.inr 0) l : ℤ) : ℚ) * a l =
      S.leftCoordinates 0 := by
    simp only [reduction_matrix_mul_apply_inr, Fin.cons_zero]
    rfl
  have hInrSucc : ∀ j : Fin r,
      ∑ l, (((reductionMatrix (r := r) e * S.left) (Sum.inr j.succ) l : ℤ) : ℚ) * a l =
        ∑ l, (S.left (Sum.inr j) l : ℚ) * a l := fun j => by
    simp only [reduction_matrix_mul_apply_inr, Fin.cons_succ]
  refine ⟨{
    left := reductionMatrix (r := r) e * S.left
    right := S.right * inverseReductionMatrix (r := r) e
    inv := ⟨?_, ?_, ?_, ?_⟩
    scale := h₀ ^ b * S.scale
    hDenom3 := ⟨mul_ne_zero (pow_ne_zero _ hh₀) S.hDenom3.1,
      (nat_abs_pow_mul_le hX hConstLe S.hDenom3.2 le_rfl).trans (Nat.pow_le_pow_right hX1 hMulAddLe)⟩
    eqn := Fin.cons (minpoly (IntPoly s) (intPolyEmbed (C (h₀ ^ (b - 1) * S.scale)) * τ))
      fun j => minpoly (IntPoly s) (entries j)
    hEntries2 := fun i => ?_ }⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc S.left, S.inv.1, Matrix.one_mul,
      reduction_matrix_mul_inverse_eq_one]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (inverseReductionMatrix e), inverse_mul_reduction_matrix_eq_one,
      Matrix.one_mul, S.inv.2.1]
  · rintro (i | j) l
    · rw [reduction_matrix_mul_apply_inl]
      exact (nat_abs_sub_mul_le hX (heLe i) (S.inv.2.2.1 _ _) (S.inv.2.2.1 _ _)).trans
        (Nat.pow_le_pow_right hX1 (by omega))
    · rw [reduction_matrix_mul_apply_inr]
      exact (S.inv.2.2.1 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · rintro l (i | j)
    · rw [mul_inverse_reduction_matrix_apply_inl]
      exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [mul_inverse_reduction_matrix_apply_inr_zero]
        exact (nat_abs_add_sum_mul_le hX (by omega) heLe (S.inv.2.2.2 _ _)
          (fun _ => S.inv.2.2.2 _ _)).trans (Nat.pow_le_pow_right hX1 hThreeLe)
      · rw [mul_inverse_reduction_matrix_apply_inr_succ]
        exact (S.inv.2.2.2 _ _).trans (Nat.pow_le_pow_right hX1 (by omega))
  · refine Fin.cases ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩
      (fun j => ⟨minpoly.monic (integralClosure.isIntegral _), ?_, ?_⟩) i
    · exact (@hIntegralSizeBound X (scaledCoefficientBound b) (b * b) s intermediateField hFieldSpec _ hMemField hX
        (hEFamily.trans (Nat.le_mul_of_pos_left b hb)) hScaledBound).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_right _ _))
    · rw [Fin.cons_zero, hLeftEq, hInrZero, show ((h₀ ^ b * S.scale : ℤ) : ℚ) * S.leftCoordinates 0 =
        (h₀ : ℚ) ^ b * S.scale * S.leftCoordinates 0 by push_cast; ring]
      exact eval_minpoly_eq_zero_of_specialization χ t' hχ _ _ hChiScaled
    · obtain ⟨E, hEntryMem3, hFieldStructure, hE⟩ := hEntryField j
      exact (@hIntegralSizeBound X (scaledEvaluationBound b) (b * b) s E hFieldStructure _ hEntryMem3 hX hE (hEntryBound2 j)).1.mono hX1 le_rfl
        (hbound _ (Nat.le_add_left _ _))
    · rw [Fin.cons_succ, hLeftEq, hInrSucc, show ((h₀ ^ b * S.scale : ℤ) : ℚ) *
          ∑ l, (S.left (Sum.inr j) l : ℚ) * a l =
        (h₀ : ℚ) ^ b * S.scale * ∑ l, (S.left (Sum.inr j) l : ℚ) * a l by push_cast; ring]
      exact eval_minpoly_eq_zero_of_specialization χ t' hχ _ _ (hEntryEval j)

end ArithBounds.Construction6.SumProductStateReduction2

namespace ArithBounds.Construction6
open SumProductStateReduction2

theorem exists_sum_product_reduction_bound : HeightBoundFromAuxiliaryStatements :=
  fun hSC hPolynomialBounds hExistsCharacter hSpecialization6 _ hRootLift _ hIntegralSizeBound => ⟨stateReductionBound, fun _ _ hG _ _ _ _ _ _ S hd hX hdb hrel =>
    nonempty_reduced_state_of_small_relation hSC hPolynomialBounds hExistsCharacter hSpecialization6 hRootLift hIntegralSizeBound hG S hd hX hdb hrel⟩

end ArithBounds.Construction6
