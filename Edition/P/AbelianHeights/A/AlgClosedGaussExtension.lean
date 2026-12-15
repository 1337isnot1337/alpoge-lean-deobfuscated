/- Reading edition
Builds a one-variable rational function field, shows Gauss valuations there take base
values, and transfers this through algebraic extensions to construct an algebraically
closed valued field containing a Gauss element.
-/

module
public import P.AbelianHeights.R.ResidueTranscendenceAndGaussValuations
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
open Dual
open scoped NNReal

variable {Φ : Type} [Field Φ]

variable (Φ) in
private abbrev UnivariateFractionField : Type := FractionRing (MvPolynomial (Fin 1) Φ)

variable (Φ) in
private def rationalFunctionVar : UnivariateFractionField Φ := algebraMap (MvPolynomial (Fin 1) Φ) (UnivariateFractionField Φ) (MvPolynomial.X 0)

private theorem aeval_var_eq_algebraMap (P : MvPolynomial (Fin 1) Φ) :
    MvPolynomial.aeval ![rationalFunctionVar Φ] P = algebraMap (MvPolynomial (Fin 1) Φ) (UnivariateFractionField Φ) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply Φ (MvPolynomial (Fin 1) Φ) (UnivariateFractionField Φ),
      MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    obtain rfl := Subsingleton.elim i 0
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
    rfl

private theorem var_algebraicIndependent : AlgebraicIndependent Φ ![rationalFunctionVar Φ] := by
  have h : ![rationalFunctionVar Φ] = IsScalarTower.toAlgHom Φ (MvPolynomial (Fin 1) Φ) (UnivariateFractionField Φ) ∘ MvPolynomial.X := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  rw [h]
  exact (MvPolynomial.algebraicIndependent_X (Fin 1) Φ).map' (IsFractionRing.injective _ _)

private theorem adjoin_var_eq_top : IntermediateField.adjoin Φ (Set.range ![rationalFunctionVar Φ]) = ⊤ := by
  have hm : ∀ P : MvPolynomial (Fin 1) Φ,
      MvPolynomial.aeval ![rationalFunctionVar Φ] P ∈ IntermediateField.adjoin Φ (Set.range ![rationalFunctionVar Φ]) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) Φ) x
  rw [← aeval_var_eq_algebraMap, ← aeval_var_eq_algebraMap]
  exact div_mem (hm a) (hm b)

private theorem gauss_valuation_algebra_map (w : Valuation Φ ℝ≥0) (v : Valuation (UnivariateFractionField Φ) ℝ≥0) (hWitness : Dual.IsGaussValuation w v ![rationalFunctionVar Φ])
    (a : Φ) : v (algebraMap Φ (UnivariateFractionField Φ) a) = w a := by
  classical
  have h := hWitness (MvPolynomial.C a)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases ha : a = 0 <;> simp [ha, MvPolynomial.support_C]

private theorem valuation_polynomial_in_base_values (s : FinitePlace5) (w : Valuation Φ ℝ≥0) (hw : ∀ x, ∃ c, w x = s.v c)
    (v : Valuation (UnivariateFractionField Φ) ℝ≥0) (hWitness : Dual.IsGaussValuation w v ![rationalFunctionVar Φ]) (P : MvPolynomial (Fin 1) Φ) :
    ∃ c, v (algebraMap _ (UnivariateFractionField Φ) P) = s.v c := by
  rw [← aeval_var_eq_algebraMap, hWitness P]
  rcases P.support.eq_empty_or_nonempty with he | hNonzero
  · exact ⟨0, by simp [he]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ hNonzero fun d => w (P.coeff d)
    obtain ⟨c, hc⟩ := hw (P.coeff d)
    exact ⟨c, hd.trans hc⟩

private theorem valuation_rational_in_base_values (s : FinitePlace5) (w : Valuation Φ ℝ≥0) (hw : ∀ x, ∃ c, w x = s.v c)
    (v : Valuation (UnivariateFractionField Φ) ℝ≥0) (hWitness : Dual.IsGaussValuation w v ![rationalFunctionVar Φ]) (y : UnivariateFractionField Φ) : ∃ c, v y = s.v c := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) Φ) y
  obtain ⟨c₁, h₁⟩ := valuation_polynomial_in_base_values s w hw v hWitness a
  obtain ⟨c₂, h₂⟩ := valuation_polynomial_in_base_values s w hw v hWitness b
  exact ⟨c₁ / c₂, by rw [map_div₀, map_div₀, h₁, h₂]⟩

private theorem exists_equal_valuations_of_sum_zero {Ω ι : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (s : Finset ι) (y : ι → Ω)
    (hs : ∑ i ∈ s, y i = 0) (hNonzero : ∃ i ∈ s, y i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ y i ≠ 0 ∧ w (y i) = w (y j) := by
  classical
  obtain ⟨k, hk, hyk⟩ := hNonzero
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => w (y i)) ⟨k, hk⟩
  have hyi : y i ≠ 0 := by
    intro h0
    have h1 := hmax k hk
    rw [h0, map_zero] at h1
    exact hyk ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  have hWNeZero : w (y i) ≠ 0 := (Valuation.ne_zero_iff w).2 hyi
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ j ∈ s.erase i, w (y j) < w (y i) := fun j hj =>
    lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
      (fun h => hcon i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm hyi h.symm)
  have hsum := w.map_sum_lt hWNeZero hlt
  rw [← Finset.add_sum_erase s y hi, add_eq_zero_iff_eq_neg] at hs
  have h2 := congrArg w hs
  rw [Valuation.map_neg] at h2
  rw [← h2] at hsum
  exact lt_irrefl _ hsum

private theorem root_in_base_values_of_pow_eq (s : FinitePlace5) {A B r : ℝ≥0} {i j : ℕ} (hij : i < j) (hB : B ≠ 0) (hr : r ≠ 0)
    (h : A * r ^ i = B * r ^ j) (hA' : ∃ c, A = s.v c) (hB' : ∃ c, B = s.v c) : ∃ c, r = s.v c := by
  obtain ⟨a, rfl⟩ := hA'
  obtain ⟨b, rfl⟩ := hB'
  have hn : 0 < j - i := Nat.sub_pos_of_lt hij
  have hj : r ^ j = r ^ (j - i) * r ^ i := by rw [← pow_add, Nat.sub_add_cancel hij.le]
  have hPowEq : r ^ (j - i) = s.v (a / b) := by
    rw [map_div₀, eq_div_iff hB]
    apply mul_right_cancel₀ (pow_ne_zero i hr)
    rw [h, hj]
    ring
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  refine ⟨z, (pow_left_inj₀ zero_le zero_le hn.ne').1 ?_⟩
  rw [hPowEq, ← hz, map_pow]

private theorem algebraic_extension_values_in_base {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (s : FinitePlace5) (v : Valuation K ℝ≥0) (hWitness : ∀ y, ∃ c, v y = s.v c) (w₀ : Valuation Ω ℝ≥0)
    (hw₀ : ∀ y, w₀ (algebraMap K Ω y) = v y) (x : Ω) : ∃ c, w₀ x = s.v c := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  rw [Polynomial.aeval_eq_sum_range] at hpx
  obtain ⟨i, -, j, -, hij, hyi, heq⟩ := exists_equal_valuations_of_sum_zero w₀ _ _ hpx
    ⟨p.natDegree, Finset.self_mem_range_succ _, by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (Polynomial.leadingCoeff_ne_zero.2 hp)) (pow_ne_zero _ hx)⟩
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, hw₀, hw₀] at heq
  have hr : w₀ x ≠ 0 := (Valuation.ne_zero_iff w₀).2 hx
  have hA : v (p.coeff i) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 fun h => hyi (by rw [h, zero_smul])
  have hB : v (p.coeff j) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at heq
    exact mul_ne_zero hA (pow_ne_zero _ hr) heq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact root_in_base_values_of_pow_eq s hlt hB hr heq (hWitness _) (hWitness _)
  · exact root_in_base_values_of_pow_eq s hlt hA hr heq.symm (hWitness _) (hWitness _)

private theorem is_alg_closed_residue_field3 {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w₀ : Valuation Ω ℝ≥0) :
    IsAlgClosed (IsLocalRing.ResidueField w₀.valuationSubring) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, hLifts, -, hMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective (f := IsLocalRing.residue w₀.valuationSubring)
      IsLocalRing.residue_surjective p)) hp
  have hDegreeNeZero : (q.map (algebraMap w₀.valuationSubring Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (by rw [hMonic.leadingCoeff, map_one]; exact one_ne_zero)]
    intro h0
    have h1 := Polynomial.degree_pos_of_irreducible hirr
    rw [← hLifts, Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _
      (by rw [hMonic.leadingCoeff, map_one]; exact one_ne_zero), h0] at h1
    exact lt_irrefl _ h1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hDegreeNeZero
  have hint : IsIntegral w₀.valuationSubring z := ⟨q, hMonic, by rw [← Polynomial.eval_map]; exact hz⟩
  have hValLeOne : w₀ z ≤ 1 := (Valuation.valuationSubring.integers (v := w₀)).isIntegral_iff_v_le_one.1 hint
  set z' : w₀.valuationSubring := ⟨z, (w₀.mem_valuationSubring_iff z).2 hValLeOne⟩
  have h0 : q.eval z' = 0 := by
    apply Subtype.ext
    change algebraMap w₀.valuationSubring Ω (q.eval z') = 0
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    exact hz
  refine ⟨IsLocalRing.residue w₀.valuationSubring z', ?_⟩
  rw [← hLifts, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem exists_alg_closed_extension_with_gauss : ExistsGaussTranscendentalExt := by
  intro hGoingUp hGE Φ _ _ s w hw
  obtain ⟨v, hWitness⟩ := hGE Φ (UnivariateFractionField Φ) 1 ![rationalFunctionVar Φ] w var_algebraicIndependent adjoin_var_eq_top
  obtain ⟨w₀, hw₀⟩ := hGoingUp (UnivariateFractionField Φ) (AlgebraicClosure (UnivariateFractionField Φ)) v
  let ι : Φ →+* AlgebraicClosure (UnivariateFractionField Φ) :=
    (algebraMap (UnivariateFractionField Φ) (AlgebraicClosure (UnivariateFractionField Φ))).comp (algebraMap Φ (UnivariateFractionField Φ))
  letI : Algebra AlgebraicNumbers3 (AlgebraicClosure (UnivariateFractionField Φ)) := (ι.comp (algebraMap AlgebraicNumbers3 Φ)).toAlgebra
  let l : Φ →ₐ[AlgebraicNumbers3] AlgebraicClosure (UnivariateFractionField Φ) := { ι with commutes' := fun _ => rfl }
  have hValuationEq : segmentPoint w₀ l = w :=
    Valuation.ext fun a => (hw₀ (algebraMap Φ (UnivariateFractionField Φ) a)).trans (gauss_valuation_algebra_map w v hWitness a)
  refine ⟨AlgebraicClosure (UnivariateFractionField Φ), inferInstance, inferInstance, inferInstance, w₀, l,
    algebraMap (UnivariateFractionField Φ) (AlgebraicClosure (UnivariateFractionField Φ)) (rationalFunctionVar Φ), ⟨fun c => ?_, fun x => ?_⟩, hValuationEq,
    is_alg_closed_residue_field3 w₀, ?_⟩
  · change w₀ (algebraMap (UnivariateFractionField Φ) _ (algebraMap Φ (UnivariateFractionField Φ) (algebraMap AlgebraicNumbers3 Φ c))) = s.v c
    rw [hw₀, gauss_valuation_algebra_map w v hWitness, hw.1]
  · exact algebraic_extension_values_in_base s v (valuation_rational_in_base_values s w hw.2 v hWitness) w₀ hw₀ x
  · intro P
    have hg : (algebraMap (UnivariateFractionField Φ) (AlgebraicClosure (UnivariateFractionField Φ)) ∘ ![rationalFunctionVar Φ]) =
        ![algebraMap (UnivariateFractionField Φ) (AlgebraicClosure (UnivariateFractionField Φ)) (rationalFunctionVar Φ)] := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      rfl
    change w₀ (MvPolynomial.eval₂ ι ![algebraMap (UnivariateFractionField Φ) (AlgebraicClosure (UnivariateFractionField Φ)) (rationalFunctionVar Φ)] P) = _
    rw [← hg, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, hw₀, hWitness P, hValuationEq]

end ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
