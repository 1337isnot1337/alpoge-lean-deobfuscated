/- Reading edition
Combines independent evaluation mass with Wronskian product expansions and nonarchimedean
determinant bounds to prove a local height bound proportional to μ times the logarithm of
a uniformizer.
-/

import P.SurfaceInequalities.E.EvaluationIndependenceAndMultiplicity
import P.SurfaceInequalities.P.PlaceComparisonAndBudgetLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

theorem exists_bases_with_wronskian_coeff_bounds (hValData : NumberFieldValuationRingProperties) (hDenomBound7 : UniformCoordinateDenominator) : forAllLocalDerivations fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O]
    (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (N : ℕ → ℕ), IsAffinePairCover O d B θ → HasIndependentEvaluationMass O d B θ μ →
    (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧ ∀ φ, IsRegular3 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ (m : Fin (N 32) → ℕ) (G : ∀ w, Fin (N w) → K) (G' : Fin (N 32) → K), μ ≤ ∑ j, m j ∧
      (∀ w ≥ 2, IsSectionBasis O d B θ w (G w)) ∧ IsSectionBasis O d B θ 32 G' ∧ ∀ i i' l, ∃ y : Fin (N 32) → O,
        (G 7 i * d (G 7 i') - G 7 i' * d (G 7 i)) * G 17 l = ∑ j, (y j : F) • G' j ∧ ∀ j, y j ∈ maximalIdeal O ^ m j := by
  intro F K _ _ _ _ algInst3 O d hO hd _ n B θ μ N hA ⟨k, _, ν, M, ev, m, ρ, φ, g, h, h1, h2, h3, h4⟩ he
  have hBasisExists : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      IsSectionBasis O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := exists_basis_of_affine_pair_cover hValData hDenomBound7 F K algInst3 O d hO hd n B θ hA w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, model_data_reduction_proof.basis_div_pow_mem O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G f hBasisExists using hBasisExists
  have st : ∀ (w M' : ℕ) (φ' : Fin M' → K) (g' : Fin M' → ∀ i, B i), (∀ j, IsRegular3 d w (φ' j)) →
      (∀ j i, (g' j i : K) = φ' j / θ i ^ w) → (LinearIndependent k fun p j => ev p (g' j)) →
      LinearIndependent k fun p j => ev p (f (w + 2) j) := fun w M' φ' g' r1 r2 hIndep =>
    h.linear_independent_eval_of_mul_span h3 hIndep fun i l => ((hBasisExists _ (by omega)).1.exists_common_expansion_coefficients (hBasisExists _ (by omega)).2 ((h1 i).mul (r1 l)) (by ring) _ fun k => by
      rw [Pi.mul_apply, Subalgebra.coe_mul, h2, r2, div_mul_div_comm, ← pow_add]).imp fun _ h => h.2
  have ind : ∀ e, LinearIndependent k fun p j => ev p (f (2 * e + 2 + 2) j) := fun e => by
    induction e with
    | zero => exact st 2 _ _ _ h1 h2 h3
    | succ e ih => exact st (2 * e + 2 + 2) _ _ _ (hBasisExists _ (by omega)).1.generator_mem_weight_space (hBasisExists _ (by omega)).2 ih
  obtain ⟨γ, hGamma, hGammaSpec⟩ := h.exists_unimodular_eval_adapted_matrix (g := f 32) (ind 14)
  have hν : ν ≤ N 32 := by simpa using (ind 14).fintype_card_le_finrank
  have c1 := model_data_reduction_proof.weightedBasis_unimodular_transform O d B θ (hBasisExists 32 (by omega)).1 γ hGamma
  refine ⟨fun j => if h : j < ν then m ⟨j, h⟩ else 0, G, _, h4.trans ?_, fun w hw => (hBasisExists w hw).1, c1, fun i i' l => ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hν))))
    simp
  let δ : Fin (N 7) → ∀ i, B i := fun j k => ⟨_, (hA.1 k).stability_of_bounds _ (f 7 j k).2⟩
  have hδ : ∀ j, δ j ∈ base_scale_input O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f 7 j k).2, rfl⟩
  obtain ⟨hScaledLe, hTagCap⟩ := hBasisExists 7 (by omega)
  obtain ⟨hFirstCard, hConstrCost⟩ := hBasisExists 17 (by omega)
  obtain ⟨y, hyMem41, y2⟩ := c1.exists_common_expansion_coefficients (fun j => coe_sum_smul_apply_eq_div (hBasisExists 32 (by omega)).2 (γ j))
    (((hScaledLe.generator_mem_weight_space i).wronskian7 (hScaledLe.generator_mem_weight_space i')).mul (hFirstCard.generator_mem_weight_space l)) rfl ((f 7 i * δ i' - f 7 i' * δ i) * f 17 l) fun k => by
      have t0 := (hA.1 k).ne
      have u : ∀ j, G 7 j = f 7 j k * θ k ^ 7 := fun j => by rw [hTagCap, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
      simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, hConstrCost, u, wronskian_mul_right, δ]
      field_simp
      ring
  refine ⟨y, hyMem41, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · exact hGammaSpec y j hj (y2 ▸ Ideal.mul_mem_right _ _ (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · simp

section

variable {v : AbsoluteValue Qbar ℝ} (hWitness : IsNonarchimedean v) {ι : Type} [Fintype ι]
include hWitness

theorem valuation_sum_le_of_forall_le2 (a : ι → Qbar) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, v (a i) ≤ t) : v (∑ i, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (hWitness a b).trans (max_le ha hb)) (by simpa) fun i _ => h i

theorem valuation_det_le_prod_column_bounds [DecidableEq ι] (γ : Matrix ι ι Qbar) (c : ι → ℝ) (h : ∀ i j, v (γ i j) ≤ c j) : v γ.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply']
  refine valuation_sum_le_of_forall_le2 hWitness _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  rcases Int.units_eq_one_or σ.sign with e | e <;>
    simpa [e, map_prod] using Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h (σ j) j

end

theorem local_height_bound_of_independent_mass (hValData : NumberFieldValuationRingProperties) (hDenomBound7 : UniformCoordinateDenominator) (hPluriform : PluriformSpaceDimensions) (hAdaptedBasis4 : AdaptedBasisLocalIntegrality) :
    forAllDescendedFrames fun {F _ K} _ _ _ _ _ _ _ _ X d => ∀ (l : FinitePlace F) (O : ValuationSubring F)
      [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (q : F) (v : AbsoluteValue Qbar ℝ), O ≠ ⊤ → d ≠ 0 →
      2 ≤ genus2 Qbar K → (∀ a, a ∈ O ↔ l a ≤ 1) → TangentFrame.IsCompatible6 v l → q ≠ 0 → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
      IsAffinePairCover O d B θ → HasIndependentEvaluationMass O d B θ μ → HasIntegralWronskianBasis (genus2 Qbar K) v X (-(μ * Real.log (v (up q)))) := by
  intro F K₀ _ _ _ _ algInst3 K _ _ _ _ _ _ _ _ X d hadj hx hD l O _ n B θ μ q v hT hd hg hO hWitness q0 hqPos hq hA hN a U ha
  have hR := hPluriform F K₀ algInst3 K X d hadj hx hD
  obtain ⟨m, G, G', hm, hG, hG', hw⟩ := exists_bases_with_wronskian_coeff_bounds hValData hDenomBound7 F K₀ algInst3 O d hT hd n B θ μ _ hA hN fun w hw => (hR w).2.2 hw hg
  have hValIff : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (hWitness.apply_le_one a).trans (hO a).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p1 : v (up (π : F)) ≤ v (up q) := (hWitness.apply_up_le_iff _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
    (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
      (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
  have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    push_cast
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) ((hValIff b).2 b.2)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
  have hAlgebraMapSmul : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have int : ∀ w : ℕ, 2 ≤ w → ∀ φ ∈ X.R w 0,
      (∀ V : ValuationSubring K, LiesOverAbsoluteValue V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) →
      ∃ x : Fin _ → Qbar, φ = ∑ j, x j • algebraMap K₀ K (G w j) ∧ ∀ j, v (x j) ≤ 1 := fun w hw φ h1 h2 => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    rw [(hR w).1, show {φ | IsRegular3 d w φ} = (Submodule.span F (Set.range (G w)) : Set K₀) from Set.ext (hG w hw).2.1,
      model_data_reduction_proof.span_map_span_eq_span_range] at h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1 h1
    refine ⟨x, rfl, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨j, Finset.mem_univ j⟩
    refine (hi j (Finset.mem_univ j)).trans ?_
    rcases eq_or_ne (x i) 0 with e | e
    · simp [e]
    obtain ⟨V, hV, h3⟩ := hAdaptedBasis4 F K₀ algInst3 K X d hadj hx hD O n B θ hT hA.1 w _ _ (hG w hw) v hValIff (fun j => (x i)⁻¹ * x j) U
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ j)) (v.nonneg _))
      ⟨i, by rw [inv_mul_cancel₀ e, map_one]⟩
    obtain ⟨c, hc, u, hu, h4⟩ := h2 V hV
    refine (hV _).1 ?_
    convert mul_mem hc (h3 u hu) using 1
    simp only [mul_smul, ← Finset.smul_sum, Function.comp_apply] at h0 h4 ⊢
    rw [← mul_div_assoc, ← h4, Algebra.smul_def, map_inv₀]
    field_simp
  choose y hyMem41 y2 using hw
  choose x x1 scaled_C_zero_add_beta_le_C_zero_aux using fun i => int 7 (by omega) _ (ha i).1.1 (ha i).1.2
  choose x' cubic_constant_bound_le_n Delta_le_v_zero_mul_two_pow_T using fun i => int 7 (by omega) _ (ha i).2.1.1 (ha i).2.1.2
  choose z hOneLeZ2 topGram using fun i => int 17 (by omega) _ (ha i).2.2.1 (ha i).2.2.2
  refine ⟨fun j => algebraMap K₀ K (G' j), fun i j => ∑ α, ∑ β, ∑ ζ, x i α * x' i β * z i ζ * up (y α β ζ j : F),
    fun j => ⟨?_, fun V hV => ?_⟩, fun i => ?_, ?_⟩
  · exact (hR 32).1.ge (Submodule.subset_span ⟨_, hG'.generator_mem_weight_space j, rfl⟩)
  · obtain ⟨i, hi⟩ := hA.2 (V.comap (algebraMap K₀ K)) fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F Qbar K, hV, hValIff]
    obtain ⟨c, hc, u, hθ⟩ := (hA.1 i).log _ hi
    refine ⟨_, mul_mem (hi (model_data_reduction_proof.basis_div_pow_mem O d B θ hG' j i)) (pow_mem hc 32), algebraMap K₀ K u, ?_⟩
    simp only [hD, ← map_div₀, ← map_pow, ← map_mul]
    rw [mul_assoc, ← mul_pow, ← hθ, div_mul_cancel₀ _ (pow_ne_zero _ (hA.1 i).ne)]
  · have hMapEq := fun α β ζ => congrArg (algebraMap K₀ K) (hyMem41 α β ζ)
    simp only [map_mul, map_sub, ← hD, map_sum, hAlgebraMapSmul] at hMapEq
    simp only [Finset.sum_smul, mul_smul _ (up _)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (dim (genus2 Qbar K) 32)))), ← Finset.smul_sum, ← hMapEq]
    rw [wronskian7, x1, cubic_constant_bound_le_n, hOneLeZ2, mul_comm (∑ j, x' i j • _)]
    simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    simp only [Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · have hvPos : 0 < v (up q) := v.pos ((map_ne_zero _).2 q0)
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hvPos]
    refine inv_mul_le_one_of_le₀ ((valuation_det_le_prod_column_bounds hWitness.1 _ (fun j => v (up q) ^ m j) fun i j => ?_).trans ?_) (by positivity)
    · refine valuation_sum_le_of_forall_le2 hWitness.1 _ (by positivity) fun α => valuation_sum_le_of_forall_le2 hWitness.1 _ (by positivity) fun β =>
        valuation_sum_le_of_forall_le2 hWitness.1 _ (by positivity) fun ζ => ?_
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (mul_le_one₀ (mul_le_one₀ (scaled_C_zero_add_beta_le_C_zero_aux i α) (v.nonneg _) (Delta_le_v_zero_mul_two_pow_T i β)) (v.nonneg _)
        (topGram i ζ))).trans (p2 _ _ (y2 α β ζ j))
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hvPos.le ((hWitness.apply_up_lt_one_iff q).2 hqPos).le hm

end ArithmeticCore.BogomolovMiyaokaYauTheory.ActiveKeysBounded
