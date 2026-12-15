/- Reading edition
Combines discriminant estimates, local reduction criteria and bounded certificate
constructions to prove termination, soundness and completeness of the partial enumeration
under weighted tangent height bounds.
-/

import P.Periods.W.WeightedTangentUniformBoundAssembly
import P.Periods.B.BoundedEncodingCertificateCorrectness
import P.Periods.C.ComputablePeriodEncodingEnumerationPart2

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois Transcendence.K NumberField Module Finset BoundedHeightSearch Witnesses AbelianVarietyArithmetic.ArithmeticAuxiliaries

variable {n : ℕ} {K : ComplexSubfield} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (RawEncoding n)}

omit [NumberField K] in
theorem exists_ringOfIntegers_eq (int : IsIntegral ℤ (basisCombination2 β δ)) : ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem certificate_iff_good_at_unit_places (int : IsIntegral ℤ (basisCombination2 β δ)) {g m : ℕ} {c : ThetaCertificate g k m} (v : c.IsValidCertificate2 K ν) (nine : 9 ∣ k)
    {A : AbelianVariety3 K} (d : c.PresentsVariety A) : c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) ∧ c.ThreeTorsionConditions K (3 * basisCombination2 β δ) ↔
      ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e (basisCombination2 β δ)‖ = 1 → GoodReduction3 A w := by
  obtain ⟨x, hx⟩ := exists_ringOfIntegers_eq int
  rw [basisCombination2, ← hx]
  exact (and_congr (v.good_reduction_away_iff_enumeration d x) (v.certificate_iff_good_reduction_at_units nine (fun B _ _ => has_compatible_period_representations B) d x)).trans (goodReduction_unit_iff_two_three x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem discr_natAbs_le : (discr K).natAbs ≤ arithmeticModulusBound T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, basis_is_integral table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) := Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a) (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ => (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (norm_embedding_basis_le table hM σ i) (norm_embedding_basis_le table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem inertia_fixes_above_modulus : ∀ z ∈ K, IsFixedByLargePrimeInertia (arithmeticModulusBound T δ b) z :=
  (inertia_discriminant_criterion K _).2 fun _ _ lt q => lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (discr_natAbs_le table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (basisCombination2 β δ))
include δ₀ int

theorem norm_delta_and_double_eq_one (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (hp : arithmeticModulusBound T δ b < p) :
    ‖ι (basisCombination2 β δ)‖ = 1 ∧ ‖ι (2 * basisCombination2 β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ringOfIntegers_eq int
  have x₀ : x ≠ 0 := fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [arithmeticModulusBound, constraint_matrix_eq_left_mul_matrix table, ← Algebra.norm_eq_matrix_det, ← hx, ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (norm_nat_cast_lt_one_iff_dvd.1 o)).not_gt lt
  have one : ‖ι (basisCombination2 β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K AlgNumbers) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [basisCombination2, ← hx]
    exact le_antisymm (hStepLe3 (ι.comp (algebraMap K AlgNumbers)) x) (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hStepLe3 _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by omega))⟩

omit table δ₀ in
theorem sound_of_output_certificates (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : ThetaCertificate g k m, c.IsValidCertificate2 K ν ∧
    c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) ∧ c.ThreeTorsionConditions K (3 * basisCombination2 β δ) ∧
      ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.realize2 β) A) :
    ∀ x ∈ out, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A := fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, certificate_valid⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.exists_realization
  ⟨A, ⟨dim.trans_le hg, (certificate_iff_good_at_unit_places int valid nine d).1 ⟨two, three⟩⟩, certificate_valid A d⟩

theorem complete_of_small_certificates {S : ℕ} (bound : Bounded2 (b + n) (arithmeticModulusBound T δ b) S)
    (hk : (dimensionAdjustedFactorialBound (b + n) S).factorial = k)
    (hH : presentationCoefficientBound (b + n) (arithmeticModulusBound T δ b) S + 2 * certificateDenominator b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : ThetaCertificate g k m), c.IsValidCertificate2 K (arithmeticModulusBound T δ b) → c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) →
      c.ThreeTorsionConditions K (3 * basisCombination2 β δ) → c.Small2 H → 2 * certificateDenominator g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.realize2 β) A)
    (A : AbelianVariety3 K) (good : GoodReductionAwayFrom b (basisCombination2 β δ) A) : ∃ x ∈ out, QuotientRepresentation (x.realize2 β) A := by
  have := bound.certificateOfLists K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, arithmeticModulusBound]
    omega) (discr_natAbs_le table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (norm_delta_and_double_eq_one table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (certificate_iff_good_at_unit_places int valid (hk ▸ nine_dvd_adjusted_factorial _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le, q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (mul_ne_zero (by decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

theorem exists_sound_output_complete_of_bound (E b : ℕ) : ∃ out ∈ partialEncodingsOfHeightBound T E δ b,
    (∀ x ∈ out, ∃ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A ∧ QuotientRepresentation (x.realize2 β) A) ∧
      (Bounded2 (b + n) (arithmeticModulusBound T δ b) (searchBound (b + n) (arithmeticModulusBound T δ b) E) →
        ∀ A : AbelianVariety3 K, GoodReductionAwayFrom b (basisCombination2 β δ) A → ∃ x ∈ out, QuotientRepresentation (x.realize2 β) A) := by
  unfold partialEncodingsOfHeightBound
  generalize searchBound (b + n) (arithmeticModulusBound T δ b) E = S
  exact (exists_complete_encoding_list table δ₀ int (Nat.factorial_ne_zero _) (nine_dvd_adjusted_factorial _ S)
    (inertia_fixes_above_modulus table) (fun p _ ι l => (norm_delta_and_double_eq_one table δ₀ int p ι l).2) b _).imp fun _ q =>
      ⟨q.1, sound_of_output_certificates int (nine_dvd_adjusted_factorial _ S) q.2.1,
        fun bound => complete_of_small_certificates table δ₀ int bound rfl rfl q.2.2⟩

omit table δ₀ int in
theorem partial_period_enumeration_correct : PartialPeriodEnumerationCorrect := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (exists_sound_output_complete_of_bound table δ₀ int _ b).imp fun _ q => ⟨q.1, q.2.1, q.2.2 (uniform_bounds_of_weighted_tangent e C h _ _ _ le_rfl)⟩

end PeriodLatticeRealization.PeriodEncodingEnumeration
