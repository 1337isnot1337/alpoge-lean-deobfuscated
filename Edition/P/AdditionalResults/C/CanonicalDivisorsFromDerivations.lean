/- Reading edition
Studies valuations of derivatives of local parameters, constructs divisors for nonzero
derivations, and proves that these divisors are canonical in characteristic zero.
-/

module
public import P.AdditionalResults.L.LocalGeneratorsAndDerivationBounds
public import P.AdditionalResults.T.TraceResiduesAndDifferentialPullback
public import P.AdditionalResults.R.RiemannRochViaAdeleDuality

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]
set_option linter.unusedSectionVars false

theorem exists_derivation_apply_eq_one2 {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := exists_separable_ratfunc_tower ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem valuation_derivation_le_uniformizer (d : Derivation k F F) (P : Place2 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := exists_finite_local_generators (transcendental_of_order_one P P.uniformizer_spec.2.1) (separable_of_order_eq_one P P.uniformizer_spec.2.1)
  obtain ⟨s1, s2⟩ := hs P (valuation_uniformizer_lt_one P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => val_deriv_le_of_generator_bounds d P (valuation_uniformizer_lt_one P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := exists_residue_add_uniformizer_mul P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.uniformizer_spec.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (valuation_uniformizer_lt_one P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem ne_zero_and_val_eq_of_order_one (P : Place2 k F) {u : F} (hu : P.ord2 u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [Place2.ord2] at hu
  exact ⟨this, by rw [P.v_eq_sum_V this, hu, P.uniformizer_spec.1]⟩

theorem val_deriv_unit_mul_uniformizer_pow {d : Derivation k F F} (hd : d ≠ 0) (P : Place2 k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (derivation_eq_zero_of_parameter_zero (separable_of_order_eq_one P P.uniformizer_spec.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (valuation_derivation_le_uniformizer d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (valuation_uniformizer_lt_one P))

theorem deriv_uniformizer_ne_zero_and_val_eq {d : Derivation k F F} (hd : d ≠ 0) (P : Place2 k F) {u : F} (hu : P.ord2 u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (derivation_eq_zero_of_parameter_zero (separable_of_order_eq_one P P.uniformizer_spec.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (ne_zero_and_val_eq_of_order_one P hu).2, div_self ((P.1.ne_zero_iff).2 (uniformizer_ne_zero P))]
  refine ⟨fun e => hd (derivation_eq_zero_of_parameter_zero (separable_of_order_eq_one P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (uniformizer_ne_zero P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (valuation_derivation_le_uniformizer d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (valuation_uniformizer_lt_one P))

theorem derivation_ne_zero_of_transcendental3 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := finite_dimensional_over_parameter hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (derivation_eq_zero_of_parameter_zero inferInstance d e)

theorem exists_derivation_divisor {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, IsDerivationDivisor d W := by
  obtain ⟨t, t₁, t₂⟩ := exists_separating_function (k := k) (F := F)
  obtain ⟨s, hs⟩ := exists_finite_local_generators t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (derivation_eq_zero_of_parameter_zero t₂ d e)
  have fin : ∀ f : F, {P : Place2 k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | hfNeZero3
    · simp
    exact (finite_valuation_ne_one3 hfNeZero3).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.ord2 (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (finite_valuation_ne_one3 t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.ord2 (d P.u) = 0 by
    rw [Place2.ord2, (val_deriv_le_of_generator_bounds d P c.1.1 s1 c.2.le c.1.2 (valuation_uniformizer_lt_one P).le (s2 _ (valuation_uniformizer_lt_one P).le)).antisymm
      (c.2.ge.trans (valuation_derivation_le_uniformizer d P c.1.1)), WithZero.log_one, neg_neg])

theorem canonical_of_add_principal {W D : Divisor3 k F} (h : IsCanonicalDivisor (W + D)) (hD : D ∈ principalDivisors k F) : IsCanonicalDivisor W := fun E => by
  rw [h E, add_sub_right_comm, dim_add_principal hD]

theorem IsDerivationDivisor.is_canonical_divisor [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : Divisor3 k F}
    (h : IsDerivationDivisor d W) : IsCanonicalDivisor W := by
  classical
  obtain ⟨t, ht, -⟩ := exists_separating_function (k := k) (F := F)
  have t0 := derivation_ne_zero_of_transcendental3 hd ht
  have : hasGraphSizeBound k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have hPhiX : φ RatFunc.X = t := by simp [φ]
  obtain ⟨auxData, W₀, h₀⟩ := exists_differential_with_divisor (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := exists_equiv_places_of_generator (RatFunc.adjoin_X (K := k))
  have hAdjoinDegree := genus_eq_zero_of_adjoin_eq_top (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • point2 (e none)).degree = 0 := by simp [h₀.is_canonical_divisor.indexWeight.1, hAdjoinDegree]
  obtain ⟨f, hfNeZero3, hf⟩ := mem_principal_divisors_iff.1 (principal_of_degree_zero_dim_pos dg (by
    have := degree_add_one_le_dimension_add_genus (W₀ + 2 • point2 (e none))
    rw [dg, hAdjoinDegree] at this
    omega))
  have key : ∀ (Q : Place2 k F) (π : RatFunc k), ((FunctionFieldMorphism.baseChange3 φ).upper_companion Q).ord2 π = 1 →
      Q.ord2 (d (φ π)) = (FunctionFieldMorphism.baseChange3 φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.ord2 (φ π) = (FunctionFieldMorphism.baseChange3 φ).e Q := ((FunctionFieldMorphism.baseChange3 φ).order_map Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((FunctionFieldMorphism.baseChange3 φ).ramification_index_pos Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (ne_zero_and_val_eq_of_order_one _ hπ).1
    have u0 := pow_ne_zero (n + 1) (uniformizer_ne_zero Q)
    have := val_deriv_unit_mul_uniformizer_pow hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.v_eq_sum_V p0, o, hn, map_pow, Q.uniformizer_spec.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [Place2.ord2, this, ← Place2.ord2, Q.order_mul3 (pow_ne_zero _ (uniformizer_ne_zero Q)) (deriv_uniformizer_ne_zero_and_val_eq hd Q Q.uniformizer_spec.2.1).1,
      ← zpow_natCast, Q.order_zpow2, Q.uniformizer_spec.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := exists_differential_pull_add_ramification (FunctionFieldMorphism.baseChange3 φ) h₀ (W := W + (principalDivisorOfFunction k (d t) + principalDivisorOfFunction k (φ f))) fun Q => by
    have a := congrArg (· ((FunctionFieldMorphism.baseChange3 φ).upper_companion Q)) hf
    have b : Q.ord2 (φ f) = _ := (FunctionFieldMorphism.baseChange3 φ).order_map Q f
    simp only [principal_divisor_apply, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((FunctionFieldMorphism.baseChange3 φ).upper_companion Q)
    cases o with
    | none =>
      have hTNeZero : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, Place2.order_zpow2, e₁]; rfl)
      have c' : Q.ord2 t = -(FunctionFieldMorphism.baseChange3 φ).e Q :=
        hPhiX ▸ ((FunctionFieldMorphism.baseChange3 φ).order_map Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, hPhiX, d.leibniz_inv, smul_eq_mul, neg_mul, Place2.ord2, Valuation.map_neg, ← Place2.ord2,
        Q.order_mul3 (pow_ne_zero _ (inv_ne_zero hTNeZero)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.order_zpow2, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← principal_divisor_apply, e₂]
        simp)
      rw [map_sub, hPhiX, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact canonical_of_add_principal hω.is_canonical_divisor (add_mem (mem_principal_divisors_iff.2 ⟨_, t0, rfl⟩)
    (mem_principal_divisors_iff.2 ⟨_, (_root_.map_ne_zero φ).2 hfNeZero3, rfl⟩))

end coordinateData.V

end
