/- Reading edition
Establishes dimension and orbit bounds for divisors, proves finiteness of certain
approximation sets and constructs backward iterates avoiding a prescribed polynomial.
-/

import P.AdditionalResults.L.LocalMultiplicitiesAndBackwardOrbits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.TranscDegree
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : PolarizedDynamicalSystem k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

omit [IsAlgClosed k] in
theorem trdeg_drop_of_surjective_noninjective {A A' : Type} [CommRing A] [CommRing A'] [IsDomain A] [IsDomain A'] [Algebra k A] [Algebra k A']
    (φ : A →ₐ[k] A') (hφ : Function.Surjective φ) {g : A} (hg : g ≠ 0) (h0 : φ g = 0) :
    Algebra.trdeg k A' + 1 ≤ Algebra.trdeg k A := by
  obtain ⟨ι, x', hx'⟩ := exists_isTranscendenceBasis' k A'
  choose x hx using fun i => hφ (x' i)
  have e : φ ∘ x = x' := funext hx
  have hi : AlgebraicIndependent k x := AlgebraicIndependent.of_comp φ (e ▸ hx'.1)
  have ht : Transcendental (Algebra.adjoin k (Set.range x)) g := fun ha => by
    obtain ⟨⟨r, hr⟩, h1, c, h2⟩ := ha.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
    rw [Algebra.adjoin_range_eq_range_aeval] at hr
    obtain ⟨P, rfl⟩ := hr
    have h3 : φ (aeval x P) = φ (g * c) := congrArg φ h2
    rw [map_mul, h0, zero_mul, comp_aeval_apply, show (fun i => φ (x i)) = x' from e] at h3
    have := hx'.1.eq_zero_of_aeval_eq_zero P h3
    subst this
    exact h1 (Subtype.ext (map_zero _))
  have := (AlgebraicIndependent.option_iff.2 ⟨hi, ht⟩).cardinalMk_le_trdeg
  rwa [Cardinal.mk_option, hx'.cardinalMk_eq_trdeg] at this

theorem trdeg_range_map_eq (h : S.On2 x) : translateWitt k (Set.range (S.map_mem2 x)) = translateWitt k (Set.range x) := by
  have hle : S.kerFixedField (S.map_mem2 x) ≤ S.kerFixedField x := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (iterate_coord_mem_adjoin x 1 i))
  have h1 : Algebra.IsAlgebraic (S.kerFixedField (S.map_mem2 x)) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin (S.kerFixedField (S.map_mem2 x)) (Set.range x) from extendScalars_adjoin hle]
    refine isAlgebraic_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (S.kerFixedField (S.map_mem2 x)).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (S.coord_isIntegral_on h i).isAlgebraic).isIntegral
  exact trdeg_eq_of_algebraic_extension2 k (S.kerFixedField (S.map_mem2 x)) (extendScalars hle)

theorem exists_push_invariant_dimension (S : PolarizedDynamicalSystem k) : ∃ dim : Ideal S.R → ℕ, ∀ D : Ideal S.R, D.IsPrime → S.I ≤ D →
    dim D ≤ S.n + S.M ∧ dim (S.push D) = dim D ∧ (S.IsPrimeDivisor D ↔ dim D + 1 = S.n) ∧
      ∀ D' : Ideal S.R, D'.IsPrime → D < D' → dim D' < dim D := by
  have hb : ∀ D : Ideal S.R, Algebra.trdeg k (S.R ⧸ D) ≤ (S.n + S.M : ℕ) := fun D => by
    refine (trdeg_le_of_surjective (Ideal.Quotient.mkₐ k D) Ideal.Quotient.mk_surjective).trans ?_
    rw [MvPolynomial.trdeg_of_isDomain]; simp
  choose dim hd using fun D => Cardinal.lt_aleph0.1 ((hb D).trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨dim, fun D h1 h2 => ⟨by have := hb D; rw [hd] at this; exact_mod_cast this, ?_, ?_, fun D' h3 h4 => ?_⟩⟩
  · obtain ⟨K, _, _, _, z, rfl⟩ := exists_alg_closed_point_defect_ideal_eq h1
    have := trdeg_range_map_eq (S := S) (x := z) h2
    rw [← (trdeg_quotient_and_coordinate_algebra _).2, ← (trdeg_quotient_and_coordinate_algebra _).1, ← (trdeg_quotient_and_coordinate_algebra _).2, ← (trdeg_quotient_and_coordinate_algebra _).1, S.defectIdeal_map_eq_push, hd, hd] at this
    exact_mod_cast this
  · rw [PolarizedDynamicalSystem.IsPrimeDivisor, hd]
    exact ⟨fun h => by exact_mod_cast h.2.2, fun h => ⟨h1, h2, by exact_mod_cast h⟩⟩
  · obtain ⟨g, a1, a2⟩ := SetLike.exists_of_lt h4
    have := trdeg_drop_of_surjective_noninjective (Ideal.Quotient.factorₐ k h4.le) (Ideal.Quotient.factor_surjective h4.le)
      (g := Ideal.Quotient.mk D g) (fun h => a2 (Ideal.Quotient.eq_zero_iff_mem.1 h))
      (Ideal.Quotient.eq_zero_iff_mem.2 a1)
    rw [hd, hd] at this
    exact_mod_cast this
theorem exists_iterated_shift_data (hS : S.ShiftChainCondition) {π : ℕ} (hπ : 0 < π) : ∃ c : PrimeIdealDynamics S.R, c.I = S.I ∧
    (∀ j D, c.Φ^[j] D = S.push^[j * π] D) ∧ ∀ a D, c.ε a D = S.compare_of_coordinate_dependence (a * π) D := by
  obtain ⟨G, -, hG⟩ := S.exists_iterate_polys2 π hπ
  obtain ⟨dim, hd⟩ := exists_push_invariant_dimension S
  have e : Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom = S.push^[π] := funext fun D => (hG D).symm
  have e' : ∀ j D, (Ideal.comap (bind₁ G : S.R →ₐ[k] S.R).toRingHom)^[j] D = S.push^[j * π] D := fun j D => by
    rw [e, ← Function.iterate_mul, mul_comm]
  have hd' : ∀ (l : ℕ) (D : Ideal S.R), D.IsPrime → S.I ≤ D → dim (S.push^[l] D) = dim D := fun l D h1 h2 => by
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', (hd _ (iterate_push_prime_and_divisor_iff h1 h2 l).1 (iterate_push_prime_and_divisor_iff h1 h2 l).2.1).2.1, ih]
  refine ⟨⟨(bind₁ G : S.R →ₐ[k] S.R).toRingHom, S.I, fun a D => S.compare_of_coordinate_dependence (a * π) D, dim, S.d ^ (π * S.n), S.n + S.M,
    ?_, fun D h1 h2 => ?_, fun a b D h1 h2 => ?_, fun a D h1 h2 => (local_multiplicity_spec hS _ h1 h2).2.1, fun a D h1 h2 => ?_,
    fun a D D' h1 h2 h3 h4 => S.loc_trans hS h1 h2 h3 h4 (local_multiplicity_spec hS _ h1 h3).1 (local_multiplicity_spec hS _ h2 (h3.trans h4)).1,
    fun a D h1 h2 => ?_, fun D h1 h2 => (hd D h1 h2).1, fun D h1 h2 => ?_,
    fun D D' h1 h2 h3 h4 => (hd D h1 h3).2.2.2 D' h2 h4⟩, rfl, e', fun _ _ => rfl⟩
  · rw [e, iterate_push_defining_ideal]
  · rw [zero_mul]; exact (local_multiplicity_add_and_zero hS h1 h2 0 0).2
  · rw [e', add_mul]; exact (local_multiplicity_add_and_zero hS h1 h2 _ _).1
  · rw [← pow_mul, mul_comm (π * S.n), ← mul_assoc]; exact (local_multiplicity_spec hS _ h1 h2).2.2.1
  · obtain ⟨ρ, a1, a2⟩ := S.loc_of_prime hS h1 h2 (local_multiplicity_spec hS (a * π) h1 h2).1
    exact ⟨ρ, a1, fun D' b1 b2 first_index_card_le_two_pow_T => (local_multiplicity_spec hS _ b1 (h2.trans b2)).2.2.2 _ (a2 D' b1 b2 first_index_card_le_two_pow_T)⟩
  · rw [e]; exact hd' π D h1 h2
theorem prime_divisor_eq_of_le (h : S.IsPrimeDivisor D) (h' : S.IsPrimeDivisor D') (hle : D ≤ D') : D = D' := by
  obtain ⟨dim, hd⟩ := exists_push_invariant_dimension S
  by_contra hNonzero
  have a := (hd D h.1 h.2.1).2.2
  have a1 := a.1.1 h
  have a2 := (hd D' h'.1 h'.2.1).2.2.1.1 h'
  have := a.2 D' h'.1 (lt_of_le_of_ne hle hNonzero)
  omega
theorem nat_cast_ne_zero_of_le_degree_pow (hS : S.ShiftChainCondition) {r : ℕ} (h0 : 0 < r) (hr : r ≤ S.d ^ S.n) : (r : k) ≠ 0 := fun h => by
  have hd := (ringChar.spec k r).1 h
  have hp : (ringChar k).Prime := CharP.char_prime_of_ne_zero k (fun e => by rw [e] at hd; omega)
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_restricted_action
  have h1 := hS _ hp ((ringChar.spec k _).2 dvd_rfl) L w hw
  have hle : adjoin k (Set.range fun i => w (.inl i)) ≤ S.kerFixedField w :=
    adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have h2 : FiniteDimensional (adjoin k (Set.range fun i => w (.inl i))) (extendScalars hle) := by
    rw [show extendScalars hle = adjoin _ (Set.range w) from extendScalars_adjoin hle]
    refine finiteDimensional_adjoin ?_
    rintro _ ⟨i, rfl⟩
    exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (adjoin k (Set.range fun i => w (.inl i))).toSubalgebra)
      (algebra_adjoin_le_adjoin _ _) (is_integral_coord_over_base (on_of_generic hw) i).isAlgebraic).isIntegral
  rw [relfinrank_eq_finrank_of_le hle] at h1
  have h3 := Nat.le_mul_of_pos_left (S.d ^ S.n)
    (Module.finrank_pos (R := adjoin k (Set.range fun i => w (.inl i))) (M := extendScalars hle))
  have := Nat.le_of_dvd h0 hd
  omega
theorem fixed_of_iterate_fixed_by_inertia [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (hV : Over k V) (τ : Ω ≃ₐ[k] Ω)
    (hτ : ∀ a, a ≠ 0 → V.valuation (τ a - a) < V.valuation a) (h : S.GeneralPosition2 x) (l : ℕ)
    (hl : τ ∘ S.map_mem2^[l] x = S.map_mem2^[l] x) : τ ∘ x = x := by
  induction l generalizing x with
  | zero => exact hl
  | succ l ih =>
    have hg := (S.generalPosition_map (on_of_generic h)).2 h
    have h1 := ih hg hl
    have hf := S.finite_iterate_fiber2 1 (S.map_mem2 x)
    have hc := S.iterate_preimage_count hS 1 hg
    rw [one_mul, Set.ncard_eq_toFinset_card _ hf] at hc
    have hp : ∀ n : ℕ, ⇑(τ ^ n) ∘ S.map_mem2 x = S.map_mem2 x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ]; exact (congrArg (⇑(τ ^ n) ∘ ·) h1).trans ih
    obtain ⟨a, ha, b, hb, hNonzero, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.d ^ S.n + 1))
      (t := hf.toFinset) (by rw [hc, Finset.card_range]; omega) (f := fun n => ⇑(τ ^ n) ∘ x) fun n _ => by
        rw [Set.Finite.coe_toFinset]
        exact ⟨on_comp_alg_equiv (on_of_generic h) _, (iterate_map_comp_alg_equiv _ x 1).trans (hp n)⟩
    wlog hab : a < b generalizing a b
    · exact this b hb a ha hNonzero.symm e.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [Finset.mem_range] at hb
    funext i
    refine fixed_of_power_fixed_of_small_move hV τ hτ (nat_cast_ne_zero_of_le_degree_pow hS (Nat.succ_pos r) (by omega)) ((τ ^ a).injective ?_)
    have := congrFun e i
    rw [add_assoc, pow_add] at this
    exact this.symm
theorem exists_mem_prime_divisor_not_mem_ideal (h : S.IsPrimeDivisor D) : ∃ g ∈ D, g ∉ S.I := by
  refine SetLike.exists_of_lt (lt_of_le_of_ne h.2.1 fun e => ?_)
  obtain ⟨L, _, _, w, hw, -⟩ := S.exists_restricted_action
  have h1 := h.2.2
  rw [← e, ← hw, (trdeg_quotient_and_coordinate_algebra w).1, (trdeg_quotient_and_coordinate_algebra w).2, (S.generalPosition_iff (on_of_generic hw)).1 hw] at h1
  have : S.n + 1 = S.n := by exact_mod_cast h1
  omega
theorem card_avoiding_permutations_bound {A : Set (Ideal S.R)} (hA : A.Finite) (h : ∀ D ∈ A, S.IsPrimeDivisor D) : ∃ g ∉ S.I, ∀ D ∈ A, g ∈ D := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, fun _ h => h.elim⟩
  | @insert D A _ _ ih =>
    obtain ⟨g, h1, h2⟩ := ih fun D hD => h D (Or.inr hD)
    obtain ⟨g', h3, h4⟩ := exists_mem_prime_divisor_not_mem_ideal (h D (Or.inl rfl))
    refine ⟨g * g', fun h => (S.prime.mem_or_mem h).elim h1 h4, ?_⟩
    rintro D' (rfl | hD')
    · exact D'.mul_mem_left _ h3
    · exact D'.mul_mem_right _ (h2 D' hD')
theorem divisor_preimages_finite_nonempty (h : S.IsPrimeDivisor D) (l : ℕ) :
    {D' | S.IsPrimeDivisor D' ∧ S.push^[l] D' = D}.Finite ∧ {D' | S.IsPrimeDivisor D' ∧ S.push^[l] D' = D}.Nonempty := by
  constructor
  · have hm : ∀ (l : ℕ) (g : S.R) (D : Ideal S.R), g ∈ S.push^[l] D ↔ (bind₁ S.F)^[l] g ∈ D := fun l => by
      induction l with
      | zero => exact fun _ _ => Iff.rfl
      | succ l ih => intro g D; rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply']; rfl
    obtain ⟨g, h1, h2⟩ := exists_mem_prime_divisor_not_mem_ideal h
    refine (S.finite_divisors_containing (g := (bind₁ S.F)^[l] g) fun h => h2 ?_).subset fun D' hD' => ⟨hD'.1, (hm _ _ _).1 ?_⟩
    · rw [← iterate_push_defining_ideal S l]; exact (hm _ _ _).2 h
    · rw [hD'.2]; exact h1
  · induction l with
    | zero => exact ⟨D, h, rfl⟩
    | succ l ih =>
      obtain ⟨D', h1, h2⟩ := ih
      obtain ⟨K, _, _, _, z, rfl⟩ := exists_alg_closed_point_defect_ideal_eq h1.1
      obtain ⟨w, h3, rfl⟩ := S.jet_block_map_eq_top (z := z) h1.2.1
      rw [S.defectIdeal_map_eq_push] at h1 h2
      exact ⟨defectIdeal k w, (S.push_isPrime (RingHom.ker_isPrime _) h3).1 h1, h2⟩
theorem finite_same_ideal_approx_points [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (hAnnihilating : S.IsAlgebraicallyClosedUnderAction Ω) (E : IntermediateField k Ω) [IsAlgClosed E] (hV : Over k V)
    (h : S.GeneralPosition2 x) (hx : ∀ i, x i ∈ V) {m : ℕ} (hm : translateWitt E (Set.range x) = m) {u : Fin m → S.ι} (hu : ResiduallyIndependent V E (x ∘ u)) :
    (S.sameIdealApproxPoints E V x).Finite := by
  have ha := algebraic_over_residual_basis hu hm (hAnnihilating x h)
  have hg : ∀ w ∈ S.sameIdealApproxPoints E V x, S.GeneralPosition2 w := fun w hw => (vanishing_ideal_to_adjoin le_rfl hw.1).2.trans h
  have H : ∀ w ∈ S.sameIdealApproxPoints E V x, ∃ (j : Ω ≃ₐ[k] Ω) (v : S.ι → Ω), (∀ a, a ≠ 0 → V.valuation (j a - a) < V.valuation a) ∧
      w = j ∘ v ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ (E ⊔ coordinateField2 k (x ∘ u) : IntermediateField k Ω), τ a = a) ∧ v = τ ∘ x := by
    intro w hw
    obtain ⟨ρ, h1, rfl⟩ := exists_aut_of_vanishing_ideal_eq E hw.1.symm (hAnnihilating x h) (hAnnihilating w (hg w hw))
    obtain ⟨l, hl⟩ := hw.2
    obtain ⟨η, h2, h3⟩ := integralClosure_maps_conjugate hV ha ρ (fixes_residues_on_adjoin hu (fun a => hx _) ρ h1 fun a => hl.2.2 (u a))
    refine ⟨ρ * η, η.symm ∘ x, fun a h0 => ?_, by funext i; simp, η.symm, fun a ha => η.symm_apply_eq.2 (h2 a ha).symm, rfl⟩
    obtain ⟨θ, b1, b2⟩ := exists_base_element_same_valuation hu (fun a => hx _) ha a
    have first_index_card_le_two_pow_T : V.valuation θ ≠ 0 := by rw [← b2]; simpa using h0
    have := h3 (a / θ) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, b2, div_self first_index_card_le_two_pow_T]))
    rw [map_div₀, map_div₀, h2 θ ((le_sup_left : E ≤ _) b1), h1 θ b1, ← sub_div, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 first_index_card_le_two_pow_T), ← b2] at this
    exact this
  choose! j v h1 h2 h3 using H
  refine Set.Finite.of_finite_image (f := v) ((finite_orbit_of_is_algebraic _ x fun i => ha.1 _).subset ?_) fun w hw w' hw' e => ?_
  · rintro _ ⟨w, hw, rfl⟩; exact h3 w hw
  have e1 : ⇑(j w * (j w').symm) ∘ w' = w := by
    funext i
    rw [congrFun (h2 w hw) i, e, Function.comp_apply, congrFun (h2 w' hw') i]; simp
  obtain ⟨l, hl⟩ := hw.2
  obtain ⟨l', hl'⟩ := hw'.2
  rw [← e1]
  refine fixed_of_iterate_fixed_by_inertia hS hV _ (fun a h0 => ?_) (hg w' hw') (l + l') ?_
  · obtain ⟨b, rfl⟩ := (j w').surjective a
    have prodB : b ≠ 0 := fun h => h0 (by rw [h, map_zero])
    have b1 := h1 w' hw' b prodB
    have := V.valuation.map_sub_lt (h1 w hw b prodB) b1
    rw [V.valuation.map_eq_of_sub_lt b1]
    simpa using this
  · rw [← iterate_map_comp_alg_equiv, e1, (local_fiber_mono (Nat.le_add_right l l') hl).2.1, (local_fiber_mono (Nat.le_add_left l' l) hl').2.1]
theorem eventually_ramified_of_admissible [IsAlgClosed Ω] (hS : S.ShiftChainCondition) (h : S.IsAdmissibleZeta y y') {b : ℤ} (hc : IsValuationCenter O (y b) D) (hc' : IsValuationCenter O (y' b) D')
    (hD : S.IsPrimeDivisor D) (hD' : S.IsPrimeDivisor D') (hf : S.GridBoundary S.branchDivisors D') (hu : ∃ u, S.IsRamified2 (S.push^[u] D)) :
    ∃ u, S.IsRamified2 (S.push^[u] D') := by
  by_contra hn
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := eventually_iterate_eq_of_admissible h b
  have h1 : ∀ t, S.compare_of_coordinate_dependence t D' = 1 := fun t => by
    induction t with
    | zero => exact (local_multiplicity_add_and_zero hS hD'.1 hD'.2.1 0 0).2
    | succ t ih =>
      have a := iterate_push_prime_and_divisor_iff hD'.1 hD'.2.1 t
      rw [(local_multiplicity_add_and_zero hS hD'.1 hD'.2.1 t 1).1, ih, (local_multiplicity_spec hS 1 a.1 a.2.1).2.2.2 1 (not_not.1 fun h => hn ⟨t, h⟩)]
  obtain ⟨p, p1, p2, hStep16, -, hSucc, -⟩ := S.loc_gp_valuation hS (h.hShift10.1 b) hD hc (local_multiplicity_spec hS (u + (1 + l)) hD.1 hD.2.1).1
  obtain ⟨q, -, -, hDeltaLe4, fourCoordinateTensor, -, a, hWidthLe, hDepthLe⟩ :=
    S.loc_gp_valuation hS (h.targetCondition.1 b) hD' hc' (local_multiplicity_spec hS (u + (1 + l)) hD'.1 hD'.2.1).1
  rw [h1, pow_one] at hDepthLe
  rw [hl _ (by omega)] at hWidthLe
  obtain ⟨c, c1, c2⟩ := PolarizedDynamicalSystem.IsAdmissibleZeta.of_algClosed_meet S hS (PolarizedDynamicalSystem.IsAdmissibleZeta.symm S hS h) b O hD' hc' hf p
    ((le_sup_right : _ ≤ S.kerFixedField (y' b) ⊔ S.kerFixedField (y b)) p1)
  have p0 : O.valuation p ≠ 0 := by simpa using hStep16
  obtain ⟨n, e1⟩ := fourCoordinateTensor c c1 fun h => p0 (by rw [c2, h, map_zero])
  obtain ⟨n', e2⟩ := hSucc a hWidthLe fun h => hDeltaLe4 (by rw [h, map_zero] at hDepthLe; simpa using hDepthLe.symm)
  rw [← c2, ← hDepthLe, e2, ← zpow_mul, mul_assoc] at e1
  have e3 : (1 : ℤ) = _ := zpow_right_injective₀ (zero_lt_iff.2 p0) p2.ne ((zpow_one _).trans e1)
  have hEstimate12 := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) e3.symm
  have a := iterate_push_prime_and_divisor_iff hD.1 hD.2.1 u
  rw [Nat.cast_eq_one, (local_multiplicity_add_and_zero hS hD.1 hD.2.1 _ _).1, (local_multiplicity_add_and_zero hS a.1 a.2.1 _ _).1] at hEstimate12
  have hRelBound := (local_multiplicity_spec hS 1 a.1 a.2.1).1
  rw [Nat.eq_one_of_mul_eq_one_right (Nat.eq_one_of_mul_eq_one_left hEstimate12)] at hRelBound
  exact hu hRelBound

theorem bounded_orbit_intersection_lag {α : Type} (f : α → α) {c : α} (hw : (Set.range fun j : ℕ => f^[j] c).Infinite) {K : Set α}
    (hK : K.Finite) : ∃ a : ℕ, ∀ κ ∈ K, ∀ l j, f^[l] κ = f^[j] c → l ≤ j + a ∧ j ≤ l + a := by
  have h0 : ∀ i j, i < j → f^[i] c ≠ f^[j] c := fun i j hij e => hw (((Set.finite_Iio j).image fun j => f^[j] c).subset (by
    rintro _ ⟨t, rfl⟩
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < j
      · exact ⟨t, ht, rfl⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 ht)
        have := ih (r + i) (by omega)
        simpa only [Function.iterate_add_apply, e] using this))
  have h1 : ∀ i j, f^[i] c = f^[j] c → i = j := fun i j e => by
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (h0 i j h), h, absurd e.symm (h0 j i h)]
  refine ((Filter.eventually_all_finite hK (l := Filter.atTop)).2 fun κ _ => ?_).exists
  by_cases h : ∃ l j, f^[l] κ = f^[j] c
  · obtain ⟨l₀, j₀, e₀⟩ := h
    filter_upwards [Filter.eventually_ge_atTop (l₀ + j₀)] with a ha l j e
    have := h1 (l₀ + j) (l + j₀) (by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, ← e, ← e₀, ← Function.iterate_add_apply,
        ← Function.iterate_add_apply, add_comm])
    omega
  · exact Filter.Eventually.of_forall fun a l j e => absurd ⟨l, j, e⟩ h
theorem level2 (hS : S.ShiftChainCondition) {c : Ideal S.R} (hc : S.IsPrimeDivisor c) (hw : (Set.range fun j : ℕ => S.push^[j] c).Infinite) {g : S.R}
    (hg : g ∉ S.I) : ∃ h ∉ S.I, ∃ (D : Ideal S.R) (i : ℕ), S.IsPrimeDivisor D ∧ S.push^[i] D = c ∧ g ∉ D ∧
      ∀ (D' : Ideal S.R) (l : ℕ), S.IsPrimeDivisor D' → S.push^[l] D' = S.push^[l] D →
        S.GridBoundary S.branchDivisors D' ∧ ((∃ u, S.IsRamified2 (S.push^[u] D')) → h ∈ D') := by
  obtain ⟨a, ha⟩ := bounded_orbit_intersection_lag S.push hw ((finite_nonLocal_divisors hS).union (S.finite_divisors_containing hg))
  obtain ⟨D, h1, h2⟩ := (divisor_preimages_finite_nonempty hc (a + 1)).2
  obtain ⟨p, p1, p2⟩ := card_avoiding_permutations_bound ((finite_nonLocal_divisors hS).biUnion fun κ hκ => (Set.finite_Iic (a + 1 + a)).biUnion fun u _ =>
    (divisor_preimages_finite_nonempty hκ.1 u).1) fun D hD => by
      simp only [Set.mem_iUnion] at hD
      obtain ⟨_, _, _, _, h⟩ := hD
      exact h.1
  refine ⟨p, p1, D, a + 1, h1, h2, fun h => ?_, fun D' l h3 h4 => ?_⟩
  · have := ha D (Or.inr ⟨h1, h⟩) (a + 1) 0 h2
    omega
  have e : S.push^[a + 1 + l] D' = S.push^[l] c := by
    rw [Function.iterate_add_apply, h4, ← h2, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  constructor
  · rintro j _ ⟨κ, hκ, rfl⟩ rfl
    have := ha κ (Or.inl hκ) (a + 1 + l + (j + 1)) l (by rw [Function.iterate_add_apply]; exact e)
    omega
  · rintro ⟨u, hu⟩
    have hκ : S.IsPrimeDivisor (S.push^[u] D') ∧ _ := ⟨(iterate_push_prime_and_divisor_iff h3.1 h3.2.1 u).2.2.2 h3, hu⟩
    have := ha _ (Or.inl hκ) (a + 1 + l) (u + l) (by
      rw [Function.iterate_add_apply _ u, ← e, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm])
    exact p2 D' (Set.mem_biUnion hκ (Set.mem_biUnion (x := u) (show u ≤ a + 1 + a by omega) ⟨h3, rfl⟩))

end
end BoundContext.TranscDegree
