/- Reading edition
Combines effective eightfold theta heights, period comparisons and polarization estimates
to obtain computable bounds for covers and small standard certificates.
-/

import P.Periods.C.CertificateBoundsFromEightfoldHeights

namespace PeriodLatticeRealization

variable {β : ℕ → ℕ}

section
open Matrix AbelianVarietyGalois
open private HasTraceDuality.of_dvd3 IsPolarizationForm.of_dvd3 IsPrincipalPolarization.hasTraceDuality_transfer IsSiegelLatticeEmbedding.hasTraceDuality_transfer
  IsogenousToSiegelLattice.exists_polarization_sq_exponent from P.Periods.T.TraceDualityAndPolarizationTransfer

theorem trace_dual_of_eightfold_height (hβ : ∀ n, β n ≤ n) (s : EffectiveEightfoldThetaHeight β) : EffectiveTraceDualAndPolarization β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := idempotent_bounded
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := Computable2.tailComplementSum.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := Computable2.tailComplementSum.factorial2 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.factorial2 hs)
      (Computable2.tailComplementSum.pow (Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul hs hs) (.const 1)) hs)) (Computable2.tailComplementSum.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, remaining_condition, span⟩ := s n K A _ _ _ _ hb hd hK good F.uniformization2
  replace hd := hd.trans (hβ n)
  obtain ⟨j', hOmegaEq13, pr⟩ := exists_polarized_complex_structure fac.1
  obtain rfl : j = j' := remaining_condition.real_matrix_eq_of_mul_eq (remaining_condition.1.trans hOmegaEq13.1.symm)
  have card : Fintype.card (Fin (8 * AbelianVarietyGalois.dim A) ⊕ Fin (8 * AbelianVarietyGalois.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : GeneratedBySmallTrace j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨HasTraceDuality.of_dvd3 (IsSiegelLatticeEmbedding.hasTraceDuality_transfer fac F.periodLattice4 F.kernel remaining_condition (IsPrincipalPolarization.hasTraceDuality_transfer pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (IsogenousToSiegelLattice.exists_polarization_sq_exponent
      (fac.exists_bounded_period_realization remaining_condition (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.periodLattice4 F.kernel).imp
      fun E h => IsPolarizationForm.of_dvd3 h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem equivariant_polarization_of_trace_dual (hβ : ∀ n, β n ≤ n) (l : TateIsogenyStatement) (c : PolarizationGaloisCompatible)
    (b : EffectiveTraceDualAndPolarization β) (i : InvariantPolarizationBound) : EffectiveEquivariantPolarization β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (HasTraceDuality.of_dvd3 hd hdvd) (IsPolarizationForm.of_dvd3 hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module FieldOfDefinitionBounds AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

theorem cover_height_of_eightfold_height (hβ : ∀ n, β n ≤ n) (f : EffectivePeriodComparison) (q : IsogenyHeightTransfer) (s : EffectiveEightfoldThetaHeight β) :
    EffectiveCoverThetaHeight β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := degree_discriminant_bound_computable
  have hH : Computable fun x : ℕ × ℕ => Q (degreeDiscriminantBound (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize degreeDiscriminantBound = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (degreeDiscriminantBound (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨hBase, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, remaining_condition, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor remaining_condition (span.mono (by omega))
    ⟨hBase, N, hN, ker, fun v hv => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v hv) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := exists_effective_form K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hBase hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := exists_bounded_field_of_residues (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.toLevelStructure k₀ r)
    (by omega) k₀ le_add_self fun _ => B.hasCompatibleGaloisLift k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open FieldOfDefinitionBounds AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module diagonalEqualizer diagonalEqualizer.stepFiber NumberField Height

attribute [local irreducible] Computable in
theorem effective_bounds_of_cover_height (hβ : ∀ n, β n ≤ n) (h : EffectiveCoverThetaHeight β) : ComputableThetaValueHeights β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := exists_computable_log_height_bound
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (selfPowerBound D * (n * n.factorial + n + 1)) + (torsionFieldDegreeBound (n + t) + 3 ^
        (selfPowerBound (torsionFieldDegreeBound (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable torsionFieldDegreeBound := by
      unfold torsionFieldDegreeBound
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (selfPowerBound x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_selfPowerBound
      generalize selfPowerBound = τ at this ⊢
      fun_prop
    exact ⟨_, tailComplementSum.add (tailComplementSum.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (tailComplementSum.add .fst .snd)))))
      (tailComplementSum.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ hMZero d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, hFirstCurve, hSecondCurve, fix⟩ := F.exists_bounded_field_of_torsion_fixed c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans hMZero
  have hEightDvd : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have hOmegaEq13 (m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ) :
      remaining_condition X.Ω (localShiftPoint (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, Transcendence.K.remaining_condition]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (hOmegaEq13 (Sum.elim l.1 l.2))⟩
  have exp (m : symplecticIndex (AbelianVarietyGalois.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← hOmegaEq13, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb' hg' hK good F.uniformization2 X.Ω
   ⟨X.siegelProof, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := exists_effective_form K n
  obtain ⟨e', ε, _, _, Y, ρ, hRho, eq', -, r⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := F.exp) rfl
    ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩ X.siegelProof hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (n := n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left hMZero) hEightDvd (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (hRho.toLevelStructure X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => hRho.hasCompatibleGaloisLift X.ne_zero r
  replace additional_joint_input_proof := natAbs_le_three_pow_of_log_bound hK size additional_joint_input_proof
  replace eq := eq.trans eq'
  have hFinMod := eq' ▸ Y.hFinMod
  generalize 3 ^ (selfPowerBound D * _) = x₁, 3 ^ (selfPowerBound _ * _) = x₂, torsionFieldDegreeBound _ = x₃ at b deg additional_joint_input_proof hSecondCurve
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.siegelProof (eq ▸ low.mono (by omega)) (period_comparison_refl _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := exists_bounded_field_separator z.i hL (additional_joint_input_proof.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := exists_bounded_field_separator (B := B) (e.comp (algebraMap L' AlgNumbers)) (hFirstCurve.trans (by omega))
    (hSecondCurve.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := exists_bounded_orbit_separator o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (theta_values_ne_zero_of_even X.siegelProof (even_iff_two_dvd.2 (.trans (by decide) hEightDvd)) M₀)
  have val := fun a x => X.exists_normalized_translate_height_le M₀ d z eq b₀ a (x := x)
  refine ⟨(thetaNullValue M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((height_bound_nat_cast s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.isAlgebraic_translate_div_thetaNull M₀ d hFinMod n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end

open Transcendence.K Module NumberField AbelianVarietyGalois

attribute [local irreducible] Computable in
theorem EffectiveEightfoldThetaHeight.exists_small_standard_certificate (hβ : ∀ n, β n ≤ n) (s : EffectiveEightfoldThetaHeight β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : ComplexSubfield) [NumberField K] n N (A : AbelianVariety3 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      HasGoodReductionAbove (β N) n A → ∃ k m, ∃ c : ThetaCertificate (dim A) k m, c.IsValidCertificate2 K n ∧ c.Small2 (H (n, N)) ∧ c.PresentsVariety A := by
  obtain ⟨k, hk, covers⟩ := padded_refines_of_polarization exists_period_data_and_finite_fixers (equivariant_polarization_of_trace_dual hβ galois_descent_of_period_matrices polarized_period_galois_compat
    (trace_dual_of_eightfold_height hβ s) (reduction_via_congruence_rigidity exists_computable_polarization_bound))
  obtain ⟨B, hB, hBSpec⟩ := effective_bounds_of_cover_height hβ (cover_height_of_eightfold_height hβ effective_polarized_period_comparison effective_theta_height_transfer s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, relationDegree2 N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold relationDegree2; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, presentationTorsionLevel N (k N).factorial = l N :=
    ⟨_, by simp only [presentationTorsionLevel, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, nestedBound3 (b N) (b N) = t N :=
    ⟨_, by unfold nestedBound3; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, degreeHeightBound2 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * presentationTorsionLevel x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [degreeHeightBound2, e₁, e₂, e₄]
    unfold nestedBound3
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd additional_joint_input_proof ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (additional_joint_input_proof.trans le)
  have hGoodAbove := fun w E (o : N < CoordinateRankEmbedding.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK hGoodAbove
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := hBSpec N (presentationTorsionLevel N (k N).factorial) K A e _ F d₁ d₂ hK hGoodAbove _
    (presentationTorsionLevel (dim A) (k N).factorial) X (by unfold presentationTorsionLevel relationDegree2; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := PeriodLatticeRealization.exists_small_standard_certificate exists_period_data_and_finite_fixers galois_descent_of_period_matrices theta_reduction_criterion lattice_theta_spanning cover
    (d₂.trans (hβ N)) hn d₃ ((inertia_discriminant_criterion K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans additional_joint_input_proof)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, p, q, u⟩

end PeriodLatticeRealization
