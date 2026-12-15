/- Reading edition
Combines compatible period representations, computable certificate bounds and finite
search to enumerate period polynomial encodings of abelian varieties satisfying the
prescribed reduction and height bounds.
-/

import P.Periods.E.EffectivePeriodBoundsAndEncodingLists
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.Periods.C.ComputableAbelianVarietyListings

namespace PeriodLatticeRealization

open Transcendence.K Matrix Module NumberField IntermediateField AbelianVarietyGalois AbelianVarietyArithmetic.ArithmeticAuxiliaries Computable2.tailComplementSum
open private IsPrincipalPolarization.hasTraceDuality_transfer IsSiegelLatticeEmbedding.hasTraceDuality_transfer IsogenousToSiegelLattice.exists_polarization_sq_exponent from P.Periods.T.TraceDualityAndPolarizationTransfer

def ComputablePeriodEncodingEnumeration2 : Prop := ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  ∃ R : ℕ × (AlgNumbers × AlgNumbers) × ℕ → List VarietyEncoding, Computable R ∧ ∀ (E b : ℕ) (α : AlgNumbers) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : AbelianVariety3 ℚ⟮α⟯, GoodReductionAwayFrom b (δ : ℚ⟮α⟯) A ∧ QuotientRepresentation x A) ∧
      ∀ M C, UniformThetaHeightBound M C → (∀ g, twiceFactorialPeriodBound g ∣ M g) → aggregateLevelHeightBound M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : AbelianVariety3 ℚ⟮α⟯, GoodReductionAwayFrom b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), QuotientRepresentation x A

theorem exists_matrix_pair_witness {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, GeneratedBySmallTrace j E t := by
  obtain ⟨s, hs⟩ : (endomorphismRing j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (rosatiTrace E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (rosatiTrace E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem has_compatible_period_representations {K : ComplexSubfield} [NumberField K] (A : AbelianVariety3 K) : HasCompatiblePeriodRepresentations A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (goodReduction_almost_everywhere K A).1
  obtain ⟨Ω, fac, -⟩ := exists_period_data_with_field_bounds (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.uniformization2
  obtain ⟨j, hjMem, pr⟩ := exists_polarized_complex_structure fac.1
  obtain ⟨t, span⟩ := exists_matrix_pair_witness j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := idempotent_bounded
  obtain ⟨I, -, i⟩ := reduction_via_congruence_rigidity exists_computable_polarization_bound
  obtain ⟨χ, hχ⟩ := (exists_period_data_and_finite_fixers K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ HasTraceDuality F.complex d := ⟨_, Nat.factorial_pos _,
    IsSiegelLatticeEmbedding.hasTraceDuality_transfer fac F.periodLattice4 F.kernel hjMem (IsPrincipalPolarization.hasTraceDuality_transfer pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, IsPolarizationForm F.complex E k := ⟨_, by positivity,
    IsogenousToSiegelLattice.exists_polarization_sq_exponent (fac.exists_bounded_period_realization hjMem (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.periodLattice4 F.kernel⟩
  obtain ⟨E', hExtSpec, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (symplecticIndex (dim A))) le_add_self
    (dual.of_dvd3 (Nat.dvd_factorial d₀ (by omega))) (hE.of_dvd3 (Nat.dvd_factorial k₀ (by omega)))
    (polarized_period_galois_compat K A e _ F χ hχ E _ hE) fun s a ha => (galois_descent_of_period_matrices K A A e _ F F a ha).1 s
  exact ⟨_, F.exists_period_representation4 hχ hExtSpec (Nat.factorial_ne_zero _) inv⟩

theorem EffectiveEightfoldThetaHeight.exists_computable_certificate_bound {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : EffectiveEightfoldThetaHeight β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : ComplexSubfield) [NumberField K] n N (A : AbelianVariety3 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      HasGoodReductionAbove (β N) n A → ∃ k m, ∃ c : ThetaCertificate (dim A) k m,
        9 ∣ k ∧ c.IsValidCertificate2 K n ∧ c.Small2 (H (n, N)) ∧ c.PresentsVariety A := by
  obtain ⟨k, hk, hkSpec, covers⟩ := (padded_refines_of_polarization exists_period_data_and_finite_fixers (equivariant_polarization_of_trace_dual hβ galois_descent_of_period_matrices polarized_period_galois_compat
    (trace_dual_of_eightfold_height hβ s) (reduction_via_congruence_rigidity exists_computable_polarization_bound))).exists_computable_cover_level 6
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
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (hkSpec N)), p, q, u⟩

theorem computable_sum_range12 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (list_nat_sum (map (computable_list_range4 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_aggregate_level_height {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (aggregateLevelHeightBound M C) := by
  have p : Computable levelThirtyTwoDegreeBound := by
    unfold levelThirtyTwoDegreeBound
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable FieldOfDefinitionBounds.torsionFieldDegreeBound := by
    unfold FieldOfDefinitionBounds.torsionFieldDegreeBound
    fun_prop
  have D := d.comp (add p (computable_sum_range12 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (computable_sum_range12 n (add (mul (mul q q) (mul q q))
    (computable_sum_range12 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem computable_period_encoding_enumeration : ComputablePeriodEncodingEnumeration2 := by
  intro _ field
  obtain ⟨β, hβ, s, hsSpec⟩ := exists_bounded_representation3
  obtain ⟨H, hH, complete⟩ := s.exists_computable_certificate_bound hβ
  obtain ⟨R, hR, search⟩ := period_enumeration_of_computable_preds (fun f => computable_certificate_predicates f) field
  obtain ⟨N, hN, level⟩ := exists_computable_prime_bound field
  have π : Computable fun x : (ℕ × (AlgNumbers × AlgNumbers) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, ComputableFormRepresentationBound.computable_list_flatMap (computable_list_range4 (add (snd .snd) (.const 1))) (hR.comp (((toPaired π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (toPaired .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, additional_joint_input_proof, hLevel⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgNumbers) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgNumbers) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', certificate_valid⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, hValid13, -⟩ := valid.exists_realization
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (goodReduction_unit_iff_two_three x).2
      ⟨(valid.good_reduction_away_iff_enumeration hValid13 x).1 test,
        (valid.certificate_iff_good_reduction_at_units nine (fun B _ _ => has_compatible_period_representations B) hValid13 x).1 test'⟩⟩, certificate_valid A hValid13⟩
  · have hb := hsSpec M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (goodReduction_unit_iff_two_three x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, hValid13⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) additional_joint_input_proof ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (hStepLe3 (E.e.comp (algebraMap ℚ⟮α⟯ AlgNumbers)) (2 * x)) (two ▸ hLevel _ E.e (by simpa using o) l))⟩
    have test := (valid.good_reduction_away_iff_enumeration hValid13 x).2 p
    have test' := (valid.certificate_iff_good_reduction_at_units nine (fun B _ _ => has_compatible_period_representations B) hValid13 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, certificate_valid⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, certificate_valid A hValid13⟩

end PeriodLatticeRealization
