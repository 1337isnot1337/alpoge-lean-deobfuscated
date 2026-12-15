/- Reading edition
Combines computable algebraic field operations with certificate coverage and completeness
to enumerate representatives of abelian varieties satisfying the prescribed bounds.
-/

import P.Periods.S.StandardCertificateBoundsAssembly
import P.Periods.C.CertificateCoordinatesAndGoodReduction
import P.Periods.T.ThreeTorsionTestsAndPeriodEnumeration

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField AbelianVarietyArithmetic.ArithmeticAuxiliaries

section
variable {K : ComplexSubfield} [NumberField K] {g k m n : ℕ} {c : ThetaCertificate g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem goodReduction_unit_iff_two_three {A : AbelianVariety3 K} (x : 𝓞 K) : (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e (x : K)‖ = 1 → GoodReduction3 A w) ↔
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → GoodReduction3 A w) ∧
      ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → GoodReduction3 A w := by
  simp only [norm_eq_one_iff_not_mem]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem ThetaCertificate.IsValidCertificate2.has_compatible_period_representations (covers : UniformTorsionCoverBound β) (v : c.IsValidCertificate2 K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (additional_joint_input_proof : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : AbelianVariety3 K)
    (dim : dim B = g) (d : c.PresentsVariety B) : HasCompatiblePeriodRepresentations B := by
  obtain ⟨A, good, a, a₀, ha⟩ := statement_of_good_tables theta_reduction_criterion g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), additional_joint_input_proof⟩ fun w E l =>
      (isomorphic_of_same_chart_points b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).good_reduction_of_isomorphic (good.2 w E l)⟩

end

variable [Primcodable AlgNumbers]

theorem exists_computable_listing_of_coverage (field : fieldOpsComputable) {β : ℕ → ℕ} (covers : UniformTorsionCoverBound β) (complete : ComputableStandardCertificateBounds β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsPeriodEncodingEnumeration R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := period_enumeration_of_computable_preds (fun f => computable_certificate_predicates f) field
  obtain ⟨N, hN, level⟩ := exists_computable_prime_bound field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), Computable2.tailComplementSum.list_flat_map
    (Computable2.tailComplementSum.computable_list_range4 (Computable2.tailComplementSum.add .snd (.const 1))) (h := fun (x : (AlgNumbers × AlgNumbers) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((Computable2.tailComplementSum.toPaired .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, additional_joint_input_proof, hLevel⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : AlgNumbers) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgNumbers) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgNumbers) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', certificate_valid⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, hValid13, -⟩ := valid.exists_realization
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (goodReduction_unit_iff_two_three x).2 ⟨(valid.good_reduction_away_iff_enumeration hValid13 x).1 test, (valid.certificate_iff_good_reduction_at_units nine
      (valid.has_compatible_period_representations covers h₂ deg additional_joint_input_proof (hg.trans (hb _ h₃))) hValid13 x).1 test'⟩⟩, certificate_valid A hValid13⟩
  · obtain ⟨p, q⟩ := (goodReduction_unit_iff_two_three x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, hValid13⟩ := complete _ _ A h₂ deg additional_joint_input_proof ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (hStepLe3 (E.e.comp (algebraMap ℚ⟮α⟯ AlgNumbers)) (2 * x)) (two ▸ hLevel _ E.e o l))⟩
    have test := (valid.good_reduction_away_iff_enumeration hValid13 x).2 p
    have test' := (valid.certificate_iff_good_reduction_at_units nine (valid.has_compatible_period_representations covers h₂ deg additional_joint_input_proof (good.1.trans (hb _ h₃)))
      hValid13 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, certificate_valid⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, certificate_valid A hValid13⟩

theorem EffectiveEightfoldThetaHeight.exists_computable_listing_of_coverage (field : fieldOpsComputable) {β : ℕ → ℕ} (h : EffectiveEightfoldThetaHeight β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → IsPeriodEncodingEnumeration R b :=
  have covers := padded_refines_of_polarization exists_period_data_and_finite_fixers (h.period_descent_of_effective_height hβ)
  PeriodLatticeRealization.exists_computable_listing_of_coverage field covers (computable_standard_certificate_bounds hβ exists_period_data_and_finite_fixers galois_descent_of_period_matrices covers
    (transfer_effective_cover_theta_bound hβ (h.auxiliary_bound_of_effective_height hβ)) theta_reduction_criterion inertia_discriminant_criterion lattice_theta_spanning)

theorem exists_computable_listing_fixed_bound (field : fieldOpsComputable) (h : HeightFunctions.CenteredGaussianCombinations ∨ ArithmeticCore.AbelianHeights2.thetaHeightDiscriminantBound) (b : ℕ) :
    ∃ R, Computable R ∧ IsPeriodEncodingEnumeration R b :=
  have ⟨_, _, h, level⟩ := exists_divisible_theta_estimates h
  ((eightfold_height_of_divisible_levels h level b).exists_computable_listing_of_coverage field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable AlgNumbers] in
theorem enumeration_away_holds : enumerationAwayStatement := ⟨exists_computable_algebraic_encoding, fun field =>
  ⟨fun h => exists_computable_listing_fixed_bound field (.inl h), fun h =>
    ((eightfold_height_of_effective_tangent h).exists_computable_listing_of_coverage field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end PeriodLatticeRealization
