/- Reading edition
Shows that selecting minimal consistent encodings preserves coverage and uniqueness, then
combines certificate bounds to establish correctness of the enumeration.
-/

import P.Periods.E.EffectivePolarizationComparisonBounds
import P.Periods.S.StandardCertificateBoundsVariant
import P.Periods.N.NodeTagEnumerationVariant
import P.Periods.P.PeriodEnumerationUniqueness
import P.Periods.P.PeriodMapsAndCertificateComparison
import P.Periods.L.LocalCriteriaForPeriodEnumeration
import P.Periods.S.SplitPresentationCodeSizeVariant

open ArithBounds.IsArithmeticSubgroup
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AckermannUniformBounds Finset Module

variable {n : ℕ} {K : AlgebraicIntermediateField2} {β : Basis (Fin n) ℚ K}

theorem minimal_encodings_exist_unique {s g k q d : ℕ} {f : Fin (s + 1) → ℤ} {Z : Finset (Reduction2 f)} {κ : Fin n →
    Reduction2 f}
    {L : Finset (ConsistencyIndex n g k f)} (h : ∀ x ∈ L, ∀ y ∈ L, ∀ A : AbelianVariety5 K,
      QuotientRepresentation (x.2.2.joinAt β) A →
      (IsLinearizable Z κ q d x y ↔ QuotientRepresentation (y.2.2.joinAt β) A)) (A : AbelianVariety5 K) :
    ((∃ x ∈ L, QuotientRepresentation (x.2.2.joinAt β) A) → ∃ w ∈ minimalRelatedEncodings Z κ q d L, QuotientRepresentation (w.joinAt β) A) ∧
      ∀ w ∈ minimalRelatedEncodings Z κ q d L, ∀ w' ∈ minimalRelatedEncodings Z κ q d L, QuotientRepresentation (w.joinAt β) A →
        QuotientRepresentation (w'.joinAt β) A → w = w' := by
  classical
  simp only [minimalRelatedEncodings, mem_image, mem_filter]
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · obtain ⟨y, hy, least⟩ :=
      exists_min_image {x ∈ L | QuotientRepresentation (x.2.2.joinAt β) A} (·.2.2.encodingCode) ⟨x, mem_filter.2 hx⟩
    rw [mem_filter] at hy
    exact ⟨_, ⟨y, ⟨hy.1, fun z hz l => least z (mem_filter.2 ⟨hz, (h y hy.1 z hz A hy.2).1 l⟩)⟩,
      rfl⟩, hy.2⟩
  · rintro _ ⟨x, ⟨hx, p⟩, rfl⟩ _ ⟨y, ⟨hy, p'⟩, rfl⟩ a b
    exact ExplicitConstantsForm2.encoding_code_injective ((p y hy ((h x hx y hy A a).2 b)).antisymm
      (p' x hx ((h y hy x hx A b).2 a)))

variable [NumberField K] {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ}

theorem fixed_dimension_enumeration_correct (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodingCode β δ))
    {b g ν q d k H : ℕ} {Q : ℕ → ℕ} {D W : ℕ → ℕ → ℕ} (complete : IsomorphicImpliesCorrespondence (fun _ => b + n) D)
    (agreeOn : StandardCertificateExistence (fun _ => b + n) Q W) (hg : g ≤ b) (hν : arithmeticModulusBound T δ b = ν)
      (hq : Q ν = q) (q₀ : q ≠ 0)
    (nine : 9 ∣ q) (hd : D ν q = d) (hk : q * q * (densityDegreeBound g q d).factorial = k)
    (hH : W ν k + 2 * certificateDenominator g k ^ 2 = H) {out}
      (eq : initialSubset (candidateEncodingSets T δ g k q d H (certificateCodeSize T H)) = out) :
    (∀ w ∈ out, ∃ A : AbelianVariety5 K, dimension6 A = g ∧ GoodReductionAwayFrom b (encodingCode β δ) A ∧
      QuotientRepresentation (w.joinAt β) A) ∧ ∀ A : AbelianVariety5 K,
      (dimension6 A = g → GoodReductionAwayFrom b (encodingCode β δ) A → ∃ w ∈ out, QuotientRepresentation (w.joinAt β) A) ∧
        ∀ w ∈ out, ∀ w' ∈ out, QuotientRepresentation (w.joinAt β) A → QuotientRepresentation (w'.joinAt β) A → w = w' := by
  have k₀ : k ≠ 0 := hk ▸ by positivity
  replace nine : 9 ∣ k := hk ▸ (nine.mul_right _).mul_right _
  obtain ⟨s, f, κ, ζ, φ, real, hκ, short, root, e⟩ := exists_realization_minimal_encodings (δ := δ) (q := q) table k₀
    (le_add_self.trans hH.le) (hasSplitPresentation_codeSize table H) d
  obtain rfl := e.symm.trans eq
  obtain ⟨sound, all⟩ :=
    combined_node_tags_sound_complete (g := g) (ζ := ζ) table δ₀ int k₀ nine hk.dvd (hν ▸ inertia_fixes_above_modulus table)
    (fun p _ ι l => (norm_delta_and_double_eq_one table δ₀ int p ι (hν.trans_lt l)).2) real hκ short
  have deg : finrank ℚ K ≤ min (b + n) ν := by
    rw [finrank_eq_card_basis β, Fintype.card_fin, ← hν, arithmeticModulusBound]
    omega
  have additional_joint_input_proof := (abs_discr_le_modulus_pow table).trans hν.le
  have above {A : AbelianVariety5 K} (good : GoodReductionAwayFrom b (encodingCode β δ) A) : HasGoodReductionAbove (b + n) ν A :=
    ⟨good.1.trans le_self_add,
    fun w E l => good.2 w E (norm_delta_and_double_eq_one table δ₀ int _ E.e (hν.trans_lt l)).1⟩
  have final_consequence (x) (hx : x ∈ combinedNodeTag g k κ q T δ H (certificateCodeSize T H) ζ) :
    ∃ (c : _) (A : AbelianVariety5 K), x.IsChartCompatible φ β c ∧
      c.IsStandard K ν ∧ c.VanishingWeights (φ ζ) q (densityDegreeBound g q d) ∧ c.MarkedSystemPresentation A ∧ dimension6 A = g ∧
        GoodReductionAwayFrom b (encodingCode β δ) A :=
    have ⟨c, has_transfer, valid, two, three, deep⟩ := sound x hx
    have ⟨A, dim, hExpand5, _⟩ := valid.exists_projective_model_charts
    ⟨c, A, has_transfer, valid, deep, hExpand5, dim, dim.trans_le hg,
      (certificate_iff_inertia_fixes_torsion int valid nine hExpand5).1 ⟨two, three⟩⟩
  have key := minimal_encodings_exist_unique (β := β) (Z := degree_le_finrank_of_vanishing f (certificateCodeSize T H)) (κ := κ) (q := q)
    (d := d) fun x hx y hy A p => by
    obtain ⟨c, A₀, has_transfer, valid, deep, a, -, good⟩ := final_consequence x hx
    obtain ⟨c', B₀, hasDerivAt_coord, valid', hDeepPrime, a', -⟩ := final_consequence y hy
    have i := has_transfer.2.2 A₀ a
    have i' := hasDerivAt_coord.2.2 B₀ a'
    exact (real.constraints_iff_split hκ has_transfer hasDerivAt_coord).trans ⟨fun l =>
      (i'.of_isomorphic (isomorphic_of_linked_certificates K _ _ _ _ _ _ _ _ _ _ _ _ _ valid
      valid' deep hDeepPrime a a' l)).of_isomorphic (p.isomorphic_of_equivariant_period_equiv i), fun p' =>
        hd ▸ complete K ν _ _ _ _ _ _ _ _ _ _ _ _ _
        deg additional_joint_input_proof (hg.trans le_self_add) (above good) valid valid' deep hDeepPrime a a'
          ((p'.of_isomorphic (i.isomorphic_of_equivariant_period_equiv p)).isomorphic_of_equivariant_period_equiv i')⟩
  refine ⟨fun w hw => ?_, fun A => ⟨fun dim good => (key A).1 ?_, (key A).2⟩⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨c, A, has_transfer, -, -, a, dim, good⟩ := final_consequence x (mem_filter.1 hx).1
    exact ⟨A, dim, good, has_transfer.2.2 A a⟩
  · subst dim hq
    obtain ⟨m, c, valid, small, a, deep⟩ :=
      agreeOn K ν A k _ _ (hν ▸ Nat.le_add_left 2 _) deg additional_joint_input_proof (above good) k₀
      hk.dvd root
    have le := le_self_add.trans hH.le
    obtain ⟨two, three⟩ := (certificate_iff_inertia_fixes_torsion int valid nine a).2 good.2
    exact (all m c valid two three deep ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P r =>
      ⟨r.1, r.2.1.trans le, fun i => (r.2.2.1 i).trans le, r.2.2.2⟩⟩).imp fun x r => ⟨r.1, r.2 A a⟩

theorem unique_enumeration_of_height_bounds : PeriodEnumerationCorrectness := by
  intro e C h K _ n β T table δ b δ₀ int
  have s (ν) : IsPolarizedBound (b + n) ν (heightSupportEncodingBound (b + n) ν (uniformLevelHeightBound e C (b + n))) :=
    homogeneousImage (theta_bounds_of_weighted_tangent h) (rigidity_level_dvd_scaled_level e) le_rfl
  have key (g) (hg : g ∈ range (b + 1)) :=
    fixed_dimension_enumeration_correct table δ₀ int (comparisonBound_of_effective s).comparison_bound_of_power_bound (standard_certificates_of_bounds s)
    (mem_range_succ_iff.1 hg) rfl rfl (Nat.factorial_ne_zero _) (nine_dvd_adjusted_factorial _ _) rfl rfl rfl
      rfl
  simp only [enumeratePeriodEncodings, enumerateEncodingsWithBound, mem_biUnion]
  refine ⟨fun x ⟨g, hg, hx⟩ => ((key g hg).1 x hx).imp fun _ => And.right, fun A good => ?_,
    fun x ⟨g, hg, hx⟩ y ⟨g', hg', hy⟩ A B a b i => ?_⟩
  · have hg := mem_range_succ_iff.2 good.1
    exact (((key _ hg).2 A).1 rfl good).imp fun x r => ⟨⟨_, hg, r.1⟩, r.2⟩
  · obtain ⟨A₀, rfl, -, p⟩ := (key g hg).1 x hx
    obtain ⟨B₀, dim, -, p'⟩ := (key g' hg').1 y hy
    obtain rfl :=
      ((p.isomorphic_of_equivariant_period_equiv a).dim_eq_num_coordinates.trans (i.dim_eq_num_coordinates.trans (b.isomorphic_of_equivariant_period_equiv p').dim_eq_num_coordinates)).trans dim
    exact ((key _ hg).2 A).2 x hx y hy a (b.of_isomorphic i)

end PeriodLatticeRealization.PeriodEncodingEnumeration
