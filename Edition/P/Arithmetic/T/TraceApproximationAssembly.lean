/- Reading edition
Defines a local statement approximating traces by derivation data at skeleton nodes and a
global formula expressing trace heights through volumes. Then assembles earlier steps to
prove both and norm-comparable coordinates.
-/

import P.Arithmetic.T.TraceReductionToSkeleton
import P.Arithmetic.L.LocalConcentrationTopLevelChain

namespace ArithmeticCore.ValuedFunctionFields.Assembly6

open Module Conjugation
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem scheme_coefficient_identity : ChartFormsDifferByUnit := chart_unit_input finiteRankTrace_axioms_hold (finite_rank_trace_consequence finiteRankTrace_axioms_hold) laurent_coordinate_axioms

theorem tau_commutator_formula : TauCommutatorFormula := tau_commutator_formula_of_inputs laurent_coordinate_axioms scheme_coefficient_identity

theorem local_operator_formula : LocalFormula := local_formula_of_tau_identities laurent_coordinate_axioms scheme_coefficient_identity tau_commutator_formula (interpolation_step finiteRankTrace_axioms_hold laurent_coordinate_axioms splitting_bound_of_simple_root)

def LocalTraceApproximation : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ d (D₀ : Finset (Place5 Ω F))
  (ρ : S.ComponentPlace → L), IsLogBounded b d → Flat L b d → (∀ β ∈ S.nodeSupport2, ∃ c, IsNodeSmoothing M β c ∧ LocalCondition2 b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (Place5 Ω F)) (N : ℕ) (σ : L), ExtendsDerivation d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      DerivationLocalBound a D (centeredParameter2 M) N ∧ ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        IsOrthonormal2 b (gaussSupNorm X n b) q → ∃ τ, hasPoleTrace X n a D (centeredParameter2 M) N q τ ∧
          LocalCondition2 b (4 * τ) ((mumfordCoeff n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.nodeSupport2, ρ β)

def GlobalTraceHeightFormula : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (1 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), IsBasisOf Ω e (C.X.R n 0) → IsBasisOf Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : NormalizedPlace L t) (S : NodalConfiguration L)
    (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M → S.IsStableDegreeData → ∃ ρ : ℚ, IsSlopeApprox b τ ρ ∧
      (ρ : ℝ) = 13 * size2 (determinantNorm Ω (C.ν n b) e) - mumfordCoeff n * size2 (determinantNorm Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - mumfordCoeff n) * M.total_layout_size_le

theorem local_trace_approx_holds (cl : FunctionFieldInputs) (ad : NormMeanDegreeAxioms) (transportEntropy2 : ModelProperties) (main_statement : Approximation3) (rr : SplitSectionDimension) (hPushLift : PushforwardSectionLift) :
    LocalTraceApproximation := by
  have co := laurent_expansion_axioms_hold cl
  have la := derivation_lift_axioms cl
  have lo := derivation_pole_bounds cl co la
  have hAddLaw := mean_residue_existence cl ad transportEntropy2 main_statement
  have rc := branch_point_estimate cl transportEntropy2 main_statement co hAddLaw
  have hLaw := derivation_reduction_compatibility cl transportEntropy2 main_statement la hAddLaw
  have reduceQuotientByDerivPow := derivation_bound_assembly cl transportEntropy2 co lo hAddLaw rc hLaw
  have hResult := integral_lift_exists cl co la lo hAddLaw rc reduceQuotientByDerivPow (main_bounds_of_weighted ad) (degree_bound_assembly cl transportEntropy2 main_statement rr co la lo hAddLaw rc)
  have hLocal := trace_reduction_holds cl main_statement co lo hAddLaw rc hLaw reduceQuotientByDerivPow
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := hAddLaw L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := hResult L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := reduceQuotientByDerivPow L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := exists_trace_formula_family finiteRankTrace_axioms_hold laurent_coordinate_axioms scheme_coefficient_identity tau_commutator_formula cl transportEntropy2 co la local_operator_formula
    (product_frame_realization (node_derivation_symbol cl co la lo)) (addition_law_section_bound cl transportEntropy2) S hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.finite_poles2, fun n hn2 r q hq hon => ?_⟩
  have ex : ∃ (e : Place5 Ω F → ℕ → F) (τ : Ω), (∀ x ∈ D, IsPrincipalPartFamilyWithException X n x (centeredParameter2 M x) (e x) ∧ ∀ j i, M.differentialNorm X n i (e x j) ≤ 1) ∧
      IsLocalTraceValue X n a D (centeredParameter2 M) N e q τ ∧ (∀ y ∈ S.gluedDifferentials n 0, ∃ q ∈ X.R n 0, gaussSupNorm X n b.1 q ≤ 1 ∧ M.reduceQuotientByDerivPow X n q = y) ∧
      ((∀ x ∈ D, IsReducedDualBasis S n (M.sp x) (reducedParameter M) fun j => M.reduceQuotientByDerivPow X n (e x j)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        reducedPolarCoeff S 1 (reducedParameter M) β (negativeSucc i) (M.reduceQuotientByDerivPow X n (e x (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0) := by
    rcases hn2.eq_or_lt with rfl | h2
    · have io := exists_bounded_lifts_and_principal_parts cl transportEntropy2 main_statement co rc hPushLift L Ω F t ht hg X b S M hM
      choose! e he using fun x hx => (io x (hD.2.1 x hx)).2
      obtain ⟨τ, hτ⟩ := exists_trace_of_parametrization X cl co la lo ha.lift ha.finite_poles2 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩, hτ, (io x (hD.2.1 x hx)).1,
        Or.inr ⟨rfl, fun x hx => (he x hx).2.2⟩⟩
    · choose! e he using fun x hx => trace_polynomial_bounds cl transportEntropy2 main_statement rr co hAddLaw rc L Ω F t ht hg X b S M hM hB n h2 x (hD.2.1 x hx)
      obtain ⟨τ, hτ⟩ := (local_dual_basis_assembly cl co lo Ω F X n).2 d a D _ N e r q ha.lift ha.finite_poles2 (fun x hx => (he x hx).1) hq
      exact ⟨e, τ, fun x hx => ⟨fun j => ⟨((he x hx).1 j).1, Or.inr ((he x hx).1 j).2⟩, (he x hx).2.1⟩, hτ,
        transportEntropy2.map_inl3 L Ω F t ht hg X b S M hM hB n h2, Or.inl fun x hx => (he x hx).2.2⟩
  obtain ⟨e, τ, he, hτ, on, sp⟩ := ex
  obtain ⟨l, hl, hs⟩ := hLocal L Ω F t ht hg X b S M hM d a D N ha hf n hn2 e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon he hτ
  have h2 := hσ n hn2 _ r _ l (reduced_basis_independent main_statement hAddLaw L Ω F t ht hg X b S M hM n hn2 on r q hq hon) sp hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.nodeSupport2, ρ β = 2 * ∑ β ∈ S.nodeSupport2, linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) β := by
    have : ∑ β ∈ S.nodeSupport2, linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) (S.other4 β) = ∑ β ∈ S.nodeSupport2, linearParameterCoeff S (reducedVectorCoeff M a) (reducedParameter M) β := by
      have mem : ∀ β ∈ S.nodeSupport2, S.other4 β ∈ S.nodeSupport2 := fun β hβ => by
        simp only [NodalConfiguration.nodeSupport2, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.mapEq] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.other4 S.other4 mem mem (fun β _ => S.mapEq β) (fun β _ => S.mapEq β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

theorem global_trace_formula_holds (cl : FunctionFieldInputs) (ad : NormMeanDegreeAxioms) (transportEntropy2 : ModelProperties) (bu : MainResults) (hWeighted10 : WeightedFamilyAdapted)
    (lt : LocalTraceApproximation) : GlobalTraceHeightFormula := by
  have co := laurent_expansion_axioms_hold cl
  have la := derivation_lift_axioms cl
  have lo := derivation_pole_bounds cl co la
  have hClosed := local_dual_basis_assembly cl co lo
  have cp := trace_scaled_derivation_holds cl co la (trace_enlargement_holds cl co lo)
    (trace_proportional_holds finiteRankTrace_axioms_hold laurent_coordinate_axioms scheme_coefficient_identity tau_commutator_formula cl co la local_operator_formula (node_derivation_symbol cl co la lo))
  have hAlgebra := trace_basis_change_holds cl co derivation_finite_product_rule
  have al := slope_derivation_exists cl (log_deriv_mod_holds cl ad)
  intro L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he hEquiv
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, hdMem, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F), IsBasisOf Ω e (C.X.R n 0) →
      ∃ τ, hasPoleTrace C.X n a₀ D₀ (fun P => P.uniformizer5) N₀ e τ := fun n hn r e he => by
    rcases hn.eq_or_lt with rfl | hn
    · choose p hp using fun P : Place5 Ω F => exists_compatible_forms_one C.X cl co (P.order_uniformizer cl.valNeZero)
      exact (exists_trace_of_parametrization C.X cl co la lo ha₀ hp₀ (fun P _ => hp P) he.2).imp fun τ hτ => ⟨p, fun P _ => hp P, hτ⟩
    choose p hp using fun P : Place5 Ω F => (hClosed Ω F C.X n).1 hg hn P _ (P.order_uniformizer cl.valNeZero)
    obtain ⟨τ, hτ⟩ := (hClosed Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ j => ⟨(hp P j).1, Or.inr (hp P j).2⟩, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 one_le_two r' e' hEquiv
  refine ⟨13 * τ - mumfordCoeff n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, hlogLt, hResidue, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.nodeSupport2 → M.branchLength β = ρ ∧ ∃ c, IsNodeSmoothing M β c ∧ LocalCondition2 b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.nodeSupport2
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := hResidue c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [LocalCondition2] using h2⟩⟩
      have h3 := (transportEntropy2.coord L Ω F t ht C.X b S M hM.pre (S.other4 β)).2.2.1
      rw [← h1, ← hM.ext (S.other4 β).1, ← hc, map_mul, h3, mul_one, GaussianRayAgreement.branchLength]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, hDisjoint, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) hlogLt
    (fun c => by simp [hdMem]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis hDisjoint
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.valuation_algebra_map_le_one12 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, IsBasisOf Ω e (C.X.R n 0) →
      hasPoleTrace C.X n a₀ D₀ (fun P => P.uniformizer5) N₀ e τ → ∃ κ : ℚ, size2 (determinantNorm Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + mumfordCoeff n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.nodeSupport2, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := ValuationApproximation.change (hn.eq_or_lt.elim (fun h => h ▸ (hWeighted10 L Ω F t ht hg C).1 b)
      fun h => (bu L Ω F t ht hg C n h).1.1 b : HasOrthogonalBasis b.1 (C.ν n b) (C.X.R n 0)) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (hAlgebra Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := hResidue _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).change2 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, hKappaPos, hKey⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', hSizeLower⟩ := key 2 one_le_two r' e' τ' hEquiv hτ'
  refine ⟨13 * κ - mumfordCoeff n * κ' + (13 * (n * (n - 1) / 2) - mumfordCoeff n) * ((∑ β ∈ S.nodeSupport2, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ hKey) (small (mumfordCoeff n / 4) _ hSizeLower) using 2
    have : mumfordCoeff 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [hKappaPos, k1', GaussianRayAgreement.total_layout_size_le, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

theorem norm_comparable_coordinates_holds (cl : FunctionFieldInputs) (ad : NormMeanDegreeAxioms) (transportEntropy2 : ModelProperties) (main_statement : Approximation3) (rr : SplitSectionDimension) (bu : MainResults)
    (hSplit25 : SplitModelsExist) (mu : DeltaQuadraticGrowth) (hPushLift : PushforwardSectionLift) (hWeighted10 : WeightedFamilyAdapted) : DimensionFormula2 := by
  intro L Ω F _ _ _ _ _ _ t ht hg C
  have m := ad.mean L Ω t ht
  have dl := ad.degree L Ω t ht F F F
  obtain ⟨sd, del, hMain⟩ := mu L Ω F t ht hg C
  obtain ⟨a2, -, ⟨r', e', s2, hSpan, -⟩, -⟩ := bu L Ω F t ht hg C 2 le_rfl
  obtain ⟨v2, d2, -⟩ := dl.basis (C.ν 2) r' e' (s2 ▸ a2) hSpan
  have a1 := hWeighted10 L Ω F t ht hg C
  have : Module.Finite Ω (Submodule.span Ω (C.X.R 1 0 : Set F)) := by
    rw [Submodule.span_eq]
    exact cl.finiteDim _ _ _
  obtain ⟨e, -, s1, hSpanEq⟩ := Submodule.exists_fun_fin_finrank_span_eq Ω (C.X.R 1 0 : Set F)
  replace s1 := s1.trans (Submodule.span_eq _)
  obtain ⟨v1, d1, -⟩ := dl.basis (C.ν 1) _ e (s1.symm ▸ a1) hSpanEq
  obtain ⟨τ, hτ⟩ := global_trace_formula_holds cl ad transportEntropy2 bu hWeighted10 (local_trace_approx_holds cl ad transportEntropy2 main_statement rr hPushLift) L Ω F t ht hg C 1 le_rfl _ r' e e'
    ⟨hSpanEq, s1⟩ ⟨hSpan, s2⟩
  choose S M hM hB _ using hSplit25 L Ω F t ht hg C
  choose φ h1 h2 using fun b => hτ b (S b) (M b) (hM b) (hB b)
  obtain ⟨-, hProj, hSplit⟩ := slope_approx_unique_growth cl ad L Ω t ht τ φ h1
  have e1 : (13 : ℝ) • (fun b => size2 (determinantNorm Ω (C.ν 1 b) e)) =
      (fun b => (φ b : ℝ)) + ((fun b => size2 (determinantNorm Ω (C.ν 2 b) e')) + fun b : NormalizedPlace L t => delta L C.X b.1) := by
    funext b
    simp [h2, del b _ _ (hM b) (hB b), mumfordCoeff]
    ring
  have e2 := m.linear2.smul 13 _ v1
  rw [e1, m.linear2.add _ (_ + _) hProj (m.map₂ (· + ·) _ _ (by simp) v2 sd), m.linear2.add _ _ v2 sd, hSplit, ← d1, ← d2, s1,
    s2] at e2
  have hLaEq : avgLogCovolume (C.ν 1) (C.X.R 1 0) = C.la := by
    rw [WeightedCopyFamily.la, WeightedCopyFamily.meanDelta]
    linarith
  refine ⟨a1, hLaEq, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn
  · simp
  · rw [hMain n hn, hLaEq, WeightedCopyFamily.twelveLambdaSubMeanDelta]
    ring

end ArithmeticCore.ValuedFunctionFields.Assembly6
