/- Reading edition
Bounds the coordinate size of the group identity from a bounded point and combines growth
and specialization hypotheses to build a point fixed by automorphisms translating a
generic point across a subgroup.
-/

module
public import P.Consequences.U.UniversalPointTranslationAutomorphisms
public import P.Consequences.B.BoundedSpecializationAvoidingZeros
public import P.Consequences.Z.ZariskiSumsAndInvariantQuotientPoints
public import P.Consequences.W.WeightedHomogenizationOfPointCoordinates
public import P.Consequences.H.HomogenizationWithExceptionalCoefficients
public import P.Consequences.B.BoundedPolynomialGroupLawComposition
public import P.Consequences.Q.QuotientMapSpecializationCriteria
public import P.Consequences.D.DerivationwiseStepRelations
public import P.Consequences.Z.ZariskiDominationUnderSubtraction
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

theorem aeval_aeval_sum_elim_X_C {S : ProductCompatibility} {R : Type} [CommRing R] [Algebra S.k R] [Algebra S.E R]
    [IsScalarTower S.k S.E R] (basePoint33 : Fin (S.r + 1) → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (u : Fin (S.r + 1) → R) :
    aeval u (aeval (Sum.elim X fun i => C (basePoint33 i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E R (basePoint33 i)) P := by
  rw [← AlgHom.restrictScalars_apply S.k, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

theorem zero_coord_exceptional_bound {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {S : ProductCompatibility} {g M : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) (hgLeM3 : g ≤ M) {q : S.G.RationalPoint2 S.E} {coords9 : Fin (S.r + 1) → S.E} (hq : q.Has2 coords9)
    (hxq : ∀ l, Exceptional2 M fun _ : Unit => coords9 l) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E} (he : e o = 1)
    (h0 : (0 : S.G.RationalPoint2 S.E).Has2 e) (l : Fin (S.r + 1)) : Exceptional2 (G^[2] M) fun _ : Unit => e l := by
  classical
  obtain ⟨_, ⟨-, ⟨μ, hμ0, hMuBound14, hMuSpec13⟩, -⟩, hL⟩ := hS
  obtain ⟨j, l', hj⟩ := S.G.complete S.E q q coords9 coords9 hq hq
  have hz : (q - q).Has2 fun l => aeval (Sum.elim coords9 coords9) (S.G.law j l) := S.G.sound S.E q q coords9 coords9 hq hq j l' hj
  rw [sub_self] at hz
  obtain ⟨u, hu, hSmulEq⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h0 hz
  choose qq hqb hEvalRel2 using hL
  set W : Option (Fin (S.r + 1)) → S.E := fun p => Option.elim p (algebraMap S.k S.E θ) coords9 with hCast2
  have hLawEval : ∀ l, aeval (Sum.elim coords9 coords9) (S.G.law j l) =
      aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) := by
    intro l
    rw [aeval_law_eq_specialised S (hEvalRel2 j l), aeval_rename]
    refine congrArg (fun f => aeval f (qq j l)) (funext fun p => ?_)
    rcases p with _ | (i | i) <;> rfl
  have hW : ∀ p, Exceptional2 M fun _ : Unit => W p := by
    rintro (_ | i)
    · refine ⟨μ, hμ0, hMuBound14.mono hgLeM3, ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [hMuSpec13, map_zero] at h1
      exact h1
    · exact hxq i
  have hB : ∀ l, Bounded2 M (rename (Option.map (Sum.elim id id)) (qq j l)) := fun l =>
    ((polynomial_bound_properties2 _ (Option (Fin (S.r + 1))) g g (qq j l) (qq j l)).2.2.2.2.2.2.2.2.2.1 (hqb j l) _).mono hgLeM3
  have hlo : aeval (Sum.elim coords9 coords9) (S.G.law j o) = u := by
    have := congrFun hSmulEq o
    simp only [Pi.smul_apply, smul_eq_mul, he, mul_one] at this
    exact this
  have heEq : e l = aeval W (rename (Option.map (Sum.elim id id)) (qq j l)) /
      aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) := by
    rw [← hLawEval, ← hLawEval, hlo]
    have := congrFun hSmulEq l
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_div_cancel_left₀ _ hu]
  have hB0 : aeval W (rename (Option.map (Sum.elim id id)) (qq j o)) ≠ 0 := by rw [← hLawEval, hlo]; exact hu
  rw [heEq]
  exact exceptional_quotient_of_bounded_eval hG hT W hW (hB l) (hB o) hB0

theorem exists_translation_invariant_point {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (specialisation2 : BoundedSpecialisation2 G) (diffEquations : BoundedDifferenceEquations G)
    (hGrowthAux20 : BoundedSpecializationEquations G) (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hA : S.BoundedDataWithUniversalPoint g θ) {L : Type} [Field L]
    [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.RationalPoint2 L} {pivot2 : Fin (S.r + 1)}
    {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))} (hδ : S.PointOfSize g δ pivot2 b T)
    {H : AddSubgroup (S.G.RationalPoint2 S.E)} (hH : S.specialisations δ = H) {o : Fin (S.r + 1)} {e : Fin (S.r + 1) → S.E}
    (he : S.ω.InChart2 o e) (h0 : (0 : S.G.RationalPoint2 S.E).Has2 e) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω) (_ : IsScalarTower S.k S.E Ω)
      (Z Φ : S.G.RationalPoint2 Ω) (ζ : Fin (S.r + 1) → Ω) (n N : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
      (V : Finset S.E), Z.Has2 ζ ∧ ζ o = 1 ∧ S.specialisations Z = Set.univ ∧ 0 < n ∧ n ≤ G^[5] g ∧
      BoundedExceptionalSet (G^[3 * n + 30] g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, (f l).IsHomogeneous N) ∧
      (∀ l, eval e (f l) = e l) ∧ Φ.Has2 (fun l => aeval ζ (f l)) ∧
      S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (Φ - n • Z) ∧
      ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Z = Z + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hS : S.DataAndLawsOfSize g θ := hA.1
  have hr : S.r + 1 ≤ g := by obtain ⟨_, hD, -⟩ := hS; exact hD.2.2.2.1
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  obtain ⟨K₀, _, _, _, _, Z, hZSpec, ζ, T₀, fibreInterpInt, hZNondeg, hgen⟩ := exists_limit_of_approx S hA
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  set mappedZ := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z with hZMap
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  have hMappedHas : mappedZ.Has2 ξ := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) fibreInterpInt.2.1
  have hSubstUniv : S.specialisations mappedZ = Set.univ := by
    have h := S.locus_map_eq (IsScalarTower.toAlgHom S.E K₀ Ω) Z
    rw [hZNondeg] at h
    exact h
  obtain ⟨n, Ψ, o', y, hKillingNonneg, hUpperBound, hSchemeCriterion, hinv, hy, hPsiSpec, hCoordReduction⟩ := exists_descended_point hG hT diffEquations S hS fibreInterpInt hZNondeg hδ hH Ω
  set m₁ := G^[3 * n + 10] g with hm₁
  have hgLeMOne : g ≤ m₁ := hG.le_growth_iterate _ g
  have hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ := by
    intro σ hσ
    refine hinv σ 0 H.zero_mem ?_
    rw [map_zero, add_zero]
    have h1 := S.G.map_has_coords S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) hMappedHas
    have h2 : (fun l => ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) (ξ l)) = ξ := funext fun l => hσ l
    rw [h2] at h1
    exact importedLogForms.RationalPoint2.Has2.ext h1 hMappedHas
  obtain ⟨κ, _, c, d, A, -, hc, hAStep, hAH, hPsiHas⟩ := exists_bounded_homogeneous_point_reps hG hT hGrowthAux20 S hgLeMOne hr fibreInterpInt Ω hy hPsiSpec hCoordReduction hfix
  set a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => aeval (Sum.elim X fun i => C (c i)) (A l)
    with ha
  have hPsiHasXi : Ψ.Has2 fun l => aeval ξ (a l) := by simpa only [ha, aeval_substitute_right_constants2] using hPsiHas
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, aeval ξ (a l₀) ≠ 0 := by
    by_contra h
    exact hPsiHasXi.ne_zero_of_ne_zero (funext fun l => not_not.1 fun h' => h ⟨l, h'⟩)
  set m₂ := G^[6] m₁ with hm₂
  have hgLeMTwo : g ≤ m₂ := hgLeMOne.trans (hG.le_growth_iterate 6 m₁)
  have hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) (A l₀) ≠ 0 := by
    intro hContra
    apply hl₀
    rw [ha, aeval_substitute_right_constants2]
    have h1 : (Sum.elim ξ fun i => algebraMap S.E Ω (c i)) =
        algebraMap K₀ Ω ∘ Sum.elim ζ fun i => algebraMap S.E K₀ (c i) := by
      funext s
      rcases s with i | i
      · rfl
      · simp [IsScalarTower.algebraMap_apply S.E K₀ Ω]
    rw [h1, aeval_algebraMap_apply, hContra, map_zero]
  obtain ⟨q, coords9, -, hq, hqAux12, hqBound8⟩ := exists_bounded_point_aeval_ne_zero hG hT specialisation2 S hgLeMTwo (hr.trans hgLeMTwo) fibreInterpInt c hc (A l₀) (hAStep l₀) hF0
  have hEvalANeZero : eval coords9 (a l₀) ≠ 0 := by
    rw [← coe_aeval_eq_eval]
    change aeval coords9 (aeval (Sum.elim X fun i => C (c i)) (A l₀) : MvPolynomial (Fin (S.r + 1)) S.E) ≠ 0
    rw [aeval_substitute_right_constants2]
    simpa using hqBound8
  have hMappedZero : mappedZ.Specialises2 S.E (0 : S.G.RationalPoint2 S.E) := by
    have : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations mappedZ := by rw [hSubstUniv]; trivial
    exact this
  have he1 : e o = 1 := he.2.1
  have hXiNeZero : ξ o ≠ 0 := importedLogForms.RationalPoint2.Specialises2.ne_zero_of_ne_zero hMappedZero hMappedHas h0 (by rw [he1]; exact one_ne_zero)
  set normXi : Fin (S.r + 1) → Ω := (ξ o)⁻¹ • ξ with hMkEq2
  have hLevelCoords : mappedZ.Has2 normXi := hMappedHas.smul (inv_ne_zero hXiNeZero)
  have hLevelOne2 : normXi o = 1 := by simp [hMkEq2, hXiNeZero]
  have hPsiLevel : Ψ.Has2 fun l => aeval normXi (a l) := by
    have h1 : (fun l => aeval normXi (a l)) = ((ξ o)⁻¹ ^ d) • fun l => aeval ξ (a l) := by
      funext l
      rw [hMkEq2, aeval_smul_of_is_homogeneous4 (hAH l)]
      rfl
    rw [h1]
    exact hPsiHasXi.smul (pow_ne_zero _ (inv_ne_zero hXiNeZero))
  obtain ⟨j₀, i₀, hComplete⟩ := S.G.complete S.E (0 : S.G.RationalPoint2 S.E) q e coords9 h0 hq
  set basePoint33 : Fin (S.r + 1) → S.E := fun i => aeval (Sum.elim e coords9) (S.G.law j₀ i) with hBaseDef
  have hSubCoords : (0 - q).Has2 basePoint33 := S.G.sound S.E (0 : S.G.RationalPoint2 S.E) q e coords9 h0 hq j₀ i₀ hComplete
  obtain ⟨j₁, i₁, hj₁⟩ := S.G.complete S.E (0 : S.G.RationalPoint2 S.E) (0 - q) e basePoint33 h0 hSubCoords
  set w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E :=
    fun l => aeval (Sum.elim X fun i => C (basePoint33 i)) (S.G.law j₁ l) with hw
  have hwe : ∀ l, eval e (w l) = aeval (Sum.elim e basePoint33) (S.G.law j₁ l) := fun l => by
    have h := aeval_aeval_sum_elim_X_C (R := S.E) basePoint33 (S.G.law j₁ l) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  have hEvalRel2 : q.Has2 fun l => eval e (w l) := by
    have h1 : (0 - (0 - q)).Has2 fun l => aeval (Sum.elim e basePoint33) (S.G.law j₁ l) :=
      S.G.sound S.E (0 : S.G.RationalPoint2 S.E) (0 - q) e basePoint33 h0 hSubCoords j₁ i₁ hj₁
    rw [sub_sub_cancel] at h1
    simpa only [hwe] using h1
  obtain ⟨u₀, hu0Spec, hwx⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hq hEvalRel2
  obtain ⟨sigmaMap, hSigmaFix⟩ := exists_closure_aut_of_universal_point S fibreInterpInt.1 fibreInterpInt.2.1 hgen hZNondeg Ω q
  have hSigmaHas : (S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k) mappedZ).Has2
      fun l => aeval normXi (w l) := by
    rw [hSigmaFix]
    have hEvalNeZero : aeval normXi (w i₁) ≠ 0 := fun h' =>
      hj₁ (by rw [← hwe i₁]; exact PointRelationConstruction.eval_eq_zero_of_specialises S hLevelCoords h0 hLevelOne2 he1 hMappedZero h')
    have hc' : (S.const Ω (0 - q)).Has2 fun i => algebraMap S.E Ω (basePoint33 i) :=
      S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hSubCoords
    have h1 : (mappedZ - S.const Ω (0 - q)).Has2
        fun l => aeval (Sum.elim normXi fun i => algebraMap S.E Ω (basePoint33 i)) (S.G.law j₁ l) :=
      S.G.sound Ω mappedZ _ normXi _ hLevelCoords hc' j₁ i₁ (by rw [← aeval_aeval_sum_elim_X_C]; exact hEvalNeZero)
    have h2 : mappedZ - S.const Ω (0 - q) = mappedZ + S.const Ω q := by rw [map_sub, map_zero]; abel
    rw [h2] at h1
    simpa only [hw, aeval_aeval_sum_elim_X_C] using h1
  have hPointRel := PointRelationConstruction.map_has_coords_bind S hLevelCoords (sigmaMap : Ω →ₐ[S.E] Ω) hSigmaHas hAH hPsiLevel
  obtain ⟨J₀, hJRelation, -, hJSpec⟩ := PointRelationConstruction.exists_specialisation_correspondence S hLevelCoords hLevelOne2 h0 he1 hMappedZero
  have hEvalBindNe : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [eval_bind1_of_homogeneous hwx (hAH l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu0Spec) hEvalANeZero
  obtain ⟨psiOne, psiTwo, hRelSpec⟩ := hJRelation _ _ hPointRel l₀ (hΛ l₀) hEvalBindNe
  set v : Fin (S.r + 1) → S.E := fun m => eval e (bind₁ w (a m)) with hWitness
  obtain ⟨j₂, i₂, hj₂⟩ := S.G.complete S.E psiOne psiOne v v psiTwo psiTwo
  have hDiffHas : (psiOne - psiOne).Has2 fun l => aeval (Sum.elim v v) (S.G.law j₂ l) :=
    S.G.sound S.E psiOne psiOne v v psiTwo psiTwo j₂ i₂ hj₂
  rw [sub_self] at hDiffHas
  obtain ⟨μ₀, hμ₀, hMuSpec⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h0 hDiffHas
  have hv' : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e basePoint33) (S.G.law j₁ l')) c) (A m) := by
    intro m
    have h1 : v m = aeval (fun i => eval e (w i)) (a m) := by
      rw [hWitness]
      exact (aeval_bind₁ e w (a m))
    rw [h1, ha]
    simp only
    rw [aeval_substitute_right_constants2]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact hwe i
    · simp
  set W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E :=
    fun p => Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim coords9 e)) with hW
  obtain ⟨U, hUNondeg, hMAux, hHasSum3⟩ := exists_bounded_group_law_composition S hS hgLeMTwo (by omega) c A hAStep j₀ j₁ j₂ coords9 e basePoint33 v
    (fun _ => rfl) hv' W (fun _ => rfl)
  have hinner : ∀ (R : Type) [Field R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
      (x : Fin (S.r + 1) → R), (fun m => aeval (Sum.elim (fun l' => aeval (Sum.elim x fun i => algebraMap S.E R (basePoint33 i))
        (S.G.law j₁ l')) fun i => algebraMap S.E R (c i)) (A m)) = fun m => aeval x (bind₁ w (a m)) := by
    intro R _ _ _ _ x
    funext m
    rw [aeval_bind₁, ha]
    simp only
    rw [aeval_substitute_right_constants2]
    refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
    rcases s with i | i
    · exact (aeval_aeval_sum_elim_X_C basePoint33 _ x).symm
    · rfl
  have hUEval : ∀ l, aeval (Sum.elim e W) (U l) = μ₀ * e l := by
    intro l
    have h1 := hHasSum3 S.E e l
    rw [hinner S.E e] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    have h2 := congrFun hMuSpec l
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    rw [← h2]
    exact h1
  obtain ⟨rowProfile, hRowSpec, hMuAux⟩ := hMAux o
  have hRowEval : aeval W rowProfile = μ₀ := by rw [hMuAux, hUEval o, he1, mul_one]
  set M := G^[8] m₂ with hM
  have hmTwoLeM : m₂ ≤ M := hG.le_growth_iterate 8 m₂
  have hExceptional3 : ∀ l, Exceptional2 M fun _ : Unit => e l := by
    intro l
    have h := zero_coord_exceptional_bound hG hT hS (hgLeMTwo.trans (hG.le_growth_iterate 6 m₂)) hq hqAux12 he1 h0 l
    rw [← Function.iterate_add_apply] at h
    exact h
  have hWs : ∀ p, Exceptional2 M fun _ : Unit => W p := by
    rintro (_ | (i | (i | i)))
    · obtain ⟨_, ⟨-, ⟨μ, hμ0, hMuBound14, hMuSpec13⟩, -⟩, -⟩ := hS
      refine ⟨μ, hμ0, hMuBound14.mono (hgLeMTwo.trans hmTwoLeM), ?_⟩
      have h1 := aeval_algebraMap_apply (R := ℤ) S.E (fun _ : Unit => θ) μ
      rw [hMuSpec13, map_zero] at h1
      exact h1
    · exact (hc i).mono hmTwoLeM
    · exact (hqAux12 i).mono (hG.iterate_growth_le_tower (by norm_num) le_rfl)
    · exact hExceptional3 i
  have hFiveMPowLe : 5 * m₂ ^ 4 ≤ M := by
    have h1 : m₂ ≤ G^[1] m₂ + 2 := by have := hG.le_growth_iterate 1 m₂; omega
    have h2 : 4 ≤ G^[1] m₂ + 2 := by have := hG.add_two_le_growth m₂; simp only [Function.iterate_one]; omega
    have h3 : m₂ ^ 4 ≤ G^[2] m₂ := hG.mul_le_next_iterate2 h1 h2
    have h4 : 5 ≤ G^[2] m₂ := le_trans (by norm_num) (hG.thousand_le_iterate m₂)
    exact (hG.val_prod_le_add h4 h3).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hrM : S.r + 1 ≤ M := hr.trans (hgLeMTwo.trans hmTwoLeM)
  obtain ⟨N, f, V₀, hVAux, hVSecond, hfh, hVLast⟩ := exists_homogeneous_exceptional_forms hG hT W hWs U (fun l => (hUNondeg l).mono hFiveMPowLe) hrM
    (hRowSpec.mono hFiveMPowLe) (by rw [hRowEval]; exact hμ₀) o
  have hfe : ∀ l, eval e (f l) = e l := by
    intro l
    have h := hVLast S.E e he1 l
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' : eval e (f l) = (aeval W rowProfile)⁻¹ * aeval (Sum.elim e W) (U l) := h
    rw [h', hRowEval, hUEval l, inv_mul_cancel_left₀ hμ₀]
  set Φ := S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - S.const Ω psiOne with hΦ
  have hConstCoords2 : (S.const Ω psiOne).Has2 fun m => algebraMap S.E Ω (v m) :=
    S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) psiTwo
  have hEvalU2 : ∀ l, aeval (Sum.elim normXi fun p => algebraMap S.E Ω (W p)) (U l) =
      aeval (Sum.elim (fun m => aeval normXi (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
    intro l
    have h := hHasSum3 Ω normXi l
    rw [hinner Ω normXi] at h
    exact h
  have hUo : aeval (Sum.elim normXi fun p => algebraMap S.E Ω (W p)) (U o) ≠ 0 := by
    intro h'
    have h'' : aeval normXi (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) = 0 := by
      rw [aeval_substitute_right_constants2]
      exact h'
    have h2 := PointRelationConstruction.eval_eq_zero_of_specialises S hLevelCoords h0 hLevelOne2 he1 hMappedZero h''
    have h3 : eval e (aeval (Sum.elim X fun i => C (W i)) (U o) : MvPolynomial (Fin (S.r + 1)) S.E) =
        aeval (Sum.elim e W) (U o) := by
      have := aeval_substitute_right_constants2 (K := S.E) W (U o) e
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at this
      exact this
    rw [h3, hUEval o, he1, mul_one] at h2
    exact hμ₀ h2
  have hPhiHasLaw : Φ.Has2 fun l =>
      aeval (Sum.elim (fun m => aeval normXi (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) :=
    S.G.sound Ω _ _ _ _ hPointRel hConstCoords2 j₂ o (by rw [← hEvalU2]; exact hUo)
  have hPhiHasF : Φ.Has2 fun l => aeval normXi (f l) := by
    have h1 : (fun l => aeval normXi (f l)) = (algebraMap S.E Ω μ₀)⁻¹ • fun l =>
        aeval (Sum.elim (fun m => aeval normXi (bind₁ w (a m))) fun m => algebraMap S.E Ω (v m)) (S.G.law j₂ l) := by
      funext l
      rw [hVLast Ω normXi hLevelOne2 l, hRowEval, map_inv₀, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact hEvalU2 l
    rw [h1]
    exact hPhiHasLaw.smul (inv_ne_zero ((map_ne_zero _).2 hμ₀))
  have hSigmaClosed2 := zariskiDominated_map S (H : Set (S.G.RationalPoint2 S.E)) (sigmaMap : Ω →ₐ[S.E] Ω) hSchemeCriterion
  have hSigmaSub : S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • mappedZ - Ψ) =
      n • mappedZ + n • S.const Ω q - S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ := by
    rw [map_sub, map_nsmul, hSigmaFix, smul_add]
  set X₁ := S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ - n • mappedZ - n • S.const Ω q with hX₁
  have hDomX : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) X₁ := by
    have h1 := IntegralApproximationReduction.ZariskiDominationSubtraction.zariskiDominated_sub S H
      (zariskiDominated_const S (H : Set (S.G.RationalPoint2 S.E)) (K := Ω) H.zero_mem) hSigmaClosed2
    have h2 : S.const Ω 0 - S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k) (n • mappedZ - Ψ) = X₁ := by
      rw [hSigmaSub, map_zero, hX₁]
      abel
    rwa [h2] at h1
  have hRelAux := pair_mem_of_closed hJRelation hLevelCoords h0 (hΛ o) he1
  have hJMem := const_pair_mem hJRelation q
  have hJX : (X₁, psiOne - n • q) ∈ J₀ := by
    have := J₀.sub_mem (J₀.sub_mem hRelSpec (J₀.nsmul_mem hRelAux n)) (J₀.nsmul_mem hJMem n)
    simpa [Prod.smul_mk, Prod.mk_sub_mk, hX₁] using this
  have hmem : psiOne - n • q ∈ H := mem_subgroup_of_dominated_specializes hH hDomX (hJSpec _ _ hJX)
  have hDomSub : S.zariskiDominated (H : Set (S.G.RationalPoint2 S.E)) (Φ - n • mappedZ) := by
    have h1 := IntegralApproximationReduction.ZariskiDominationSubtraction.zariskiDominated_sub S H hDomX
      (zariskiDominated_const S (H : Set (S.G.RationalPoint2 S.E)) (K := Ω) hmem)
    have h2 : X₁ - S.const Ω (psiOne - n • q) = Φ - n • mappedZ := by
      rw [hX₁, hΦ, map_sub, map_nsmul]
      abel
    rwa [h2] at h1
  have hinv' : ∀ s ∈ H, ∃ σ : Ω ≃ₐ[S.E] Ω,
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) mappedZ = mappedZ + S.const Ω s ∧
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Φ = Φ := by
    intro s hs
    obtain ⟨σs, hSigmaSpec⟩ := exists_closure_aut_of_universal_point S fibreInterpInt.1 fibreInterpInt.2.1 hgen hZNondeg Ω s
    refine ⟨σs, hSigmaSpec, ?_⟩
    have hSigmaInv2 : S.G.map S.homogeneous ((sigmaMap.symm : Ω →ₐ[S.E] Ω).restrictScalars S.k) mappedZ = mappedZ - S.const Ω q := by
      have h := PointRelationConstruction.map_symm_map_point S sigmaMap mappedZ
      rw [hSigmaFix, map_add, PointRelationConstruction.map_aut_const] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((sigmaMap.trans (σs.trans sigmaMap.symm) : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k) mappedZ = mappedZ + S.const Ω s := by
      rw [PointRelationConstruction.map_aut_trans, hSigmaFix, PointRelationConstruction.map_aut_trans, map_add, hSigmaSpec, PointRelationConstruction.map_aut_const, map_add,
        map_add, hSigmaInv2, PointRelationConstruction.map_aut_const, PointRelationConstruction.map_aut_const]
      abel
    have h := hinv _ s hs hconj
    simp only [PointRelationConstruction.map_aut_trans] at h
    have h' := congrArg (S.G.map S.homogeneous ((sigmaMap : Ω →ₐ[S.E] Ω).restrictScalars S.k)) h
    rw [PointRelationConstruction.map_map_symm] at h'
    rw [hΦ, map_sub, h', PointRelationConstruction.map_aut_const]
  have hBoundedImage : BoundedExceptionalSet M (Finset.univ.image e) := by
    refine ⟨(Finset.card_image_le.trans (by simp)).trans hrM, fun t ht => ?_⟩
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact hExceptional3 l
  have hVBound := hVAux.union2 hBoundedImage
  have hbound : G^[3] M + M ≤ G^[3 * n + 30] g := by
    have h1 : G^[3] M + M ≤ G^[4] M := hG.val_add_le le_rfl (hG.le_growth_iterate 3 M)
    have h2 : G^[4] M = G^[4 + (8 + (6 + (3 * n + 10)))] g := by
      simp only [hM, hm₂, hm₁, Function.iterate_add_apply]
    rw [h2] at h1
    exact h1.trans (hG.iterate_growth_le_tower (by omega) le_rfl)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, mappedZ, Φ, normXi, n, N, f,
    V₀ ∪ Finset.univ.image e, hLevelCoords, hLevelOne2, hSubstUniv, hKillingNonneg, hUpperBound, hVBound.mono hbound, fun l =>
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)),
        fun α => Finset.mem_union_left _ (hVSecond l α)⟩, hfh, hfe, hPhiHasF, hDomSub, hinv'⟩

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
