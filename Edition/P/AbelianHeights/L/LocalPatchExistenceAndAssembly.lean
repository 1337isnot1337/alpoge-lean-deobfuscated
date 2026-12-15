/- Reading edition
Defines local patches over principal opens with standard and compatible form data, proves
restriction, splitting and analytic independence properties, and assembles many auxiliary
propositions into the main statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements
public import P.AbelianHeights.P.PatchMorphismAndScalingStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open MvPolynomial ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
  {k : Type} [Field k] (ρ : F.GradedReduction2 k)

structure LocalPatch (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] where
  [algebra : Algebra (adjoinInverse K h) T]
  algebraMap_eq : ∀ r, algebraMap (adjoinInverse K h) T (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r)
  patch : PolynomialFrameModel F (adjoinInverse K h)
  dualNumberDatum : PatchDatum F (adjoinInverse K h) T
  dualFormData : PatchFormData dualNumberDatum
  good : isGoodPatch F (adjoinInverse K h) T
  standard : patch.IsNormalized dualNumberDatum
  hPatchCondition : patch.formsCompatible dualFormData
  dual_form_orthonormal : dualFormData.FormRankAtMost F.rank

variable {ρ}

abbrev LocalPatch.transportModel {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : LocalPatch ρ h T) : ImportedModel (F.toProductCompatibility2 ρ) T :=
  letI := P.algebra
  { Red2 := adjoinInverse K h
    Lift := ratioAlgebra (adjoinInverse K h) F.coord
    Total := T ⊗[adjoinInverse K h] ratioAlgebra (adjoinInverse K h) F.coord
    integersAlgebraOnCompositum := inferInstanceAs (Algebra R (adjoinInverse K h))
    dualNumberDatum := P.dualNumberDatum
    coord := IsScalarTower.toAlgHom k ρ.Red T
    hBaseCoord := fun r => (congrArg (fun f : adjoinInverse K h →+* T => f (algebraMap R _ r))
      P.standard.1).trans (P.algebraMap_eq r)
    smooth := P.patch.smoothOverInt
    smoothOverBase := P.patch.smoothOverBase
    polynomialJacobianCoords := P.patch.polynomialJacobianCoords
    dualFormData := P.dualFormData
    dual_form_orthonormal := P.dual_form_orthonormal }

def localPatchesExist : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ScaledDerivationSetup R K g)
    (k : Type) [Field k] (ρ : F.GradedReduction2 k) (i : F.Open) (E : Fin g → F.Target5) (h : R)
    (T : Type) [CommRing T] [Algebra ρ.Red T] (j : T →ₐ[ρ.Red] FractionRing ρ.Red),
    Function.Injective j → F.den i * F.minor E ∣ h → IsUnit (algebraMap ρ.Red T (ρ.red h)) →
      Nonempty (LocalPatch ρ h T)

theorem localPatchesExist_of_inputs (h₁ : principalOpenLocalizes) (h₂ : patchDatumOnPrincipalOpen) (h₃ : nonzeroDivisorOnReduction)
    (h₄ : goodBaseChangeCriterion) (h₅ : scaleHypothesesDatumExists) (h₆ : compatibleFormsExist) (h₇ : orthonormalColumnsExist) :
    localPatchesExist := by
  intro R K _ _ _ g F k _ ρ i E h T _ _ j hj hd hu
  have h0 : h ≠ 0 := by
    rintro rfl
    simpa using hu.map j
  have := (h₁ R K F.injective h h0).1
  let φ : adjoinInverse K h →+* T := IsLocalization.Away.lift (g := (algebraMap ρ.Red T).comp ρ.red) h hu
  have hφ : ∀ r, φ (algebraMap R _ r) = algebraMap ρ.Red T (ρ.red r) :=
    fun r => IsLocalization.Away.lift_eq h hu r
  let := φ.toAlgebra
  let := ((j : T →+* FractionRing ρ.Red).comp φ).toAlgebra
  obtain ⟨π, -⟩ := h₂ R K g F i E h h0 hd
  obtain ⟨e, he⟩ := π.exists_point (FractionRing ρ.Red) (algebraMap _ _)
  have hr := h₃ R K g F k ρ i h (FractionRing ρ.Red) h0 ((dvd_mul_right _ _).trans hd) fun r =>
    (congrArg j (hφ r)).trans (j.commutes _)
  have hg : isGoodPatch F (adjoinInverse K h) T := h₄ _ K _ T (FractionRing ρ.Red) F.coord F.genericCoord_ne_zero
    F.origin F.order ⟨j, fun _ => rfl⟩ e hj he π.blockOfSubmodules
    (fun c => have := π.smooth c; inferInstance) hr (π.evalZero4 T)
  obtain ⟨𝒟, hD⟩ := h₅ R K g F _ T π hg
  obtain ⟨μ, hμ⟩ := h₆ R K g F _ T π 𝒟 hg hD
  exact ⟨⟨hφ, π, 𝒟, μ, hg, hD, hμ, h₇ R K g F _ T π 𝒟 μ hg hD hμ⟩⟩

theorem exists_restriction_of_dvd (h₁ : principalOpenLocalizes) (h₂ : patchMorphismExists)
    (h₃ : formsCompatibleUnderMorphism) (h₄ : morphismMatrixDetOne) (hg : 0 < g) {h h' : R} {T T' : Type}
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : LocalPatch ρ h T)
    (P' : LocalPatch ρ h' T') (j : T →ₐ[ρ.Red] T') (hj : Function.Injective j) (h0 : h' ≠ 0)
    (hd : h ∣ h') : ∃ φ : P.transportModel.Restriction2 P'.transportModel, ∀ w, φ.onBase2 w = j w := by
  let := P.algebra
  let := P'.algebra
  have := (h₁ R K F.injective h (ne_zero_of_dvd_ne_zero h0 hd)).1
  let β := Subalgebra.inclusion ((h₁ R K F.injective h' h0).2 h hd)
  have hβ : (j : T →+* T').comp (algebraMap (adjoinInverse K h) T) =
      (algebraMap (adjoinInverse K h') T').comp (β : adjoinInverse K h →+* adjoinInverse K h') :=
    IsLocalization.ringHom_ext (Submonoid.powers h) (RingHom.ext fun r => by
      simp [P.algebraMap_eq, P'.algebraMap_eq])
  obtain ⟨φ, e₁, e₂, hφ⟩ := h₂ R K g F _ T P.patch _ T' P'.patch P.dualNumberDatum P'.dualNumberDatum β j
    (fun _ => rfl) (RingHom.congr_fun hβ) P.standard P'.standard
  have e₃ : ∀ r, φ.onBase (algebraMap R _ r) = algebraMap R _ r := fun r => by
    rw [e₁]
    exact β.commutes r
  have e₄ : ∀ w, φ.onBase2 w = j w := RingHom.congr_fun e₂
  exact ⟨⟨φ, e₃, fun a => (e₄ _).trans (j.commutes a), fun a b hab =>
    hj ((e₄ a).symm.trans (hab.trans (e₄ b))),
    h₃ R K g F _ T P.patch _ T' P'.patch P.dualNumberDatum P'.dualNumberDatum P.dualFormData P'.dualFormData φ P.good
      P.standard P'.standard P.hPatchCondition P'.hPatchCondition e₃ hφ,
    h₄ R K g F _ T P.patch _ T' P'.patch P.dualNumberDatum P'.dualNumberDatum φ hg e₃ hφ⟩, e₄⟩

theorem localPatch_grading_compatible [CharZero K] (h₁ : principalOpenLocalizes) (h₂ : gradedScalingAutomorphism)
    (h₃ : scalingMorphismExists) (h₄ : scalingMorphismWeights) (hg : 0 < g) {h : R}
    (P : LocalPatch ρ h (FractionRing ρ.Red)) (h0 : h ≠ 0) (Γ : P.transportModel.dualNumberDatum.Grading3)
    (hΓ : letI := P.algebra; gradingMatchesScale (𝒟 := P.dualNumberDatum) Γ) (t : kˣ) :
    Nonempty (P.transportModel.GradedTorusAction Γ t) := by
  let := P.algebra
  have := (h₁ R K F.injective h h0).1
  obtain ⟨s, σ, hs, hσ⟩ := h₂ k ρ.Red (FractionRing ρ.Red) ρ.grade t
  let u := Units.map (algebraMap k (FractionRing ρ.Red)).toMonoidHom t
  have hu : ∀ d : ℤ, ((u ^ d : (FractionRing ρ.Red)ˣ) : FractionRing ρ.Red) =
      algebraMap k _ ((t : k) ^ d) := fun d => by simp [u]
  have hr : ∀ (d : ℕ) (r : R), F.scale (algebraMap R K r) = 2 ^ d * algebraMap R K r →
      σ (algebraMap (adjoinInverse K h) _ (algebraMap R _ r)) =
        (u : FractionRing ρ.Red) ^ d * algebraMap (adjoinInverse K h) _ (algebraMap R _ r) := by
    intro d r hd
    rw [P.algebraMap_eq, hσ, hs d _ (ρ.good_of_mem d r hd), Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, map_pow]
    rfl
  obtain ⟨φ, e, hφ⟩ := h₃ R K g F _ _ P.patch P.dualNumberDatum h Γ u σ P.standard hΓ hr
  obtain ⟨c₁, c₂⟩ := h₄ R K g F _ _ P.patch P.dualNumberDatum P.dualFormData u φ hg P.good P.standard
    P.hPatchCondition (e ▸ hr) hφ
  rw [hu] at c₁ c₂
  refine ⟨⟨φ, s, hs, fun a => (RingHom.congr_fun e _).trans (hσ a), fun d v hWitness => ?_, ?_, c₂⟩⟩
  · change φ.onFun (P.dualNumberDatum.red v) = algebraMap k (FractionRing ρ.Red) _ • P.dualNumberDatum.red v
    rw [P.standard.2.1, hφ.1 d 1 v ((hΓ.2 d v).1 hWitness), map_one, hu, smul_tmul', smul_eq_mul]
  · have : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.toProductCompatibility2 ρ).offset6) = 1 := by
      simp [ScaledDerivationSetup.toProductCompatibility2]
    rw [this]
    exact c₁

variable (ρ) in
abbrev ReducedMinorIndex : Type := {p : F.Open × (Fin g → F.Target5) // ρ.red (F.minor p.2) ≠ 0}

def ReducedMinorIndex.patchDenominator (a : ReducedMinorIndex ρ) : R := F.den a.1.1 * F.minor a.1.2

theorem ReducedMinorIndex.red_patchDenominator_ne_zero (a : ReducedMinorIndex ρ) : ρ.red a.patchDenominator ≠ 0 := by
  rw [ReducedMinorIndex.patchDenominator, map_mul]
  exact mul_ne_zero (ρ.den_ne_zero3 _) a.2

theorem exists_minor_ne_zero_of_den_ne_zero (h : denominatorPowerInMinorIdeal) {A : Type} [CommRing A] [IsDomain A] (x : R →+* A)
    (i : F.Open) (hx : x (F.den i) ≠ 0) : ∃ E, x (F.minor E) ≠ 0 := by
  obtain ⟨m, hm⟩ := h R K g F i
  by_contra! hE
  have : Ideal.span (Set.range F.minor) ≤ RingHom.ker x :=
    Ideal.span_le.2 (by rintro _ ⟨E, rfl⟩; exact hE E)
  exact pow_ne_zero m hx (by simpa using this hm)

theorem exists_lift_of_away_unit {S A : Type} (T : Type) [CommRing S] [CommRing A] [CommRing T]
    [Algebra S T] (x : S →+* A) (s : S) [IsLocalization.Away s T] (hs : IsUnit (x s)) :
    ∃ y : T →+* A, ∀ w, y (algebraMap S T w) = x w :=
  ⟨IsLocalization.Away.lift s hs, IsLocalization.Away.lift_eq s hs⟩

theorem LocalPatch.split (h₁ : compatibleFormsSplit) {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    [Algebra k T] [IsScalarTower k ρ.Red T] (P : LocalPatch ρ h T) : P.transportModel.dualFormData.HasDualBasis :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.dualNumberDatum P.dualFormData P.good P.standard P.hPatchCondition

theorem LocalPatch.exists_independent_weierstrass_coords (h₁ : weierstrassIndependence) {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] (P : LocalPatch ρ h T) {A : Type}
    [Field A] (y : T →+* A) :
    (∃ e : P.transportModel.dualNumberDatum.chart2 P.transportModel.dualNumberDatum.origin →+* A, ∀ w, e (algebraMap _ _ w) = y w) ∧
      ∃ β : Fin (F.toProductCompatibility2 ρ).rank → (F.toProductCompatibility2 ρ).Func, LinearIndependent A fun b =>
        P.transportModel.dualFormData.evalForm2 y (P.transportModel.dualNumberDatum.derivVector (P.transportModel.dualFormData.func (β b))) :=
  letI := P.algebra
  h₁ R K g F _ _ P.patch P.dualNumberDatum P.dualFormData P.good P.standard P.hPatchCondition A y
    (by simpa using (map_ne_zero (y.comp (algebraMap k T))).2 ρ.numSpec)

theorem LocalPatch.exists_filtration_with_frame_and_lifts [CharZero K] [Fintype (ReducedMinorIndex ρ)] (h₁ : principalOpenLocalizes)
    (h₂ : gradedScalingAutomorphism) (h₃ : scalingMorphismExists) (h₄ : scalingMorphismWeights) (h₅ : gradingExists)
    (h₆ : MinorAndFieldScaling) (hg : 0 < g)
    (G : LocalPatch ρ (∏ a : ReducedMinorIndex ρ, a.patchDenominator) (FractionRing ρ.Red))
    (h0 : ∏ a : ReducedMinorIndex ρ, a.patchDenominator ≠ 0) : ∃ Γ : G.transportModel.dualNumberDatum.Grading3,
      (∀ f i, algebraMap R (adjoinInverse K _) (F.frame f i) ∈ Γ.baseDegree 1) ∧
        ∀ t, Nonempty (G.transportModel.GradedTorusAction Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : ReducedMinorIndex ρ, a.patchDenominator)) =
      2 ^ e * algebraMap R K (∏ a : ReducedMinorIndex ρ, a.patchDenominator) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.scaleDen a.1.1
      refine ⟨d + (F.rank2 + g * F.dimension3), ?_⟩
      rw [ReducedMinorIndex.patchDenominator, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.dualNumberDatum _ e he G.standard
  exact ⟨Γ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.scaleFrame f i),
    localPatch_grading_compatible h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

set_option maxHeartbeats 800000 in
theorem main_of_inputs (h₁ : principalOpenLocalizes) (h₂ : localPatchesExist) (h₃ : patchMorphismExists)
    (h₄ : formsCompatibleUnderMorphism) (h₅ : morphismMatrixDetOne) (h₆ : gradedScalingAutomorphism)
    (h₇ : scalingMorphismExists) (h₈ : scalingMorphismWeights) (h₉ : denominatorPowerInMinorIdeal) (h₁₀ : reductionIntegralityCriterion)
    (h₁₁ : compatibleFormsSplit) (h₁₂ : weierstrassIndependence) (h₁₃ : gradingExists) (hGradingInput : MinorAndFieldScaling) :
    atlasExistenceStatement := by
  intro R K _ _ _ _ _ g hg F k _ ρ ⟨i₀⟩
  classical
  obtain ⟨E₀, hE0⟩ := exists_minor_ne_zero_of_den_ne_zero h₉ ρ.red i₀ (ρ.den_ne_zero3 i₀)
  let H : R := ∏ a : ReducedMinorIndex ρ, a.patchDenominator
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.red_patchDenominator_ne_zero
  have hHNe : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : ReducedMinorIndex ρ, a.patchDenominator ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), hE0⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : ReducedMinorIndex ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.patchDenominator) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.patchDenominator), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : ReducedMinorIndex ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.patchDenominator) (hunit _ a.red_patchDenominator_ne_zero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.red_patchDenominator_ne_zero)).eq_iff]
  have hP := fun a : ReducedMinorIndex ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.patchDenominator _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.patchDenominator))
  have P := fun a => (hP a).some
  choose res hres using fun a => exists_restriction_of_dvd h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) hHNe
    (hdvd a)
  obtain ⟨Γ, hΓ, hs⟩ := G.exists_filtration_with_frame_and_lifts h₁ h₆ h₇ h₈ h₁₃ hGradingInput hg hHNe
  refine ⟨{
    Gen := FractionRing ρ.Red
    Index := ReducedMinorIndex ρ
    Loc := Loc
    gen := G.transportModel
    loc := fun a => (P a).transportModel
    res := res
    inj_map := IsFractionRing.injective ρ.Red _
    exists_lp_coordinate_of_cells := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => ?_
    hJacobianUnit := fun f => hunit _ (ρ.jacobian_ne_zero f)
    split := fun a => (P a).split h₁₁
    dualNumberGrading := Γ
    grading := hΓ
    pick4 := fun t => (hs t).some }, ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, hWitness⟩ := IsLocalization.Away.surj (ρ.red (ReducedMinorIndex.patchDenominator ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) hWitness
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : ReducedMinorIndex ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.patchDenominator)) := hx
    obtain ⟨y, hy⟩ := exists_lift_of_away_unit (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.patchDenominator) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := exists_minor_ne_zero_of_den_ne_zero h₉ (x.comp ρ.red) i hx
    let a : ReducedMinorIndex ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.patchDenominator)) := IsUnit.mk0 _ (by
      rw [ReducedMinorIndex.patchDenominator, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := exists_lift_of_away_unit (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).exists_independent_weierstrass_coords h₁₂ y⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
