/- Reading edition
Constructs a coordinate-preserving equivalence of point sets and combines infinitesimal
form and polynomial subtraction hypotheses to transport the projective group law.
-/

module
public import P.Consequences.P.ProjectiveModelGroupAssembly
public import P.Consequences.T.TorusExtensionsAndGroupLawStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace DeriveImportedGroupLaw
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)
  {L : Type} [Field L] [Algebra k L] {ω : importedLogForms ρ}

theorem exists_point_of_bounded (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) (P : T.CoordinateFamily L) :
    ∃ (P' : ω.RationalPoint2 L) (x : Fin (r + 1) → L), P'.Has2 x ∧ T.Has2 P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.pointLift hx
  obtain ⟨P', hP'⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ h1.2 ⟨j, (hΛ j).mpr (T.chartOf2 hx), by simp [h1.1]⟩
  exact ⟨P', x, hP', CotangentRealizationReduction.has_of_chart_coordinates T hx⟩

def toRationalPoint2 (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) (P : T.CoordinateFamily L) : ω.RationalPoint2 L :=
  (exists_point_of_bounded T hρ hΛ P).choose

theorem to_points_has_iff (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) (P : T.CoordinateFamily L)
    (x : Fin (r + 1) → L) : (toRationalPoint2 T hρ hΛ P).Has2 x ↔ T.Has2 P x := by
  obtain ⟨x₀, h1, h2⟩ := (exists_point_of_bounded T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h1 h
    exact CotangentRealizationReduction.has_const_smul T h2 hu
  · obtain ⟨u, hu, rfl⟩ := CotangentRealizationReduction.exists_smul_of_has_coordinates T h2 h
    exact h1.smul hu

theorem to_points_bijective (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) :
    Function.Bijective (toRationalPoint2 (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (exists_point_of_bounded T hρ hΛ P).choose_spec
    have h3 : (toRationalPoint2 T hρ hΛ Q).Has2 x := hPQ ▸ h1
    exact CotangentRealizationReduction.eq_of_common_coordinates T h2 ((to_points_has_iff T hρ hΛ Q x).mp h3)
  · have hrep := importedLogForms.RationalPoint2.has_rep P'
    obtain ⟨j, hj, hj'⟩ := P'.2.2
    have hRepSmul := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution ((hΛ j).mp hj) (by simp [hj']) (hRepSmul.satisfies_equations hρ)
    exact ⟨P, importedLogForms.RationalPoint2.Has2.ext ((to_points_has_iff T hρ hΛ P _).mpr (CotangentRealizationReduction.has_of_chart_coordinates T hP)) hRepSmul⟩

def pointsEquiv (hρ : Homogeneous2 ρ) (hΛ : ∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) : T.CoordinateFamily L ≃ ω.RationalPoint2 L :=
  Equiv.ofBijective _ (to_points_bijective T hρ hΛ)

end DeriveImportedGroupLaw

theorem derive_imported_group_law : DeriveImportedGroupLaw := by
  intro hF hC hL k _ r ι ρ hρ T o e h0 ω h hΛ hAux
  set c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k := fun a => ω.c (a.cast h.symm)
  have hc : ∀ (L : Type) [Field L] [Algebra k L] a b (x : Fin (r + 1) → L) (D : L → L),
      ω.value2 a b x D = ∑ l, aeval x (c (a.cast h) b l) * D (x l) := fun _ _ _ _ _ _ _ => by
    simp [c, importedLogForms.value2]
  have hLambdaCopy := hΛ
  have ht := (hF k r ι ρ T o e h0).1
  obtain ⟨n, law, hLaw⟩ := hL k r ι ρ T
  let E : ∀ (L : Type) [Field L] [Algebra k L], T.CoordinateFamily L ≃ ω.RationalPoint2 L := fun L _ _ =>
    DeriveImportedGroupLaw.pointsEquiv T hρ hLambdaCopy
  have hE : ∀ (L : Type) [Field L] [Algebra k L] (P : T.CoordinateFamily L) x, (E L P).Has2 x ↔ T.Has2 P x := fun L _ _ P x =>
    DeriveImportedGroupLaw.to_points_has_iff T hρ hLambdaCopy P x
  have hHasTransfer : ∀ (L : Type) [Field L] [Algebra k L] (P : ω.RationalPoint2 L) x, P.Has2 x → T.Has2 ((E L).symm P) x :=
    fun L _ _ P x h => (hE L _ x).mp (by rwa [Equiv.apply_symm_apply])
  have hat : ∀ (L : Type) [Field L] [Algebra k L] (P : T.CoordinateFamily L) (b : Fin (r + 1)) x, T.Has2 P x → ω.InChart2 b x →
      T.FieldInequalityAt P b x := fun L _ _ P b x h hb => by
    simpa [hb.2.1] using PolynomialSubtractionLawExistence.chart_rep_of_normalize T h ((hLambdaCopy b).mp hb.1) (by simp [hb.2.1])
  let grp : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.RationalPoint2 L) := fun L _ _ => (E L).symm.addCommGroup
  have hsub : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.RationalPoint2 L),
      (grp L).sub P Q = E L ((E L).symm P - (E L).symm Q) := fun _ _ _ _ _ => rfl
  let G : ω.importedGroupLaw :=
    { group := grp, n := n, law := law
      complete := fun L _ _ P Q x y hP hQ => (hLaw L _ _ x y (hHasTransfer L P x hP) (hHasTransfer L Q y hQ)).1
      sound := fun L _ _ P Q x y hP hQ j l h => by
        rw [hsub]
        exact (hE L _ _).mpr ((hLaw L _ _ x y (hHasTransfer L P x hP) (hHasTransfer L Q y hQ)).2 j l h)
      invariant := fun L _ _ P Q x y z o₁ o₂ hO hP hQ hz h₁ h₂ h₃ a D => by
        rw [hsub] at hz
        simp only [hc]
        exact CotangentRealizationReduction.differential_value_sub T h0 ht hAux (hat L _ o₁ x (hHasTransfer L P x hP) h₁) (hat L _ o₂ y (hHasTransfer L Q y hQ) h₂)
          (hat L _ hO z ((hE L _ z).mp hz) h₃) _ D }
  refine ⟨G, fun L _ _ b x hx D hD l => ?_, fun L _ _ b x hx a D D' => ?_, fun L _ _ => ?_⟩
  · obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution ((hLambdaCopy b).mp hx.1) hx.2.1 hx.2.2
    refine CotangentRealizationReduction.deriv_eq_zero_of_values_eq_zero T h0 hAux hP D (fun a => ?_) l
    simpa [hc] using hD (a.cast h.symm)
  · simp only [hc]
    exact hC k r ι ρ T o e c h0 ht hAux L b x ((hLambdaCopy b).mp hx.1) hx.2.1 hx.2.2 _ D D'
  · refine ⟨{ E L with map_add' := fun P Q => ?_ }, fun P x => hE L P x⟩
    show E L (P + Q) = E L ((E L).symm (E L P) + (E L).symm (E L Q))
    simp

end ArithmeticResults.LogCotangent2
