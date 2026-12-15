/- Reading edition
Proves the degeneration step producing plane curves of bounded genus over large constant
fields, using a universal coefficient polynomial system, specialization of Chebyshev
singular points, and algebraicity of finitely many singular coordinates.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace PlaneCurveDegeneration

open MvPolynomial

def planeCurvePoly {R : Type*} [CommRing R] (a b : ℕ) (c : ℕ × ℕ → R) : MvPolynomial (Fin 2) R :=
  X 1 ^ a + ∑ p ∈ le_ack_five_factorial_add a b, C (c p) * X 0 ^ p.1 * X 1 ^ p.2

theorem importedPlanePoly_eq {Ω : Type} [Field Ω] (a b : ℕ) (c : ℕ × ℕ → Ω) :
    planeCurvePolynomial a b c = planeCurvePoly a b c := rfl

theorem map_planeCurvePoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a b : ℕ)
    (c : ℕ × ℕ → R) : map φ (planeCurvePoly a b c) = planeCurvePoly a b (fun p => φ (c p)) := by
  simp [planeCurvePoly, map_sum]

theorem planeCurvePoly_congr {R : Type*} [CommRing R] (a b : ℕ) {c c' : ℕ × ℕ → R}
    (h : ∀ p ∈ le_ack_five_factorial_add a b, c p = c' p) : planeCurvePoly a b c = planeCurvePoly a b c' := by
  unfold planeCurvePoly
  rw [Finset.sum_congr rfl fun p hp => by rw [h p hp]]

theorem map_eval_eq_eval_map2 {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (q : σ → R)
    (P : MvPolynomial σ R) : φ (eval q P) = eval (fun i => φ (q i)) (map φ P) := by
  rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

def polyOrPartial {R : Type*} [CommRing R] (P : MvPolynomial (Fin 2) R) :
    Option (Fin 2) → MvPolynomial (Fin 2) R
  | none => P
  | some i => pderiv i P

theorem map_polyOrPartial {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Fin 2) R) (o : Option (Fin 2)) :
    map φ (polyOrPartial P o) = polyOrPartial (map φ P) o := by
  cases o <;> simp [polyOrPartial, pderiv_map]

theorem isSingular_iff_polyOrPartial {Ω : Type} [Field Ω] (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) :
    IsSingularPoint3 f p ↔ ∀ o, eval p (polyOrPartial f o) = 0 := by
  simp [IsSingularPoint3, Option.forall, polyOrPartial]


theorem singular_points_finite (hPG : GenusSingularPointBound) {k F : Type} [Field k] [Field F] [Algebra k F]
    [IsCurveFunctionField k F] {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : Place5 k F} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) (h : OnePlacePlaneModel F a b c x y P) :
    {p : Fin 2 → k | IsSingularPoint3 (planeCurvePolynomial a b c) p}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((a - 1) * (b - 1) + 1)
  have := hPG k F a b c x y P ha hb hab h t fun p hp => ht hp
  omega

theorem singular_coord_algebraic (hSub : IntermediateFieldFGAndFixed) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra ℂ Ω]
    (E : IntermediateField ℂ Ω) (f : MvPolynomial (Fin 2) Ω)
    (hf : ∀ σ : Ω →+* Ω, (∀ e ∈ E, σ e = e) → map σ f = f)
    (hfin : {p | IsSingularPoint3 f p}.Finite) {p : Fin 2 → Ω} (hp : IsSingularPoint3 f p) (i : Fin 2) :
    IsAlgebraic E (p i) := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℂ E).injective
  set A := algebraicClosure E Ω
  have hfix : ∀ σ : Ω ≃ₐ[A] Ω, ∀ e ∈ E, σ e = e := fun σ e he =>
    σ.commutes ⟨e, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨e, he⟩ : E))⟩
  set S := hfin.toFinset
  have hmaps : ∀ σ : Ω ≃ₐ[A] Ω, ∀ s ∈ S, (fun j => σ (s j)) ∈ S := by
    intro σ s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    refine (isSingular_iff_polyOrPartial _ _).2 fun o => ?_
    have h1 := map_eval_eq_eval_map2 (σ : Ω →+* Ω) s (polyOrPartial f o)
    rw [(isSingular_iff_polyOrPartial _ _).1 hs o, map_zero, map_polyOrPartial, hf _ (hfix σ)] at h1
    simpa using h1.symm
  set Q : Polynomial Ω := ∏ s ∈ S, (Polynomial.X - Polynomial.C (s i))
  have hQInvariant : ∀ σ : Ω ≃ₐ[A] Ω, Q.map (σ : Ω →+* Ω) = Q := by
    intro σ
    have hinj : Function.Injective fun s : Fin 2 → Ω => fun j => σ (s j) := fun s t h =>
      funext fun j => σ.injective (congrFun h j)
    have himage : S.image (fun s : Fin 2 → Ω => fun j => σ (s j)) = S :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hmaps σ))
        (Finset.card_image_of_injective _ hinj).ge
    simp only [Q, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himage]
    rw [Finset.prod_image fun s _ t _ h => hinj h]
    rfl
  have hcoeff : ∀ n, Q.coeff n ∈ A := fun n =>
    (hSub E Ω A A).2 inferInstance _ fun σ => by
      have := congrArg (fun P => Polynomial.coeff P n) (hQInvariant σ)
      simpa [Polynomial.coeff_map] using this
  obtain ⟨Q', hQ'⟩ : Q ∈ Polynomial.lifts (algebraMap A Ω) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoeff n⟩, rfl⟩
  rw [Polynomial.coe_mapRingHom] at hQ'
  have hQNe : Q ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C (s i)).ne_zero
  have hpS : p ∈ S := (Set.Finite.mem_toFinset _).2 hp
  have hA : IsAlgebraic A (p i) := by
    refine ⟨Q', fun h => hQNe (by rw [← hQ', h, Polynomial.map_zero]), ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_prod]
    exact Finset.prod_eq_zero hpS (by simp)
  exact hA.restrictScalars (R := E)

theorem algebraic_of_generators_algebraic {Ω : Type} [Field Ω] [Algebra ℂ Ω] (E : IntermediateField ℂ Ω)
    (T : Set Ω) (hT : ∀ t ∈ T, IsAlgebraic E t)
    (hL : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ T) Ω) : Algebra.IsAlgebraic E Ω := by
  set A := algebraicClosure E Ω
  set L := IntermediateField.adjoin ℂ T
  have hLMem : ∀ l ∈ L, l ∈ A := by
    have : L ≤ A.restrictScalars ℂ :=
      IntermediateField.adjoin_le_iff.2 fun t ht => mem_algebraicClosure_iff.2 (hT t ht)
    exact fun l hl => this hl
  let ι : L →+* A :=
    { toFun := fun l => ⟨l, hLMem l.1 l.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  refine ⟨fun ω => ?_⟩
  obtain ⟨q, hqNe, hqRoot⟩ := hL.isAlgebraic ω
  have hA : IsAlgebraic A ω := by
    refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).2 hqNe, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hqRoot
  exact hA.restrictScalars (R := E)

abbrev CurveParameterIndex (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) : Type := ↥(le_ack_five_factorial_add a b) ⊕ (↥Z × Fin 2)

abbrev SingularityEquationIndex (Z : Finset (Fin 2 → ℂ)) : Type := ↥Z × Option (Fin 2)

def universalCoefficient (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (p : ℕ × ℕ) : MvPolynomial (CurveParameterIndex a b Z) ℂ :=
  if h : p ∈ le_ack_five_factorial_add a b then X (Sum.inl ⟨p, h⟩) else 0

def singularityEquation (a b : ℕ) (Z : Finset (Fin 2 → ℂ)) (l : SingularityEquationIndex Z) : MvPolynomial (CurveParameterIndex a b Z) ℂ :=
  eval (fun i => X (Sum.inr (l.1, i))) (polyOrPartial (planeCurvePoly a b (universalCoefficient a b Z)) l.2)

def curveParameterValues (a b : ℕ) (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)) : CurveParameterIndex a b Z → ℂ :=
  Sum.elim (fun p => c p.1) (fun pair => pair.1.1 pair.2)

theorem ringHom_apply_equation {a b : ℕ} {Z : Finset (Fin 2 → ℂ)} {S : Type*} [CommRing S]
    (φ : MvPolynomial (CurveParameterIndex a b Z) ℂ →+* S) (l : SingularityEquationIndex Z) :
    φ (singularityEquation a b Z l) = eval (fun i => φ (X (Sum.inr (l.1, i))))
      (polyOrPartial (planeCurvePoly a b fun p => φ (universalCoefficient a b Z p)) l.2) := by
  rw [singularityEquation, map_eval_eq_eval_map2, map_polyOrPartial, map_planeCurvePoly]

theorem endpoint_mem_exponents {a b : ℕ} (ha : 2 ≤ a) : (b, 0) ∈ le_ack_five_factorial_add a b := by
  simp [le_ack_five_factorial_add]
  omega

end PlaneCurveDegeneration

open PlaneCurveDegeneration MvPolynomial in
theorem genus_degeneration_step_holds : GenusDegenerationStep := by
  classical
  intro hPBound hCurveInput2 hDetermined hPG hSub g a b ha hb hab hg
  obtain ⟨hcard, c₀, Z, hc₀, hFibreInterp, hZSpec9⟩ := hPBound a b ha hb hab
  obtain ⟨Z', hZSubset, hZCard⟩ :=
    Finset.exists_subset_card_eq (s := Z) (n := (a - 1) * (b - 1) / 2 - g) (by omega)
  have hp₀ : ∀ l, eval (curveParameterValues a b c₀ Z') (singularityEquation a b Z' l) = 0 := by
    rintro ⟨z, o⟩
    have h1 := (isSingular_iff_polyOrPartial _ _).1 (hZSpec9 z (hZSubset z.2)) o
    rw [ringHom_apply_equation, planeCurvePoly_congr a b (c' := c₀) fun p hp => by
      simp [universalCoefficient, hp, curveParameterValues]]
    simp only [eval_X, curveParameterValues, Sum.elim_inr]
    exact h1
  obtain ⟨Ω, _, _, _, x, s, hx, hgen, halg, hTrans, hDeg⟩ :=
    hCurveInput2 (CurveParameterIndex a b Z') (SingularityEquationIndex Z') (singularityEquation a b Z') (curveParameterValues a b c₀ Z') hp₀
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℂ Ω).injective
  set c : ℕ × ℕ → Ω := fun p => if h : p ∈ le_ack_five_factorial_add a b then x (Sum.inl ⟨p, h⟩) else 0
  have hc : ∀ p, aeval x (universalCoefficient a b Z' p) = c p := by
    intro p
    by_cases h : p ∈ le_ack_five_factorial_add a b <;> simp [universalCoefficient, c, h]
  set q : ↥Z' → Fin 2 → Ω := fun z i => x (Sum.inr (z, i))
  have hQProp : ∀ z, IsSingularPoint3 (planeCurvePolynomial a b c) (q z) := by
    intro z
    refine (isSingular_iff_polyOrPartial _ _).2 fun o => ?_
    have h1 := ringHom_apply_equation (aeval x).toRingHom (z, o)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, hc, hx] at h1
    exact h1.symm
  have hq : Function.Injective q := by
    intro z z' h
    refine Subtype.ext (funext fun i => ?_)
    have h1 := hgen (X (Sum.inr (z, i)) - X (Sum.inr (z', i))) (by
      simpa [sub_eq_zero, q] using congrFun h i)
    simpa [curveParameterValues, sub_eq_zero] using h1
  have hcNe : c (b, 0) ≠ 0 := by
    intro h0
    have h1 := hgen (X (Sum.inl ⟨(b, 0), endpoint_mem_exponents ha⟩)) (by simpa [c, endpoint_mem_exponents ha] using h0)
    exact hc₀ (by simpa [curveParameterValues] using h1)
  obtain ⟨F, _, _, _, hFAlg, hFProp, P, hP⟩ := hDetermined Ω a b c ha hb hab hcNe
  have hPG2 := hPG Ω F a b c hFAlg hFProp P ha hb hab hP (Finset.univ.image q) (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨z, rfl⟩
    exact hQProp z)
  rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_coe] at hPG2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_option] at hDeg
  set E := IntermediateField.adjoin ℂ (c '' le_ack_five_factorial_add a b)
  have hCoeffMem : ∀ p ∈ le_ack_five_factorial_add a b, c p ∈ E := fun p hp => IntermediateField.subset_adjoin _ _ ⟨p, hp, rfl⟩
  have hfin := singular_points_finite hPG ha hb hab hP
  have hT : ∀ t ∈ Set.range x, IsAlgebraic E t := by
    rintro _ ⟨j | ⟨z, i⟩, rfl⟩
    · have h1 : x (Sum.inl j) = c j.1 := by simp [c, j.2]
      rw [h1]
      exact isAlgebraic_algebraMap (⟨c j.1, hCoeffMem j.1 j.2⟩ : E)
    · refine singular_coord_algebraic hSub E (planeCurvePolynomial a b c) (fun σ hσ => ?_) hfin (hQProp z) i
      rw [importedPlanePoly_eq, map_planeCurvePoly]
      exact planeCurvePoly_congr a b fun p hp => hσ _ (hCoeffMem p hp)
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, c, hFAlg, hFProp,
    P, s, hP, ?_, hTrans, ?_, algebraic_of_generators_algebraic E _ hT halg⟩
  · generalize (a - 1) * (b - 1) = N at *
    omega
  · generalize (a - 1) * (b - 1) = N at *
    omega

end ArithmeticCore.ValuedFunctionFields.curve2
