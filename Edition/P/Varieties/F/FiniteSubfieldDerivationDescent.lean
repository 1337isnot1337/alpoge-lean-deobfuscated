/- Reading edition
Descends parameters, forms and matrices to a finitely generated subfield killed by the
same derivations, and combines energy and chart bounds to produce coefficient derivative
matrices.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.C.CoefficientDerivativeMatrixDescent
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.CoefficientDerivativeDescent

namespace ProjectiveVarieties2

namespace DerivationDescent2

theorem exists_fg_field_of_definition {n p : ℕ} {σ k L J : Type} [Field k] [Field L] [Algebra k L] [Finite J] (τ : Fin p → L)
    (F : MvPolynomial σ L) (h : J → GL (Fin n) L) : ∃ (E : IntermediateField k L) (τ₀ : Fin p → E)
      (F₀ : MvPolynomial σ E) (h₀ : J → GL (Fin n) E), (∀ a, algebraMap E L (τ₀ a) = τ a) ∧
      map (algebraMap E L) F₀ = F ∧ (∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val) ∧
      (⊤ : IntermediateField k E).FG ∧ ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → (∀ α, D (F.coeff α) = 0) →
        (∀ j i i', D ((h j).val i i') = 0) → ∀ y : E, D (algebraMap E L y) = 0 := by
  classical
  let S : Set L := (Set.range τ ∪ (fun α => F.coeff α) '' F.support) ∪
    Set.range fun x : J × Fin n × Fin n => (h x.1).val x.2.1 x.2.2
  have hS : S.Finite := ((Set.finite_range _).union (F.support.finite_toSet.image _)).union (Set.finite_range _)
  have sub := IntermediateField.subset_adjoin k S
  have m1 : ∀ α, F.coeff α ∈ IntermediateField.adjoin k S := fun α => by
    by_cases hα : α ∈ F.support
    · exact sub (Or.inl (Or.inr ⟨α, hα, rfl⟩))
    · rw [notMem_support_iff.1 hα]
      exact zero_mem _
  let M : J → Matrix (Fin n) (Fin n) (IntermediateField.adjoin k S) := fun j =>
    Matrix.of fun i i' => ⟨(h j).val i i', sub (Or.inr ⟨(j, i, i'), rfl⟩)⟩
  have hM : ∀ j, (M j).map (algebraMap _ L) = (h j).val := fun j => by
    ext i i'
    rfl
  have hDetNe : ∀ j, (M j).det ≠ 0 := fun j h0 => by
    have := RingHom.map_det (algebraMap _ L) (M j)
    rw [h0, map_zero, RingHom.mapMatrix_apply, hM] at this
    exact (Matrix.isUnits_det_units (h j)).ne_zero this.symm
  refine ⟨IntermediateField.adjoin k S, fun a => ⟨τ a, sub (Or.inl (Or.inl ⟨a, rfl⟩))⟩,
    ∑ α ∈ F.support, monomial α ⟨F.coeff α, m1 α⟩, fun j => Matrix.GeneralLinearGroup.mkOfDetNeZero (M j) (hDetNe j),
    fun _ => rfl, ?_, hM, ?_, fun D h1 h2 h3 y => derivation_eq_zero_on_adjoin S D ?_ y y.2⟩
  · rw [map_sum]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_monomial]
    rfl
  · exact IntermediateField.fg_top_iff.2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite hS))
  · rintro s ((⟨a, rfl⟩ | ⟨α, _, rfl⟩) | ⟨x, rfl⟩)
    · exact h1 a
    · exact h2 α
    · exact h3 _ _ _

theorem reduction_main (elimination3 : EliminationExists) (specializeParams4 : ActionLaws) (derivation6 : DerivationCriteria) (co : Core) (r n n' d a₀ b₀ : ℕ) (c : ℝ)
    (θ : MultiplicationOperatorModel n (multiDegreeIndex r n d)) (𝒞 : NiceFormFamily r n n' d a₀ b₀ θ) (im : CurvedFormMetric n' d a₀ b₀ c θ) (p : ℕ) (k E L J : Type)
    [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    [Finite J] (τ : Fin p → L) (F : MultiForm r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MultiForm r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField k E).FG) (hp : 0 < p) (hIndep71 : AlgebraicIndependent k τ)
    (hFGood : 𝒞.P L F)
    (hDerivZero9 : ∀ (D : Derivation k L L) Y, derivCoeffs2 D F = matrixAction2 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation k L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (s : L), 0 < m ∧ s ≠ 0 ∧ ∀ O : ValuationSubring L, Over k O → ∀ i,
      (∃ (z : Fin p → L) (M : Matrix (Fin p) (Fin p) L), O.valuation (s * one2 τ i) ≤ O.valuation M.det ^ m ∧
        ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
      ∀ j, GoodReduction3 (n - (n' + 1)) d O (linearSubst4 (h j).val F) → ∃ (α : Fin p → CoordIndex r n →₀ ℕ) (M : Matrix (Fin p) (Fin p) L),
        O.valuation (s * one2 τ i) ≤ O.valuation M.det ^ m ∧
          ∀ (D : Derivation k L L) b, ∑ a, M b a * D (τ a) = D ((linearSubst4 (h j).val F).coeff (α b)) := by
  haveI : CharZero k := (algebraMap k ℂ).charZero
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨e⟩ := elimination3 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (derivation6 k L).2.2 E
  have kill : ∀ D : Derivation k E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have hIndep : AlgebraicIndependent k τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k E L) (by
    have : (IsScalarTower.toAlgHom k E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis k τ₀ := isTranscendenceBasis_of_isAlgebraic_adjoin hIndep fun y => ((derivation6 k E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (derivation6 k E).2.1 p τ₀ hIndep
  have hP2 : 𝒞.P E F₀ := (𝒞.field E L (algebraMap E L) F₀).1 (by rwa [hF])
  have ho := (𝒞.basic L F hFGood).1
  have hBasic := (𝒞.basic E F₀ hP2).1
  have mp := fun P : MultiForm r n E => (specializeParams4 r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MultiForm r n E), IsMultihomogeneous d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (coeffEval (map (algebraMap E L) P) (e.φ l)) = 1) → GoodReduction3 (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_eq_one2 O _ _ hl
  have hDerivZero : ∀ (D : Derivation k E E) Y, derivCoeffs2 D F₀ = matrixAction2 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derivCoeffs2 D' F = map (algebraMap E L) (derivCoeffs2 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((specializeParams4 r n L F).2.2.2.2.2.2.2.2.2 k D').1, coeff_map, ((specializeParams4 r n E F₀).2.2.2.2.2.2.2.2.2 k D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, hDerivZero9 D' _ e1 a, map_zero]
  obtain ⟨m, s, hm, hs, H⟩ := co r n n' d a₀ b₀ c θ 𝒞 im p k E J τ₀ δ F₀ h₀ hp fg tb hδ hP2 hDerivZero
  refine ⟨m, algebraMap E L s, hm, (map_ne_zero _).2 hs, fun O hO i => ?_⟩
  have hOver : Over k (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, hz⟩, H2⟩ := H _ hOver i
  have e1 : algebraMap E L (s * one2 τ₀ i) = algebraMap E L s * one2 τ i := by
    rw [map_mul, map_augmented_parameter, funext hτ]
  refine ⟨⟨fun b => algebraMap E L (z b), (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a (z b) / z b), ?_,
    fun D b => ?_⟩, fun j hj => ?_⟩
  · rw [← e1, ← RingHom.map_det]
    exact valuation_map_le_pow_of_comap O _ _ _ _ hz
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (linearSubst4 (h₀ j).val F₀) = linearSubst4 (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((specializeParams4 r n L F).2.2.2.1 d ho).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, hα⟩ := H2 j (down O _ (((specializeParams4 r n E F₀).2.2.2.1 d hBasic).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, (algebraMap E L).mapMatrix (Matrix.of fun b a => δ a ((linearSubst4 (h₀ j).val F₀).coeff (α b))), ?_,
      fun D b => ?_⟩
    · rw [← e1, ← RingHom.map_det]
      exact valuation_map_le_pow_of_comap O _ _ _ _ hα
    · rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hτ]

end DerivationDescent2

theorem coefficient_derivative_matrix_of_core : FormLaws → EliminationExists → SmoothHypersurfaces2.DerivationCriteria → Core → RelativeDerivativeDeterminantBounds := by
  intro hAux elimination3 derivation6 co r n n' d a₀ b₀ c θ 𝒞 im p k L J _ _ _ _ _ τ F h hp hIndep71 hFGood hDerivZero9 gen
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := DerivationDescent2.exists_fg_field_of_definition (k := k) τ F h
  refine DerivationDescent2.reduction_main elimination3 hAux.linearSubst4 derivation6 co r n n' d a₀ b₀ c θ 𝒞 im p k E L J τ F h τ₀ F₀ h₀ hτ hF hh fg hp hIndep71 hFGood hDerivZero9 fun D hD y => ?_
  refine kill D hD (fun α => ?_) (gen D hD).2 y
  rw [← ((hAux.linearSubst4 r n L F).2.2.2.2.2.2.2.2.2 k D).1, (gen D hD).1]
  simp

end ProjectiveVarieties2
