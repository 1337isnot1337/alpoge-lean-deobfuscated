/- Reading edition
Pushes frame data along field embeddings preserving integrality of weighted products, and
uses frames over finitely generated subfields of the algebraic closure of ℚ to prove
differential frame existence.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.F.FiniteSubfieldDerivationDescent
import P.Varieties.D.DerivationScalarExtensionOverAlgebraics
set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.CoefficientDerivativeDescent Matrix

namespace ProjectiveVarieties2

namespace AlgebraicClosureFrames

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), one2 τ₀ i * multilinearContract π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, map_augmented_parameter, funext hτ, multilinearContract, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem reduction_main (o : DirectionsIncluded) (co : tensorInLogAndCoefficientFrames) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra AlgNumbers E] [Algebra AlgNumbers L]
    [Algebra E L] [IsScalarTower AlgNumbers E L] [Finite J] (τ : Fin p → L) (F : MultiForm r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : MultiForm r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField AlgNumbers E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (hIndep71 : AlgebraicIndependent AlgNumbers τ)
    (hFGood : IsNiceForm n' d a₀ b₀ F) (hDerivZero9 : ∀ (D : Derivation AlgNumbers L L) Y, derivCoeffs2 D F = matrixAction2 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation AlgNumbers L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over AlgNumbers O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation AlgNumbers L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, GoodReduction3 (n - (n' + 1)) d O (linearSubst4 (h j).val F) → ∃ (α : Fin p → CoordIndex r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation AlgNumbers L L) b, ∑ a, M b a * D (τ a) = D ((linearSubst4 (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), one2 τ i * multilinearContract π (fun t => M' (I t)) ∈ O := by
  have hOSpec := o.latticeInput
  have hOMap := o.linearSubst4
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap AlgNumbers E).injective
  obtain ⟨e⟩ := o.elimination2 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (hOSpec AlgNumbers L).2.2 E
  have kill : ∀ D : Derivation AlgNumbers E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have hIndepAlg : AlgebraicIndependent AlgNumbers τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom AlgNumbers E L) (by
    have : (IsScalarTower.toAlgHom AlgNumbers E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis AlgNumbers τ₀ := isTranscendenceBasis_of_isAlgebraic_adjoin hIndepAlg fun y => ((hOSpec AlgNumbers E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (hOSpec AlgNumbers E).2.1 p τ₀ hIndepAlg
  have hCompatF0 : IsNiceForm n' d a₀ b₀ F₀ := ((o.combineInputs r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : MultiForm r n E => (hOMap r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : MultiForm r n E), IsMultihomogeneous d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (coeffEval (map (algebraMap E L) P) (e.φ l)) = 1) → GoodReduction3 (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact comap_valuation_eq_one2 O _ _ hl
  have hDerivZero : ∀ (D : Derivation AlgNumbers E E) Y, derivCoeffs2 D F₀ = matrixAction2 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : derivCoeffs2 D' F = map (algebraMap E L) (derivCoeffs2 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((hOMap r n L F).2.2.2.2.2.2.2.2.2 AlgNumbers D').1, coeff_map, ((hOMap r n E F₀).2.2.2.2.2.2.2.2.2 AlgNumbers D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, hDerivZero9 D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ hCompatF0 hDerivZero J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have hOver : Over AlgNumbers (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', hMem138, hFstEq2⟩, H2⟩ := H _ hOver
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ hMem138 hFstEq2).1, fun D b => ?_, (push _ O hτ hMem138 hFstEq2).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (linearSubst4 (h₀ j).val F₀) = linearSubst4 (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((hOMap r n L F).2.2.2.1 d hFGood.isMultihomogeneous_action).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', hMem138, hFstEq2⟩ := H2 j (down O _ (((hOMap r n E F₀).2.2.2.1 d hCompatF0.isMultihomogeneous_action).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ hMem138 hFstEq2).1, fun D b => ?_, (push _ O hτ hMem138 hFstEq2).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end AlgebraicClosureFrames

theorem tensor_differential_frames_proof : DirectionsIncluded → tensorInLogAndCoefficientFrames → tensorInDifferentialFrames := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp hIndep71 hFGood hDerivZero9 gen
  obtain ⟨_⟩ := AlgebraicClosureFrames.nonempty_algebra_algebraicClosure_rat L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := DerivationDescent2.exists_fg_field_of_definition (k := AlgNumbers) τ F h
  obtain ⟨m, π, hPiSpec, H⟩ := AlgebraicClosureFrames.reduction_main o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (AlgebraicClosureFrames.algebraicIndependent_of_rat AlgNumbers hIndep71) hFGood
    (fun D Y e a => by
      obtain ⟨D', q⟩ := AlgebraicClosureFrames.exists_restrictScalars_rat AlgNumbers D
      exact (q _).symm.trans (hDerivZero9 D' Y (Eq.trans (by simp only [derivCoeffs2, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := AlgebraicClosureFrames.exists_restrictScalars_rat AlgNumbers D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.linearSubst4 r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, hPiSpec, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', hMem138, hFstEq2, hSndEq5⟩, H2⟩ := H O (AlgebraicClosureFrames.over_of_over_rat AlgNumbers hO)
  refine ⟨⟨z, M, M', hMem138, fun D b => ?_, hSndEq5⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := AlgebraicClosureFrames.up AlgNumbers o.latticeInput D
    simpa only [q] using hFstEq2 D' b
  · obtain ⟨α, M, M', hMem138, hFstEq2, hSndEq5⟩ := H2 j hj
    refine ⟨α, M, M', hMem138, fun D b => ?_, hSndEq5⟩
    obtain ⟨D', q⟩ := AlgebraicClosureFrames.up AlgNumbers o.latticeInput D
    simpa only [q] using hFstEq2 D' b

end ProjectiveVarieties2
