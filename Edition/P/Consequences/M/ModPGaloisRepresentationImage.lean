/- Reading edition
Builds the mod-p Galois representation from a torsion basis, proving it is a continuous
homomorphism into GL2 cut out by the finite torsion field. It then derives small-degree
field reductions and anisotropic commutant facts.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

noncomputable section

namespace ArithmeticResults.EllipticTorsionTheory

open ArithmeticResults Module Matrix
open scoped Classical

namespace GaloisImageReduction

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ GeometricPoints W}

private theorem galois_action_mul (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    galoisAction W (σ * τ) P = galoisAction W σ (galoisAction W τ P) := by
  cases P <;> rfl

private theorem galois_action_one (P : GeometricPoints W) : galoisAction W 1 P = P := by
  cases P <;> rfl

private theorem galois_action_mem_torsion_range (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galoisAction W σ (e v) ∈ e.range := by
  refine he.2 _ ?_
  have hWitness : p • v = 0 := by
    ext i
    simp
  rw [← map_nsmul, ← map_nsmul, hWitness, map_zero, map_zero]

private def galoisCoords (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  Classical.choose (AddMonoidHom.mem_range.mp (galois_action_mem_torsion_range he σ v))

private theorem torsion_galoisCoords (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (galoisCoords he σ v) = galoisAction W σ (e v) :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp (galois_action_mem_torsion_range he σ v))

private def galoisCoordsAddHom (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := galoisCoords he σ
  map_zero' := he.1 (by rw [torsion_galoisCoords, map_zero, map_zero])
  map_add' v w := he.1 (by rw [map_add, torsion_galoisCoords, torsion_galoisCoords, torsion_galoisCoords, map_add, map_add])

private def galoisMatrix2 (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((galoisCoordsAddHom he σ).toZModLinearMap p)

private theorem torsion_galoisMatrix_mulVec (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : e (galoisMatrix2 he σ *ᵥ v) = galoisAction W σ (e v) := by
  rw [galoisMatrix2, LinearMap.toMatrix'_mulVec]
  exact torsion_galoisCoords he σ v

private theorem matrix_eq_of_mulVec_eq2 {A B : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private def galoisMatrixHom2 (he : IsTorsionBasis W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := galoisMatrix2 he
  map_one' := matrix_eq_of_mulVec_eq2 fun v => he.1 (by rw [torsion_galoisMatrix_mulVec, galois_action_one, one_mulVec])
  map_mul' σ τ := matrix_eq_of_mulVec_eq2 fun v => he.1 (by
    rw [torsion_galoisMatrix_mulVec, ← mulVec_mulVec, torsion_galoisMatrix_mulVec, torsion_galoisMatrix_mulVec, galois_action_mul])

private def galoisRepresentation (he : IsTorsionBasis W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (galoisMatrixHom2 he).toHomUnits

private theorem galoisAction_torsion_eq (he : IsTorsionBasis W p e) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (v : Fin 2 → ZMod p) : galoisAction W σ (e v) = e ((galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  (torsion_galoisMatrix_mulVec he σ v).symm


private def pointCoordinates : GeometricPoints W → Set (AlgebraicClosure F)
  | .zero => ∅
  | .some x y _ => {x, y}

private theorem point_coordinates_finite (P : GeometricPoints W) : (pointCoordinates P).Finite := by
  cases P <;> simp [pointCoordinates]

private theorem galoisAction_fixed (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W)
    (h : ∀ z ∈ pointCoordinates P, σ z = z) : galoisAction W σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    simp only [pointCoordinates, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq] at h
    simp [galoisAction, WeierstrassCurve.Affine.Point.map_some, h.1, h.2]

private def torsionField (e : (Fin 2 → ZMod p) →+ GeometricPoints W) : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (⋃ v, pointCoordinates (e v))

private theorem torsionField_finiteDimensional : FiniteDimensional F (torsionField e) := by
  have : Finite (⋃ v, pointCoordinates (e v)) := (Set.finite_iUnion fun v => point_coordinates_finite _).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem fixing_le_ker (he : IsTorsionBasis W p e) :
    (torsionField e).fixingSubgroup ≤ (galoisRepresentation he).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker]
  ext1
  refine matrix_eq_of_mulVec_eq2 fun v => he.1 ?_
  rw [← galoisAction_torsion_eq he, Units.val_one, one_mulVec]
  refine galoisAction_fixed σ _ fun z hz => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ z ?_
  exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨v, hz⟩)

private theorem isOpen_comap_rep (he : IsTorsionBasis W p e) (H : Subgroup (GL (Fin 2) (ZMod p))) :
    IsOpen (H.comap (galoisRepresentation he) : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) := by
  have := torsionField_finiteDimensional (e := e)
  refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen (torsionField e))
  refine (fixing_le_ker he).trans fun σ hσ => ?_
  rw [Subgroup.mem_comap, (MonoidHom.mem_ker).1 hσ]
  exact H.one_mem

private theorem exists_field_of_open_subgroup [NumberField F]
    (S : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (hS : IsOpen (S : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) (h0 : S.index ≠ 0) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ finrank F K ≤ S.index ∧
      K.fixingSubgroup ≤ S := by
  set K := IntermediateField.fixedField S
  have hK : K.fixingSubgroup = S :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨S, Subgroup.isClosed_of_isOpen S hS⟩
  have hfd : FiniteDimensional F K := (InfiniteGalois.isOpen_iff_finite K).1 (by rw [hK]; exact hS)
  refine ⟨K, hfd, ?_, hK.le⟩
  have : S.FiniteIndex := ⟨h0⟩
  rw [← AlgHom.card F K (AlgebraicClosure F), Fintype.card_eq_nat_card]
  refine Nat.card_le_card_of_surjective (Quotient.lift (s := QuotientGroup.leftRel S)
    (fun σ => (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val) ?_) ?_
  · intro σ τ hστ
    have hmem : σ⁻¹ * τ ∈ K.fixingSubgroup := hK ▸ QuotientGroup.leftRel_apply.mp hστ
    ext x
    have hx := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hmem x x.2
    calc σ x = σ ((σ⁻¹ * τ) x) := by rw [hx]
      _ = τ x := by simp [AlgEquiv.mul_apply]
  · intro φ
    refine ⟨QuotientGroup.mk (AlgEquiv.ofBijective (φ.liftNormal (AlgebraicClosure F))
      (AlgHom.normal_bijective F _ _ _)), ?_⟩
    ext x
    exact φ.liftNormal_commutes (AlgebraicClosure F) x

private theorem exists_small_field_semilinear [NumberField F] (he : IsTorsionBasis W p e)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hA : IsExceptionalMatrixSpace A) (H : Subgroup (GL (Fin 2) (ZMod p)))
    (hH : ∀ σ, galoisRepresentation he σ ∈ H → (galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p))ᵀ ∈ A)
    (h0 : H.relIndex (galoisRepresentation he).range ≠ 0) (hScaleSixty : H.relIndex (galoisRepresentation he).range ≤ 60) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
      FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ IsExceptionalMatrixSpace A ∧
      ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galoisAction W σ (e a) = e (a ᵥ* g) := by
  rw [← Subgroup.index_comap] at h0 hScaleSixty
  obtain ⟨K, hfd, hdeg, hK⟩ := exists_field_of_open_subgroup _ (isOpen_comap_rep he H) h0
  refine ⟨K, A, hfd, hdeg.trans hScaleSixty, hA, fun σ hσ => ⟨_, hH σ (hK hσ), ?_, fun a => ?_⟩⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  · rw [vecMul_transpose]
    exact galoisAction_torsion_eq he σ a

private theorem commutant_of_anisotropic {J M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hIndexJ : IsAnisotropicTraceless J)
    (h : M * J = J * M) : ∃ s t : ZMod p, M = s • 1 + t • J := by
  obtain ⟨hStepError, hsq⟩ := hIndexJ
  rw [trace_fin_two] at hStepError
  have hb : J 0 1 ≠ 0 := by
    intro hb
    apply hsq (J 0 0)
    rw [det_fin_two, hb]
    linear_combination J 0 0 * hStepError
  have hZeroAux := congrFun (congrFun h 0) 0
  have hPair2 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hZeroAux hPair2
  set t := M 0 1 / J 0 1
  have ht : t * J 0 1 = M 0 1 := div_mul_cancel₀ _ hb
  refine ⟨M 0 0 - t * J 0 0, t, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp
  · simp [ht]
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * hZeroAux - J 1 0 * ht
  · simp
    apply mul_right_cancel₀ hb
    linear_combination (-1 : ZMod p) * hPair2 + (J 0 0 - J 1 1) * ht

private theorem kernel_vectors_collinear {N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hN : N ≠ 0)
    {v w : Fin 2 → ZMod p} (hNz2 : v ≠ 0) (hWitness : N *ᵥ v = 0) (hw : N *ᵥ w = 0) : ∃ c : ZMod p, w = c • v := by
  obtain ⟨i, hi⟩ : ∃ i, N i 0 ≠ 0 ∨ N i 1 ≠ 0 := by
    by_contra! h
    exact hN (Matrix.ext fun i j => by fin_cases j <;> simp [(h i).1, (h i).2])
  have eval3 := congrFun hWitness i
  have scaledEntry2 := congrFun hw i
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at eval3 scaledEntry2
  have hD : v 0 * w 1 - v 1 * w 0 = 0 := by
    rcases hi with hi | hi
    · apply mul_left_cancel₀ hi
      linear_combination w 1 * eval3 - v 1 * scaledEntry2
    · apply mul_left_cancel₀ hi
      linear_combination v 0 * scaledEntry2 - w 0 * eval3
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h1 => hNz2 (by ext k; fin_cases k <;> simp [h0, h1])
    have hw0 : v 1 * w 0 = 0 := by linear_combination -hD + w 1 * h0
    refine ⟨w 1 / v 1, ?_⟩
    ext k
    fin_cases k
    · simp [h0, (mul_eq_zero.1 hw0).resolve_left h1]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨w 0 / v 0, ?_⟩
    ext k
    fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      linear_combination hD

private theorem common_eigenvector_of_split (hp2 : (2 : ZMod p) ≠ 0) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hStepError : J.trace = 0) (hDetAux4 : J.det ≠ 0) {a : ZMod p} (ha : a ^ 2 + J.det = 0) :
    ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M * J = J * M →
      ∃ c : ZMod p, M *ᵥ v = c • v := by
  rw [trace_fin_two] at hStepError
  set N := J - a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  have hN : N ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp [N] at h0 h1
    have h2 : 2 * a = 0 := by linear_combination hStepError - h0 - h1
    have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_left hp2
    exact hDetAux4 (by linear_combination ha - a * ha0)
  have hDLe3 : N.det = 0 := by
    rw [det_fin_two] at ha ⊢
    simp [N]
    linear_combination ha - a * hStepError
  obtain ⟨v, hNz2, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hDLe3
  refine ⟨v, hNz2, fun M hM => ?_⟩
  obtain ⟨c, hc⟩ := kernel_vectors_collinear hN hNz2 hWitness (w := M *ᵥ v) (by
    have hNM : N * M = M * N := by
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hM]
    rw [mulVec_mulVec, hNM, ← mulVec_mulVec, hWitness, mulVec_zero])
  exact ⟨c, hc⟩

private theorem false_of_commute_and_anticommute (hp2 : (2 : ZMod p) ≠ 0) {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hIndexJ : J.det ≠ 0) (hg : g.det ≠ 0) (h1 : g * J = J * g) (h2 : g * J = -(J * g)) : False := by
  have h : (2 : ZMod p) • (J * g) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (h1 ▸ h2)
  have hz := congrArg det ((smul_eq_zero.mp h).resolve_left hp2)
  rw [det_mul, Matrix.det_zero] at hz
  exact mul_ne_zero hIndexJ hg hz

end GaloisImageReduction

open GaloisImageReduction in
theorem galois_image_reduction : GaloisImageReduction := by
  intro hInput hMatrixAlternative F _ _ W p _ e hFifth he hPowLe
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hDetMap2 : ∀ σ, (galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := fun σ =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
  by_cases hProj5 : p ∣ Nat.card (galoisRepresentation he).range
  · rcases hInput p _ hProj5 with ⟨v, hNz2, hWitness⟩ | hSL
    · refine exists_small_field_semilinear he (rowLineStabilizer v) (Or.inl ⟨v, hNz2, rfl⟩) ⊤ (fun σ _ => ?_) (by simp) (by simp)
      obtain ⟨c, hc⟩ := hWitness _ ⟨σ, rfl⟩
      exact ⟨c, by rw [vecMul_transpose, hc]⟩
    · exfalso
      refine hPowLe ⟨e, he, fun g => ?_⟩
      obtain ⟨σ, hσ⟩ := hSL g
      exact ⟨σ, fun v => by rw [galoisAction_torsion_eq he, hσ]; rfl⟩
  · rcases hMatrixAlternative p _ hFifth hProj5 with ⟨J, hStepError, hDetAux4, hIndexJ⟩ | ⟨hidx, -⟩
    · set matrixWitness := Matrix.GeneralLinearGroup.mkOfDetNeZero J hDetAux4
      set H := Subgroup.centralizer {matrixWitness}
      have hcomm : ∀ σ, (galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * galoisRepresentation he σ ∨
          (galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * galoisRepresentation he σ) :=
        fun σ => hIndexJ _ ⟨σ, rfl⟩
      have hJPow : (matrixWitness : Matrix (Fin 2) (Fin 2) (ZMod p)) = J := rfl
      have hmem : ∀ σ, galoisRepresentation he σ ∈ H ↔
          (galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * galoisRepresentation he σ := by
        intro σ
        rw [Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.val_mul, Units.val_mul, hJPow]
      have hidx : (H.comap (galoisRepresentation he)).index ≤ 2 ∧ (H.comap (galoisRepresentation he)).index ≠ 0 := by
        by_cases imported_bound_spec : ∀ σ, σ ∈ H.comap (galoisRepresentation he)
        · rw [(Subgroup.eq_top_iff' _).2 imported_bound_spec, Subgroup.index_top]
          omega
        · push Not at imported_bound_spec
          obtain ⟨σ₀, hSigmaZero⟩ := imported_bound_spec
          rw [Subgroup.mem_comap, hmem] at hSigmaZero
          have hY := (hcomm σ₀).resolve_left hSigmaZero
          have h2 : (H.comap (galoisRepresentation he)).index = 2 := by
            refine Subgroup.index_eq_two_iff.2 ⟨σ₀, fun b => ?_⟩
            simp only [Subgroup.mem_comap, hmem]
            rw [map_mul, Units.val_mul]
            set X := (galoisRepresentation he b : Matrix (Fin 2) (Fin 2) (ZMod p))
            set Y := (galoisRepresentation he σ₀ : Matrix (Fin 2) (Fin 2) (ZMod p))
            have hXY : (X * Y).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (hDetMap2 b) (hDetMap2 σ₀)
            rcases hcomm b with hX | hX
            · have hP : X * Y * J = -(J * (X * Y)) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, mul_assoc]
              exact Or.inr ⟨hX, fun h => false_of_commute_and_anticommute hp2 hDetAux4 hXY h hP⟩
            · have hP : X * Y * J = J * (X * Y) := by
                rw [mul_assoc, hY, mul_neg, ← mul_assoc, hX, neg_mul, neg_neg, mul_assoc]
              exact Or.inl ⟨hP, fun h => false_of_commute_and_anticommute hp2 hDetAux4 (hDetMap2 b) h hX⟩
          omega
      rw [Subgroup.index_comap] at hidx
      by_cases hs : ∃ a : ZMod p, a ^ 2 + J.det = 0
      · obtain ⟨a, ha⟩ := hs
        obtain ⟨v, hNz2, hWitness⟩ := common_eigenvector_of_split hp2 hStepError hDetAux4 ha
        refine exists_small_field_semilinear he (rowLineStabilizer v) (Or.inl ⟨v, hNz2, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨c, hc⟩ := hWitness _ ((hmem σ).1 hσ)
        exact ⟨c, by rw [vecMul_transpose, hc]⟩
      · push Not at hs
        have hNotConstant : IsAnisotropicTraceless J := ⟨hStepError, hs⟩
        have hJt : IsAnisotropicTraceless Jᵀ := ⟨by rwa [trace_transpose], by simpa [det_transpose] using hs⟩
        refine exists_small_field_semilinear he (matrixPencil Jᵀ) (Or.inr ⟨Jᵀ, hJt, rfl⟩) H (fun σ hσ => ?_) hidx.2
          (by omega)
        obtain ⟨s, t, hst⟩ := commutant_of_anisotropic hNotConstant ((hmem σ).1 hσ)
        exact ⟨s, t, by rw [hst, transpose_add, transpose_smul, transpose_one, transpose_smul]⟩
    · have hNz2 : (![1, 0] : Fin 2 → ZMod p) ≠ 0 := fun h => by simpa using congrFun h 0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
      refine exists_small_field_semilinear he (rowLineStabilizer ![1, 0]) (Or.inl ⟨_,               hNz2, rfl⟩) (Subgroup.center _)
        (fun σ hσ => ?_) (by omega) (by omega)
      obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hσ
      refine ⟨c, ?_⟩
      rw [vecMul_transpose, ← hc]
      ext i
      fin_cases i <;> simp

end ArithmeticResults.EllipticTorsionTheory
