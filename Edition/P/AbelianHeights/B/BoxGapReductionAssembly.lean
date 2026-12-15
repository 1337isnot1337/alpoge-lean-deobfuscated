/- Reading edition
Evaluates minor polynomials, shows derivations give tangent cone vectors, bounds
coordinate type cardinalities by iterated growth, and combines the kernel minor and
specialisation statements to prove the box gap reduction.
-/

module
public import P.AbelianHeights.P.PivotMinorPolynomialSizeBounds
public import P.AbelianHeights.K.KernelMinorStatementProof
public import P.AbelianHeights.S.SpecialisationThroughRatios

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction

open MvPolynomial Matrix ArithmeticCore.V.Vojta NumberField Height Module Fintype

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConePolynomialData 𝒞 g) {τ : Type} [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ}
  (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)

def partnerDeterminant (I : Fin k → 𝓗.E) : MvPolynomial (Base 𝒞 τ) ℤ :=
  (Matrix.of fun a b => partnerEntry 𝓗 a₀ (col b).1 (I a) (col b).2).det

theorem aeval_partnerDeterminant {S : Type} [CommRing S] (x : 𝒞.θ ⊕ 𝒞.η → S) (v : τ → 𝒞.θ ⊕ 𝒞.η → S) (I : Fin k → 𝓗.E) :
    aeval (combineCoordinates x v) (partnerDeterminant 𝓗 a₀ col I) =
      minorDet (fun e (q : τ × 𝓗.E) => 𝓗.relationPairing x a₀ (v q.1) e q.2) col I := by
  have h := RingHom.map_det (aeval (combineCoordinates x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] S).toRingHom
    (Matrix.of fun a b => partnerEntry 𝓗 a₀ (col b).1 (I a) (col b).2)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [partnerDeterminant, h, minorDet]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, aeval_partnerEntry]

theorem aeval_minorPolynomial {K : Type} [CommRing K] (x : 𝒞.θ ⊕ 𝒞.η → K) (v : τ → 𝒞.θ ⊕ 𝒞.η → K)
    (I : Fin k → 𝓗.E) : aeval (combineCoordinates x v) (augmentedDeterminant 𝓗 a₀ E₀ col σ I) = (Matrix.of fun a b => Sum.elim
      (kernelRowEntry (fun j q => aeval (combineCoordinates x v) (baseRowEntry 𝓗 a₀ E₀ j q)) col σ)
      (fun i j => 𝓗.coordinate8 x E₀ (I i) j) a (σ b)).det := by
  have h := RingHom.map_det (aeval (combineCoordinates x v) : MvPolynomial (Base 𝒞 τ) ℤ →ₐ[ℤ] K).toRingHom
    (Matrix.of fun a b => Sum.elim (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ)
      (fun i => updatedMinor 𝓗 E₀ (I i)) a (σ b))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [augmentedDeterminant, h]
  congr 1
  ext a b
  rcases a with i | i
  · simp [RingHom.mapMatrix_apply, aeval_kernelRowEntry]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Sum.elim_inr, updatedMinor,
      ConePolynomialData.coordinate8, RingHom.coe_coe, aeval_rename]
    rfl

theorem derivation_isConeTangent {K : Type} [Field K] [CharZero K] (w : 𝒞.θ ⊕ 𝒞.η → K) (hw : ∀ G ∈ 𝒞.I, aeval w G = 0)
    (D : Derivation ℚ K K) : ConePolynomialData.IsConeTangent 𝒞 w fun l => D (w l) := by
  intro G hG
  have h := ArithmeticCore.V.CenteredGaussianCombinations.Frames2.derivation_aeval_eq_sum_pderiv6 D w G
  rw [hw G hG, map_zero] at h
  rw [h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

omit [DecidableEq τ] in
theorem card_base_le_iterate {G : ℕ → ℕ} (hG : Good G) {s : ℕ} [Fintype τ] (hs : card (𝒞.θ ⊕ 𝒞.η) ≤ s)
    (hτ : card τ ≤ s) : card (Base 𝒞 τ) ≤ G^[2] s := by
  rw [Fintype.card_sum, Fintype.card_prod]
  exact hG.val_add_le (i := 1) (hs.trans (hG.le_growth_iterate 1 s)) (hG.val_prod_le_add (i := 0) hτ hs)

theorem card_variants_le_iterate {G : ℕ → ℕ} (hG : Good G) {s : ℕ} (hS : 𝓗.Sized2 s) (hk : k ≤ g) :
    card (BoxIndex 𝓗 k) ≤ G^[5] s := by
  obtain ⟨hθ, -, hΦ, hE, hg, -⟩ := card_le_of_sized hS
  have hr : g - k ≤ s := (Nat.sub_le g k).trans hg
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unit]
  have h1 : (g - k) * g ≤ G^[1] s := hG.val_prod_le_add (i := 0) hr hg
  have h2 : card 𝓗.E ^ k ≤ G^[1] s := hG.twice_pow_le (i := 0) hE (hk.trans hg)
  have h3 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
    hG.val_prod_le_add (i := 1) (hG.twice_pow_le (i := 0) hE hg) (hΦ.trans (hG.le_growth_iterate 1 s))
  have h4 : card 𝒞.θ + 1 ≤ G^[2] s :=
    hG.up (i := 1) (by have := hG.lowerTail s; rw [Function.iterate_one]; omega) (by norm_num)
  have h6 : card 𝓗.E ^ k + (card 𝓗.E ^ g * card 𝒞.Φ + (card 𝒞.θ + 1)) ≤ G^[4] s :=
    hG.val_add_le (hG.up h2 (by norm_num)) (hG.val_add_le h3 h4)
  exact hG.val_add_le (hG.up h1 (by norm_num)) h6

theorem boxGapReduction_of_kernel_specialisation (hSK : kernelMinorStatement) (hBaseCase10 : specialisationRatioStatement) : ConeHeightReduction := by
  intro hKS G G' hL hT hLocMap s g b k 𝒞 𝓗 E _ _ F _ _ w a₀ T shiftDerivation x v E₀ col hS hEstimates hbs hFixing hF hRepr hAuxInput hD hWAux
    hLinearSolution
  intro π
  have hG : Good G := hL.1
  obtain ⟨hAlgSizeOf, hResult, -, -, -, -, hFiniteDegreeSteps, hSizeG, hGSize, -⟩ := hT.1.1
  obtain ⟨hθs, hCardS, hΦs, hHeightS, hgs, hGSpec11⟩ := card_le_of_sized hS
  have hCardTau : card E.τ ≤ s := hRepr.weightedColumnBlocks.1
  set W₀ : Base 𝒞 E.τ → E.K := combineCoordinates w fun t l => shiftDerivation t (w l) with hMonic10
  set X₀ : Base 𝒞 E.τ → F := combineCoordinates x v with hXZero2
  have hspec : Specialises2 W₀ X₀ := hRepr.specialises
  have hWInl : ∀ t, w (.inl (T t)) = E.y t := fun t => congrFun hRepr.free t
  set P := aeval w (𝓗.D E₀) with hPEq
  set A : Fin g → E.τ × 𝓗.E → E.K := fun j q => aeval W₀ (baseRowEntry 𝓗 a₀ E₀ j q) with hADef
  set C : 𝓗.E → Fin g → E.K := fun e j => 𝓗.coordinate8 w E₀ e j with hSum14
  obtain ⟨-, hL2, -, hEstHeight⟩ := hEstimates E.K w hAuxInput
  have hA : ∀ j q, A j q = 𝓗.relationPairing w a₀ (fun l => shiftDerivation q.1 (w l)) (E₀ j) q.2 :=
    fun j q => aeval_partnerEntry 𝓗 w _ a₀ q.1 (E₀ j) q.2
  have hSolve : ∀ e (q : E.τ × 𝓗.E), 𝓗.relationPairing w a₀ (fun l => shiftDerivation q.1 (w l)) e q.2 = P⁻¹ * ∑ j, C e j * A j q := by
    intro e q
    rw [eq_inv_mul_iff_mul_eq₀ hD]
    simp only [hA, hSum14]
    exact (hEstHeight _ (derivation_isConeTangent w hAuxInput.1 (shiftDerivation q.1)) a₀ e q.2).2.2 E₀
  have hdiag : ∀ i j, C (E₀ i) j = if i = j then P else 0 := by
    intro i j
    split_ifs with h
    · subst h
      simp [hSum14, ConePolynomialData.coordinate8, hPEq]
    · exact hL2 E₀ i j h
  have hNormalizedCols : isMaximalNonzeroMinor (fun e q => P⁻¹ * ∑ j, C e j * A j q) col := by
    have h : (fun e q => P⁻¹ * ∑ j, C e j * A j q) =
        fun e (q : E.τ × 𝓗.E) => 𝓗.relationPairing w a₀ (fun l => shiftDerivation q.1 (w l)) e q.2 :=
      funext fun e => funext fun q => (hSolve e q).symm
    rw [h]
    exact hLinearSolution
  obtain ⟨hk, σ, hμ, hSigmaSpec, hSigmaAux⟩ := hSK E.K (E.τ × 𝓗.E) 𝓗.E g k A C E₀ P col hD hdiag hNormalizedCols
  have hG' : ∀ n ≤ 99, G^[n] s ≤ G' s := fun n hn => (hG.iterate_growth_le_tower hn le_rfl).trans (hL.2 s)
  have hIterSucc : G (G^[11] s) = G^[12] s := (Function.iterate_succ_apply' G 11 s).symm
  have hExistsQ : ∀ c : 𝒞.θ, ∃ Q : MvPolynomial (Option E.τ) ℤ, Bounded2 (G s) Q ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) Q = 0 ∧
      aeval (fun o : Option E.τ => o.elim (w (.inl c)) E.y) (pderiv none Q) ≠ 0 :=
    fun c => hFiniteDegreeSteps E s (w (.inl c)) (hRepr.weightedColumnBlocks.2.2 (.inl c))
  choose minPoly2 hProductAux10 hDiffNonneg4 hDiffLe2 using hExistsQ
  obtain ⟨α, hα⟩ := hAuxInput.2
  obtain ⟨f, hf⟩ := hWAux
  have hunit : aeval w (𝓗.U α * 𝒞.W f * 𝓗.D E₀) ≠ 0 := by
    rw [map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hα.ne_zero hf) hD
  have hμ' : aeval W₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) ≠ 0 := by
    have h : aeval W₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) = (pivotMinor A col σ).det := aeval_pivotMinorDet 𝓗 a₀ E₀ col σ W₀
    rw [h]
    exact hμ
  have hLinRel : ∀ i q, ∑ j, aeval W₀ (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) *
      aeval W₀ (baseRowEntry 𝓗 a₀ E₀ j q) = 0 := by
    intro i q
    have h : ∀ j, aeval W₀ (kernelRowEntry (baseRowEntry 𝓗 a₀ E₀) col σ i j) = kernelRowEntry A col σ i j :=
      fun j => aeval_kernelRowEntry 𝓗 a₀ E₀ col σ W₀ i j
    simp only [h]
    exact hSigmaSpec i q
  set w₁ := extendedPoint5 𝓗 a₀ E₀ col σ T minPoly2 α f W₀ with hw₁
  have hden : ∀ j, aeval W₀ (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j) ≠ 0 := by
    rintro (⟨i, j⟩ | I | q | c | u)
    · exact hμ'
    · simp only [commonDenominators, map_mul, map_pow]
      refine mul_ne_zero (pow_ne_zero _ hμ') (pow_ne_zero _ ?_)
      rw [aeval_rename]
      exact hD
    · simp [commonDenominators]
    · simp only [commonDenominators]
      rw [aeval_rename]
      have hF : (W₀ ∘ fun o : Option E.τ => (.inl (.inl (o.elim c T)) : Base 𝒞 E.τ)) =
          fun o : Option E.τ => o.elim (w (.inl c)) E.y := by
        funext o
        cases o with
        | none => rfl
        | some t => exact hWInl t
      rw [hF]
      exact hDiffLe2 c
    · simp only [commonDenominators]
      rw [aeval_rename]
      exact hunit
  have hbase : ∀ l, AlgOfSize2 (G^[2] s) E.y (W₀ l) := by
    rintro (l | ⟨t, l⟩)
    · exact algOfSize_mono45 (hRepr.weightedColumnBlocks.2.2 l) (hG.le_growth_iterate 2 s)
    · have hShiftSpec : E.StructuralData (G s) fun i => shiftDerivation t (E.y i) := by
        refine ⟨hCardTau.trans (hG.le_growth_iterate 1 s), hCardTau.trans (hG.le_growth_iterate 1 s), fun i => ?_⟩
        have h := (hAlgSizeOf E s _ _ (hRepr.weightedColumnBlocks.2.2 l) (hRepr.weightedColumnBlocks.2.2 l)).2.2.2.2.2 (if t = i then 1 else 0)
          (by split_ifs <;> simp [Nat.one_le_two_pow])
        show AlgOfSize2 (G s) E.y (shiftDerivation t (E.y i))
        rw [hRepr.dual]
        split_ifs at h ⊢ <;> simpa using h
      exact hSizeG E (G s) (shiftDerivation t) (w l) hShiftSpec (algOfSize_mono45 (hRepr.weightedColumnBlocks.2.2 l) (hG.le_growth_iterate 1 s))
  have hW1Spec : ∀ l, AlgOfSize2 (G^[10] s) E.y (w₁ l) := by
    rintro (l | j)
    · exact algOfSize_mono45 (hbase l) (hG.iterate_growth_le_tower (by norm_num) le_rfl)
    · have h := (hResult E (G^[9] s) (Base 𝒞 E.τ)).1 W₀ (w₁ (.inr j))
        (fun l => algOfSize_mono45 (hbase l) (hG.iterate_growth_le_tower (by norm_num) le_rfl))
        ⟨clearedNumerators 𝓗 a₀ E₀ col σ j, commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j, bounded_matrixEntry2 hG hS a₀ E₀ col σ hk j,
          bounded_derivedEntry hG hS a₀ E₀ col σ T minPoly2 α f hk hProductAux10 j, hden j, by
            simp only [hw₁, extendedPoint5, Sum.elim_inr]
            field_simp [hden j]⟩
      rw [show (10 : ℕ) = 9 + 1 from rfl, Function.iterate_succ_apply']
      exact h
  set tangentDeterminedByCoords : E.τ → Base 𝒞 E.τ := fun t => .inl (.inl (T t)) with hBoundAux4
  have hW0Comp : W₀ ∘ tangentDeterminedByCoords = E.y := funext hWInl
  set denomProduct := pivotMinorDet 𝓗 a₀ E₀ col σ * rename Sum.inl (𝓗.D E₀) * ∏ j, commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j
    with hFactorization
  have hProdBounded : Bounded2 (G^[11] s) denomProduct := by
    have h1 : Bounded2 (G^[4] s + s + (Finset.univ : Finset (BoxIndex 𝓗 k)).card * G^[9] s) denomProduct :=
      bounded_mul56 (bounded_mul56 (bounded_pivotMinorDet hG hS a₀ E₀ col σ hk) (bounded_rename50 (hS.forms2.2.1 E₀) _))
        (bounded_prod22 Finset.univ _ fun j _ => bounded_derivedEntry hG hS a₀ E₀ col σ T minPoly2 α f hk hProductAux10 j)
    refine bounded_mono202 h1 ?_
    rw [Finset.card_univ]
    have hc := card_variants_le_iterate 𝓗 hG hS hk
    have h2 : card (BoxIndex 𝓗 k) * G^[9] s ≤ G^[10] s := hG.val_prod_le_add (hG.up hc (by norm_num)) le_rfl
    have h3 : G^[4] s + s ≤ G^[10] s := hG.up (hG.val_add_le (i := 4) le_rfl (hG.le_growth_iterate 4 s)) (by norm_num)
    exact hG.val_add_le h3 h2
  have hProdNeZero : aeval W₀ denomProduct ≠ 0 := by
    rw [hFactorization, map_mul, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero hμ' ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => hden j)
    rw [aeval_rename]
    exact hD
  obtain ⟨H, hHNonneg, hEntropyB, hEstimate⟩ := hGSize E (G^[11] s) (Base 𝒞 E.τ) W₀ tangentDeterminedByCoords denomProduct hW0Comp
    (fun l => algOfSize_mono45 (hbase l) (hG.iterate_growth_le_tower (by norm_num) le_rfl)) hProdBounded hProdNeZero
  by_cases hx : aeval X₀ denomProduct = 0
  · left
    refine ⟨H, hHNonneg, bounded_mono202 hEntropyB ?_, hEstimate F X₀ hspec hx⟩
    rw [hIterSucc]
    exact hG' 12 (by norm_num)
  have hx' : aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) * aeval X₀ (rename Sum.inl (𝓗.D E₀)) *
      ∏ j, aeval X₀ (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j) ≠ 0 := by
    have h := hx
    rw [hFactorization, map_mul, map_mul, map_prod] at h
    exact h
  have hPivotNeZero : aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx')
  have hPx : aeval x (𝓗.D E₀) ≠ 0 := by
    have h := right_ne_zero_of_mul (left_ne_zero_of_mul hx')
    rw [aeval_rename] at h
    exact h
  have hEvalNeZero14 : ∀ j, aeval X₀ (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j) ≠ 0 :=
    fun j => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx') j (Finset.mem_univ j)
  have hWx : aeval x (𝒞.W f) ≠ 0 := by
    have h := hEvalNeZero14 (.inr (.inr (.inr (.inr ()))))
    change aeval X₀ (rename Sum.inl (𝓗.U α * 𝒞.W f * 𝓗.D E₀)) ≠ 0 at h
    rw [aeval_rename, map_mul, map_mul] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
  set x' : Base 𝒞 E.τ ⊕ BoxIndex 𝓗 k → F :=
    Sum.elim X₀ fun j => aeval X₀ (clearedNumerators 𝓗 a₀ E₀ col σ j) / aeval X₀ (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j) with hXPrimeEq
  have hW1Rel : Specialises2 w₁ x' :=
    hBaseCase10 (Base 𝒞 E.τ) (BoxIndex 𝓗 k) E.K F W₀ X₀ (clearedNumerators 𝓗 a₀ E₀ col σ) (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f) hspec hden hEvalNeZero14
  have hMatrixScale : (Matrix.of fun a b => ∑ j, C (E₀ (σ (.inr a))) j * A j (col b)) = P • pivotMinor A col σ := by
    ext a b
    simp [hdiag, pivotMinor]
  have hN₀ : (Matrix.of fun a b => Sum.elim (kernelRowEntry A col σ) (fun i => C (E₀ (σ (.inr i)))) a (σ b)).det =
      (pivotMinor A col σ).det ^ (g - k) * P ^ k := by
    have h := hSigmaAux (E₀ ∘ σ ∘ .inr)
    simp only [Function.comp_apply] at h
    rw [hMatrixScale, det_smul, Fintype.card_fin] at h
    apply mul_left_cancel₀ hμ
    rw [← h]
    ring
  have hMinorEval : ∀ I, aeval W₀ (augmentedDeterminant 𝓗 a₀ E₀ col σ I) =
      (Matrix.of fun a b => Sum.elim (kernelRowEntry A col σ) (fun i => C (I i)) a (σ b)).det :=
    fun I => aeval_minorPolynomial 𝓗 a₀ E₀ col σ w (fun t l => shiftDerivation t (w l)) I
  have hDEval : aeval W₀ (rename Sum.inl (𝓗.D E₀)) = P := by
    rw [aeval_rename]
    rfl
  have hPivotDet : aeval W₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) = (pivotMinor A col σ).det :=
    aeval_pivotMinorDet 𝓗 a₀ E₀ col σ W₀
  let Λ := derivedSpecialization 𝓗 E w shiftDerivation a₀ E₀ col σ T minPoly2 α f hAuxInput hRepr.one hWInl hRepr.dual hD hμ' hLinRel hunit
    fun c => ⟨hDiffNonneg4 c, hDiffLe2 c⟩
  have hKSApplied := hKS 𝒞 g (g - k) k b s 𝓗 σ (Base 𝒞 E.τ ⊕ BoxIndex 𝓗 k) E.K E.τ w₁ Λ hEstimates hFixing
  have hLambdaU : Λ.u = fun I => (.inr (.inr (.inl I)) : Base 𝒞 E.τ ⊕ BoxIndex 𝓗 k) := rfl
  have hW1Inr : ∀ j, w₁ (.inr j) = aeval W₀ (clearedNumerators 𝓗 a₀ E₀ col σ j) / aeval W₀ (commonDenominators 𝓗 a₀ E₀ col σ T minPoly2 α f j) :=
    fun j => rfl
  have hu : w₁ ∘ Λ.u ≠ 0 := by
    intro h
    have h0 : w₁ (Λ.u (E₀ ∘ σ ∘ .inr)) = 0 := congrFun h (E₀ ∘ σ ∘ .inr)
    rw [hLambdaU] at h0
    dsimp only at h0
    rw [hW1Inr] at h0
    change aeval W₀ (rename Sum.inl (𝓗.D E₀) * augmentedDeterminant 𝓗 a₀ E₀ col σ (E₀ ∘ σ ∘ .inr)) /
      aeval W₀ (pivotMinorDet 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = 0 at h0
    rw [map_mul, map_mul, map_pow, map_pow, hDEval, hPivotDet, hMinorEval] at h0
    simp only [Function.comp_apply] at h0
    rw [hN₀] at h0
    have hDetPowMulNe : (pivotMinor A col σ).det ^ (g - k) * P ^ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hD)
    rw [mul_div_assoc, div_self hDetPowMulNe, mul_one] at h0
    exact hD h0
  have hTargetNe : w₁ ∘ Λ.target ≠ 0 := by
    intro h
    have h0 := congrFun h (E₀, f)
    change aeval W₀ (rename Sum.inl (𝓗.D E₀ * 𝒞.W f ^ (g - k))) / aeval W₀ 1 = 0 at h0
    rw [map_one, div_one, aeval_rename, map_mul, map_pow] at h0
    exact mul_ne_zero hD (pow_ne_zero _ hf) h0
  have hCardSumLe : card (𝒞.θ ⊕ 𝒞.η) ≤ s := by
    have h := hS.baseLe3
    omega
  have hGraded : E.StructuralData (G^[11] s) w₁ := by
    refine ⟨hCardTau.trans (hG.le_growth_iterate 11 s), ?_, fun l => algOfSize_mono45 (hW1Spec l) (hG.iterate_growth_le_tower (by norm_num) le_rfl)⟩
    rw [Fintype.card_sum]
    have h6 : card (Base 𝒞 E.τ) + card (BoxIndex 𝓗 k) ≤ G^[6] s :=
      hG.val_add_le (hG.up (card_base_le_iterate hG hCardSumLe hCardTau) (by norm_num : 2 ≤ 5)) (card_variants_le_iterate 𝓗 hG hS hk)
    exact hG.up h6 (by norm_num : 6 ≤ 11)
  have hCardSumBound : card 𝒞.θ + card (Fin k → 𝓗.E) + card ((Fin g → 𝓗.E) × 𝒞.Φ) + (g - k) * (𝒞.k₁ + 1) +
      (g - k) * b ≤ G^[11] s := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    have hr : g - k ≤ s := (Nat.sub_le g k).trans hgs
    have h1 : card 𝓗.E ^ k ≤ G^[2] s := hG.up (hG.twice_pow_le (i := 0) hHeightS (hk.trans hgs)) (by norm_num)
    have h2 : card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[2] s :=
      hG.val_prod_le_add (i := 1) (hG.twice_pow_le (i := 0) hHeightS hgs) (hΦs.trans (hG.le_growth_iterate 1 s))
    have h3 : (g - k) * (𝒞.k₁ + 1) ≤ G^[2] s :=
      hG.val_prod_le_add (i := 1) (hr.trans (hG.le_growth_iterate 1 s)) (by have := hG.lowerTail s; rw [Function.iterate_one]; omega)
    have h4 : (g - k) * b ≤ G^[2] s := hG.up (hG.val_prod_le_add (i := 0) hr hbs) (by norm_num)
    have h0 : card 𝒞.θ ≤ G^[2] s := hθs.trans (hG.le_growth_iterate 2 s)
    have s1 : card 𝒞.θ + card 𝓗.E ^ k ≤ G^[3] s := hG.val_add_le h0 h1
    have s2 : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ ≤ G^[4] s :=
      hG.val_add_le s1 (hG.up h2 (by norm_num : 2 ≤ 3))
    have hCardLe : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) ≤ G^[5] s :=
      hG.val_add_le s2 (hG.up h3 (by norm_num : 2 ≤ 4))
    have hCardBLe : card 𝒞.θ + card 𝓗.E ^ k + card 𝓗.E ^ g * card 𝒞.Φ + (g - k) * (𝒞.k₁ + 1) + (g - k) * b ≤
        G^[6] s := hG.val_add_le hCardLe (hG.up h4 (by norm_num : 2 ≤ 5))
    exact hG.up hCardBLe (by norm_num : 6 ≤ 11)
  have hMain := hLocMap E (G^[11] s) ((g - k) * (𝒞.k₁ + 1)) ((g - k) * b) (Base 𝒞 E.τ ⊕ BoxIndex 𝓗 k) 𝒞.θ (Fin k → 𝓗.E)
    ((Fin g → 𝓗.E) × 𝒞.Φ) w₁ (Λ.point ∘ .inl) Λ.u Λ.target T hGraded hCardSumBound (funext hWInl) ⟨a₀, hRepr.one⟩ hu hTargetNe
    (valuation_bound_mono4 hKSApplied (hG.le_growth_iterate 11 s)) F x' (hF.trans (hG.le_growth_iterate 11 s)) hW1Rel
  rcases hMain with hex | hineq
  · left
    refine exceptional_mono hex ?_
    rw [hIterSucc]
    exact hG' 12 (by norm_num)
  right
  have hPointInl : x' ∘ (Λ.point ∘ Sum.inl) = x ∘ Sum.inl := rfl
  have hTargetEq : x' ∘ Λ.target = fun q : (Fin g → 𝓗.E) × 𝒞.Φ =>
      (fun E' => aeval x (𝓗.D E')) q.1 * ((fun f' => aeval x (𝒞.W f')) ^ (g - k)) q.2 := by
    funext q
    change aeval X₀ (rename Sum.inl (𝓗.D q.1 * 𝒞.W q.2 ^ (g - k))) / aeval X₀ 1 = _
    rw [map_one, div_one, aeval_rename, map_mul, map_pow]
    rfl
  have hEvalD : aeval X₀ (rename Sum.inl (𝓗.D E₀)) = aeval x (𝓗.D E₀) := by
    rw [aeval_rename]
    rfl
  have hXUEq : ∀ I, x' (Λ.u I) = aeval x (𝓗.D E₀) / aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) * π I := by
    intro I
    have hEvalW : aeval W₀ (rename Sum.inl (𝓗.D E₀) ^ k * pivotMinorDet 𝓗 a₀ E₀ col σ ^ (g - k) *
        partnerDeterminant 𝓗 a₀ col I - pivotMinorDet 𝓗 a₀ E₀ col σ * augmentedDeterminant 𝓗 a₀ E₀ col σ I) = 0 := by
      have hFrameEvalW : aeval W₀ (partnerDeterminant 𝓗 a₀ col I) =
          P⁻¹ ^ k * (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det := by
        have h' : aeval W₀ (partnerDeterminant 𝓗 a₀ col I) = minorDet (fun e (q : E.τ × 𝓗.E) =>
            𝓗.relationPairing w a₀ (fun l => shiftDerivation q.1 (w l)) e q.2) col I :=
          aeval_partnerDeterminant 𝓗 a₀ col w (fun t l => shiftDerivation t (w l)) I
        rw [h']
        show (Matrix.of fun i j => 𝓗.relationPairing w a₀ (fun l => shiftDerivation (col j).1 (w l)) (I i) (col j).2).det = _
        have hm : (Matrix.of fun i j => 𝓗.relationPairing w a₀ (fun l => shiftDerivation (col j).1 (w l)) (I i) (col j).2) =
            P⁻¹ • Matrix.of fun a b => ∑ j, C (I a) j * A j (col b) := by
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
          exact hSolve (I a) (col b)
        rw [hm, det_smul, Fintype.card_fin]
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, hDEval, hPivotDet, hFrameEvalW, hMinorEval, ← hSigmaAux I, sub_eq_zero]
      have hPowInvCancel : P ^ k * P⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD, one_pow]
      linear_combination ((pivotMinor A col σ).det ^ (g - k) *
        (Matrix.of fun a b => ∑ j, C (I a) j * A j (col b)).det) * hPowInvCancel
    have hrel := hspec _ hEvalW
    rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, sub_eq_zero, hEvalD] at hrel
    have hFrameEvalX : aeval X₀ (partnerDeterminant 𝓗 a₀ col I) = π I := aeval_partnerDeterminant 𝓗 a₀ col x v I
    rw [hFrameEvalX] at hrel
    have hN' : aeval X₀ (augmentedDeterminant 𝓗 a₀ E₀ col σ I) = aeval x (𝓗.D E₀) ^ k *
        aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) ^ (g - k) * π I / aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ) := by
      rw [eq_div_iff hPivotNeZero, hrel]
      ring
    change aeval X₀ (rename Sum.inl (𝓗.D E₀) * augmentedDeterminant 𝓗 a₀ E₀ col σ I) /
      aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ ^ (g - k) * rename Sum.inl (𝓗.D E₀) ^ k) = _
    rw [map_mul, map_mul, map_pow, map_pow, hEvalD, hN']
    field_simp <;> ring
  have hLogHeightU : logHeight (x' ∘ Λ.u) = logHeight π := by
    have h : x' ∘ Λ.u = (aeval x (𝓗.D E₀) / aeval X₀ (pivotMinorDet 𝓗 a₀ E₀ col σ)) • π := funext fun I => hXUEq I
    rw [h, logHeight_smul_eq_logHeight _ (div_ne_zero hPx hPivotNeZero)]
  have hLogHeightTarget : logHeight (x' ∘ Λ.target) = logHeight (fun E' => aeval x (𝓗.D E')) +
      ((g - k : ℕ) : ℝ) * logHeight (fun f' => aeval x (𝒞.W f')) := by
    rw [hTargetEq, logHeight_fun_mul_eq (x := fun E' => aeval x (𝓗.D E')) (y := (fun f' => aeval x (𝒞.W f')) ^ (g - k))
      (fun h => hPx (congrFun h E₀)) (fun h => pow_ne_zero (g - k) hWx (congrFun h f)), logHeight_pow]
  rw [hLogHeightTarget, hLogHeightU, hPointInl] at hineq
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have hnum : 0 ≤ logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)| := by
    have := logHeight_nonneg π
    have := logHeight_nonneg (x ∘ Sum.inl)
    linarith
  have hHeightRatioLe : (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((G^[11] s : ℕ) + 1 : ℝ) ≤
      (logHeight π + logHeight (x ∘ Sum.inl) + Real.log |(discr F : ℝ)|) / ((s : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hnum (by positivity)
    have := hG.le_growth_iterate 11 s
    exact_mod_cast Nat.add_le_add_right this 1
  have hC : ((G (G^[11] s) : ℕ) : ℝ) ≤ (G' s : ℝ) := by
    rw [hIterSucc]
    exact_mod_cast hG' 12 (by norm_num)
  have hcast : ((g - k : ℕ) : ℝ) = (g : ℝ) - k := Nat.cast_sub hk
  rw [Nat.cast_mul, hcast] at hineq
  push_cast at hineq
  linarith [hineq, hHeightRatioLe, hC]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ConeHeightReduction

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

public theorem boxKernelLowerBound : ConeHeightReduction :=
  ConeHeightReduction.boxGapReduction_of_kernel_specialisation ConeHeightReduction.kernel_minor_statement_holds ConeHeightReduction.specialisation_extend_ratios

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
