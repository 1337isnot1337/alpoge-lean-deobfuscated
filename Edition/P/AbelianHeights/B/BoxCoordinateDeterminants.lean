/- Reading edition
Expresses box coordinates as determinants with one replaced column, packages this column
replacement as a linear functional, and uses it to establish the atlas linear independence
statement.
-/

module
public import P.AbelianHeights.B.BoxCoordinateDeterminantFunctional
public import P.AbelianHeights.C.ChartNormBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open SlotRelation Matrix

namespace atlasLinearIndependence

variable {k : Type} [Field k] {𝒮 : ProductCompatibility k} {T A : Type} [CommRing T] [Algebra k T] [Field A]
  (M : ImportedModel 𝒮 T) (y : T →+* A)

def augmentedCoordinateDet (l : FunctionDualIndex 𝒮) (w : 𝒮.CoordDual → A) : A :=
  (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
    (j.elim 0 fun b => M.dualFormData.evalForm2 y (M.dualNumberDatum.derivVector (M.dualFormData.func (l.1 b)))) (l.2 i))
    none fun i => w (l.2 i)).det

def columnDetLinear (l : FunctionDualIndex 𝒮) : (𝒮.CoordDual → A) →ₗ[A] A where
  toFun := augmentedCoordinateDet M y l
  map_add' w w' := by
    simp only [augmentedCoordinateDet]
    rw [show (fun i => (w + w') (l.2 i)) = (fun i => w (l.2 i)) + fun i => w' (l.2 i) from rfl,
      det_updateCol_add]
  map_smul' c w := by
    simp only [augmentedCoordinateDet, RingHom.id_apply, smul_eq_mul]
    rw [show (fun i => (c • w) (l.2 i)) = c • fun i => w (l.2 i) from rfl, det_updateCol_smul]

@[simp] theorem columnDetLinear_apply (l : FunctionDualIndex 𝒮) (w : 𝒮.CoordDual → A) : columnDetLinear M y l w = augmentedCoordinateDet M y l w := rfl

theorem boxCoord_eq_columnDet (l : FunctionDualIndex 𝒮) (ω : M.dualNumberDatum.forms2) : y (augmentedFormDet M l ω) = augmentedCoordinateDet M y l (M.dualFormData.evalForm2 y ω) := by
  rw [boxCoord_eq_det_updateCol, RingHom.map_det, augmentedCoordinateDet]
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply, DifferentialReductionData.FormData.evalForm2]

theorem boxCoord_eq_columnDetLinear (l : FunctionDualIndex 𝒮) (ω : M.dualNumberDatum.forms2) :
    y (augmentedFormDet M l ω) = columnDetLinear M y l (M.dualFormData.evalForm2 y ω) := by
  rw [columnDetLinear_apply, boxCoord_eq_columnDet]

end atlasLinearIndependence

open atlasLinearIndependence in
public theorem atlasLinearIndependence_holds : atlasLinearIndependence := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hP A _ x f I ξ ⟨a, y, hy, ⟨e, he⟩, β, hβ⟩ hRel
  obtain ⟨δ, hDeltaPos, ϖ, -, hϖ, hPl⟩ := hP.2 a
  have : Nontrivial (𝒜.Loc a) := y.domain_nontrivial
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom
    (f := (algebraMap (𝒜.Loc a) (𝒜.loc a).Total).comp (algebraMap k (𝒜.Loc a)))
    ((𝒜.loc a).dualNumberDatum.injective.comp (algebraMap k (𝒜.Loc a)).injective) p
  have : CharP A p := charP_of_injective_ringHom (f := y.comp (algebraMap k (𝒜.Loc a)))
    (y.comp (algebraMap k (𝒜.Loc a))).injective p
  simp only [map_mul] at hRel
  obtain ⟨hW, hD⟩ := mul_ne_zero_iff.mp hRel
  obtain ⟨Ψ, hPsiLinear, hPsiSpec⟩ := ArithmeticCore.AbelianHeights2.SlotRelation.projection_functionals_exist p _ _ _ _ _ _ _ _ (𝒜.loc a).dualNumberDatum
  obtain ⟨ω, hω⟩ := 𝒜.split a
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin 𝒮.dim → (𝒮.CoordDual → A) →ₗ[A] A, ∀ b v, Φ b v = ∑ L, v L * e (Ψ b (ω L)) :=
    ⟨fun b =>
      { toFun := fun v => ∑ L, v L * e (Ψ b (ω L))
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [mul_assoc, Finset.mul_sum] }, fun _ _ => rfl⟩
  have hPhiCoords : ∀ b ϑ, Φ b ((𝒜.loc a).dualFormData.evalForm2 y ϑ) = e (Ψ b ϑ) := by
    intro b ϑ
    conv_rhs => rw [hω ϑ, map_sum, map_sum]
    simp [hΦ, DifferentialReductionData.FormData.evalForm2, Algebra.smul_def, he]
  obtain ⟨w, hwDef⟩ : ∃ w : Fin 𝒮.dim → 𝒮.CoordDual → A, ∀ a', w a' = (𝒜.loc a).dualFormData.evalForm2 y (hDeltaPos f a') +
      ∑ i, ξ i • (𝒜.loc a).dualFormData.evalForm2 y (ϖ f i a') := ⟨_, fun _ => rfl⟩
  have hε : y ((𝒜.loc a).dualNumberDatum.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) ≠ 0 := by
    rw [(𝒜.loc a).hBaseCoord, map_pow, hy]
    exact pow_ne_zero p hW
  have hw : ∀ a' b, Φ b (w a') =
      if a' = b then y ((𝒜.loc a).dualNumberDatum.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) else 0 := by
    intro a' b
    simp [hwDef, map_sum, hPhiCoords, hPsiSpec _ _ _ (hϖ f).1, hPsiSpec _ _ _ ((hϖ f).2 _), he, apply_ite y]
  obtain ⟨c, hc⟩ : ∃ c : Fin 𝒮.dim → Fin 𝒮.dim → A, ∀ j b,
      c j b = y ((𝒜.loc a).dualNumberDatum.base ((η.loc a).η (I j) b)) ^ p := ⟨_, fun _ _ => rfl⟩
  have hLinRel : ∀ j l, x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i =
      columnDetLinear (𝒜.loc a) y l (∑ a', c j a' • w a') := by
    intro j l
    obtain ⟨h0, h1⟩ := hPl l f (I j)
    simp only [← hy, h0, h1, frameCombination, map_sum, map_mul, map_pow, boxCoord_eq_columnDetLinear, hc, hwDef, map_add,
      map_smul, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.linearIndependent_iff]
  intro lam hLam
  obtain ⟨shiftedSum, hShiftedDef⟩ : ∃ shiftedSum : 𝒮.CoordDual → A, shiftedSum = ∑ j, lam j • ∑ a', c j a' • w a' := ⟨_, rfl⟩
  have hShiftedZero : ∀ l, augmentedCoordinateDet (𝒜.loc a) y l shiftedSum = 0 := by
    intro l
    have h := congrFun hLam l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hLinRel, Pi.zero_apply] at h
    rw [← columnDetLinear_apply, hShiftedDef, map_sum]
    simpa only [map_smul, smul_eq_mul] using h
  have hShiftedSpan : shiftedSum ∈ Submodule.span A
      (Set.range fun b => (𝒜.loc a).dualFormData.evalForm2 y ((𝒜.loc a).dualNumberDatum.derivVector ((𝒜.loc a).dualFormData.func (β b)))) := by
    by_contra hn
    have hli : LinearIndependent A fun o : Option (Fin 𝒮.rank) => o.elim shiftedSum fun b =>
        (𝒜.loc a).dualFormData.evalForm2 y ((𝒜.loc a).dualNumberDatum.derivVector ((𝒜.loc a).dualFormData.func (β b))) :=
      linearIndependent_option.mpr ⟨hβ, hn⟩
    obtain ⟨γ, hγ⟩ := ArithmeticCore.AbelianHeights2.SlotRelation.exists_nonzero_det_of_linearIndependent A _ _ _ hli
    apply hγ
    have h := hShiftedZero (β, γ)
    rw [augmentedCoordinateDet] at h
    convert h using 2
    ext i j
    cases j <;> simp [updateCol_apply]
  have hPhiShifted : ∀ b, Φ b shiftedSum = 0 := fun b => LinearMap.mem_ker.mp <| (Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [hPhiCoords, hPsiLinear, map_zero]))) hShiftedSpan
  have hLamCZero : ∀ b, ∑ j, lam j * c j b = 0 := by
    intro b
    have h := hPhiShifted b
    simp only [hShiftedDef, map_sum, map_smul, hw, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h' : (∑ j, lam j * c j b) * y ((𝒜.loc a).dualNumberDatum.base (algebraMap 𝒮.Base _ (𝒮.jacobian f)) ^ p) = 0 := by
      rw [Finset.sum_mul]
      simpa only [mul_assoc] using h
    exact (mul_eq_zero.mp h').resolve_right hε
  have hDetNe : (Matrix.of fun j b => c j b).det ≠ 0 := by
    have hC : (Matrix.of fun j b => c j b) = (frobenius A p).mapMatrix
        ((y.comp (𝒜.loc a).dualNumberDatum.base).mapMatrix (Matrix.of fun i => (η.loc a).η (I i))) := by
      ext j b
      simp [hc, frobenius_def]
    rw [hC, ← RingHom.map_det, ← RingHom.map_det, (η.loc a).det_eq I, RingHom.comp_apply,
      (𝒜.loc a).hBaseCoord, hy, frobenius_def]
    exact pow_ne_zero p hD
  have hVecMulZero : lam ᵥ* (Matrix.of fun j b => c j b) = 0 := by
    ext b
    simpa [vecMul, dotProduct] using hLamCZero b
  intro j
  simpa using congrFun (Matrix.eq_zero_of_vecMul_eq_zero hDetNe hVecMulZero) j
