/- Reading edition
Defines patch coordinate matrices and logarithmic derivatives of coordinate ratios, proves
supporting matrix and derivation identities, and assembles model derivation data from
determinant and Jacobian formulas.
-/

module
public import P.AbelianHeights.M.MinorRatioStatements
public import P.AbelianHeights.P.PrincipalOpenLocalization

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists

open MvPolynomial SlotRelation Matrix ArithmeticCore.VarietyChartAndMorphismExistence LogChartPatching

def patchLogDerivative {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}
    {k : Type} [Field k] {ρ : F.GradedReduction2 k} {h : R} {T : Type} [CommRing T] [Algebra ρ.Red T]
    (P : LocalPatch ρ h T) (b : Fin g) (c : F.Source2) : ratioAlgebra (adjoinInverse K h) F.coord :=
  letI := P.algebra
  P.dualNumberDatum.baseDeriv b (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c) *
    ((coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹ : (ratioAlgebra (adjoinInverse K h) F.coord)ˣ)

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ScaledDerivationSetup R K g}

private theorem det_update_row_eq_sum_single {L : Type} [CommRing L] (M : Matrix (Fin g) (Fin g) L) (a : Fin g)
    (x : Fin g → L) : (M.updateRow a x).det = ∑ j, x j * (M.updateRow a (Pi.single j 1)).det := by
  rw [det_eq_sum_mul_adjugate_row _ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [adjugate_apply, updateRow_idem, updateRow_self]

private theorem is_unit_loss_weight2 {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : PolynomialFrameModel F B)
    (a : Fin g) : IsUnit (π.lossWeight a) := by
  unfold PolynomialFrameModel.lossWeight firstOrScalar
  split_ifs
  exacts [isUnit_one, π.minorUnit]

def patchCoordMatrix {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : PolynomialFrameModel F B) :
    Matrix (Fin g) (Fin g) K :=
  fun a j => π.polynomial2.scaledCofactor π.base a j / algebraMap B K (π.lossWeight a)

private theorem algebraMap_minorRatio_eq_sum {B E : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : PolynomialFrameModel F B) (ι : E → F.Target5) (e : E) (a : Fin g) :
    algebraMap B K (minorRatio2 π ι e a) = ∑ j, patchCoordMatrix π a j * F.coordinates2 (ι e) j := by
  obtain ⟨u, hu⟩ := is_unit_loss_weight2 π a
  have hw : algebraMap B K (Ring.inverse (π.lossWeight a)) = (algebraMap B K (π.lossWeight a))⁻¹ := by
    rw [← hu, Ring.inverse_unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  have hm : algebraMap R K (F.minor (Function.update π.base a (ι e))) = π.polynomial2.volume *
      ((Matrix.of fun i j => F.coordinates2 (π.base i) j).updateRow a (F.coordinates2 (ι e))).det := by
    rw [IsScalarTower.algebraMap_apply R B K, ← π.minorEq, π.polynomial2.rootSpec, π.coordinatesEq]
    congr 2
    ext i j
    by_cases hi : i = a
    · subst hi
      simp
    · simp [hi]
  rw [minorRatio2, map_mul, hw, ← IsScalarTower.algebraMap_apply, hm, det_update_row_eq_sum_single,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [patchCoordMatrix, ChartDerivationData.scaledCofactor, π.coordinatesEq]
  ring

private theorem sum_derivation_apply13 {B S ι : Type} [CommRing B] [CommRing S] [Algebra B S]
    (s : Finset ι) (f : ι → Derivation B S S) (z : S) : (∑ j ∈ s, f j) z = ∑ j ∈ s, f j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

private theorem patch_derivation_apply {k : Type} [Field k] {ρ : F.GradedReduction2 k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : LocalPatch ρ h T) (a : Fin g) (z : ratioAlgebra (adjoinInverse K h) F.coord) :
    (letI := P.algebra; (P.dualNumberDatum.baseDeriv a z : K)) = ∑ j, patchCoordMatrix P.patch a j * F.deriv j z := by
  letI := P.algebra
  have h1 := P.standard.2.2.2.2.2.2 a z
  have hw : algebraMap (adjoinInverse K h) K (P.patch.lossWeight a) ≠ 0 := ((is_unit_loss_weight2 P.patch a).map _).ne_zero
  simp only [ChartDerivationData.field, sum_derivation_apply13, Derivation.smul_apply,
    P.patch.deriv_eq, smul_eq_mul] at h1
  simp only [patchCoordMatrix, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [eq_div_iff hw, mul_comm, h1]

private theorem derivation_mem_adjoin {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation ℤ S S) (s : Set S) (hb : ∀ b, D (algebraMap B S b) ∈ Algebra.adjoin B s)
    (hs : ∀ x ∈ s, D x ∈ Algebra.adjoin B s) : ∀ z ∈ Algebra.adjoin B s, D z ∈ Algebra.adjoin B s := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap b => exact hb b
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private def restrictDerivation {B : Type} [CommRing B] [Algebra B K] (A : Subalgebra B K)
    (D : Derivation ℤ K K) (hA : ∀ z ∈ A, D z ∈ A) : Derivation ℤ A A where
  toFun z := ⟨D (z : K), hA _ z.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' n x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [D.leibniz])

private theorem congruence_conj_cancel {L : Type} [Field L] (A M N v : Matrix (Fin g) (Fin g) L)
    (hN : N = M * Aᵀ) (hDetUnit16 : IsUnit N.det) : Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = v := by
  have h1 : Aᵀ * (N⁻¹ * M) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, ← hN, nonsing_inv_mul _ hDetUnit16]
  calc Aᵀ * (N⁻¹ * (M * v * Mᵀ) * (N⁻¹)ᵀ) * A = (Aᵀ * (N⁻¹ * M)) * v * (Aᵀ * (N⁻¹ * M))ᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = v := by rw [h1]; simp

private theorem dot_mulVec_transpose {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec,
    mulVec_mulVec, Matrix.mul_assoc]

private theorem double_sum_transpose {L : Type} [CommRing L] (A v : Matrix (Fin g) (Fin g) L)
    (x y : Fin g → L) : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) := by
  have h1 : ∑ a, ∑ b, v a b * ((∑ l, A b l * x l) * (∑ j, A a j * y j)) =
      (A *ᵥ y) ⬝ᵥ (v *ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ j, ∑ l, (Aᵀ * v * A) j l * (x l * y j) = y ⬝ᵥ ((Aᵀ * v * A) *ᵥ x) := by
    simp only [dotProduct, mulVec]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2, dot_mulVec_transpose]

private theorem log_derivative_quotient {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    (D : Derivation B S S) (u u' : Sˣ) :
    D u * ↑u⁻¹ - D u' * ↑u'⁻¹ = D (↑u * ↑u'⁻¹) * (↑u' * ↑u⁻¹) := by
  have h1 : D (↑u'⁻¹ : S) = -(↑u'⁻¹ : S) ^ 2 * D u' := by
    have := D.leibniz_of_mul_eq_one (a := (↑u'⁻¹ : S)) (b := ↑u') (by simp)
    simpa [smul_eq_mul] using this
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul]
  have hu : (u : S) * ↑u⁻¹ = 1 := u.mul_inv
  have hu' : (u' : S) * ↑u'⁻¹ = 1 := u'.mul_inv
  linear_combination (D u' * ↑u'⁻¹ * (↑u * ↑u⁻¹) - D u * ↑u⁻¹) * hu' + (D u' * ↑u'⁻¹) * hu

private theorem patchLogDerivative_eq_sum {k : Type} [Field k] {ρ : F.GradedReduction2 k} {h : R} {T : Type} [CommRing T]
    [Algebra ρ.Red T] (P : LocalPatch ρ h T) (b : Fin g) (c : F.Source2) :
    (patchLogDerivative P b c : K) = ∑ l, patchCoordMatrix P.patch b l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin)) := by
  letI := P.algebra
  show (P.dualNumberDatum.baseDeriv b (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c) : K) *
    (F.coord F.origin / F.coord c) = _
  rw [patch_derivation_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  show patchCoordMatrix P.patch b l * F.deriv l (F.coord c / F.coord F.origin) * (F.coord F.origin / F.coord c) = _
  rw [div_eq_mul_inv _ (F.coord c / F.coord F.origin), inv_div]
  ring

theorem model_derivation_of_det_and_deriv (h₁ : MinorRatioDetIdentity) (h₂ : DerivationJacobianFormula) : ModelDerivationExists := by
  intro R K E Θ _ _ _ _ g F ι Λ k _ ρ h T _ _ _ _ P hg hh ⟨o, ho⟩ hProp
  letI := P.algebra
  refine ⟨{ η := minorRatio2 P.patch ι, det_eq := ?_, ℓ := patchLogDerivative P, sub_mem := ?_, stageBound2 := ?_ }, rfl⟩
  · intro I
    rw [hProp.2.1 I]
    exact h₁ R K g F (adjoinInverse K h) P.patch hg (ι ∘ I)
  · intro b c c'
    have hlc := P.standard.2.2.1
    have key := log_derivative_quotient (P.dualNumberDatum.baseDeriv b) (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)
      (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c')
    change P.dualNumberDatum.red (patchLogDerivative P b c) - P.dualNumberDatum.red (patchLogDerivative P b c') ∈ P.dualNumberDatum.overlap c c'
    rw [← map_sub, show patchLogDerivative P b c - patchLogDerivative P b c' = _ from key, map_mul]
    refine Subalgebra.mul_mem _ ?_ ?_
    · have hx : ((coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c : ratioAlgebra (adjoinInverse K h) F.coord) *
          ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c')⁻¹) ∈ P.dualNumberDatum.baseAlg c' := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c, by simp⟩
      convert P.dualNumberDatum.chart_le_overlap_right c c' (P.dualNumberDatum.field_mem_chart b c' _ (P.dualNumberDatum.good_of_mem c' _ hx)) using 1
      exact (P.dualNumberDatum.field_red b _).symm
    · have hy : ((coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c' : ratioAlgebra (adjoinInverse K h) F.coord) *
          ↑(coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹) ∈ P.dualNumberDatum.baseAlg c := by
        rw [hlc]
        exact Algebra.subset_adjoin ⟨c', by simp⟩
      exact P.dualNumberDatum.chart_le_overlap_left c c' (P.dualNumberDatum.good_of_mem c _ hy)
  · intro f i
    obtain ⟨v, d, hd₁, hd₂, hd₃, hdProp, hVectorSpec⟩ := hProp.2.2 f i
    have hle : adjoinInverse K (F.den o) ≤ adjoinInverse K h := (principalOpenLocalizes_holds R K F.injective h hh).2 _ ho
    have hJacNe : algebraMap R K (F.jacobian f) ≠ 0 := fun e =>
      ρ.jacobian_ne_zero f (by rw [F.injective (e.trans (map_zero _).symm), map_zero])
    have hbase : ∀ c (b : adjoinInverse K h), d c (algebraMap (adjoinInverse K h) K b) =
        algebraMap (adjoinInverse K h) K ((P.patch.polynomialJacobianCoords f).part i b) :=
      fun c => h₂ R K g F (adjoinInverse K h) P.patch f i (d c) hJacNe (hd₁ c)
    have hsub : ∀ c, ∀ w ∈ chart2 (adjoinInverse K (F.den o)) F.coord c, w ∈ chart2 (adjoinInverse K h) F.coord c := by
      intro c w hw
      induction hw using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a', rfl⟩ := hx
        exact coord_div_coord_mem_chart F.coord a' c
      | algebraMap b => exact Subalgebra.algebraMap_mem (chart2 (adjoinInverse K h) F.coord c) (⟨b, hle b.2⟩ : adjoinInverse K h)
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    have hDerivChart : ∀ c a, d c (F.coord a / F.coord c) ∈ chart2 (adjoinInverse K h) F.coord c :=
      fun c a => hsub c _ (hd₂ o c a)
    have hDerivMem : ∀ c, ∀ z ∈ ratioAlgebra (adjoinInverse K h) F.coord, d c z ∈ ratioAlgebra (adjoinInverse K h) F.coord := by
      intro c
      refine derivation_mem_adjoin (B := adjoinInverse K h) (d c) _ (fun b => ?_) ?_
      · rw [hbase]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have e : F.coord a / F.coord b = F.coord a / F.coord c * (F.coord b / F.coord c)⁻¹ := by
          rw [inv_div, div_mul_div_cancel₀ (F.genericCoord_ne_zero c)]
        have hT : ∀ x y, F.coord x / F.coord y ∈ ratioAlgebra (adjoinInverse K h) F.coord := coord_ratio_mem_torus _ _
        have hD : ∀ x, d c (F.coord x / F.coord c) ∈ ratioAlgebra (adjoinInverse K h) F.coord :=
          fun x => chart_le_torus _ _ c (hDerivChart c x)
        have hI : (F.coord b / F.coord c)⁻¹ ∈ ratioAlgebra (adjoinInverse K h) F.coord := by
          rw [inv_div]
          exact hT c b
        show d c (F.coord a / F.coord b) ∈ ratioAlgebra (adjoinInverse K h) F.coord
        rw [e, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem (hT a c) (mul_mem (neg_mem (pow_mem hI 2)) (hD b))) (mul_mem hI (hD a))
    have hcoe : ∀ a c, (((coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin a *
        (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹ : (ratioAlgebra (adjoinInverse K h) F.coord)ˣ) :
          ratioAlgebra (adjoinInverse K h) F.coord) : K) = F.coord a / F.coord c := fun a c => by
      show F.coord a / F.coord F.origin * (F.coord F.origin / F.coord c) = _
      exact div_mul_div_cancel₀ (F.genericCoord_ne_zero _)
    have hChartExists : ∀ c, ∀ x ∈ chart2 (adjoinInverse K h) F.coord c, ∃ w ∈ chartRing2 (adjoinInverse K h)
        (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin) c, (w : K) = x := by
      intro c x hx
      have hChartLe : chart2 (adjoinInverse K h) F.coord c ≤ (chartRing2 (adjoinInverse K h)
          (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin) c).map (ratioAlgebra (adjoinInverse K h) F.coord).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩, hcoe a c⟩
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.1 (hChartLe hx)
      exact ⟨w, hw, rfl⟩
    let d' : F.Source2 → Derivation ℤ (ratioAlgebra (adjoinInverse K h) F.coord) (ratioAlgebra (adjoinInverse K h) F.coord) :=
      fun c => restrictDerivation (ratioAlgebra (adjoinInverse K h) F.coord) (d c) (hDerivMem c)
    let baseMatrix : Matrix (Fin g) (Fin g) K := Matrix.of fun i j => F.coordinates2 (P.patch.base i) j
    let chartMatrix : Matrix (Fin g) (Fin g) (adjoinInverse K h) :=
      Matrix.of fun i a => minorRatio2 P.patch id (P.patch.base i) a
    have hDetUnit : IsUnit chartMatrix.det := by
      rw [h₁ R K g F (adjoinInverse K h) P.patch hg P.patch.base, ← P.patch.minorEq]
      exact P.patch.minorUnit
    have hMapEq2 : chartMatrix.map (algebraMap (adjoinInverse K h) K) = baseMatrix * (patchCoordMatrix P.patch)ᵀ := by
      ext i a
      simp only [Matrix.map_apply, Matrix.of_apply, chartMatrix, baseMatrix, Matrix.mul_apply, transpose_apply]
      rw [algebraMap_minorRatio_eq_sum]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hinv : (chartMatrix⁻¹).map (algebraMap (adjoinInverse K h) K) = (chartMatrix.map (algebraMap (adjoinInverse K h) K))⁻¹ := by
      refine (inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, mul_nonsing_inv _ hDetUnit, Matrix.map_one _ (map_zero _) (map_one _)]
    let adjMatrix : Matrix (Fin g) (Fin g) (adjoinInverse K h) := fun i i' =>
      ⟨F.coordinates2 (P.patch.base i) ⬝ᵥ v *ᵥ F.coordinates2 (P.patch.base i'), hle (hdProp o _ _)⟩
    have hX : adjMatrix.map (algebraMap (adjoinInverse K h) K) = baseMatrix * v * baseMatrixᵀ := by
      ext i i'
      show F.coordinates2 (P.patch.base i) ⬝ᵥ v *ᵥ F.coordinates2 (P.patch.base i') = _
      simp only [baseMatrix, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    let v' : Matrix (Fin g) (Fin g) (adjoinInverse K h) := chartMatrix⁻¹ * adjMatrix * (chartMatrix⁻¹)ᵀ
    have hv' : (patchCoordMatrix P.patch)ᵀ * v'.map (algebraMap (adjoinInverse K h) K) * patchCoordMatrix P.patch = v := by
      have hMapDetUnit : IsUnit (chartMatrix.map (algebraMap (adjoinInverse K h) K)).det := by
        have := hDetUnit.map (algebraMap (adjoinInverse K h) K)
        rw [RingHom.map_det] at this
        exact this
      rw [show v'.map (algebraMap (adjoinInverse K h) K) = (chartMatrix.map (algebraMap (adjoinInverse K h) K))⁻¹ *
          (baseMatrix * v * baseMatrixᵀ) * ((chartMatrix.map (algebraMap (adjoinInverse K h) K))⁻¹)ᵀ by
        simp only [v', Matrix.map_mul, transpose_map, hinv, hX]]
      rw [hMapEq2] at hMapDetUnit ⊢
      exact congruence_conj_cancel _ baseMatrix _ v rfl hMapDetUnit
    have hℓ := patchLogDerivative_eq_sum P
    refine ⟨v', d', fun c b => Subtype.ext (hbase c b), fun c z hz => ?_, fun c z => ?_, fun a e e' => ?_⟩
    · change z ∈ P.dualNumberDatum.baseAlg c at hz
      change d' c z ∈ P.dualNumberDatum.baseAlg c
      rw [P.standard.2.2.1] at hz ⊢
      refine derivation_mem_adjoin (d' c) _ (fun b => ?_) ?_ z hz
      · rw [show d' c (algebraMap _ _ b) = algebraMap _ _ ((P.patch.polynomialJacobianCoords f).part i b) from
          Subtype.ext (hbase c b)]
        exact Subalgebra.algebraMap_mem _ _
      · rintro _ ⟨a, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hChartExists c _ (hDerivChart c a)
        have hDerivCoord : d' c ((coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin a *
            (coordRatioUnit (adjoinInverse K h) F.genericCoord_ne_zero F.origin c)⁻¹ : (ratioAlgebra (adjoinInverse K h) F.coord)ˣ) :
              ratioAlgebra (adjoinInverse K h) F.coord) = w := by
          refine Subtype.ext ?_
          show d c _ = _
          rw [hwz]
          exact congrArg (d c) (hcoe a c)
        rw [hDerivCoord]
        exact hw
    · apply Subtype.ext
      have hOriginEq : P.dualNumberDatum.origin = F.origin := P.standard.2.2.2.2.2.1
      show d c (z : K) = ((d' P.dualNumberDatum.origin z - ∑ a, ∑ b,
        v' a b • (patchLogDerivative P b c * P.dualNumberDatum.baseDeriv a z) : ratioAlgebra (adjoinInverse K h) F.coord) : K)
      rw [hOriginEq, hd₃ c z]
      push_cast
      congr 1
      rw [← hv', ← double_sum_transpose]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      show _ = algebraMap (adjoinInverse K h) K (v' a b) * ((patchLogDerivative P b c : K) * (P.dualNumberDatum.baseDeriv a z : K))
      rw [hℓ b c, patch_derivation_apply]
      rfl
    · have hη : ∀ e, (algebraMap (adjoinInverse K h) K) ∘ minorRatio2 P.patch ι e =
          patchCoordMatrix P.patch *ᵥ F.coordinates2 (ι e) :=
        fun e => funext fun a => algebraMap_minorRatio_eq_sum P.patch ι e a
      have hMulVec : ∀ w : Fin g → adjoinInverse K h, (algebraMap (adjoinInverse K h) K) ∘ (v' *ᵥ w) =
          v'.map (algebraMap (adjoinInverse K h) K) *ᵥ ((algebraMap (adjoinInverse K h) K) ∘ w) :=
        fun w => funext fun a => RingHom.map_mulVec _ _ _ _
      apply P.patch.injective
      show algebraMap (adjoinInverse K h) K (2 ^ g * algebraMap R (adjoinInverse K h) (Λ.t a) ^ 2 *
          (minorRatio2 P.patch ι e ⬝ᵥ v' *ᵥ minorRatio2 P.patch ι e')) =
        algebraMap (adjoinInverse K h) K (∑ c, algebraMap R (adjoinInverse K h) (Λ.R a e e' c) *
          (P.patch.polynomialJacobianCoords f).part i (algebraMap R (adjoinInverse K h) (Λ.t c)))
      rw [map_mul, map_mul, map_pow, map_pow, map_ofNat, RingHom.map_dotProduct, hMulVec, hη, hη,
        dot_mulVec_transpose, hv', ← IsScalarTower.algebraMap_apply, hVectorSpec a e e', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← hbase F.origin, ← IsScalarTower.algebraMap_apply]

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.atlasDataExists
