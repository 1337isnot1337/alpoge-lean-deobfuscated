/- Reading edition
Develops scalar extension and iterated fiber derivations for theta products, then uses
evaluation at the origin and nonzero minors to bound ranks of graded pieces.
-/

module
public import P.AbelianHeights.T.ThetaFiberDerivationFrameConstruction
public import P.AbelianHeights.E.ExtendedChartDerivationVanishing
public import P.AbelianHeights.T.ThetaProductLinearRelations
public import P.AbelianHeights.T.ThetaScalingAutomorphisms
public import P.Arithmetic.C.CofactorDerivationsAndChartJacobians
public import P.AbelianHeights.F.FiberFieldRestrictionAndDerivations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence

abbrev SiegelChartFractionField (g : ℕ) := FractionRing (SiegelChartAlgebra g)

abbrev fiberAlgebraOverBase (g : ℕ) : Algebra (SiegelChartFractionField g) (ThetaFiberFractionField g) := (baseFractionToFiberField g).toAlgebra

abbrev fiberModuleOverBase (g : ℕ) : Module (SiegelChartFractionField g) (ThetaFiberFractionField g) := (fiberAlgebraOverBase g).toModule

abbrev fiberSMulOverBase (g : ℕ) : SMul (SiegelChartFractionField g) (ThetaFiberFractionField g) := (fiberAlgebraOverBase g).toSMul

attribute [local instance 2000] fiberAlgebraOverBase fiberModuleOverBase fiberSMulOverBase

theorem base_smul_eq_mul (z : SiegelChartFractionField g) (x : ThetaFiberFractionField g) : z • x = baseFractionToFiberField g z * x := rfl

theorem ThetaCoefficientRingData.algebraMap_mem_base_field {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (T : ThetaCoefficientRingData g M c B) (b : B) : algebraMap B (ThetaFiberFractionField g) b ∈ baseFunctionField g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def thetaProducts (M m : ℕ) : Set (ThetaFiberFractionField g) :=
  Set.range fun β : Fin m → ThetaCharacteristic g M => ∏ j, fiberTheta M (β j)

abbrev thetaProductSpan (M m : ℕ) : Submodule (SiegelChartFractionField g) (ThetaFiberFractionField g) :=
  Submodule.span (SiegelChartFractionField g) (thetaProducts (g := g) M m)

theorem base_mul_mem_theta_product_span {M n : ℕ} {r z : ThetaFiberFractionField g} (hr : r ∈ baseFunctionField g)
    (hz : z ∈ thetaProductSpan (g := g) M n) : r * z ∈ thetaProductSpan (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem ThetaCoefficientRingData.gradedPiece_le_theta_product_span {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (T : ThetaCoefficientRingData g M c B) {m : ℕ} {x : ThetaFiberFractionField g} (hx : x ∈ gradedPiece B (fiberTheta (g := g) M) m) :
    x ∈ thetaProductSpan (g := g) M m := by
  have hmul : ∀ (a : ThetaCharacteristic g M) (n : ℕ) (z : ThetaFiberFractionField g), z ∈ thetaProductSpan (g := g) M n →
      fiberTheta M a * z ∈ thetaProductSpan (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu hWitness => rw [mul_add]; exact add_mem hu hWitness
    | smul r u _ hu => rw [base_smul_eq_mul, mul_left_comm]; exact base_mul_mem_theta_product_span ⟨r, rfl⟩ hu
  unfold gradedPiece at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := base_mul_mem_theta_product_span (T.algebraMap_mem_base_field r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : ThetaFiberFractionField g) ∈ thetaProducts (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu hWitness => exact add_mem hu hWitness
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu hWitness => rw [add_mul]; exact add_mem hu hWitness
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact base_mul_mem_theta_product_span (T.algebraMap_mem_base_field r) hu

theorem card_le_of_linear_independent_theta_products {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → ThetaFiberFractionField g} (hWitness : LinearIndependent (SiegelChartFractionField g) v)
    (hmem : ∀ i, v i ∈ thetaProductSpan (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, hbSubset, hbLinearIndependent, hb⟩ := exists_linearIndependent (SiegelChartFractionField g) (thetaProducts (g := g) M m)
  have key : ∀ t : Finset (ThetaFiberFractionField g), (t : Set (ThetaFiberFractionField g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => hbSubset (ht z.2)
    obtain ⟨q, hq, hrel⟩ := exists_relation_of_card_gt hM hm (by rw [Fintype.card_coe]; omega) β
    have hSumSmulZero : ∑ z : t, algebraMap (SiegelChartAlgebra g) (SiegelChartFractionField g) (q z) • (z : ThetaFiberFractionField g) = 0 := by
      have h := congrArg (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, algebraMap_basePullback_eq] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [base_smul_eq_mul, baseFractionToFiberField_algebraMap2, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : ThetaFiberFractionField g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ hSumSmulZero
    exact hq (funext fun z => IsFractionRing.injective (SiegelChartAlgebra g) (SiegelChartFractionField g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v hWitness b (by rintro _ ⟨i, rfl⟩; rw [hbLinearIndependent]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem clear_denominator_theta_product_span {M m : ℕ} {x : ThetaFiberFractionField g} (hx : x ∈ thetaProductSpan (g := g) M m) :
    ∃ q : SiegelChartAlgebra g, q ≠ 0 ∧ ∃ F : ExtendedChartAlgebra g, isFiberHomogeneous m F ∧
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F = baseToFiberField g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, scaledThetaGenerator M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using isFiberHomogeneous_prod Finset.univ _ fun j => isFiberHomogeneous_thetaCoordinates M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, isFiberHomogeneous_zero m, by simp⟩
  | add u v _ _ hu hWitness =>
    obtain ⟨q, hq, F, hF, hUEq9⟩ := hu
    obtain ⟨q', hq', F', hF', hFPrimeSpec⟩ := hWitness
    refine ⟨q * q', mul_ne_zero hq hq', basePullback g q' * F + basePullback g q * F', ?_, ?_⟩
    · simpa using ((isFiberHomogeneous_basePullback q').mul hF).add ((isFiberHomogeneous_basePullback q).mul hF')
    · rw [map_add, map_mul, map_mul, hUEq9, hFPrimeSpec, algebraMap_basePullback_eq, algebraMap_basePullback_eq, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, hUEq9⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := exists_base_fraction_repr (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, basePullback g a * F, by simpa using (isFiberHomogeneous_basePullback a).mul hF, ?_⟩
    rw [map_mul, hUEq9, algebraMap_basePullback_eq, base_smul_eq_mul, ← hab, map_mul]
    ring

section ScalarTower

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
  (P : ChartDerivationData B (ThetaCharacteristic g M) g (fiberTheta (g := g) M))
  (hd : ∀ j f, P.deriv j f = fiberFieldDerivation j f) (hcov : P.coordinates2 = scaledThetaGradientEntry M)
  (hvol : P.volume = scaledBaseCoordinateSquare g c)

include hcov hvol in
theorem deflatedFiber_mem_base_field (E : Fin g → ThetaCharacteristic g M) (i j : Fin g) :
    P.scaledCofactor E i j ∈ baseFunctionField g := by
  rw [ChartDerivationData.scaledCofactor, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (baseToFiberField_mem_baseFunctionField _)) (det_mem_subfield3 _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact baseToFiberField_mem_baseFunctionField _

include hd in
theorem field_eq_sum_fiber_derivations (E : Fin g → ThetaCharacteristic g M) (i : Fin g) (x : ThetaFiberFractionField g) :
    P.field E i x = ∑ j, P.scaledCofactor E i j * fiberFieldDerivation j x := by
  simp [ChartDerivationData.field, hd]

include hd hcov hvol in
theorem field_mem_regular_subring (E : Fin g → ThetaCharacteristic g M) (i : Fin g) {x : ThetaFiberFractionField g}
    (hx : x ∈ chartRegularSubring g) : P.field E i x ∈ chartRegularSubring g := by
  rw [field_eq_sum_fiber_derivations P hd]
  exact sum_mem fun j _ => mul_mem (restrictFraction_of_mem_base (deflatedFiber_mem_base_field P hcov hvol E i j)).1
    (fiberDerivation_mem_regular j hx)

include hd in
theorem field_base_mul (E : Fin g → ThetaCharacteristic g M) (i : Fin g) {r : ThetaFiberFractionField g} (hr : r ∈ baseFunctionField g)
    (x : ThetaFiberFractionField g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (baseFractionToFiberField g z) = 0 := by simp [field_eq_sum_fiber_derivations P hd, fiber_derivation_base_fraction_zero]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem minor_mul_fiber_derivation (E : Fin g → ThetaCharacteristic g M) (j : Fin g) (x : ThetaFiberFractionField g) :
    algebraMap B (ThetaFiberFractionField g) (P.minor E) * fiberFieldDerivation j x = ∑ i, P.coordinates2 (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.coordinates2 (E i) j with hA
  have key : ∀ k, ∑ i, P.coordinates2 (E i) j * P.scaledCofactor E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (ThetaFiberFractionField g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ChartDerivationData.scaledCofactor, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [field_eq_sum_fiber_derivations P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.rootSpec]
  rfl

def iteratedFrameDerivation (E : Fin g → ThetaCharacteristic g M) (l : List (Fin g)) (x : ThetaFiberFractionField g) : ThetaFiberFractionField g :=
  l.foldr (fun i h => P.field E i h) x

theorem iteratedFrameDerivation_append_single (E : Fin g → ThetaCharacteristic g M) (l : List (Fin g)) (i : Fin g)
    (x : ThetaFiberFractionField g) : iteratedFrameDerivation P E (l ++ [i]) x = iteratedFrameDerivation P E l (P.field E i x) := by
  simp [iteratedFrameDerivation, List.foldr_append]

theorem iteratedFrameDerivation_sum (E : Fin g → ThetaCharacteristic g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → ThetaFiberFractionField g) : iteratedFrameDerivation P E l (∑ k ∈ s, f k) = ∑ k ∈ s, iteratedFrameDerivation P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem iteratedFrameDerivation_base_mul (E : Fin g → ThetaCharacteristic g M) (l : List (Fin g)) {r : ThetaFiberFractionField g}
    (hr : r ∈ baseFunctionField g) (x : ThetaFiberFractionField g) : iteratedFrameDerivation P E l (r * x) = r * iteratedFrameDerivation P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (field_base_mul P hd E i hr _)

include hd hcov hvol in
theorem iteratedFrameDerivation_mem_regular (E : Fin g → ThetaCharacteristic g M) (l : List (Fin g)) {x : ThetaFiberFractionField g}
    (hx : x ∈ chartRegularSubring g) : iteratedFrameDerivation P E l x ∈ chartRegularSubring g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact field_mem_regular_subring P hd hcov hvol E i ih

include hd hcov hvol in
theorem fiber_derivatives_preserve_vanishing {E : Fin g → ThetaCharacteristic g M} (hμ : algebraMap B (ThetaFiberFractionField g) (P.minor E) ≠ 0)
    (hMuAux9 : algebraMap B (ThetaFiberFractionField g) (P.minor E) ∈ baseFunctionField g) {h : ThetaFiberFractionField g} (hh : h ∈ chartRegularSubring g)
    (hV : ∀ l, restrictFraction (iteratedFrameDerivation P E l h) = 0) (l : List (Fin g)) :
    iteratedFiberDerivation l h ∈ chartRegularSubring g ∧ ∀ l', restrictFraction (iteratedFrameDerivation P E l' (iteratedFiberDerivation l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨fiberDerivation_mem_regular j hz, fun l' => ?_⟩
    set μ := algebraMap B (ThetaFiberFractionField g) (P.minor E)
    have hScaledCoeffMem : ∀ i, μ⁻¹ * P.coordinates2 (E i) j ∈ baseFunctionField g := fun i =>
      mul_mem (inv_mem hMuAux9) (by rw [hcov]; exact baseToFiberField_mem_baseFunctionField _)
    have hmem : ∀ i, iteratedFrameDerivation P E l' (P.field E i (iteratedFiberDerivation l h)) ∈ chartRegularSubring g := fun i =>
      iteratedFrameDerivation_mem_regular P hd hcov hvol E l' (field_mem_regular_subring P hd hcov hvol E i hz)
    have hFieldExpansion : fiberFieldDerivation j (iteratedFiberDerivation l h) = ∑ i, (μ⁻¹ * P.coordinates2 (E i) j) * P.field E i (iteratedFiberDerivation l h) := by
      rw [← inv_mul_cancel_left₀ hμ (fiberFieldDerivation j _), minor_mul_fiber_derivation P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show restrictFraction (iteratedFrameDerivation P E l' (fiberFieldDerivation j (iteratedFiberDerivation l h))) = 0
    rw [hFieldExpansion, iteratedFrameDerivation_sum, Finset.sum_congr rfl fun i _ => iteratedFrameDerivation_base_mul P hd E l' (hScaledCoeffMem i) _,
      restrictFraction_sum _ _ fun i _ => mul_mem (restrictFraction_of_mem_base (hScaledCoeffMem i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [restrictFraction_mul (restrictFraction_of_mem_base (hScaledCoeffMem i)).1 (hmem i), ← iteratedFrameDerivation_append_single, hW,
      mul_zero]

theorem gradedPiece_frame_derivation_control (E : Fin g → ThetaCharacteristic g M) (c₀ : ThetaCharacteristic g M) {m : ℕ}
    {s : ThetaFiberFractionField g} (hs : s ∈ gradedPiece B (fiberTheta (g := g) M) m) (l : List (Fin g)) :
    fiberTheta M c₀ ^ (m + 2 * l.length) * iteratedFrameDerivation P E l (s / fiberTheta M c₀ ^ m) ∈
      gradedPiece B (fiberTheta (g := g) M) (m + 2 * l.length) := by
  have hy := fiber_theta_ne_zero (g := g) M
  induction l with
  | nil =>
    show fiberTheta M c₀ ^ (m + 2 * 0) * (s / fiberTheta M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.scaled_field_div_mem_graded_piece hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem theta_span_vanishing_of_frame_jets {E : Fin g → ThetaCharacteristic g M}
    (hμ : algebraMap B (ThetaFiberFractionField g) (P.minor E) ≠ 0) (hMuAux9 : algebraMap B (ThetaFiberFractionField g) (P.minor E) ∈ baseFunctionField g)
    {c₀ : ThetaCharacteristic g M} (hc₀ : thetaGenerator M c₀ ≠ 0) {m : ℕ} {s : ThetaFiberFractionField g} (hs : s ∈ thetaProductSpan (g := g) M m)
    (h : ∀ l, restrictFraction (fiberTheta M c₀ ^ (m + 2 * l.length) *
      iteratedFrameDerivation P E l (s / fiberTheta M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := clear_denominator_theta_product_span hs
  set y₀ := fiberTheta (g := g) M c₀ with hy₀
  have hMemGroup : y₀ ∈ chartRegularSubring g := algebraMap_mem_chartRegularSubring _
  have hInvMemGroup : y₀⁻¹ ∈ chartRegularSubring g := ⟨1, scaledThetaGenerator M c₀, by rwa [restrict_thetaCoordinates],
    by rw [map_one]; exact inv_mul_cancel₀ (fiber_theta_ne_zero M c₀)⟩
  have hfz : s / y₀ ^ m ∈ chartRegularSubring g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, basePullback g q, by rwa [restrict_basePullback], by rw [algebraMap_basePullback_eq, hFs, mul_comm]⟩
      (pow_mem hInvMemGroup m)
  have hV : ∀ l, restrictFraction (iteratedFrameDerivation P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [restrictFraction_mul (pow_mem hMemGroup _) (iteratedFrameDerivation_mem_regular P hd hcov hvol E l hfz), hy₀, fiberTheta,
      ← map_pow, restrictFraction_algebraMap, map_pow, restrict_thetaCoordinates] at h1
    exact (mul_eq_zero.1 h1).resolve_left (baseToFiberField_ne_zero (pow_ne_zero _ hc₀))
  have e : algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) F = (baseToFiberField g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (fiber_theta_ne_zero M c₀))]
  have hqz : baseToFiberField g q ∈ chartRegularSubring g := algebraMap_mem_chartRegularSubring (basePullback g q)
  have hF0 : F = 0 := eq_zero_of_homogeneous_words_vanish hF fun l => by
    have h2 := restrict_iterated_mul_eq_zero (mul_mem hqz (pow_mem hMemGroup m)) hfz
      (fun l => (fiber_derivatives_preserve_vanishing P hd hcov hvol hμ hMuAux9 hfz hV l).2 []) l
    rw [← e, iteratedFiberDerivation_algebraMap, restrictFraction_algebraMap] at h2
    exact base_to_fiber_field_injective (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (baseToFiberField_ne_zero hq)

end ScalarTower

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]

def ThetaCoefficientRingData.regularCoefficientAlgebra (T : ThetaCoefficientRingData g M c B) : Subalgebra B (ThetaFiberFractionField g) where
  carrier := {x | x ∈ chartRegularSubring g ∧ restrictFraction x ∈ Set.range (algebraMap B (ThetaFiberFractionField g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [restrictFraction_mul hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [restrictFraction_add hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := restrictFraction_of_mem_base (T.algebraMap_mem_base_field b)
    exact ⟨h1, b, h2.symm⟩

theorem ThetaCoefficientRingData.gradedPiece_le_regularCoeffAlgebra (T : ThetaCoefficientRingData g M c B) (n : ℕ) :
    gradedPiece B (fiberTheta (g := g) M) n ≤ Subalgebra.toSubmodule T.regularCoefficientAlgebra := by
  have hy : ∀ a, fiberTheta (g := g) M a ∈ T.regularCoefficientAlgebra := fun a =>
    ⟨algebraMap_mem_chartRegularSubring _, T.null a, by
      rw [fiberTheta, restrictFraction_algebraMap, restrict_thetaCoordinates, T.mapNull]⟩
  induction n with
  | zero => rw [gradedPiece, pow_zero, Submodule.one_le]; exact T.regularCoefficientAlgebra.one_mem
  | succ n ih =>
    rw [gradedPiece, pow_succ', Submodule.mul_le]
    exact fun u hu v hWitness => T.regularCoefficientAlgebra.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.regularCoefficientAlgebra)).2 (Set.range_subset_iff.2 hy) hu) (ih hWitness)

theorem ThetaCoefficientRingData.card_le_of_independent_gradedPiece (hM : 0 < M) (h2 : 2 ∣ M) (T : ThetaCoefficientRingData g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → ThetaFiberFractionField g} (hWitness : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ gradedPiece B (fiberTheta (g := g) M) m) : LinearIndependent (SiegelChartFractionField g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, hPSpec⟩ := T.exists_theta_derivation_frame hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.nullSpanTop (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.minorsSpanTop)
  have hθ : thetaGenerator M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.mapNull, h0, map_zero, map_zero]))
  have hμ : algebraMap B (ThetaFiberFractionField g) (P.minor E) ≠ 0 := by
    rw [hPSpec]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := fiberTheta (g := g) M c₀
  have hScaledTermMem : ∀ l i, y₀ ^ (m + 2 * l.length) * iteratedFrameDerivation P E l (v i / y₀ ^ m) ∈ T.regularCoefficientAlgebra :=
    fun l i => T.gradedPiece_le_regularCoeffAlgebra _ (gradedPiece_frame_derivation_control P E c₀ (hmem i) l)
  have hIntegralInputs : ∀ z : ι → ThetaFiberFractionField g, (∀ i, z i ∈ baseFunctionField g) → ∀ l,
      restrictFraction (y₀ ^ (m + 2 * l.length) * iteratedFrameDerivation P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * restrictFraction (y₀ ^ (m + 2 * l.length) * iteratedFrameDerivation P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => restrictFraction_of_mem_base (hz i)
    rw [Finset.sum_div, iteratedFrameDerivation_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, iteratedFrameDerivation_base_mul P hd E l (hz i), mul_left_comm],
      restrictFraction_sum _ _ fun i _ => mul_mem (hz' i).1 (hScaledTermMem l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [restrictFraction_mul (hz' i).1 (hScaledTermMem l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (hScaledTermMem l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, hMaxBound⟩ := exists_integral_linear_relation T.injective Finset.univ (fun i l => w l i)
    (fun i => baseFractionToFiberField g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← hIntegralInputs _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, baseFractionToFiberField g (a i) * v i = 0 from ha, zero_div,
        show iteratedFrameDerivation P E l 0 = 0 by simpa using iteratedFrameDerivation_sum P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using restrictFraction_algebraMap (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 hWitness b ?_ i₁)
  simp only [Algebra.smul_def]
  refine theta_span_vanishing_of_frame_jets P hd hcov hvol hμ (T.algebraMap_mem_base_field _) hθ
    (sum_mem fun i _ => base_mul_mem_theta_product_span (T.algebraMap_mem_base_field _) (T.gradedPiece_le_theta_product_span (hmem i)))
    fun l => ?_
  rw [hIntegralInputs _ (fun i => T.algebraMap_mem_base_field _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [hMaxBound l, map_zero]

end Bound

theorem ThetaCoefficientRingData.rank_gradedPiece_le {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : ThetaCoefficientRingData g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (gradedPiece B (fiberTheta (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (ThetaFiberFractionField g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := card_le_of_linear_independent_theta_products hM hm (T.card_le_of_independent_gradedPiece hM h2
    (hs.map' (gradedPiece B (fiberTheta (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.gradedPiece_le_theta_product_span i.1.2
  rwa [Fintype.card_coe] at h

end ArithmeticCore.AbelianHeights2
