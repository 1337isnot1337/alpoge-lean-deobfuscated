/- Reading edition
Builds coordinate-scaling and torsion-translation algebra maps on holomorphic function
algebras, tracks their effect on theta functions, derivations and homogeneous forms, and
extends injective maps to the fiber function field.
-/

module
public import P.AbelianHeights.T.ThetaFiberDerivationFrameConstruction
public import P.AbelianHeights.T.ThetaCharacteristicShiftAndNonvanishing
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension ArithmeticCore.VarietyChartAndMorphismExistence

open scoped ContDiff

private def scaleCoordinate3 (i : ExtendedChartIndex g) (r : ℂ) (x : ExtendedChartIndex g → ℂ) : ExtendedChartIndex g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem contDiff_scaleCoordinate (i : ExtendedChartIndex g) (r : ℂ) : ContDiff ℂ ∞ (scaleCoordinate3 i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold scaleCoordinate3
  fun_prop

private theorem scaleCoordinate_mapsTo {i : ExtendedChartIndex g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (scaleCoordinate3 i r) (extendedChartOpen g) (extendedChartOpen g) := by
  intro x hx
  have h : symmetricMatrixOfCoordinates (fun s => scaleCoordinate3 i r x (.inl s)) = symmetricMatrixOfCoordinates fun s => x (.inl s) := by
    simp only [symmetricMatrixOfCoordinates, scaleCoordinate3]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show sourceSiegel (symmetricMatrixOfCoordinates _)
  rw [h]
  exact hx

private def scaleCoordinateAlgHom (i : ExtendedChartIndex g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    ExtendedChartAlgebra g →ₐ[ℂ] ExtendedChartAlgebra g :=
  holomorphicAlgebra.comap7 (scaleCoordinate3 i r) (contDiff_scaleCoordinate i r).contDiffOn (scaleCoordinate_mapsTo hi r)

private theorem scaleCoordinate_inv_cancel (i : ExtendedChartIndex g) {r : ℂ} (hr : r ≠ 0) (x : ExtendedChartIndex g → ℂ) :
    scaleCoordinate3 i r (scaleCoordinate3 i r⁻¹ x) = x := by
  funext k
  simp only [scaleCoordinate3]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem scaleCoordinateAlgHom_injective {i : ExtendedChartIndex g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (scaleCoordinateAlgHom i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨scaleCoordinate3 i r (scaleCoordinate3 i r⁻¹ x), scaleCoordinate_mapsTo hi r (scaleCoordinate_mapsTo hi r⁻¹ x.2)⟩ =
      f'.1 ⟨scaleCoordinate3 i r (scaleCoordinate3 i r⁻¹ x), scaleCoordinate_mapsTo hi r (scaleCoordinate_mapsTo hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : ExtendedChartAlgebra g => f.1 ⟨scaleCoordinate3 i r⁻¹ x, scaleCoordinate_mapsTo hi r⁻¹ x.2⟩) h
  have hx : (⟨scaleCoordinate3 i r (scaleCoordinate3 i r⁻¹ x), scaleCoordinate_mapsTo hi r (scaleCoordinate_mapsTo hi r⁻¹ x.2)⟩ :
      extendedChartOpen g) = x := Subtype.ext (scaleCoordinate_inv_cancel i hr x)
  rwa [hx] at h1

private def liftFractionRingHom (φ : ExtendedChartAlgebra g →+* ExtendedChartAlgebra g) (hφ : Function.Injective φ) :
    ThetaFiberFractionField g →+* ThetaFiberFractionField g :=
  IsFractionRing.lift (g := (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem liftFractionRingHom_algebraMap (φ : ExtendedChartAlgebra g →+* ExtendedChartAlgebra g) (hφ : Function.Injective φ)
    (f : ExtendedChartAlgebra g) : liftFractionRingHom φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem baseToFiberField_eq_algebraMap (F : SiegelChartAlgebra g) :
    baseToFiberField g F = algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (basePullback g F) := rfl

private theorem baseFractionToFiberField_algebraMap (F : SiegelChartAlgebra g) :
    baseFractionToFiberField g (algebraMap _ _ F) = baseToFiberField g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem stalkMap_fixes_base_fractions (φ : ExtendedChartAlgebra g →+* ExtendedChartAlgebra g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (basePullback g F) = basePullback g F) (x : FractionRing (SiegelChartAlgebra g)) :
    liftFractionRingHom φ hφ (baseFractionToFiberField g x) = baseFractionToFiberField g x := by
  have : (liftFractionRingHom φ hφ).comp (baseFractionToFiberField g) = baseFractionToFiberField g :=
    IsFractionRing.ringHom_ext (A := SiegelChartAlgebra g) fun F => by
      rw [RingHom.comp_apply, baseFractionToFiberField_algebraMap, baseToFiberField_eq_algebraMap, liftFractionRingHom_algebraMap, h]
  exact congrArg (fun ψ : FractionRing (SiegelChartAlgebra g) →+* ThetaFiberFractionField g => ψ x) this

private theorem derivation_commute_div {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have hFixed57 : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ hFixed57
  rw [map_div₀ σ A B, key hFixed57, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem stalkMap_commute_fiberDerivation (φ : ExtendedChartAlgebra g →+* ExtendedChartAlgebra g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (normalizedCoordinateDerivation j f) = normalizedCoordinateDerivation j (φ f)) (x : ThetaFiberFractionField g) :
    liftFractionRingHom φ hφ (fiberFieldDerivation j x) = fiberFieldDerivation j (liftFractionRingHom φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ExtendedChartAlgebra g) x
  have hD : ∀ f, fiberFieldDerivation j (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) f) =
      algebraMap _ _ (normalizedCoordinateDerivation j f) := fiber_field_derivation_algebraMap j
  have hc : ∀ f, liftFractionRingHom φ hφ (fiberFieldDerivation j (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) f)) =
      fiberFieldDerivation j (liftFractionRingHom φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, liftFractionRingHom_algebraMap, liftFractionRingHom_algebraMap, h, hD]
  exact derivation_commute_div _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem scaleFiber_fixes_base (hi : ∀ p, (.inr none : ExtendedChartIndex g) ≠ .inl (some p)) (r : ℂ)
    (F : SiegelChartAlgebra g) : scaleCoordinateAlgHom (.inr none) hi r (basePullback g F) = basePullback g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show scaleCoordinate3 (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [scaleCoordinate3]

private theorem scaleFiber_theta_eq_smul (hi : ∀ p, (.inr none : ExtendedChartIndex g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : ThetaCharacteristic g M) :
    scaleCoordinateAlgHom (.inr none) hi r (scaledThetaGenerator M c) = algebraMap ℂ _ r * scaledThetaGenerator M c := by
  refine Subtype.ext (funext fun x => ?_)
  show scaleCoordinate3 (.inr none) r x.1 (.inr none) *
      weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun s => scaleCoordinate3 (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => scaleCoordinate3 (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [scaleCoordinate3]
  simp
  ring

private theorem scaleBase_fixes_theta (hi : ∀ p, (.inl none : ExtendedChartIndex g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : ThetaCharacteristic g M) :
    scaleCoordinateAlgHom (.inl none) hi r (scaledThetaGenerator M c) = scaledThetaGenerator M c := by
  refine Subtype.ext (funext fun x => ?_)
  show scaleCoordinate3 (.inl none) r x.1 (.inr none) *
      weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun s => scaleCoordinate3 (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => scaleCoordinate3 (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * weightedThetaSeries2 0 M (symmetricMatrixOfCoordinates fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [scaleCoordinate3, symmetricMatrixOfCoordinates]

private theorem scaleBase_homogeneous_eq_pow (hi : ∀ p, (.inl none : ExtendedChartIndex g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) :
    scaleCoordinateAlgHom (.inl none) hi r (basePullback g F) = algebraMap ℂ _ (r ^ d) * basePullback g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => scaleCoordinate3 (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [scaleCoordinate3, symmetricMatrixOfCoordinates, mul_pow]
  ring

private theorem scaleBase_commute_derivation (hi : ∀ p, (.inl none : ExtendedChartIndex g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : ExtendedChartAlgebra g) :
    scaleCoordinateAlgHom (.inl none) hi r (normalizedCoordinateDerivation j f) = normalizedCoordinateDerivation j (scaleCoordinateAlgHom (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : ExtendedChartIndex g → ℂ := Pi.single (.inr (some j)) 1 with hWitness
  have hTranslateSmul : ∀ u : ℂ, scaleCoordinate3 (.inl none) r (x.1 + u • v) = scaleCoordinate3 (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [scaleCoordinate3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hWitness]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := scaleCoordinate_mapsTo hi r x.2
  have hd : (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v (scaleCoordinateAlgHom (.inl none) hi r f)).1 x =
      (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v f).1 ⟨scaleCoordinate3 (.inl none) r x.1, hm⟩ := by
    refine holomorphicAlgebra.directional_derivation_eq_line_deriv _ _
      (F := fun y => holomorphicAlgebra.extend2 f (scaleCoordinate3 (.inl none) r y))
      (fun y => (holomorphicAlgebra.extend_apply2 f _).symm) x ?_
    rw [holomorphicAlgebra.directional_derivation_apply2]
    simp only [hTranslateSmul]
    have hl : HasDerivAt (fun u : ℂ => scaleCoordinate3 (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (scaleCoordinate3 (.inl none) r x.1)
    have hF : HasFDerivAt (holomorphicAlgebra.extend2 f) (fderiv ℂ (holomorphicAlgebra.extend2 f) (scaleCoordinate3 (.inl none) r x.1))
        (scaleCoordinate3 (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (holomorphicAlgebra.differentiable_at_extend f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (holomorphicAlgebra.directionalDerivation3 (extendedChartOpen g) v (scaleCoordinateAlgHom (.inl none) hi r f)).1 x
  rw [hd]


private theorem aeval_mul_of_isHomogeneous3 {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hSupportSumEqM : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hSupportSumEqM]
  ring

theorem ThetaCoefficientRingData.has_homogeneous_relations {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (T : ThetaCoefficientRingData g M c B) :
    HasHomogeneousRelations B (fiberTheta (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : ExtendedChartIndex g) ≠ .inl (some p) := fun p h => by cases h
  set y := fiberTheta (g := g) M with hy
  set N := G.totalDegree
  have hSumOfNeZero : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (ThetaFiberFractionField g) t ^ n = 0 := by
    intro t ht
    set σ := liftFractionRingHom (scaleCoordinateAlgHom (.inr none) hi t).toRingHom (scaleCoordinateAlgHom_injective hi ht)
    have hFixed57 : ∀ b : B, σ (algebraMap B (ThetaFiberFractionField g) b) = algebraMap B (ThetaFiberFractionField g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact stalkMap_fixes_base_fractions _ _ (scaleFiber_fixes_base hi t) x
    let sigmaAlgHom : ThetaFiberFractionField g →ₐ[B] ThetaFiberFractionField g := { σ with commutes' := hFixed57 }
    have hSigmaOnY : ∀ a, sigmaAlgHom (y a) = algebraMap ℂ (ThetaFiberFractionField g) t * y a := by
      intro a
      show σ (algebraMap _ _ (scaledThetaGenerator M a)) = _
      rw [liftFractionRingHom_algebraMap]
      show algebraMap _ _ (scaleCoordinateAlgHom (.inr none) hi t (scaledThetaGenerator M a)) = _
      rw [scaleFiber_theta_eq_smul, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : sigmaAlgHom (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (ThetaFiberFractionField g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [hSigmaOnY]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (ThetaFiberFractionField g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (ThetaFiberFractionField g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [aeval_mul_of_isHomogeneous3 (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (ThetaFiberFractionField g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have hRootEval7 : (algebraMap ℂ (ThetaFiberFractionField g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact hSumOfNeZero t ht
  have hinf : ((algebraMap ℂ (ThetaFiberFractionField g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (ThetaFiberFractionField g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono hRootEval7)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (ThetaFiberFractionField g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def augmentedChartPoint (α : Fin g → ℝ) (β : Fin g → ℂ) (x : ExtendedSymmetricIndex g → ℂ) : ExtendedChartIndex g → ℂ :=
  Sum.elim x fun o => o.elim (x none * thetaExpTerm (symmetricMatrixOfCoordinates x) β α)
    fun j => (symmetricMatrixOfCoordinates x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem contDiff_torsionPoint (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (augmentedChartPoint α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : ExtendedSymmetricIndex g → ℂ => augmentedChartPoint α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [augmentedChartPoint, Sum.elim_inr, Option.elim, thetaExpTerm, symmetricMatrixOfCoordinates, quadForm_symmetricMatrixOfCoords]
    rw [h]
    fun_prop
  · have h : (fun x : ExtendedSymmetricIndex g → ℂ => augmentedChartPoint α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * symmetricDirection p j k) * (α k : ℂ) + β j := by
      funext x
      simp [augmentedChartPoint, symmetricMatrixOfCoordinates, symmetricMatrixOfCoords, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem torsionPoint_mapsTo (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (augmentedChartPoint α β) (siegelChartOpen g) (extendedChartOpen g) := fun _ hx => hx

private def torsionSpecialization (α : Fin g → ℝ) (β : Fin g → ℂ) : ExtendedChartAlgebra g →ₐ[ℂ] SiegelChartAlgebra g :=
  holomorphicAlgebra.comap7 (augmentedChartPoint α β) (contDiff_torsionPoint α β).contDiffOn (torsionPoint_mapsTo α β)

private theorem torsionSpecialization_base (α : Fin g → ℝ) (β : Fin g → ℂ) (F : SiegelChartAlgebra g) :
    torsionSpecialization α β (basePullback g F) = F := rfl

private theorem thetaTerm_mul_shifted_sum {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    thetaExpTerm τ β α * weightedShiftedThetaSum 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * weightedShiftedThetaSum 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := theta_char_add_eq_shift hτ A α (fun j => β j + w j)
  have h2 := thetaTerm_add_smul τ β w 1 α
  rw [one_smul, mul_one] at h2
  have hVecAddMul : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, hVecAddMul, hw, h2, mul_comm (thetaExpTerm τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem exp_eq_twistRoot_pow {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = thetaRootOfUnity M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem torsionSpecialization_theta_char {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : ThetaCharacteristic g M) : ∃ (c : ThetaCharacteristic g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      torsionSpecialization (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (scaledThetaGenerator M a) =
        algebraMap ℂ (SiegelChartAlgebra g) (thetaRootOfUnity M ^ n) * thetaGenerator M c := by
  obtain ⟨c, k, hc, hθ⟩ := exists_level_char_representative hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := exp_eq_twistRoot_pow hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := symmetricMatrixOfCoordinates x.1 with hTauDef2
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * thetaExpTerm τ β α *
      weightedThetaSeries2 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    thetaRootOfUnity M ^ n * (x.1 none * weightedThetaSeries2 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * thetaExpTerm τ β α * weightedShiftedThetaSum 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, thetaTerm_mul_shifted_sum hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have hThetaAtZero := hθ 0 τ 0
  beta_reduce at hThetaAtZero
  rw [hA, hB, hThetaAtZero, weightedThetaSeries2]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem exists_denominator_clearing {ι B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (hB : ∀ b : B, algebraMap B (ThetaFiberFractionField g) b ∈ (baseFractionToFiberField g).range) (G : MvPolynomial ι B) :
    ∃ q : SiegelChartAlgebra g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (SiegelChartAlgebra g), ∀ w : ι → ExtendedChartAlgebra g,
      baseToFiberField g q * MvPolynomial.aeval (fun a => algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (w a)) G =
        algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (MvPolynomial.eval₂ (basePullback g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (SiegelChartAlgebra g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : SiegelChartAlgebra g,
      algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) r =
        algebraMap (SiegelChartAlgebra g) (FractionRing (SiegelChartAlgebra g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), baseToFiberField g q * algebraMap B (ThetaFiberFractionField g) (G.coeff d) =
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (basePullback g (p d hd)) := by
    intro d hd
    rw [← hx, ← baseToFiberField_eq_algebraMap, ← baseFractionToFiberField_algebraMap, ← baseFractionToFiberField_algebraMap, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem aeval_eq_zero_of_specialization3 {ι B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)]
    (hinj : Function.Injective (algebraMap B (ThetaFiberFractionField g)))
    (hB : ∀ b : B, algebraMap B (ThetaFiberFractionField g) b ∈ (baseFractionToFiberField g).range)
    (ψ : ExtendedChartAlgebra g →+* SiegelChartAlgebra g) (hψ : ∀ F, ψ (basePullback g F) = F) (v : ι → ExtendedChartAlgebra g) (y : ι → B)
    (hy : ∀ a, algebraMap B (ThetaFiberFractionField g) (y a) = baseToFiberField g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := exists_denominator_clearing hB G
  have h1 : MvPolynomial.eval₂ (basePullback g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (ExtendedChartAlgebra g) (ThetaFiberFractionField g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (basePullback g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (basePullback g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => basePullback g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (basePullback g).toRingHom (fun a => basePullback g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (basePullback g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (ThetaFiberFractionField g) (MvPolynomial.aeval y G) = algebraMap B (ThetaFiberFractionField g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (ThetaFiberFractionField g) (y a)) =
      fun a => algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (basePullback g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (base_to_fiber_field_injective (g := g))).2 hq)

private theorem char_eq_of_modEq {M : ℕ} {c t : ThetaCharacteristic g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem twistRoot_pow_eq_one (M : ℕ) (hM : 0 < M) : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem ThetaCoefficientRingData.exists_adjoin_representative {M c : ℕ} {B : Type} [CommRing B] [Algebra B (ThetaFiberFractionField g)] (hM : 0 < M) (T : ThetaCoefficientRingData g M c B)
    (a₀ t : ThetaCharacteristic g M) :
    ∃ (s : Algebra.adjoin B (Set.range (fiberTheta (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨fiberTheta M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => torsionSpecialization_theta_char (g := g) hM a' b' a
  set ψ := torsionSpecialization (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with hPsiEq
  set y' : ThetaCharacteristic g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have hMapYPrime : ∀ a, algebraMap B (ThetaFiberFractionField g) (y' a) = baseToFiberField g (ψ.toRingHom (scaledThetaGenerator M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.mapRoot, T.mapNull]
    show _ = baseToFiberField g (ψ (scaledThetaGenerator M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (fiberTheta (g := g) M) with hf
  have hKerEvalZero : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    aeval_eq_zero_of_specialization3 T.injective T.mem_range ψ.toRingHom (fun F => rfl) (scaledThetaGenerator M) y' hMapYPrime G
      (RingHom.mem_ker.1 hG)
  have hRootEval7 : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.mapRoot, ← map_pow, twistRoot_pow_eq_one M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') hKerEvalZero).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (hRootEval7.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine char_eq_of_modEq fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨fiberTheta M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (fiberTheta (g := g) M))).toAlgHom
      ⟨fiberTheta M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨fiberTheta M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem exists_edge_slope_lower_bound (g : ℕ) : ∃ σ : ThetaFiberFractionField g →+* ThetaFiberFractionField g,
    (∀ (M : ℕ) (a : ThetaCharacteristic g M), σ (fiberTheta M a) = fiberTheta M a) ∧
    (∀ (j : Fin g) (f : ThetaFiberFractionField g), σ (fiberFieldDerivation j f) = fiberFieldDerivation j (σ f)) ∧
    ∀ (d : ℕ) (F : SiegelChartAlgebra g), isHomogeneousInScale d F → σ (baseToFiberField g F) = 2 ^ d * baseToFiberField g F := by
  have hi : ∀ p, (.inl none : ExtendedChartIndex g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := scaleCoordinateAlgHom_injective hi (two_ne_zero (α := ℂ))
  refine ⟨liftFractionRingHom (scaleCoordinateAlgHom (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show liftFractionRingHom _ _ (algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (scaledThetaGenerator M a)) =
      algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (scaledThetaGenerator M a)
    rw [liftFractionRingHom_algebraMap]
    exact congrArg _ (scaleBase_fixes_theta hi 2 M a)
  · exact stalkMap_commute_fiberDerivation _ _ j (scaleBase_commute_derivation hi 2 j) f
  · rw [baseToFiberField_eq_algebraMap, liftFractionRingHom_algebraMap]
    show algebraMap (ExtendedChartAlgebra g) (ThetaFiberFractionField g) (scaleCoordinateAlgHom (.inl none) hi 2 (basePullback g F)) = _
    rw [scaleBase_homogeneous_eq_pow hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end ArithmeticCore.AbelianHeights2
