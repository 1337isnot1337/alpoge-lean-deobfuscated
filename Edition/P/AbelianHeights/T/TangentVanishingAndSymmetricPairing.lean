/- Reading edition
Expands polynomials at dual numbers, shows tangent vectors vanish under Jacobian
coordinate conditions, extends ring maps through localizations, and computes trace
pairings with symmetric elementary matrices.
-/

module
public import P.AbelianHeights.C.ConeDerivationRelationData
public import P.AbelianHeights.D.DifferentialDatumMorphismsAndMinors
public import P.AbelianHeights.H.HomogeneousFractionsAndThetaCones
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Data.Matrix.Basis

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ThetaConeTangentParametrization

open MvPolynomial TrivSqZeroExt

theorem aeval_dualNumber {σ K : Type} [Fintype σ] [DecidableEq σ] [CommRing K] (x v : σ → K)
    (G : MvPolynomial σ ℤ) :
    aeval (fun l => (inl (x l) + inr (v l) : DualNumber K)) G =
      inl (aeval x G) + inr (∑ l, v l * aeval x (pderiv l G)) := by
  induction G using MvPolynomial.induction_on with
  | C a => ext <;> simp
  | add p r hp hr =>
    rw [map_add, hp, hr]
    ext <;> simp [Finset.sum_add_distrib, mul_add]
  | mul_X p l hp =>
    rw [map_mul, hp, aeval_X]
    have hX : ∀ l' : σ, aeval x (pderiv l' (X l : MvPolynomial σ ℤ)) = if l = l' then 1 else 0 := by
      intro l'
      rw [pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    ext
    · simp
    · simp only [snd_mul, fst_add, fst_inl, fst_inr, snd_add, snd_inl, snd_inr, add_zero, zero_add,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Derivation.leibniz, map_add, map_mul,
        hX, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, aeval_X]
      rw [Finset.sum_mul, add_comm]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ => by ring

variable {𝒞 : Cone}

theorem tangent_eq_zero_of_jacobian {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (x v : 𝒞.θ ⊕ 𝒞.η → K)
    (hx : ∀ G ∈ 𝒞.I, aeval x G = 0) (hWitness : ConePolynomialData.IsConeTangent 𝒞 x v) (t W : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)
    (ht : aeval x t ≠ 0) (hW : aeval x W ≠ 0) (φ : ι → 𝒞.θ ⊕ 𝒞.η)
    (F : SlotRelation.JacobianCoordinates ℤ (fun s => algebraMap 𝒞.CoordinateRing3 (𝒞.LocalizedCoordinateRing3 t) (𝒞.coordinateClass (X (φ s))))
      (algebraMap 𝒞.CoordinateRing3 (𝒞.LocalizedCoordinateRing3 t) (𝒞.coordinateClass W)))
    (hφ : ∀ s, v (φ s) = 0) : v = 0 := by
  classical
  let χ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* DualNumber K :=
    (aeval fun l => (inl (x l) + inr (v l) : DualNumber K)).toRingHom
  have hχ : ∀ G, χ G = inl (aeval x G) + inr (∑ l, v l * aeval x (pderiv l G)) :=
    aeval_dualNumber x v
  have hChiZero : ∀ G ∈ 𝒞.I, χ G = 0 := fun G hG => by
    rw [hχ, hx G hG, hWitness G hG]
    simp
  have hu : IsUnit (Ideal.Quotient.lift 𝒞.I χ hChiZero (𝒞.coordinateClass t)) := by
    rw [Ideal.Quotient.lift_mk, isUnit_iff_isUnit_fst, hχ]
    simpa using ht
  let Ψ : 𝒞.LocalizedCoordinateRing3 t →+* DualNumber K := IsLocalization.Away.lift (𝒞.coordinateClass t) hu
  have hΨ : ∀ G, Ψ (algebraMap 𝒞.CoordinateRing3 (𝒞.LocalizedCoordinateRing3 t) (𝒞.coordinateClass G)) = χ G := fun G => by
    simp only [Ψ, IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  let π : 𝒞.LocalizedCoordinateRing3 t →+* K := (fstHom K K K).toRingHom.comp Ψ
  letI : Module (𝒞.LocalizedCoordinateRing3 t) K := Module.compHom K π
  have hSmul : ∀ (a : 𝒞.LocalizedCoordinateRing3 t) (k : K), a • k = π a * k := fun _ _ => rfl
  haveI : @IsScalarTower ℤ (𝒞.LocalizedCoordinateRing3 t) K Algebra.toSMul _ _ := @IsScalarTower.mk _ _ _ Algebra.toSMul _ _
    (fun n a k => by
    rw [hSmul, hSmul, Algebra.smul_def n a, map_mul, mul_assoc, eq_intCast (algebraMap ℤ (𝒞.LocalizedCoordinateRing3 t)) n,
      map_intCast]
    first
      | exact (zsmul_eq_mul n (π a * k)).symm
      | exact ((Algebra.smul_def n (π a * k)).trans (by rw [eq_intCast (algebraMap ℤ K) n])).symm
      | simp)
  let δ : Derivation ℤ (𝒞.LocalizedCoordinateRing3 t) K :=
    { toFun := fun b => (Ψ b).snd
      map_add' := fun a b => by simp
      map_smul' := fun n b => by
        rw [RingHom.id_apply, Algebra.smul_def n b, map_mul, eq_intCast (algebraMap ℤ (𝒞.LocalizedCoordinateRing3 t)) n, map_intCast]
        first
          | simp [snd_mul, zsmul_eq_mul]
          | simp [snd_mul, Algebra.smul_def, eq_intCast (algebraMap ℤ K) n]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (Ψ (a * b)).snd = a • (Ψ b).snd + b • (Ψ a).snd
        rw [hSmul, hSmul, map_mul, snd_mul]
        simp only [π, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          fstHom_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring }
  have hδ : ∀ b, δ b = (Ψ b).snd := fun _ => rfl
  have hPiEval : π (algebraMap 𝒞.CoordinateRing3 (𝒞.LocalizedCoordinateRing3 t) (𝒞.coordinateClass W)) = aeval x W := by
    simp only [π, RingHom.coe_comp, Function.comp_apply, hΨ, hχ]
    simp
  have hDeltaZero : ∀ b, δ b = 0 := by
    intro b
    have h := congrArg δ.liftKaehlerDifferential (F.expand b)
    rw [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D] at h
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, hSmul, hδ, hΨ, hχ, snd_add, snd_inl,
      snd_inr, zero_add] at h
    have hf : ∀ s, ∑ l, v l * aeval x (pderiv l (X (φ s) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)) = 0 := by
      intro s
      rw [Finset.sum_eq_single (φ s)]
      · simp [hφ s]
      · intro l _ hl
        rw [pderiv_X, Pi.single_apply, if_neg (Ne.symm hl)]
        simp
      · simp
    simp only [hf, mul_zero, Finset.sum_const_zero] at h
    rw [hPiEval] at h
    rw [hδ]
    exact (mul_eq_zero.1 h).resolve_left hW
  funext l
  have h := hDeltaZero (algebraMap 𝒞.CoordinateRing3 (𝒞.LocalizedCoordinateRing3 t) (𝒞.coordinateClass (X l)))
  rw [hδ, hΨ, hχ] at h
  simpa [pderiv_X, Pi.single_apply] using h

theorem exists_ringHom_extend_localization {A FracField4 R σ : Type} [CommRing A] [IsDomain A] [Field FracField4] [Algebra A FracField4]
    [IsFractionRing A FracField4] [CommRing R] [Nontrivial R] (ρ : MvPolynomial σ ℤ →+* FracField4) (h : A)
    (hρ : ∀ G, ∃ (m : ℕ) (F : A), ρ G * algebraMap A FracField4 h ^ m = algebraMap A FracField4 F)
    (e : A →+* R) (he : IsUnit (e h)) :
    ∃ Φ : MvPolynomial σ ℤ →+* R, ∀ G (m : ℕ) (F : A),
      ρ G * algebraMap A FracField4 h ^ m = algebraMap A FracField4 F → Φ G * e h ^ m = e F := by
  classical
  have h0 : h ≠ 0 := by
    rintro rfl
    simp at he
  have hj : IsUnit (algebraMap A FracField4 h) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective A FracField4)).2 h0)
  let j : Localization.Away h →+* FracField4 := IsLocalization.Away.lift h hj
  let E : Localization.Away h →+* R := IsLocalization.Away.lift h he
  have hInj : Function.Injective j := by
    refine (injective_iff_map_eq_zero j).2 fun z hz => ?_
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) z
    have h1 : j (IsLocalization.mk' (Localization.Away h) a s) = 0 := hz
    change IsLocalization.lift _ (IsLocalization.mk' (Localization.Away h) a s) = 0 at h1
    rw [IsLocalization.lift_mk'_spec, mul_zero,
      map_eq_zero_iff _ (IsFractionRing.injective A FracField4)] at h1
    rw [h1]
    exact IsLocalization.mk'_zero s
  choose m F hF using fun l => hρ (X l)
  let pre : σ → Localization.Away h := fun l =>
    IsLocalization.mk' (Localization.Away h) (F l) (⟨h ^ m l, m l, rfl⟩ : Submonoid.powers h)
  let ψ : MvPolynomial σ ℤ →+* Localization.Away h := eval₂Hom (Int.castRingHom _) pre
  have hCompEq6 : j.comp ψ = ρ := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int ((j.comp ψ).comp C) (ρ.comp C)) n
    · simp only [RingHom.coe_comp, Function.comp_apply, ψ, eval₂Hom_X']
      change IsLocalization.lift _ (IsLocalization.mk' (Localization.Away h) (F l)
        (⟨h ^ m l, m l, rfl⟩ : Submonoid.powers h)) = ρ (X l)
      rw [IsLocalization.lift_mk'_spec, ← hF l, map_pow]
      ring
  refine ⟨E.comp ψ, fun G k F' hG => ?_⟩
  have hloc : ψ G * algebraMap A (Localization.Away h) h ^ k = algebraMap A (Localization.Away h) F' := by
    apply hInj
    rw [map_mul, map_pow, ← RingHom.comp_apply, hCompEq6]
    simp only [j, IsLocalization.Away.lift_eq]
    exact hG
  have := congrArg E hloc
  simpa only [map_mul, map_pow, E, IsLocalization.Away.lift_eq, RingHom.coe_comp, Function.comp_apply] using this

theorem sum_symmetricDirection_pairing {g : ℕ} (d : SymmetricIndex g → ℂ) (F : Fin g → Fin g → ℂ)
    (hF : ∀ j k, F j k = F k j) :
    ∑ j, ∑ k, (∑ p, (d p / 2) • symmetricDirection p) j k * F j k = ∑ p, d p * F p.1.1 p.1.2 := by
  have h1 : ∀ j k, (∑ p, (d p / 2) • symmetricDirection p) j k * F j k =
      ∑ p, d p / 2 * (symmetricDirection p j k * F j k) := by
    intro j k
    rw [Matrix.sum_apply, Finset.sum_mul]
    simp [mul_assoc]
  simp_rw [h1]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [← Finset.mul_sum]
  have h2 : ∑ j, ∑ k, symmetricDirection p j k * F j k = F p.1.1 p.1.2 + F p.1.2 p.1.1 := by
    simp [symmetricDirection, Matrix.single_apply, add_mul, Finset.sum_add_distrib, ite_and]
  rw [h2, hF p.1.2 p.1.1]
  ring

theorem isSymm_sum_symmetricDirection {g : ℕ} (d : SymmetricIndex g → ℂ) :
    (∑ p, d p • symmetricDirection p).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetricDirection, Matrix.add_apply, Matrix.single_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  split_ifs <;> first | rfl | (exfalso; omega) | simp_all | ring

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ThetaConeTangentParametrization
