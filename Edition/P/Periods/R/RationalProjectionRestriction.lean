/- Reading edition
Builds standard bases of ℝ²ⁿ and ℚ²ⁿ, real extensions of rational linear maps, the period
map as a real linear map, and proves that rational projections restrict to isometric
sub-objects of lower dimension.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.S.SymplecticProjectionDimensionReduction
import P.Periods.R.RationalSymplecticLatticesAndLabelActions

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

namespace ProjectionRestriction

noncomputable def realPairBasis (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (V (Fin n)) :=
  (Pi.basisFun ℝ (Fin n)).prod (Pi.basisFun ℝ (Fin n))

noncomputable def ratPairBasis (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℚ (RatCharSpace (Fin n)) :=
  (Pi.basisFun ℚ (Fin n)).prod (Pi.basisFun ℚ (Fin n))

theorem withTensor_ratPairBasis {n : ℕ} (i : Fin n ⊕ Fin n) : withTensor (ratPairBasis n i) = realPairBasis n i := by
  rcases i with i | i <;> ext j <;> simp [ratPairBasis, realPairBasis, withTensor, Pi.single_apply] <;> split_ifs <;> simp

theorem linearMap_ext_rational {n : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M] {F G : V (Fin n) →ₗ[ℝ] M}
    (h : ∀ a, F (withTensor a) = G (withTensor a)) : F = G :=
  (realPairBasis n).ext fun i => by rw [← withTensor_ratPairBasis, h]

noncomputable def realLinearExtension {n m : ℕ} (f : RatCharSpace (Fin n) →ₗ[ℚ] RatCharSpace (Fin m)) : V (Fin n) →ₗ[ℝ] V (Fin m) :=
  (realPairBasis n).constr ℝ fun i => withTensor (f (ratPairBasis n i))

theorem realLinearExtension_withTensor {n m : ℕ} (f : RatCharSpace (Fin n) →ₗ[ℚ] RatCharSpace (Fin m)) (a : RatCharSpace (Fin n)) : realLinearExtension f (withTensor a) = withTensor (f a) := by
  have : (realLinearExtension f).restrictScalars ℚ ∘ₗ ratToRealLinear = ratToRealLinear ∘ₗ f :=
    (ratPairBasis n).ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      change realLinearExtension f (withTensor _) = withTensor _
      rw [withTensor_ratPairBasis, realLinearExtension, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this a

noncomputable def periodLinearMap3 {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℂ) : V (Fin n) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := remaining_condition Ω
  map_add' a b := by
    ext i
    simp [remaining_condition, hcLe2, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [remaining_condition, hcLe2, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, Pi.add_apply, RingHom.id_apply, Complex.real_smul]
    rw [mul_add]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

noncomputable def symplecticBilin2 (n : ℕ) : V (Fin n) →ₗ[ℝ] V (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym
    (fun a b c => by simp [sym, add_dotProduct]; ring)
    (fun t a b => by simp [sym, smul_dotProduct]; ring)
    (fun a b c => by simp [sym, dotProduct_add]; ring)
    (fun t a b => by simp [sym, dotProduct_smul]; ring)

def mulVecRealLinear {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin m → ℂ) where
  toFun := (M *ᵥ ·)
  map_add' := mulVec_add M
  map_smul' t x := by simpa using mulVec_smul M (t : ℂ) x

end ProjectionRestriction

open ProjectionRestriction in
theorem projection_restriction : ProjectionRestriction := by
  intro g k Γ X c p q c₀ hp hq
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ intLattice (Fin g)) : (c * k) • p l ∈ intLattice _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    exists_isometric_split_of_projection X.siegelProof hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : RatCharSpace (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_restricted_action3 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.bounded_images_form_sublattice σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.comap7 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  have exponent : ∀ l ∈ intLattice (Fin h), (k * k * c) • l ∈ L := fun l hl => by
    change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (mem_intLattice_of_ratSymp_int fun m hm => (exists_int_symp (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, ratSymp_nsmul_left, hp.adjoint, keep, ratSymp_nsmul_right]
  let Y : ArithmeticThetaSystem h (k * k * c) Γ := ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀,
    fun a ha => int a (X.le ha), exponent, fun σ => (law σ).1, fun σ => (law σ).2⟩
  have periodPoint_eq_comp : periodLinearMap3 X.Ω ∘ₗ realLinearExtension φ = mulVecRealLinear M ∘ₗ periodLinearMap3 W := linearMap_ext_rational fun b => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, realLinearExtension_withTensor]
    exact linear b
  let χ : Hom Y X :=
    { hLattice10 := φ
      real := realLinearExtension φ
      realTensor := realLinearExtension_withTensor φ
      linear := ⟨M, fun a => LinearMap.congr_fun periodPoint_eq_comp a⟩
      lattice := fun _ ha => ha
      action := fun σ a a' e => by
        rw [← hι, ← hι, ← hu]
        exact congrArg ι e }
  have iso : (symplecticBilin2 g).compl₁₂ (realLinearExtension φ) (realLinearExtension φ) = symplecticBilin2 h := linearMap_ext_rational fun a => linearMap_ext_rational fun b => by
    rw [LinearMap.compl₁₂_apply, realLinearExtension_withTensor, realLinearExtension_withTensor]
    simp only [symplecticBilin2, LinearMap.mk₂_apply]
    rw [sym_withTensor_eq_ratSymp, sym_withTensor_eq_ratSymp, isometry]
  have cover : realLinearExtension φ ∘ₗ realLinearExtension ψ = q := linearMap_ext_rational fun a => by
    simp only [LinearMap.comp_apply, realLinearExtension_withTensor]
    rw [range, hq]
  exact ⟨h, lt, Y, χ, ⟨fun a b => DFunLike.congr_fun (DFunLike.congr_fun iso a) b, fun _ ha => ha⟩,
    fun x => ⟨realLinearExtension ψ x, LinearMap.congr_fun cover x⟩⟩

end PeriodLatticeRealization.ConcreteEstimates
