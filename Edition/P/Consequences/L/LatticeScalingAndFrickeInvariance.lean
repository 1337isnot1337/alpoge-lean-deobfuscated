/- Reading edition
Derives transformation laws for torsion Weierstrass values and lattice invariants from
lattice scaling, then combines their weights to establish Fricke invariance.
-/

module
public import P.Consequences.M.MatrixAgreementAndModularLifting
public import P.Consequences.P.PeriodLatticeRescalingIdentitiesPart2
public import P.Consequences.F.FrickeAndKroneckerPropertyStatements

@[expose] public section

namespace ArithmeticResults.recursiveStep

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

noncomputable def automorphyFactor (g : SL(2, ℤ)) (τ : ℍ) : ℂ := (g 1 0 : ℂ) * τ + g 1 1

private lemma automorphy_factor_mul_smul_ne_zero (g : SL(2, ℤ)) (τ : ℍ) :
    automorphyFactor g τ * ((g • τ : ℍ) : ℂ) = (g 0 0 : ℂ) * τ + g 0 1 ∧ automorphyFactor g τ ≠ 0 := by
  have h1 := coe_specialLinearGroup_apply g τ
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
  have hf : automorphyFactor g τ ≠ 0 := by
    intro h
    have h2 : ((g • τ : ℍ) : ℂ) = 0 := by
      rw [h1]
      simp only [automorphyFactor] at h
      rw [h, div_zero]
    have h3 := (g • τ).im_pos
    rw [← UpperHalfPlane.coe_im, h2, zero_im] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, hf⟩
  rw [h1, automorphyFactor]
  exact mul_div_cancel₀ _ hf

private lemma sl2_cast_det_eq_one {R : Type*} [CommRing R] (g : SL(2, ℤ)) :
    (g 0 0 : R) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast congrArg (Int.cast : ℤ → R) h

private lemma mem_smul_lattice_iff (g : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (periodPairOf (g • τ)).lattice ↔ automorphyFactor g τ * x ∈ (periodPairOf τ).lattice := by
  obtain ⟨key, hf⟩ := automorphy_factor_mul_smul_ne_zero g τ
  have hDetAux4 : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := sl2_cast_det_eq_one g
  simp only [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    change _ = automorphyFactor g τ * (m * 1 + n * ((g • τ : ℍ) : ℂ))
    push_cast
    simp only [automorphyFactor] at key ⊢
    change (_ : ℂ) * 1 + _ * (τ : ℂ) = _
    linear_combination (-(n : ℂ)) * key
  · rintro ⟨m, n, h⟩
    change (m : ℂ) * 1 + n * (τ : ℂ) = automorphyFactor g τ * x at h
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, ?_⟩
    change _ * 1 + _ * ((g • τ : ℍ) : ℂ) = x
    apply mul_left_cancel₀ hf
    rw [← h]
    push_cast
    simp only [automorphyFactor] at key ⊢
    linear_combination ((g 1 1 : ℂ) * n - g 1 0 * m) * key + ((m : ℂ) + n * τ) * hDetAux4

private lemma scaled_torsion_point_eq_add_period (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ))
    (v : Fin 2 → ZMod p) (τ : ℍ) :
    ∃ ℓ ∈ (periodPairOf τ).lattice, automorphyFactor g τ *
      torsionPoint p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = torsionPoint p v τ + ℓ := by
  have : NeZero p := ⟨(level_bounds_of_one_lt p).ne_zero⟩
  obtain ⟨key, -⟩ := automorphy_factor_mul_smul_ne_zero g τ
  set w := (g.1.map ((↑) : ℤ → ZMod p)).mulVec v with hw
  have hw0 : w 0 = (g 0 0 : ZMod p) * v 0 + (g 0 1 : ZMod p) * v 1 := by
    simp [hw]
  have hw1 : w 1 = (g 1 0 : ZMod p) * v 0 + (g 1 1 : ZMod p) * v 1 := by
    simp [hw]
  have hDetAux4 : (g 0 0 : ZMod p) * g 1 1 - g 0 1 * g 1 0 = 1 := sl2_cast_det_eq_one g
  have e1 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 1 - ((w 1).val : ℤ) * g 0 1 - (v 0).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination v 0 * hDetAux4
  have e2 : (p : ℤ) ∣ ((w 0).val : ℤ) * g 1 0 - ((w 1).val : ℤ) * g 0 0 + (v 1).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id, hw0, hw1]
    linear_combination (-v 1) * hDetAux4
  obtain ⟨k, hk⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hk' : ((w 0).val : ℂ) * g 1 1 - ((w 1).val : ℂ) * g 0 1 - (v 0).val = p * k := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hk
  have hl' : ((w 0).val : ℂ) * g 1 0 - ((w 1).val : ℂ) * g 0 0 + (v 1).val = p * l := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) hl
  have hp : (p : ℂ) * (p : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (level_bounds_of_one_lt p).ne_zero)
  refine ⟨k * 1 + l * τ, PeriodPair.mem_lattice.2 ⟨k, l, rfl⟩, ?_⟩
  simp only [torsionPoint, automorphyFactor, div_eq_mul_inv] at key ⊢
  linear_combination (-((w 1).val : ℂ) * (p : ℂ)⁻¹) * key + (p : ℂ)⁻¹ * hk' +
    ((τ : ℂ) * (p : ℂ)⁻¹) * hl' + ((k : ℂ) + l * τ) * hp

theorem torsion_wp_smul (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ) :
    torsionWeierstrassP p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      automorphyFactor g τ ^ 2 * torsionWeierstrassP p v τ := by
  obtain ⟨-, hf⟩ := automorphy_factor_mul_smul_ne_zero g τ
  obtain ⟨hScale9, -, -⟩ := weierstrass_rescaling_identities (periodPairOf τ) (periodPairOf (g • τ)) _ hf
    (mem_smul_lattice_iff g τ)
  obtain ⟨ℓ, hℓ, h⟩ := scaled_torsion_point_eq_add_period p g v τ
  rw [torsionWeierstrassP, torsionWeierstrassP, hScale9, h]
  exact congrArg _ (PeriodPair.weierstrassP_add_coe _ _ ⟨ℓ, hℓ⟩)

theorem lattice_invariants_smul (g : SL(2, ℤ)) (τ : ℍ) :
    latticeC4 (g • τ) = automorphyFactor g τ ^ 4 * latticeC4 τ ∧
      latticeC6 (g • τ) = automorphyFactor g τ ^ 6 * latticeC6 τ ∧
      latticeDiscriminant (g • τ) = automorphyFactor g τ ^ 12 * latticeDiscriminant τ := by
  obtain ⟨-, hf⟩ := automorphy_factor_mul_smul_ne_zero g τ
  obtain ⟨-, h₂, h₃⟩ := weierstrass_rescaling_identities (periodPairOf τ) (periodPairOf (g • τ)) _ hf
    (mem_smul_lattice_iff g τ)
  have h₄ : latticeC4 (g • τ) = automorphyFactor g τ ^ 4 * latticeC4 τ := by
    rw [latticeC4, latticeC4, h₂]; ring
  have h₆ : latticeC6 (g • τ) = automorphyFactor g τ ^ 6 * latticeC6 τ := by
    rw [latticeC6, latticeC6, h₃]; ring
  refine ⟨h₄, h₆, ?_⟩
  rw [latticeDiscriminant, latticeDiscriminant, h₄, h₆]
  ring

theorem weierstrass_p_transform : weierstrassPTransform := by
  intro p _ g v τ
  exact torsion_wp_smul p g v τ

theorem fricke_invariance : frickeInvariance := by
  intro k p _ g v τ
  obtain ⟨-, hf⟩ := automorphy_factor_mul_smul_ne_zero g τ
  obtain ⟨h₄, h₆, hΔ⟩ := lattice_invariants_smul g τ
  have hFactorPowNe : automorphyFactor g τ ^ 12 ≠ 0 := pow_ne_zero 12 hf
  fin_cases k <;> simp only [frickeFunction]
  · rw [torsion_wp_smul, h₄, h₆, hΔ]
    generalize automorphyFactor g τ = f at hFactorPowNe ⊢
    rw [show f ^ 4 * latticeC4 τ * (f ^ 6 * latticeC6 τ) * (f ^ 2 * torsionWeierstrassP p v τ) =
        f ^ 12 * (latticeC4 τ * latticeC6 τ * torsionWeierstrassP p v τ) by ring, mul_div_mul_left _ _ hFactorPowNe]
  · rw [torsion_wp_smul, h₄, hΔ]
    generalize automorphyFactor g τ = f at hFactorPowNe ⊢
    rw [show (f ^ 4 * latticeC4 τ) ^ 2 * (f ^ 2 * torsionWeierstrassP p v τ) ^ 2 =
        f ^ 12 * (latticeC4 τ ^ 2 * torsionWeierstrassP p v τ ^ 2) by ring, mul_div_mul_left _ _ hFactorPowNe]
  · rw [torsion_wp_smul, h₆, hΔ]
    generalize automorphyFactor g τ = f at hFactorPowNe ⊢
    rw [show f ^ 6 * latticeC6 τ * (f ^ 2 * torsionWeierstrassP p v τ) ^ 3 =
        f ^ 12 * (latticeC6 τ * torsionWeierstrassP p v τ ^ 3) by ring, mul_div_mul_left _ _ hFactorPowNe]

end ArithmeticResults.recursiveStep
