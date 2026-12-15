/- Reading edition
Reduces quarter-period translations to level four representatives and uses quartic
identities to establish compatibility of theta proportionality with addition on dyadic
torsion.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.G.GaloisActionOnLevelFourCoords
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.T.TwistedThetaAdditionRelations
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : RatCharSpace n → k} {a a' b b' : RatCharSpace n}
open Torsion5.TwistedTheta

theorem exists_quarter_period_rep (E : ℚ → k) {β : RatCharSpace n} (h : 4 • β ∈ intLattice n) : ∃ (i : LayeredIndex n 4) (t : ℚ),
    ∀ θ, AbstractTheta 2 E θ → ∀ A, T E θ A β = E t * T E θ A (hpq2 i) := by
  obtain ⟨z, hz⟩ := mem_int_lattice_iff.1 h
  obtain ⟨i, hl, -⟩ := exists_torsion_rep_mod four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = hpq2 i + l := ⟨β - hpq2 i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + hyPolar (hpq2 i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.remaining_condition _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [rat_symp_eq_bilin, map_add, LinearMap.add_apply, rat_symp_bilin_skew l A]
  congr 2
  ring

theorem four_smul_mem_of_two_smul_mem {β : RatCharSpace n} (h : 2 • β ∈ intLattice n) : 4 • β ∈ intLattice n := sq_smul_mem_int_lattice h

theorem proportional_on_quarter_periods (h : AbstractTheta 2 E θ) (h' : AbstractTheta 2 E θ') {c : k} (p : levelThetaCoord 4 E θ a = c • levelThetaCoord 4 E θ' a')
    {β : RatCharSpace n} (m : 4 • β ∈ intLattice n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := exists_quarter_period_rep E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (hpq2 i) = c * T E θ' (4 • a') (hpq2 i) from congrFun p i]
  ring

theorem dyadic_add_sub_four_smul (d : hYBound8 a) (d' : hYBound8 b) : hYBound8 (a + b) ∧ hYBound8 (a - b) ∧ hYBound8 (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ intLattice n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ intLattice n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem exists_level_four_coord_ne_zero (h : AbstractTheta 2 E θ) (s : SubFamily θ) (d : hYBound8 a) : ∃ i, levelThetaCoord 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (dyadic_add_sub_four_smul d d).2.2
  obtain ⟨i, t, e⟩ := exists_quarter_period_rep E (four_smul_mem_of_two_smul_mem b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (ne_zero3 h _) b₂))⟩

theorem exists_complex_compatible_form (E : ℚ → k) (β : Fin 4 → RatCharSpace n) (h₁ : ∀ j, 4 • β j ∈ intLattice n) (h₂ : 2 • ∑ j, β j ∈ intLattice n) :
    ∃ (κ : LayeredIndex n 2 → k) (ι : LayeredIndex n 2 → Fin 4 → LayeredIndex n 4), ∀ θ, RiemannThetaRelations E θ → ∀ (A : Fin 4 → RatCharSpace n) (B : RatCharSpace n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (hpq2 (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : LayeredIndex n 2) j => exists_quarter_period_rep E (β := β j - δ + hpq2 b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (four_smul_mem_of_two_smul_mem (nsmul_torsion_rep_mem two_ne_zero b)))
  refine ⟨fun b => E (-hyPolar (hpq2 b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.thetaRel
  have s1 : ∀ (A : Fin 4 → RatCharSpace n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.exists_torsion_shift_prod_norm_le fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hProdCongr := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at hProdCongr
  simp only [← add_assoc, add_sub_assoc'] at hProdCongr ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← hProdCongr]
  have hSumEq : ∑ j, hyPolar (β j) (A j) + hyPolar (hpq2 b) (-(2 • (B + δ))) =
      -hyPolar (hpq2 b) (2 • δ) + ∑ j, hyPolar (β j - δ + hpq2 b) (A j - B) := by
    simp only [rat_symp_eq_bilin, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [prod_char_eq_char_sum h, prod_char_eq_char_sum h, ← mul_assoc, ← h.add, hSumEq, h.add]
  ring

variable (h : RiemannThetaRelations E θ) (h' : RiemannThetaRelations E θ') (t : (2 : k) ≠ 0) (s : SubFamily θ) (s' : SubFamily θ') (o : ThetaCompatible E θ θ' 0 0)
include h h'

theorem ThetaCompatible.neg2 (p : ThetaCompatible E θ θ' a a') : ThetaCompatible E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (hpq2 i) = c * T E θ' (4 • -a') (hpq2 i)
  rw [smul_neg, smul_neg, ← neg_neg (hpq2 i), twisted_theta_neg h.thetaRel, twisted_theta_neg h'.thetaRel]
  exact proportional_on_quarter_periods h.thetaRel h'.thetaRel p (smul_neg 4 (hpq2 i) ▸ neg_mem (nsmul_torsion_rep_mem four_ne_zero i))

theorem ThetaCompatible.remaining_condition (p : ThetaCompatible E θ θ' a a') (l : b - a ∈ intLattice n) (l' : b' - a' ∈ intLattice n) : ThetaCompatible E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := levelCoord_add_lattice h.thetaRel a l
  have e' := levelCoord_add_lattice h'.thetaRel a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (ne_zero3 h.thetaRel _) c₀) (inv_ne_zero (ne_zero3 h.thetaRel _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (ne_zero3 h.thetaRel _) _).symm⟩

include t s s' o

theorem ThetaCompatible.add (d : hYBound8 a) (d' : hYBound8 b) (p : ThetaCompatible E θ θ' a a') (q : ThetaCompatible E θ θ' b b') :
    ThetaCompatible E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.neg2 h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.neg2 h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := exists_level_four_coord_ne_zero h.thetaRel s (dyadic_add_sub_four_smul d d').2.1
  obtain ⟨i₀, hi⟩ := exists_level_four_coord_ne_zero h.thetaRel s (dyadic_add_sub_four_smul d d').1
  have m := fun i : LayeredIndex n 4 => nsmul_torsion_rep_mem four_ne_zero i
  have key : ∀ i, levelThetaCoord 4 E θ (a + b) i * (c₀ ^ 2 * levelThetaCoord 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * levelThetaCoord 4 E θ' (a' - b') j * levelThetaCoord 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have hNegSumMem : 4 • -(hpq2 i + hpq2 j) ∈ intLattice n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(hpq2 i + hpq2 j)) ⟨2, hNegSumMem⟩
    rw [zero_add] at x₂
    have my : 4 • (-(hpq2 i + hpq2 j) + y) ∈ intLattice n := smul_add 4 _ y ▸ add_mem hNegSumMem (four_smul_mem_of_two_smul_mem y₁)
    obtain ⟨κ, ι, H⟩ := exists_complex_compatible_form E ![hpq2 i, hpq2 j, -(hpq2 i + hpq2 j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, four_smul_mem_of_two_smul_mem x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, RiemannThetaRelations E θ → ∀ a b : RatCharSpace n, 2 ^ Fintype.card n * (levelThetaCoord 4 E θ (a + b) i *
        levelThetaCoord 4 E θ (a - b) j * T E θ (4 • 0) (-(hpq2 i + hpq2 j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (levelThetaCoord 4 E θ b (ι l 0) * levelThetaCoord 4 E θ (-b) (ι l 1) * levelThetaCoord 4 E θ (-a) (ι l 2) *
          levelThetaCoord 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : RatCharSpace n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := proportional_on_quarter_periods h.thetaRel h'.thetaRel p₀ my
    have z₂ := proportional_on_quarter_periods h.thetaRel h'.thetaRel p₀ (four_smul_mem_of_two_smul_mem x₁)
    have w₁ : T E θ' (4 • 0) (-(hpq2 i + hpq2 j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, twisted_theta_zero h.thetaRel]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, twisted_theta_zero h.thetaRel]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * levelThetaCoord 4 E θ' (a' - b') j / (c₀ ^ 2 * levelThetaCoord 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end diagonalEqualizer.K

end
