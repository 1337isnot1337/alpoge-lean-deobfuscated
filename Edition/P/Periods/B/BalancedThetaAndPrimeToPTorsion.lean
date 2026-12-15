/- Reading edition
Uses balanced theta values and level-nine coordinates to extend fixation of 162-torsion to
prime-to-p torsion and obtains balance from fixation of all 3-power torsion.
-/

import P.Periods.F.FrobeniusReductionOfThetaCoordinates
import P.Periods.B.BalancedThetaCertificatesAndEnumeration

namespace PeriodLatticeRealization

open Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.K

variable {L : ComplexSubfield} [NumberField L] {e : AlgNumbers →+* ℂ} {E : ℚ → AlgNumbers} {g p : ℕ} {X : Ab L e E (Fin g)} [Fact p.Prime]
  {ι : AlgNumbers →+* PadicAlgCl p} {a₀ : RatCharSpace (Fin g)}

omit [NumberField L] in
theorem IsThreeDominant.sub_mem_lattice_of_theta_close (h : IsThreeDominant ι X.θ a₀) (t : p ≠ 3) {a a' : RatCharSpace (Fin g)} {N : ℕ} (n : ¬ p ∣ N)
    (o : N • (a - a') ∈ intLattice _) {κ : AlgNumbers} (k : ∀ b, ‖ι (levelThetaCoord 9 E X.θ a b - κ * levelThetaCoord 9 E X.θ a' b)‖ < ‖ι (X.θ a₀)‖) :
    a - a' ∈ intLattice _ := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := RationalLattice.exists_residue_field_reduction ι
  have m₀ := h.1
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  let w (s : ℚ) : R := ⟨E s, (hR _).2 (norm_embed_exp_eq_one (satisfiesRiemannRelations_of_model X.hFinMod) s).le⟩
  let ϑ (c : RatCharSpace (Fin g)) : R := ⟨X.θ c / X.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div]
    exact div_le_one_of_le₀ (h.2 c).1 pos.le)⟩
  have hθ (c) : X.θ c = X.θ a₀ * ϑ c := (mul_div_cancel₀ _ m₀).symm
  have thetaRel : AbstractTheta 3 (fun s => ρ (w s)) fun c => ρ (ϑ c) :=
    AbstractTheta.transfer5 (f := R.subtype) R.subtype_injective ρ m₀ (by
      have := X.mollify.thetaRel 3 (by decide)
      rwa [funext hθ] at this)
  have three : ((3 : ℕ) : F) ≠ 0 := fun q =>
    t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 ((CharP.cast_eq_zero_iff F p 3).1 q))
  have supp : NonvanishingOnTorsionCosets 3 fun c => ρ (ϑ c) := fun c => (h.2 c).2.imp fun b hb => ⟨hb.1, fun q => by
    have := (hρ _).1 q
    rw [map_div₀, norm_div, hb.2, div_self pos.ne'] at this
    exact lt_irrefl _ this⟩
  have prim : HasPrimitiveRootValues fun s => ρ (w s) := fun m hm => by
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have : NeZero (m : F) := ⟨hm⟩
    have root : IsPrimitiveRoot (w (2 / m)) m := by
      refine IsPrimitiveRoot.of_map_of_injective (f := e.comp R.subtype) ?_ (e.injective.comp Subtype.val_injective)
      convert Complex.isPrimitiveRoot_exp m m0 using 1
      change e (E _) = _
      rw [X.hFinMod.ex, Transcendence.K.ex]
      congr 1
      push_cast
      ring
    rw [← Polynomial.isRoot_cyclotomic_iff, ← Polynomial.map_cyclotomic m ρ]
    exact (root.isRoot_cyclotomic (Nat.pos_of_ne_zero m0)).map
  obtain ⟨x, v, v'⟩ : ∃ x : RatCharSpace (Fin g) → LayeredIndex (Fin g) 9 → R,
      (∀ c b, levelThetaCoord 9 (fun s => ρ (w s)) (fun c => ρ (ϑ c)) c b = ρ (x c b)) ∧ ∀ c b, levelThetaCoord 9 E X.θ c b = X.θ a₀ * x c b :=
    ⟨fun c b => w (hyPolar (hpq2 b) (9 • c)) * ϑ (9 • c + hpq2 b), fun c b => (map_mul ρ _ _).symm, fun c b => by
      rw [levelThetaCoord, hθ (9 • c + hpq2 b), mul_left_comm, MulMemClass.coe_mul]⟩
  have hNormDiffLt (b) : ‖ι (x a b - κ * x a' b)‖ < 1 := by
    have := k b
    rwa [v', v', mul_left_comm, ← mul_sub, map_mul, norm_mul, mul_lt_iff_lt_one_right pos] at this
  have law : ThetaArithmetic.T.HasBihomogeneousAdditionLaw 3 (levelThetaCoord 9 (fun s => ρ (w s)) fun c => ρ (ϑ c)) := ThetaArithmetic.T.level_square_coords_addition_law thetaRel (by decide) three supp
  have κ₁ : κ ∈ R := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (law.ne a')
    rw [v] at hb
    have := (hR _).1 (R.sub_mem (x a b).2 ((hR _).2 (hNormDiffLt b).le))
    rw [sub_sub_cancel, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 hb))).trans this)
  obtain ⟨d, hd⟩ := ThetaArithmetic.T.ThetaInjectivity.exists_proportional_translate law (a := a) (a' := a') (c := ρ ⟨κ, κ₁⟩) (funext fun b => by
    rw [Pi.smul_apply, v, v, smul_eq_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact (hρ _).2 (hNormDiffLt b)) (-a')
  rw [add_neg_cancel, ← sub_eq_add_neg] at hd
  exact ThetaArithmetic.T.mem_lattice_of_proportional_coords thetaRel Nat.prime_three three supp prim (mt (CharP.cast_eq_zero_iff F p N).1 n) o hd

private theorem galois_level_nine_coords_proportional {τ : absoluteGaloisGroup L} (f : FixesTorsion X.Φ τ (2 * 9 ^ 2)) {a a' : RatCharSpace (Fin g)} (u : X.Φ τ a = a') :
    ∃ c : AlgNumbers, ∀ b, τ.1 (levelThetaCoord 9 E X.θ a b) = c * levelThetaCoord 9 E X.θ a' b := by
  have h := X.mollify.thetaRel 2 le_rfl
  have nine : (9 : ℕ) ≠ 0 := by decide
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, hMollifyBound, u₃⟩ := exists_lift_preserving_fixed_torsion X.mollify τ (N := 2 * 9 ^ 2 * m) (by positivity)
  have ha : (2 * 9 ^ 2 * m) • a ∈ intLattice _ := nsmul_mem_lattice_of_dvd2 (dvd_mul_left _ _) hm
  have w := ThetaArithmetic.T.ThetaInjectivity.thetaCoord_add_lattice h nine a' (QuotientAddGroup.eq_iff_sub_mem.1 ((hMollifyBound a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := TwistedTheta.nsmul_torsion_rep_mem nine b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_shift_trivial_phase h nine (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 9 ^ 2 * m) • hpq2 b ∈ intLattice _ := nsmul_mem_lattice_of_dvd2 ⟨18 * m, by ring⟩ hb
  replace ha : (2 * 9 ^ 2 * m) • 9 • a ∈ intLattice _ := smul_comm 9 (2 * 9 ^ 2 * m) a ▸ nsmul_mem ha 9
  rw [Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.remaining_condition _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (E (hyPolar (hpq2 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [TwistedTheta.rat_symp_eq_bilin, map_add, LinearMap.add_apply]
  linear_combination TwistedTheta.rat_symp_bilin_skew y (9 • U a)

theorem IsThreeDominant.FixesTorsion (h : IsThreeDominant ι X.θ a₀) (t : p ≠ 3) {τ : absoluteGaloisGroup L} (f : ActsByResiduePower ι 1 τ.1) (fx : FixesTorsion X.Φ τ 162)
    {N : ℕ} (n : ¬ p ∣ N) : FixesTorsion X.Φ τ N := by
  intro y o
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', q⟩ := QuotientAddGroup.mk_surjective (X.Φ τ a)
  obtain ⟨c, hc⟩ := galois_level_nine_coords_proportional fx q.symm
  have pos : 0 < ‖ι (X.θ a₀)‖ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 h.1)
  refine q.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 (h.sub_mem_lattice_of_theta_close t n (κ := c * X.θ a₀ / τ.1 (X.θ a₀))
    ((QuotientAddGroup.eq_zero_iff _).1 ?_) fun b => ?_)).symm
  · rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, q, smul_sub, ← map_nsmul, o, map_zero, sub_zero]
  have := f (levelThetaCoord 9 E X.θ a b / X.θ a₀) (by
    rw [map_div₀, norm_div, levelThetaCoord, map_mul, norm_mul, norm_embed_exp_eq_one (satisfiesRiemannRelations_of_model X.hFinMod), one_mul]
    exact div_le_one_of_le₀ (h.2 _).1 pos.le)
  rw [← mul_lt_iff_lt_one_right pos, ← norm_neg (ι (_ - _)), ← norm_mul, ← map_neg, ← map_mul, map_div₀ τ.1, hc] at this
  convert this using 3
  have := h.1
  field_simp
  ring

omit [NumberField L] in
private theorem fixesTorsion_mul_three_pow {τ : absoluteGaloisGroup L} {A : ℕ} (hA : A ≠ 0) (h₁ : Jacobian2.FixesTorsion X.Φ τ A)
    (h₂ : ∀ j, Jacobian2.FixesTorsion X.Φ τ (3 ^ j)) (j : ℕ) : Jacobian2.FixesTorsion X.Φ τ (A * 3 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, d, hd⟩ := ThetaArithmetic.T.CoprimePowerDivisibility.coordinateSubmodule (r := 3) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have split : D = x • c • D + y • 3 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [split, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 3 ^ (k + j) * c = d * (A * 3 ^ j) by
      rw [pow_add]; linear_combination 3 ^ j * hd, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 3 ^ (k + j) = 3 ^ k * (A * 3 ^ j) by ring, mul_smul, h, smul_zero])]

theorem exists_dominant_three_torsion_point (t : p ≠ 3) (u : ∀ τ : absoluteGaloisGroup L, ActsByResiduePower ι 1 τ.1 → ∀ j, Jacobian2.FixesTorsion X.Φ τ (3 ^ j)) :
    ∃ a₀, 3 • a₀ ∈ intLattice _ ∧ IsThreeDominant ι X.θ a₀ := by
  obtain ⟨a₀, z₀, hz0Spec⟩ := (abstract_theta_map (X.mollify.thetaRel 3 (by decide)) ι).exists_max_norm_on_every_torsion_coset (by decide)
    (padic_norm_nat_eq_one_of_not_dvd fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 d))
    (theta_norm_ratio_bounded X.hFinMod.sg (by decide) e X.hFinMod.exceptionRateNNReal ι) fun N N₀ => by
      obtain ⟨K, _, le, hK⟩ := exists_number_field_fixing_torsion X.mollify (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, ρ₁, hρ⟩ := RationalLattice.additional_joint_input_proof ι K
      refine ⟨ρ, ρ₁, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := ArithmeticAuxiliaries.norm_descent_of_galois_fixed K p ι (X.θ a) fun σ hσ =>
        theta_fixed_of_fixes_twice_sq_torsion X.mollify (g := upper_companion le σ) (m := N * 3 ^ j) (by positivity) (by
          rw [show 2 * (N * 3 ^ j) ^ 2 = 2 * N ^ 2 * 3 ^ (2 * j) by ring]
          exact fixesTorsion_mul_three_pow (by positivity) (hK σ) (u _ hσ) _) ha
      by_cases w₀ : w = 0
      · left
        simpa [w₀] using hw
      · exact Or.inr (hw ▸ hρ w w₀)
  obtain ⟨b, b₁, b₂⟩ := (hz0Spec 0).2
  rw [zero_add] at b₂
  refine ⟨b, b₁, fun d => z₀ (norm_eq_zero.1 (by rw [← b₂, d, map_zero, norm_zero])), ?_⟩
  rwa [b₂]

end PeriodLatticeRealization
