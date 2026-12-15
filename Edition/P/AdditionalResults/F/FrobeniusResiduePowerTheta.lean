/- Reading edition
Shows the residue-power congruence property is stable under powers, then constructs
theta-type coordinates on which Frobenius-like Galois elements act by scalar-multiplied
q-th powers for odd primes.
-/

import P.AdditionalResults.U.UltrametricThetaNormalization
import P.AdditionalResults.I.InjectivityOfLevelFourCoordinates
import P.AdditionalResults.D.DyadicTorsionFrobeniusReduction

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module

noncomputable section
namespace diagonalEqualizer.stepFiber

variable {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}

theorem residuePower_pow {L : ComplexSubfield} {p q : ℕ} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p} {γ : absoluteGaloisGroup L} (f : ActsByResiduePower ι q γ.1)
    (r : ℕ) : ActsByResiduePower ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := RationalLattice.exists_residue_field_reduction ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := K.exists_frobenius_lift_image hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

theorem exists_theta_coords_of_frobenius {n : Type} [Fintype n] [DecidableEq n] {L : ComplexSubfield} [NumberField L] (Y : Ab L e ε n) {p : ℕ}
    [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p} (t : p ≠ 2)
    (u : ∀ γ : absoluteGaloisGroup L, ActsByResiduePower ι 1 γ.1 → ∀ j, FixesTorsion Y.Φ γ (2 ^ j)) : ∃ (F : Type) (_ : Field F) (E : ℚ → F)
      (θ : RatCharSpace n → F), diagonalEqualizer.K.RiemannThetaRelations E θ ∧ (2 : F) ≠ 0 ∧ NonvanishingOnTorsionCosets 2 θ ∧ ∀ (τ : absoluteGaloisGroup L) q, q ≠ 0 → ActsByResiduePower ι q τ.1 →
        FixesTorsion Y.Φ τ (2 * 4 ^ 2) → ∀ a a' : RatCharSpace n, Y.Φ τ a = a' →
          ∃ c, ∀ b, Torsion5.levelThetaCoord 4 E θ a b ^ q = c * Torsion5.levelThetaCoord 4 E θ a' b := by
  have h := K.satisfiesRiemannRelations_of_model Y.hFinMod
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := RationalLattice.exists_residue_field_reduction ι
  obtain ⟨a₀, -, m₀, hm0Spec⟩ := exists_half_period_padic_max Y.mollify Y.hFinMod (fun d => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 d))
    ι u
  have p₀ := norm_pos_iff.2 ((_root_.map_ne_zero ι).2 m₀)
  obtain ⟨ϑ, hθ⟩ : ∃ ϑ : RatCharSpace n → R, ∀ a, Y.θ a = Y.θ a₀ * ϑ a := ⟨fun a => ⟨Y.θ a / Y.θ a₀, (hR _).2 (by
    rw [map_div₀, norm_div, div_le_one p₀]; exact (hm0Spec a).1)⟩, fun a => (mul_div_cancel₀ _ m₀).symm⟩
  obtain ⟨w, hw⟩ : ∃ w : ℚ → R, ∀ s, ε s = w s := ⟨fun s => ⟨ε s, (hR _).2 (K.norm_embed_exp_eq_one h s).le⟩, fun _ => rfl⟩
  have k := K.reduced_theta_structure ρ h m₀ hw hθ
  have s : NonvanishingOnTorsionCosets 2 fun a => ρ (ϑ a) := fun a => (hm0Spec a).2.imp fun b o => ⟨o.1, fun z => by
    have := o.2
    rw [hθ (a + b), map_mul, norm_mul, mul_eq_left₀ p₀.ne'] at this
    exact ((hρ _).1 z).ne this⟩
  refine ⟨F, _, _, _, k, K.two_ne_zero_of_char_ne_two (p := p) t, s, fun τ q q₀ f fx a a' v => ?_⟩
  obtain ⟨x, v₁, v₂⟩ : ∃ x : RatCharSpace n → LayeredIndex n 4 → R,
      (∀ a b, Torsion5.levelThetaCoord 4 (fun s => ρ (w s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, Torsion5.levelThetaCoord 4 ε Y.θ a b = Y.θ a₀ * x a b :=
    ⟨fun a b => w (hyPolar (hpq2 b) (4 • a)) * ϑ (4 • a + hpq2 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [Torsion5.levelThetaCoord, hw, hθ (4 • a + hpq2 b), mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨y, hy⟩ := galois_coord_proportional_of_fixes Y fx v
  simp only [v₁]
  refine (K.reduction_pow_proportional hR hρ q₀ f (κ := y * Y.θ a₀ / τ.1 (Y.θ a₀)) (fun b => ?_)
    (by simpa only [v₁] using K.Injectivity.exists_levelCoord_ne_zero k s a) (by simpa only [v₁] using K.Injectivity.exists_levelCoord_ne_zero k s a')).imp
    fun _ => And.right
  have := hy b
  rw [v₂, v₂, map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((_root_.map_ne_zero _).2 m₀), mul_comm, this, mul_assoc]

end diagonalEqualizer.stepFiber
