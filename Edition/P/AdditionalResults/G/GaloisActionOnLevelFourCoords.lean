/- Reading edition
Computes how level-four theta coordinates change under translation by the integer lattice.
Shows that a Galois automorphism fixing enough torsion sends level-four coordinates at one
characteristic to a multiple of those at its image.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module

noncomputable section
namespace diagonalEqualizer.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : RatCharSpace n → k}
open Torsion5.TwistedTheta

theorem levelCoord_add_lattice (h : AbstractTheta 2 E θ) (a : RatCharSpace n) {l} (hl : l ∈ intLattice n) :
    levelThetaCoord 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + hyPolar a l)) • levelThetaCoord 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * hf3 _ (hpq2 b) l = z := by
    obtain ⟨w, rfl⟩ := mem_int_lattice_iff.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, nsmul_torsion_rep four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← rat_symp_eq_bilin, hyPolar, hApprox13, dotProduct]⟩
  rw [Pi.smul_apply, levelThetaCoord, levelThetaCoord, smul_add, add_right_comm, h.remaining_condition _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← char_two_mul_int h z, ← h.add,
    ← hz]
  congr 2
  simp only [rat_symp_eq_bilin, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : RatCharSpace n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ intLattice n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end diagonalEqualizer.K

namespace diagonalEqualizer.stepFiber

variable {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}

theorem galois_coord_proportional_of_fixes {n : Type} [Fintype n] [DecidableEq n] {L : ComplexSubfield} [NumberField L] (Y : Ab L e ε n) {τ : absoluteGaloisGroup L}
    (f : FixesTorsion Y.Φ τ (2 * 4 ^ 2)) {a a' : RatCharSpace n} (u : Y.Φ τ a = a') :
    ∃ c : AlgNumbers, ∀ b, τ.1 (Torsion5.levelThetaCoord 4 ε Y.θ a b) = c * Torsion5.levelThetaCoord 4 ε Y.θ a' b := by
  have h := Y.mollify.thetaRel 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, hUBound, u₃⟩ := exists_lift_preserving_fixed_torsion Y.mollify τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ intLattice n := nsmul_mem_lattice_of_dvd2 (dvd_mul_left _ _) hm
  have w := K.levelCoord_add_lattice h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((hUBound a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := TwistedTheta.nsmul_torsion_rep_mem four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := exists_lattice_shift_trivial_phase h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • hpq2 b ∈ intLattice n := nsmul_mem_lattice_of_dvd2 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ intLattice n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.remaining_condition _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (hyPolar (hpq2 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [TwistedTheta.rat_symp_eq_bilin, map_add, LinearMap.add_apply]
  linear_combination TwistedTheta.rat_symp_bilin_skew y (4 • U a)

end diagonalEqualizer.stepFiber
