/- Reading edition
Derives level-four theta translation and periodicity formulas, proves character sum
cancellation and relates multiplicative actions to linear lifts fixing residues modulo the
lattice.
Plain archive names stay. Read pairing5 as periodicity under a lattice multiple,
act2 as the multiplicative action formula and transfer5 as transfer of the theta
axioms.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.Q.QuarterCoordinatesAndCharacterSums
import P.AdditionalResults.R.RationalLatticeResiduesAndCharacters
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.T.TwistedThetaAdditionRelations
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.L.LevelFourThetaTorsionRealization
set_option autoImplicit false

namespace CanonicalHeights2.P.LevelFourThetaActions
open Torsion5 Matrix
open Transcendence.K (LayeredIndex)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : RatCharSpace n → k} (h : AbstractTheta r e θ)
theorem hSucc (b : LayeredIndex n 4) : 4 • hpq2 b ∈ intLattice n := LatticeResidues.nsmul_torsion_rep_mem (by norm_num) b
theorem rat_torsion_rep_zero : hpq2 (0 : LayeredIndex n 4) = 0 := by ext <;> simp [hpq2]
theorem rat_symp_zero_left (x : RatCharSpace n) : hyPolar 0 x = 0 := by simp [hyPolar]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, TwistedTheta.char_two_mul_int h, mul_one]
theorem rational_phase_finite_order (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (LatticeResidues.character_int_mul_and_ne_zero h _ t).1, ← TwistedTheta.char_two_mul_int h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : RatCharSpace n} (m : 4 • c ∈ intLattice n) (a : RatCharSpace n) (b : LayeredIndex n 4) :
    levelThetaCoord 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + hyPolar (4 • a) (4 • c) + 2 * hyPolar (hpq2 b) (4 • c)) * levelThetaCoord 4 e θ a b := by
  unfold levelThetaCoord
  rw [smul_add, add_right_comm (4 • a), h.remaining_condition _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + hpq2 b)) ?_
  simp only [TwistedTheta.rat_symp_eq_bilin, map_add, LinearMap.add_apply]
  ring
theorem pairing5 {a : RatCharSpace n} {N : ℕ} (u : N • a ∈ intLattice n) (m : ℕ) : levelThetaCoord 4 e θ ((m + N) • a) = levelThetaCoord 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := LatticeResidues.dot_product_integral_of_integral (LatticeResidues.mem_hom_iff_intertwines.1 u).1 (LatticeResidues.mem_hom_iff_intertwines.1 u).2
  obtain ⟨y, hy⟩ := LatticeResidues.symplectic_pairing_integral (hSucc b) u
  have w := TwistedTheta.rat_symp_bilin_skew a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + hyPolar (4 • m • a) (4 • N • a) + 2 * hyPolar (hpq2 b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [TwistedTheta.rat_symp_eq_bilin, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, TwistedTheta.constantCoeff_eq_one h, one_mul]
theorem act2 {g : k → k} (hMulMap : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : RatCharSpace n →ₗ[ℚ] RatCharSpace n} (A : ThetaArithmetic.IsCompatibleTorsionAction e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ intLattice n → U a - a ∈ intLattice n) {a : RatCharSpace n} (u : N • a ∈ intLattice n) : g ∘ levelThetaCoord 4 e θ a = levelThetaCoord 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • hpq2 b ∈ intLattice n := LatticeResidues.up (Dvd.dvd.mul_right (by norm_num) N) (hSucc b)
  have pa : (32 * N) • 4 • a ∈ intLattice n := by
    rw [smul_comm]
    exact nsmul_mem (LatticeResidues.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + hpq2 b) ∈ intLattice n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ intLattice n, U (hpq2 b) = hpq2 b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • hpq2 b) (by rw [show 32 • (8 : ℚ)⁻¹ • hpq2 b = 4 • hpq2 b by module]; exact hSucc b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := LatticeResidues.dot_product_integral_of_integral (LatticeResidues.mem_hom_iff_intertwines.1 m).1 (LatticeResidues.mem_hom_iff_intertwines.1 m).2
  obtain ⟨y, hy⟩ := LatticeResidues.symplectic_pairing_integral (hSucc b) m
  have w := TwistedTheta.rat_symp_bilin_skew l (U a)
  rw [Function.comp_apply]
  unfold levelThetaCoord
  rw [hMulMap, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.remaining_condition _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + hpq2 b)) (ev h (32 * z + y) ?_)
  · simp only [TwistedTheta.rat_symp_eq_bilin, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem sum_symplectic_character_eq_zero [CharZero k] {i : LayeredIndex n 4} (i0 : i ≠ 0) : ∑ j : LayeredIndex n 4, e (2 * hyPolar (hpq2 i) (4 • hpq2 j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : LayeredIndex n 4, e (2 * hyPolar (hpq2 i) (4 • hpq2 j)) ≠ 1 := by
    by_contra! q
    have d := fun x => ofReal_dotProduct (hpq2 i).1 (hpq2 i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => cellsFromWires h.add h.one m ?_) (funext fun x => not_not.1 fun m => cellsFromWires h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (two_mul_nat_cast_div_four _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (two_mul_nat_cast_div_four _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, TwistedTheta.constantCoeff_eq_one h, a]
  refine sum_eq_zero_of_nontrivial_character (χ := fun j : LayeredIndex n 4 => e (2 * hyPolar (hpq2 i) (4 • hpq2 j))) (fun a b => ?_) q
  have m : hpq2 (a + b) - (hpq2 a + hpq2 b) ∈ intLattice n := LatticeResidues.mem_hom_iff_intertwines.2 ⟨fun x => fin_four_add_div_four_sub_eq_int (a.1 x) (b.1 x), fun x => fin_four_add_div_four_sub_eq_int (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := LatticeResidues.symplectic_pairing_integral (hSucc i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [TwistedTheta.rat_symp_eq_bilin, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end CanonicalHeights2.P.LevelFourThetaActions

open CanonicalHeights2.P.LevelFourThetaActions Torsion5 Matrix in
theorem CanonicalHeights2.P.level_four_theta_of_hermitian_lifts (periodPoints2 : CanonicalHeights2.MainStatement2) : CanonicalHeights2.ThetaGaloisLawOnTorsion := by
  intro g e W c ε θ hSystem k lv
  have c0 : c ≠ 0 := fun z => hSystem.sg.thetaTorsion_ne_zero (m := 4) (by decide) (by norm_num) (withTensor 0) (funext fun b => by rw [diagonalEqualizer.RowIndex.level_four_coord_eq_embedded_value hSystem, z, zero_mul]; rfl)
  have h : AbstractTheta 2 ε θ := AbstractTheta.transfer5 e.injective (RingHom.id _) c0 (by simpa only [hSystem.ex, ← hSystem.exceptionRateNNReal] using complex_theta_system hSystem.sg two_ne_zero)
  refine ⟨⟨(periodPoints2 g e W c ε θ hSystem).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => hpq2 ((Fintype.equivFin (Transcendence.K.LayeredIndex (Fin g) 4)).symm j), Fintype.card_pos,
    by convert card_fin_four_pair_le_sixteen_pow g, fun a i => ⟨a + (4 : ℚ)⁻¹ • hpq2 i, _, rational_phase_finite_order h (hyPolar (hpq2 i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => act2 h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := RationalLattice.exists_int_matrix_multiple a
    exact LevelFourThetaActions.fin n (pairing5 h u)
  · obtain ⟨N, n, u⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨M, m, v⟩ := RationalLattice.exists_int_matrix_multiple b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => act2 h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (LatticeResidues.up (dvd_mul_right N M) u) x) (zsmul_mem (LatticeResidues.up (dvd_mul_left M N) v) y)
  · unfold levelThetaCoord
    rw [rat_torsion_rep_zero, show 4 • (a + (4 : ℚ)⁻¹ • hpq2 i) = 4 • a + hpq2 i by module, add_zero, rat_symp_zero_left, TwistedTheta.constantCoeff_eq_one h, one_mul]
  · generalize (Fintype.equivFin (Transcendence.K.LayeredIndex (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • hpq2 (E j)).1 ⬝ᵥ (4 • hpq2 (E j)).2 + hyPolar (4 • a) (4 • hpq2 (E j)))) * levelThetaCoord 4 ε θ (a + hpq2 (E j)) i =
        (∑ j : Transcendence.K.LayeredIndex (Fin g) 4, ε (2 * hyPolar (hpq2 i) (4 • hpq2 j))) * levelThetaCoord 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (hSucc _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * hyPolar (hpq2 i) (4 • hpq2 j)) * levelThetaCoord 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => rational_phase_finite_order h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [sum_symplectic_character_eq_zero h n, zero_mul])⟩
    simp only [rat_torsion_rep_zero, rat_symp_zero_left, mul_zero, TwistedTheta.constantCoeff_eq_one h, Finset.sum_const, Finset.card_univ, nsmul_one]
