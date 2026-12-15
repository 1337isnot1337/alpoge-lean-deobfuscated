/- Reading edition
Develops arithmetic of congruence subgroup levels and rational isomorphisms with bounded
denominators, including congruence closure under products and powers, coherent sequence
compatibility, and uniqueness of Galois-compatible matrix sequences.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.I.IntegerCastAdjointCompatibility
import P.PureShimura.S.SpecialPointsInProductDomains
import P.PureShimura.S.ScalarExtensionOfKillingForm
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.Q
open Matrix PureShimura2.L PureShimura2.LinearGroup PureShimura2.LinearGroup.SubmoduleModel PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.normProduct (IsBoundedIsogeny translateWitt coprimeLevelSet)
open PureShimura2.LinearGroup.CoordinateAgreement (ratio_eq_of_proportional2)
variable {D D' E : Datum2} {α : weights5 D'.n D.n ℚ} {β : weights5 D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : Vec2 D.n ℝ} {γ : IntGL D.n}

def LevelThreeActsFreely : Prop := ∀ (D : Datum2), ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, act2 γ y = y → γ = 1
theorem rational_action_mul (β : weights5 E.n D'.n ℚ) (α : weights5 D'.n D.n ℚ) (y : Vec2 D.n ℝ) : translateWitt (β * α) y = translateWitt β (translateWitt α y) :=
  (congrArg (· *ᵥ y) (ratMatrixToReal_mul β α)).trans (mulVec_mulVec _ _ _).symm
theorem rational_action_one (y : Vec2 D.n ℝ) : translateWitt (D' := D) 1 y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
theorem mulVec_castInt_eq (γ : IntGL D.n) (y : Vec2 D.n ℝ) : translateWitt (D' := D) (queryKey γ.1) y = act2 γ y := congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) y
theorem hom_comp4 {β : weights5 E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨mul_comp3 h.1 h'.1, fun y m => (rational_action_mul β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem den_eq_one_iff_exists_int {m n : ℕ} {A : weights5 m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, queryKey B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem den_mul_eq_one_of_dvd {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem height_mono_dvd (h : IsBoundedIsogeny D D' d α) (p : 0 < N) (c : d ∣ N) : IsBoundedIsogeny D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨den_mul_eq_one_of_dvd (f i j).1 c, den_mul_eq_one_of_dvd (f i j).2 c⟩⟩⟩
theorem exists_height_of_iso (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, IsBoundedIsogeny D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := exists_common_denominator_matrix α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨den_eq_one_iff_exists_int.2 ⟨A, e⟩ i j, den_eq_one_iff_exists_int.2 ⟨B, e'⟩ i j⟩⟩
theorem exists_inverse_denomIso (h : IsBoundedIsogeny D D' d α) : ∃ β, IsBoundedIsogeny D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem exists_int_scaled_of_height (h : IsBoundedIsogeny D D' d α) : ∃ A, queryKey A = (d : ℚ) • α := den_eq_one_iff_exists_int.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem isogeny_trans {β : weights5 E.n D'.n ℚ} (h : IsBoundedIsogeny D D' d α) (h' : IsBoundedIsogeny D' E N β) : ∃ d, IsBoundedIsogeny D E d (β * α) :=
  let ⟨α', a, b, c⟩ := exists_inverse_denomIso h; let ⟨β', a', b', c'⟩ := exists_inverse_denomIso h'
  exists_height_of_iso (hom_comp4 h.2.1 h'.2.1) (hom_comp4 a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem equivariantBasisChange_of_height (h : IsBoundedIsogeny D D' d α) : D.EquivariantBasisChanges D' α := by
  obtain ⟨β, -, a, b⟩ := exists_inverse_denomIso h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem exists_denomIso_of_equivariant (h : D.EquivariantBasisChanges D' α) : ∃ d, IsBoundedIsogeny D D' d α := by
  obtain ⟨β, a, b⟩ := exists_inverse_of_rank_eq h.1 h.2.1
  refine exists_height_of_iso h.2.2 ⟨lie_hom_inverse h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (basis_change_bijective_surjective h).2 m
  exact ((rational_action_mul β α x).symm.trans (by rw [b, rational_action_one])).symm.subst (motive := (· ∈ D.X)) k
theorem congr_one_of_mem_congruence (h : γ ∈ D.level2 M) : sameValueAt M γ.1 1 := (((canonical_heights_holds3 D M).1 γ).1 h).2
theorem mem_principalCongruenceSubgroup_of_congr (h : γ ∈ D.level2 N) (c : sameValueAt M γ.1 1) : γ ∈ D.level2 M := Subgroup.subset_closure ⟨(((canonical_heights_holds3 D N).1 γ).1 h).1, c⟩
theorem exists_denomIso_of_mem_congruence (h : γ ∈ D.level2 M) : ∃ d, IsBoundedIsogeny D D d (queryKey γ.1) := exists_denomIso_of_equivariant ((canonical_heights_holds3 D M).2 γ (((canonical_heights_holds3 D M).1 γ).1 h).1)
theorem exists_mem_principalCongruence_eq_mul {B : SquareMatrix D.n ℤ} (h : D.EquivariantBasisChanges D (queryKey B)) (c : sameValueAt M B 1) : ∃ γ ∈ D.level2 M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := exists_inverse_of_rank_eq h.1 rfl
  have k := congrArg det (harm.killingMatrix2 h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => intMatrixToRat_injective ?_, ?_⟩, c⟩, rfl⟩
  · rw [intMatrixToRat_mul, intMatrixToRat_mul, int_cast_ad_eq_rational_ad, int_cast_ad_eq_rational_ad, int_cast_mulVec_rat]; exact h.2.2.1 _
  · rw [← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast]; exact (mul_eq_smul_one_of_reverse D D _ h).1
theorem congr_one_conj_of_mul_eq_one {n : ℕ} {A B U : SquareMatrix n ℤ} (e : A * B = 1) (c : sameValueAt M U 1) : sameValueAt M (A * (U * B)) 1 := by
  simpa [e] using sameValueAt_mul2 (congr_refl2 (A := A)) (sameValueAt_mul2 c (congr_refl2 (A := B)))
theorem pow_congr_one {n : ℕ} {A : SquareMatrix n ℤ} (c : sameValueAt M A 1) (e : ℕ) : sameValueAt M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact congr_refl2
  | succ e a => simpa [pow_succ] using sameValueAt_mul2 a c
theorem congr_one_of_mul_congr_one {n : ℕ} {A B : SquareMatrix n ℤ} (a : sameValueAt M A 1) (c : sameValueAt M (A * B) 1) : sameValueAt M B 1 := by
  simpa using sameValueAt_trans (sameValueAt_symm (sameValueAt_mul2 a (congr_refl2 (A := B)))) c
theorem bounded_mul6 {n : ℕ} (a : M ∈ coprimeLevelSet n p) (b : N ∈ coprimeLevelSet n p) : M * N ∈ coprimeLevelSet n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem pow_mem6 {n : ℕ} (a : M ∈ coprimeLevelSet n p) (j : ℕ) : M ^ j ∈ coprimeLevelSet n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem large_primes_valid_act (n : ℕ) (h : 0 < Q) : ForAlmostAllPrimes fun p _ => Q ∈ coprimeLevelSet n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem ord2 {n : ℕ} (hp : p.Prime) (a : M ∈ coprimeLevelSet n p) {A B : SquareMatrix n ℤ} (c : sameValueAt M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ sameValueAt M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (sameValueAt_of_dvd (Dvd.intro_left _ rfl) c)
    have c' := congr_iff_reduce_eq2.1 (sameValueAt_of_dvd (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have hPowCong : sameValueAt l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := congr_iff_reduce_eq2.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => pow_congr_one (sameValueAt_of_dvd q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : SquareMatrix n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact pow_congr_one hPowCong e i j)
        (by rw [pow_mul]; exact pow_congr_one e2 _ i j)
theorem dvd_of_pow_dvd_mul {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.ThetaFamilyData} {C' : D'.ThetaFamilyData} {σ : ℂ ≃+* ℂ} {u u' : ℕ → SquareMatrix D.n ℤ}
theorem action_entry_compatible (m : C.GaloisCompatibleData σ y y' u) : IsCoherentSeq u := (C.wf _ _ _ _ m).2.2.2.1
theorem coherent_congr_one_iff_of_dvd {n : ℕ} {u : ℕ → SquareMatrix n ℤ} (c : IsCoherentSeq u) (p : 0 < N) (d : M ∣ N) : sameValueAt M (u M) 1 ↔ sameValueAt M (u N) 1 :=
  ⟨sameValueAt_trans (sameValueAt_symm (c M N p d)), sameValueAt_trans (c M N p d)⟩
theorem action_compatible (m : C.GaloisCompatibleData σ y y' u) (h : γ ∈ D.level2 3) : C.GaloisCompatibleData σ y (act2 γ y') fun N => γ.1 * u N := ((inverse_matching_holds D (correspondenceOfDatum C) σ y y' u m).2.2.1 γ h).1
theorem exists_congr_relating_targets {z : Vec2 D.n ℝ} (m : C.GaloisCompatibleData σ y y' u) (m' : C.GaloisCompatibleData σ y z u') :
    ∃ β ∈ D.level2 3, z = act2 β y' ∧ ∀ N, 0 < N → sameValueAt N (u' N) (β.1 * u N) := by
  simpa using (inverse_matching_holds D (correspondenceOfDatum C) σ y y' u m).2.1 1 (one_mem _) z u' ((PrimeFiltrationFamily.arithmeticAction_one_apply y).symm ▸ m')
theorem congr_of_compatible (f : LevelThreeActsFreely) (m : C.GaloisCompatibleData σ y y' u) (m' : C.GaloisCompatibleData σ y y' u') (p : 0 < N) : sameValueAt N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := exists_congr_relating_targets m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
theorem theta_quotient_eq_of_compatible (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.GaloisCompatibleData σ y y' u) (c : sameValueAt M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (ratio_eq_of_proportional2 ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem exists_values_of_fixed_ratios (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.GaloisCompatibleData σ y y u ∧ sameValueAt M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (theta_quotient_eq_of_compatible p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using action_compatible m (roundedWeight_le_scaled d a), by simpa using sameValueAt_mul2 (congr_one_of_mem_congruence a) c⟩
end PureShimura2.Lattice3.Q
