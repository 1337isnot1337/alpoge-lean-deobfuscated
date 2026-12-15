/- Reading edition
Uses integer matrix kernels, valuation fields over perfect fields, and diagonal torus
action coefficient formulas to derive level bounds from action laws.
-/

import P.Varieties.E.EquationAndFormLawImplications
set_option autoImplicit false

namespace ProjectiveVarieties2.LocalShift
open MvPolynomial Matrix IsLocalRing
theorem kernel_trivial_or_exists_denominator {T : Type} [Fintype T] {N : ℕ} (w : Matrix T (Fin N) ℤ) : ∃ q : ℕ, 0 < q ∧ ((∃ μ ≠ 0, w *ᵥ μ = 0) ∨
    ∀ (k : Type) [Field k] (y : Fin N → k), (q : k) ≠ 0 → w.map (Int.castRingHom k) *ᵥ y = 0 → y = 0) := by
  by_cases h : (wᴴ * w).det = 0
  · obtain ⟨μ, m, e⟩ := exists_mulVec_eq_zero_iff.2 h
    exact ⟨1, one_pos, .inl ⟨μ, m, (conjTranspose_mul_self_mulVec_eq_zero w μ).1 e⟩⟩
  · refine ⟨_, Int.natAbs_pos.2 h, .inr fun k _ y q e => eq_zero_of_mulVec_eq_zero (M := (wᴴ * w).map (Int.castRingHom k)) (fun z => q ?_)
      (by rw [Matrix.map_mul, ← mulVec_mulVec, e, mulVec_zero])⟩
    have z' : (((wᴴ * w).det : ℤ) : k) = 0 := ((Int.castRingHom k).map_det _).trans z
    rw [Nat.cast_natAbs]
    rcases abs_choice (wᴴ * w).det with a | a
    · rw [a, z']
    · rw [a, Int.cast_neg, z', neg_zero]
theorem exists_perfect_residue_extension (k : Type) [Field k] [PerfectField k] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (O : ValuationSubring K) (t : K),
    PerfectField (ResidueField O) ∧ (∀ a, algebraMap k K a ∈ O) ∧ t ≠ 0 ∧ O.valuation t ≠ 1 := by
  let O : ValuationSubring (FractionRing (PowerSeries k)) := .ofSubring (algebraMap (PowerSeries k) _).range (ValuationRing.isInteger_or_isInteger _)
  let f : PowerSeries k →+* O := (algebraMap (PowerSeries k) _).codRestrict O fun a => ⟨a, rfl⟩
  have inj : Function.Injective f := fun a b e => IsFractionRing.injective _ (FractionRing (PowerSeries k)) (congrArg Subtype.val e)
  have sj : Function.Surjective f := fun ⟨_, a, e⟩ => ⟨a, Subtype.ext e⟩
  have nu : ¬ IsUnit (f PowerSeries.X) := fun u => PowerSeries.X_prime.not_isUnit ((MulEquiv.isUnit_map (f := RingEquiv.ofBijective f ⟨inj, sj⟩)).1 u)
  refine ⟨_, _, inferInstance, O, f PowerSeries.X, ?_, fun a => ⟨PowerSeries.C a, rfl⟩, fun z => PowerSeries.X_ne_zero (inj ((Subtype.ext z).trans (map_zero f).symm)),
    fun z => nu ((O.valuation_eq_one_iff _).2 z)⟩
  let _ : Algebra k (ResidueField O) := (((residue O).comp f).comp PowerSeries.C).toAlgebra
  have : Algebra.IsAlgebraic k (ResidueField O) := ⟨fun a => by
    obtain ⟨b, rfl⟩ := (residue_surjective.comp sj) a
    rw [b.eq_X_mul_shift_add_const, Function.comp_apply, map_add, map_add, map_mul, map_mul, (residue_eq_zero_iff _).2 nu, zero_mul, zero_add]
    exact isAlgebraic_algebraMap _⟩
  exact Algebra.IsAlgebraic.perfectField k
theorem prod_zpow_eq_zpow_sum4 {K ι : Type} [Field K] {t : K} (t0 : t ≠ 0) (f : ι → ℤ) (s : Finset ι) : ∏ i ∈ s, t ^ f i = t ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s m ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ t0]
variable {s N : ℕ} {k : Type} [Field k]
theorem co (F : MultiForm s N k) (q : CoordIndex s N) (α : CoordIndex s N →₀ ℕ) : (X q * pderiv q F).coeff α = α q * F.coeff α := by
  induction F using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [X_mul_pderiv_monomial, coeff_smul, coeff_monomial, nsmul_eq_mul]
    split_ifs with h <;> simp [h]
  | add p q a b => simp [mul_add, a, b]
theorem act2 (F : MultiForm s N k) (y : Fin N → k) (α : CoordIndex s N →₀ ℕ) : (matrixAction2 (diagonal y) F).coeff α = (∑ i, (∑ l, (α (l, i) : k)) * y i) * F.coeff α := by
  have e : ∀ l i, ∑ j, C (diagonal y i j) * (X (l, j) * pderiv (l, i) F) = C (y i) * (X (l, i) * pderiv (l, i) F) := fun l i => by
    rw [Finset.sum_eq_single i (fun j _ n => by rw [diagonal_apply_ne' _ n, C_0, zero_mul]) fun n => (n (Finset.mem_univ i)).elim, diagonal_apply_eq]
  simp only [matrixAction2, e, coeff_sum, coeff_C_mul, co, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem sub2 (F : MultiForm s N k) (u : Fin N → k) (h : ∀ α ∈ F.support, ∏ q : CoordIndex s N, u q.2 ^ α q = 1) : linearSubst4 (diagonal u) F = F := by
  have e : ∀ q : CoordIndex s N, (∑ j, C (diagonal u q.2 j) * X (q.1, j) : MultiForm s N k) = C (u q.2) * X q := fun q => by
    rw [Finset.sum_eq_single q.2 (fun j _ n => by rw [diagonal_apply_ne' _ n, C_0, zero_mul]) fun n => (n (Finset.mem_univ _)).elim, diagonal_apply_eq]
  rw [linearSubst4, aeval_def, eval₂_eq']
  refine (Finset.sum_congr rfl fun α hα => ?_).trans F.as_sum.symm
  simp only [e, mul_pow, Finset.prod_mul_distrib, ← C_pow]
  rw [← map_prod C, h α hα, C_1, one_mul, monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, algebraMap_eq]
end ProjectiveVarieties2.LocalShift
open ProjectiveVarieties2.LocalShift MvPolynomial Matrix in
theorem ProjectiveVarieties2.level_bounds_of_action_laws : ProjectiveVarieties2.ActionLaws → ProjectiveVarieties2.DiagonalActionInjective := by
  intro _ s N d
  choose q q0 hq using fun T : Finset (CoordIndex s N →₀ ℕ) => kernel_trivial_or_exists_denominator (Matrix.of fun (α : T) i => ∑ l, (α.1 (l, i) : ℤ))
  refine ⟨∏ T ∈ (multiDegreeSupport s N d).powerset, q T, Finset.prod_pos fun T _ => q0 T, fun k _ _ F y n m hDeg z => ?_⟩
  rw [Nat.cast_prod] at n
  rcases hq F.support with ⟨μ, hMuMem, e⟩ | h
  · obtain ⟨K, _, _, O, t, _, hOSpec, t0, t1⟩ := exists_perfect_residue_extension k
    have le : ∀ t : K, t ≠ 0 → ∀ i, O.valuation t ^ μ i ≤ 1 := fun t t0 i => by
      have w := hDeg K O (GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => t ^ μ i) (by
        rw [det_diagonal]
        exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ t0)) hOSpec (sub2 _ _ fun α hα => by
          have a : ∑ i, (∑ l, (α (l, i) : ℤ)) * μ i = 0 := congrFun e ⟨α, support_map_subset _ _ hα⟩
          simp only [← zpow_natCast, ← _root_.zpow_mul]
          rw [prod_zpow_eq_zpow_sum4 t0, Fintype.sum_prod_type_right, ← zpow_zero t, ← a]
          simp only [← Finset.mul_sum, mul_comm]) i i
      rw [← map_zpow₀, O.valuation_le_one_iff]
      exact (congrArg (· ∈ O) (diagonal_apply_eq (fun i => t ^ μ i) i)).mp w
    refine (hMuMem (funext fun i => ?_)).elim
    have p := O.valuation.pos_iff.2 t0
    have a := le t⁻¹ (inv_ne_zero t0) i
    rw [map_inv₀, _root_.inv_zpow, inv_le_one₀ (zpow_pos p _)] at a
    exact (zpow_eq_one_iff_right₀ p.le t1).1 ((le t t0 i).antisymm a)
  · refine h k y (Finset.prod_ne_zero_iff.1 n _ (Finset.mem_powerset.2 m)) (funext fun α => ?_)
    have a := act2 F y α
    rw [z] at a
    simpa [mulVec, dotProduct] using (mul_eq_zero.1 a.symm).resolve_right (mem_support_iff.1 α.2)
