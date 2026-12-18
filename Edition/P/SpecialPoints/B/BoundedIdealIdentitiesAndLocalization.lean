/- Reading edition
Derives bounded ideal identities from vanishing under complex ring homomorphisms and
transfers the stated localization condition to a uniformly bounded factorial.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.E.EffectiveIntegralVanishingIdentities
import P.SpecialPoints.B.BoundedTracesAndRingPresentations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.baseError
open MvPolynomial Setup6 K
variable {F : ℕ → ℕ} (hInput31 : boundedIntegralKernelStatement) (id : LatticeIndexBound) (fl : boundedPrimitiveElementStatement) (f : ∀ R, A 31 R ≤ F R)
theorem polynomial_size_mono4 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : SizeAtMost2 a P) (l : a ≤ b) : SizeAtMost2 b P :=
  ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem ack_thirty_one_le_growth_iterate (g : MonotoneWithAckermannLowerBound F) (R) : A 31 R ≤ hxPolar F R := (up (j := 22 + 9) le_rfl).trans (A_comp_eq_add.ge.trans
  (((ack_mono_right 6).iterate 22 (g.le R)).trans (nat_le_iterate_of_bound g (by norm_num))))
include hInput31 id fl f
theorem effective_integral_vanishing : C.effectiveRadicalMembership F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ ι _ a a₀ c h ⟨Q, q, e⟩ v
  choose P p r using h
  obtain ⟨_, k⟩ := finite_and_card_le_of_sizeAtMost (hundred_le_lam (j := 15) b) (standardProductBasis n) (S := {P | SizeAtMost2 (A 15 R) P ∧ aeval ρ P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial σ ℤ | SizeAtMost2 (A 15 R) P ∧ aeval ρ P = 0}
  rw [A_comp_eq_add, Nat.card_eq_fintype_card] at k
  obtain ⟨N, m, z, l, l', y, t, u⟩ := exists_bounded_integral_ideal_identity (R := A 19 R) hInput31 (hundred_le_lam b) (standardProductBasis n) (Fintype.card_sum.trans_le (ad b (standardProductBasis c) k)) (f := Sum.elim P Subtype.val)
    (Sum.forall.2 ⟨fun i => polynomial_size_mono4 (p i) (standardProductBasis le_rfl), fun i => polynomial_size_mono4 i.2.1 (up le_rfl)⟩) (polynomial_size_mono4 q (standardProductBasis le_rfl)) fun ξ w => by
      obtain ⟨x, o⟩ := gen b id fl n s d ξ fun P m => w (.inr ⟨P, m⟩)
      rw [← o, ← e]
      exact v x fun i => (congrArg x (r i)).trans ((o _).trans (w (.inl i)))
  have o : A 8 (A 19 R) ≤ F R := (up A_comp_eq_add.le).trans (f R)
  refine ⟨N, m, z, l.trans o, l'.trans o, fun i => aeval ρ (y (.inl i)), fun i => ⟨_, polynomial_size_mono4 (t _) o, rfl⟩, ?_⟩
  have := congrArg (aeval ρ) u
  simp only [map_mul, map_pow, map_natCast, map_sum, map_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← r, ← e] at this
  rwa [Finset.sum_eq_zero (s := .univ) (f := fun i => aeval ρ (y (.inr i)) * aeval ρ i.1) fun i _ => mul_eq_zero_of_right _ i.2.2, add_zero] at this
theorem exists_poly_derivation_extends : C.uniformFactorialLocalization F := by
  intro R σ B _ _ _ _ ρ b ⟨n, s, d⟩ m t N h z e
  choose T p r using h
  obtain rfl : t = fun b => aeval ρ (T b) := funext r
  refine etaOfScale s z e (Nat.factorial_pos _) fun L _ w M0 h h' i => ?_
  have n' : Fintype.card (σ ⊕ σ) ≤ A 1 R := Fintype.card_sum.trans_le (ad b (j := 0) n n)
  obtain ⟨_, k⟩ := finite_and_card_le_of_sizeAtMost (hundred_le_lam (j := 20) b) (up n') (S := {P | SizeAtMost2 (A 20 R) P ∧ aeval w P = 0}) fun _ h => h.1
  haveI := Fintype.ofFinite {P : MvPolynomial (σ ⊕ σ) ℤ | SizeAtMost2 (A 20 R) P ∧ aeval w P = 0}
  rw [A_comp_eq_add, Nat.card_eq_fintype_card] at k
  have q : ∀ P : MvPolynomial σ ℤ, SizeAtMost2 (A 15 R) P → SizeAtMost2 (A 20 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ SizeAtMost2 (A 20 R) (hVDep P) := fun P a =>
    (rename_and_transform_size_bounds (hundred_le_lam b) (standardProductBasis n) a).imp (polynomial_size_mono4 · A_comp_eq_add.le) (polynomial_size_mono4 · A_comp_eq_add.le)
  obtain ⟨N', j, z', l, -, y, -, u⟩ := exists_bounded_integral_ideal_identity (R := A 23 R) hInput31 (hundred_le_lam b) (up n') k (f := Subtype.val) (b := X (.inr i)) (fun i => polynomial_size_mono4 i.2.1 (up le_rfl))
    ((integer_poly_size_iff_coeff_bound (hundred_le_lam b)).2 (AlgebraicHeight.poly_bound_X (constantLift b (by norm_num)) _)) fun ξ v => (aeval_X _ _).trans (tangent_coordinate_eq_zero z e (gen b id fl n s d) ξ
      (fun P a => ⟨v ⟨_, (q P a.1).1, (h P a.2).1⟩, v ⟨_, (q P a.1).2, (h P a.2).2⟩⟩) (fun c => v ⟨_, (q _ (polynomial_size_mono4 (p c) (standardProductBasis le_rfl))).2, h' c⟩) i)
  have := congrArg (aeval w) u
  rw [map_sum, Finset.sum_eq_zero fun i _ => (map_mul _ _ _).trans (mul_eq_zero_of_right _ i.2.2), map_mul, map_natCast, map_pow, aeval_X] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (ne_zero_of_dvd_ne_zero M0 (Nat.cast_dvd_cast
    (Nat.dvd_factorial z' (l.trans (A_comp_eq_add.le.trans (f R)))))))

end PureShimuraBounds2.baseError
