/- Reading edition
Proves derivations kill algebraic elements in characteristic zero, scaling identities for
homogeneous polynomials, constancy of integral power series, and lifting étale ring maps
into multivariable power series.
-/

import P.PureShimura.E.EtaleCoordinateFrameworkStatements
import P.PureShimura.A.AdicCompletenessOfMultivariatePowerSeries

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.ChartAmalgamation
open Subring (inclusion)
open Ideal (span mem_span_singleton)
variable {p n : ℕ} {R R' S A B O : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing A] [CommRing B] [CommRing O]

theorem exists_lift_of_range_subset4 (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, ∀ v, i (g v) = F v :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem hIdem4 (e : R' ≃+* S) (x : R' →+* A) (ι : R →+* R') : (x.comp e.symm.toRingHom).comp (e.toRingHom.comp ι) = x.comp ι :=
  RingHom.ext fun _ => congrArg x (e.symm_apply_apply _)
theorem fiberTranslationCentralizer_of_eq_zero (h : (p : A) = 0) : fiberTranslationCentralizer p A := by
  rw [fiberTranslationCentralizer, Ideal.span_singleton_eq_bot.2 h]; infer_instance
theorem derivation_vanishes_algebraic [IsDomain A] [CharZero A] (d : Derivation ℤ A A) {r : A} (h : IsAlgebraic ℤ r) : d r = 0 := by
  obtain ⟨P, n, e⟩ := h
  induction k : P.natDegree using Nat.strong_induction_on generalizing P with | _ k ih =>
  have := d.map_aeval P r
  rw [e, map_zero, smul_eq_mul] at this
  refine (mul_eq_zero.1 this.symm).elim (fun z => ?_) id
  have c : P.natDegree ≠ 0 := fun c => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero c] at e n
    exact n (by simpa using e)
  exact ih _ (k ▸ Polynomial.natDegree_derivative_lt c) _ (fun z => c (Polynomial.natDegree_eq_zero_of_derivative_eq_zero z)) z rfl
theorem isAlgebraic_of_eq_algebraMap {F : Type} [Field F] [Algebra AlgNumbers F] {S : Subring F} {b : S} {c : AlgNumbers} (e : b.1 = algebraMap _ _ c) : IsAlgebraic ℤ b :=
  (isAlgebraic_algHom_iff S.subtype.toIntAlgHom Subtype.val_injective).1 (show IsAlgebraic ℤ b.1 from e ▸
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ AlgNumbers).2 (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap AlgNumbers F).toIntAlgHom)
theorem isIntegral_map_tower [Algebra O B] (f : R →+* B) {a : R} (h : IsIntegral ℤ a) : IsIntegral O (f a) := (map_isIntegral_int f h).tower_top
theorem extendedLabel_derivation_comp (δ : Derivation ℤ A A) (φ : R →+* A) : IsTwistedDerivation φ (.mk' (fun a => δ (φ a)) (by simp)) := fun a b => by simp [mul_comm]
theorem derivation_vanishes_of_ground_relation (shiftDerivation : existsWeightZeroQuotient) (torsion_bound_of_projection_inputs : UniversalLiftExists) (hp : p.Prime) {t : Fin n → R} (g : EtaleCoordsWithDomainQuotient p t) {ι : R →+* R'} (c : tailComplementSum p ι) {d} (du : DualCoordinates2 d (ι ∘ t))
    (f : R' →+* A) (h : fiberTranslationCentralizer p A) {r} (z : ∀ i, d i r = 0) (δ : Derivation ℤ A A) : δ (f r) = 0 := by
  obtain ⟨⟨d₀, u⟩, k⟩ := shiftDerivation n R t g.1
  replace k := (k d₀ u).2
  have e : ∀ j a, d j (ι a) = ι (d₀ j a) := fun j a => (k R' ι _ (extendedLabel_derivation_comp (d j) ι) a).trans (by simp [show ∀ l, d j (ι (t l)) = _ from du j])
  simpa [z] using DFunLike.congr_fun (((torsion_bound_of_projection_inputs p n R t hp g).2 R' ι c).2.2.2.2.2.2 A (.mk' (fun r => δ (f r) - ∑ j, δ (f (ι (t j))) * f (d j r))
    fun a b => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) h.toIsHausdorff fun a => by
      simp only [AddMonoidHom.mk'_apply, e]
      exact sub_eq_zero.2 (k A (f.comp ι) _ (extendedLabel_derivation_comp δ _) a)) r
theorem sum_product_of_injective_placement {F k : Type} [Field F] [Field k] {S : Subring F} (χ : S →+* k) (β : O →+* k) (i : Function.Injective β) :
    ∃ (Y : Subring F) (χ' : Y →+* O), (∀ a : Y, IsUnit (χ' a) → a.1⁻¹ ∈ Y) ∧ (∀ u s : S, χ s ≠ 0 → χ u / χ s ∈ β.range → u.1 / s.1 ∈ Y) ∧
      ∀ (a b : Y) (u s : S), u.1 * a.1 = s.1 * b.1 → χ u * β (χ' a) = χ s * β (χ' b) := by
  have := RingHom.ker_isPrime χ
  obtain ⟨Z, l, ψ, rfl, v⟩ : ∃ (Z : Subring F) (l : S ≤ Z) (ψ : Z →+* k), ψ.comp (inclusion l) = χ ∧ ∀ a, ψ a ≠ 0 → IsUnit a := by
    have u : ∀ y : (RingHom.ker χ).primeCompl, IsUnit (χ y) := fun y => Ne.isUnit y.2
    refine ⟨_, LocalSubring.le_ofPrime S (RingHom.ker χ), IsLocalization.lift u, IsLocalization.lift_comp u, fun a n => ?_⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker χ).primeCompl a
    exact (IsLocalization.AtPrime.isUnit_mk'_iff _ _ x s).2 fun z => n (by
      beta_reduce; rw [IsLocalization.lift_mk', show χ x = 0 from z, zero_mul])
  have le : (β.range.comap ψ).map Z.subtype ≤ Z := fun _ ⟨a, _, e⟩ => e ▸ a.2
  obtain ⟨g, e⟩ := exists_lift_of_range_subset4 β i (ψ.comp (inclusion le)) (by rintro ⟨_, a, m, rfl⟩; exact m)
  have q : ∀ u s : Z, ψ s ≠ 0 → ψ u / ψ s ∈ β.range → u.1 / s.1 ∈ (β.range.comap ψ).map Z.subtype := fun u s n m => by
    obtain ⟨b, e⟩ := (v s n).exists_right_inv
    refine ⟨u * b, ?_, (congrArg (u.1 * ·) (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e))).trans (div_eq_mul_inv _ _).symm⟩
    rwa [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right ((map_mul ψ s b).symm.trans ((congrArg ψ e).trans (map_one ψ))), ← map_mul] at m
  refine ⟨_, g, fun a u => one_div a.1 ▸ q 1 (inclusion le a) (fun z => (u.map β).ne_zero ((e a).trans z)) ⟨u.unit⁻¹.1, ?_⟩,
    fun u s => q (inclusion l u) (inclusion l s), fun a b u s h => ?_⟩
  · rw [map_units_inv, map_one, one_div]; exact congrArg _ (e a)
  · rw [e, e]
    exact (map_mul ψ _ _).symm.trans ((congrArg ψ (Subtype.ext h)).trans (map_mul ψ _ _))
theorem div_mem_powerSeries_of_order_le {k : Type} [Field k] {f g : LaurentSeries k} (n : g ≠ 0) (h : f ≠ 0 → g.order ≤ f.order) :
    f / g ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range := by
  rcases eq_or_ne f 0 with rfl | m
  · rw [zero_div]; exact zero_mem _
  have := HahnSeries.order_mul (div_ne_zero m n) n
  rw [div_mul_cancel₀ _ n] at this
  exact ⟨_, LaurentSeries.X_order_mul_powerSeriesPart (Int.toNat_of_nonneg (by have := h m; omega))⟩
section
open MvPolynomial
variable {σ : Type} [Fintype σ] {P : MvPolynomial σ O}
theorem hFourK (u : P.IsHomogeneous n) (κ : O →+* R) (c : R) (x) : eval₂ κ (fun l => c * x l) P = c ^ n * eval₂ κ x P := by
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = n from (Finsupp.degree_eq_sum m).symm.trans ((DFunLike.congr_fun Finsupp.degree_eq_weight_one m).trans (u (mem_support_iff.1 k)))]
  ring
theorem exists_homogeneous_eval_eq {σ : Type} (κ : O →+* R) (x : σ → R) {i} (e : x i = 1) (P : MvPolynomial σ O) :
    ∃ (d : ℕ) (G : MvPolynomial σ O), G.IsHomogeneous d ∧ eval₂Hom κ x G = eval₂Hom κ x P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, _, isHomogeneous_C _ a, rfl⟩
  | add _ _ a b =>
    obtain ⟨d, G, a, a'⟩ := a
    obtain ⟨d', G', b, b'⟩ := b
    exact ⟨_, _, (a.mul (isHomogeneous_X_pow i d')).add ((isHomogeneous_X_pow i d).mul b), by
      simp only [map_add, map_mul, map_pow, eval₂Hom_X', e, one_pow, mul_one, one_mul, a', b']⟩
  | mul_X _ l a =>
    obtain ⟨d, G, a, a'⟩ := a
    exact ⟨_, _, a.mul (isHomogeneous_X _ l), by rw [map_mul, map_mul, a']⟩
end
open MvPowerSeries LatticeModel.AuxiliaryHypothesis
variable {σ : Type}
theorem const_of_isIntegral_powerSeries {F : MvPowerSeries σ ℂ} (h : IsIntegral ℂ F) : C (constantCoeff F) = F := by
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one ℂ F (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible h))
  rfl
theorem mem_range_of_mul_unit_const {β : O →+* B} (i : Function.Injective β) {F G : MvPowerSeries σ B} (h : F ∈ (map β).range) (w : O)
    (e : β w * constantCoeff F = 1) (k : G * F ∈ (map β).range) : G ∈ (map β).range := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨u, q⟩ := (isUnit_iff_constantCoeff.2 (IsUnit.of_mul_eq_one_right (b := constantCoeff F) w (i (by
    rw [map_mul, map_one]; exact e)))).exists_right_inv
  rw [← mul_one G, ← map_one (map β), ← q, map_mul, ← mul_assoc]
  exact mul_mem k ⟨u, rfl⟩
theorem etale_lift_powerSeries [Fintype σ] {φ : S →+* R} (h : φ.Etale) (ε : S →+* MvPowerSeries σ O) (x : R →+* O) (e : ∀ a, constantCoeff (ε a) = x (φ a)) :
    ∃ Θ : R →+* MvPowerSeries σ O, Θ.comp φ = ε ∧ constantCoeff.comp Θ = x := by
  algebraize [φ, ε]
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := S) (I := varIdeal σ O)
    ⟨(Ideal.Quotient.mk _).comp (C.comp x), fun r => (Ideal.Quotient.eq.2 (by
      obtain ⟨g, q, -⟩ := exists_scaled_trace_projection (ε r)
      exact (eq_sub_of_add_eq' ((congrArg (C · + _) (e r)).symm.trans q.symm)) ▸ sum_mem fun i _ => Ideal.mul_mem_right _ _ (X_mem_augmentationIdeal i))).symm⟩
  refine ⟨f, f.comp_algebraMap, RingHom.ext fun r => sub_eq_zero.1 ((map_sub constantCoeff (f r) (C (x r))).symm.trans ?_)⟩
  exact (Ideal.span_le (I := RingHom.ker constantCoeff)).2 (by rintro _ ⟨i, rfl⟩; exact constantCoeff_X i)
    (Ideal.Quotient.eq.1 (DFunLike.congr_fun hf r))

end PureShimura2.extendLie.ChartAmalgamation
