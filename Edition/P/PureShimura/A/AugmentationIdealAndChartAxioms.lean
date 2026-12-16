/- Reading edition
Characterizes powers of the variable ideal in multivariable power series by vanishing
low-degree coefficients, and defines transport and gauge uniqueness properties. Combines
local axioms to extend Frobenius structures to power series.
-/

import P.PureShimura.N.NilpotentRigidityAndAdicFixedPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix MvPowerSeries
open Transfer4 (WeightedLieData)
variable {n l p m : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A R : Type} [CommRing A] [CommRing R] {a : LocalAlgebraicChart n m R}

variable (m A) in
abbrev augmentationIdeal : Ideal (FormalCoordinateData m A) := Ideal.span (Set.range X)
theorem mem_augIdeal_pow_iff_coeff_zero (r : ℕ) (f : FormalCoordinateData m A) : f ∈ augmentationIdeal m A ^ r ↔ ∀ d : Fin m →₀ ℕ, ∑ i, d i < r → coeff d f = 0 := by
  classical
  have hCoeffXMul : ∀ i (g : FormalCoordinateData m A) d, coeff d (X i * g) = if Finsupp.single i 1 ≤ d then coeff (d - Finsupp.single i 1) g else 0 :=
    fun i g d => by rw [X_def, coeff_monomial_mul, one_mul]
  have dg : ∀ i (d : Fin m →₀ ℕ), ∑ j, (d + Finsupp.single i 1 : Fin m →₀ ℕ) j = ∑ j, d j + 1 := fun i d => by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ']
    refine ⟨fun h => Submodule.mul_induction_on (C := fun f => ∀ d : Fin m →₀ ℕ, ∑ i, d i < r + 1 → coeff d f = 0) h
      (fun u hu v hvMem d e => ?_) fun u v a b d e => by rw [map_add, a d e, b d e, add_zero],
      fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hu
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [mul_comm (c i), mul_assoc, hCoeffXMul]
      split_ifs with q
      · refine (ih _).1 (Ideal.mul_mem_left _ _ hvMem) _ ?_
        have := dg i (d - Finsupp.single i 1)
        rw [tsub_add_cancel_of_le q] at this
        omega
      · rfl
    obtain ⟨g, hg⟩ : ∃ g : Fin m → FormalCoordinateData m A, ∀ i d, coeff d (g i) = if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0 :=
      ⟨fun i d => _, fun _ _ => rfl⟩
    have e : f = ∑ i, X i * g i := MvPowerSeries.ext fun d => by
      have t : ∀ i, coeff d (X i * g i) = if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := fun i => by
        rw [hCoeffXMul, hg, ite_and]
        refine ite_congr (by rw [Finsupp.single_le_iff, Nat.one_le_iff_ne_zero]) (fun q => ite_congr (propext (forall₂_congr
          fun j c => by simp [c.ne])) (fun _ => ?_) fun _ => rfl) fun _ => rfl
        rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 q))]
      simp only [map_sum, t]
      by_cases z : ∃ i, d i ≠ 0
      · obtain ⟨i, hiNonzero, hiMinimal⟩ := (wellFounded_lt (α := Fin m)).has_min {i | d i ≠ 0} z
        have hBelowZero : ∀ j < i, d j = 0 := fun j c => by_contra fun q => hiMinimal j q c
        rw [Finset.sum_eq_single i (fun j _ c => ite_eq_right fun q => (lt_or_gt_of_ne c).elim (fun c => q.1 (hBelowZero j c))
          fun c => hiNonzero (q.2 i c)) (by simp), ite_eq_left ⟨hiNonzero, hBelowZero⟩]
      · simp [h d (by simp [fun i => not_not.1 (not_exists.1 z i)])]
    rw [e]
    refine sum_mem fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ((ih _).2 fun d c => ?_)
    rw [hg, h _ (by rw [dg]; omega), ite_self]
theorem mem_augIdeal_iff_constantCoeff (f : FormalCoordinateData m A) : f ∈ augmentationIdeal m A ↔ constantCoeff f = 0 := by
  rw [← pow_one (augmentationIdeal m A), mem_augIdeal_pow_iff_coeff_zero]
  refine ⟨fun h => h 0 (by simp), fun h d c => ?_⟩
  rwa [show d = 0 from Finsupp.ext fun i => Finset.sum_eq_zero_iff.1 (Nat.lt_one_iff.1 c) i (Finset.mem_univ i)]
theorem padicComplete_quotient_augIdeal_pow (P : TorsionApproximation p A) (r : ℕ) : TorsionApproximation p (FormalCoordinateData m A ⧸ augmentationIdeal m A ^ r) := by
  classical
  refine padicRegularComplete_of_addEquiv_pi (ι := {d : Fin m →₀ ℕ // ∑ i, d i < r}) (AddEquiv.ofBijective (QuotientAddGroup.lift (augmentationIdeal m A ^ r).toAddSubgroup
    (Pi.addMonoidHom fun d : {d : Fin m →₀ ℕ // ∑ i, d i < r} => (coeff d.1).toAddMonoidHom)
    fun f h => funext fun d => (mem_augIdeal_pow_iff_coeff_zero r f).1 h d.1 d.2) ⟨?_, fun v => ?_⟩) P
  · refine (injective_iff_map_eq_zero _).2 fun f h => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_augIdeal_pow_iff_coeff_zero r f).2 fun d c => congrFun h ⟨d, c⟩)
  · exact ⟨Ideal.Quotient.mk _ fun d => if c : ∑ i, d i < r then v ⟨d, c⟩ else 0, funext fun d => dif_pos d.2⟩

variable (p H μ Λ a) in
def ParallelTransportUniqueAt : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x', isChartPlace p I π → AsympMonotone (Ideal.span {π}) x x' →
  (∃! Y, IsPrimrecBoundedIndex H a I x x' Y) ∧ ∀ Y, IsPrimrecBoundedIndex H a I x x' Y → isLatticeAutomorphism H Λ Y ∧ FiniteGrowthAlgebra.EntrywiseCongrMod (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', isLatticeAutomorphism H Λ Y' ∧ Y * hCofWeight p H μ A = hCofWeight p H μ A * Y') ∧
    ∀ x'' Y', AsympMonotone (Ideal.span {π}) x' x'' → IsPrimrecBoundedIndex H a I x' x'' Y' → IsPrimrecBoundedIndex H a I x x'' (Y' * Y)
variable (p H μ Λ a) in
def GaugeNormalFormUniqueAt : Prop := ∀ (A : Type) [CommRing A] I (π : A) x, isChartPlace p I π →
  ∀ Z, ActiveKeysBounded H μ Λ Z → ∃! x', AsympMonotone (Ideal.span {π}) x x' ∧ ∃ Y, IsPrimrecBoundedIndex H a I x x' Y ∧ isWeightTriangular H μ (Y * ex H (π • Z))
variable (p H μ Λ) in
structure AutomorphyHypothesis : Prop where
  hp : p.Prime ∧ 3 < p
  hRelation3 : ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex H μ A
  ch : ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart n m R), a.withinBounds p H μ Λ → ParallelTransportUniqueAt p H μ Λ a ∧ FrobeniusStructureUniqueAt p H μ Λ a ∧ GaugeNormalFormUniqueAt p H μ Λ a
theorem extendedGroupLaw (ty : UniqueFrobeniusLift) (fb : factorization3) (hgZero2 : HasInvariantPlacementSize) : ForAllLargePrimes fun p _ _ H μ Λ _ => AutomorphyHypothesis p H μ Λ :=
  both ty (both fb (both hgZero2 (weight_property_of_primes fun _ _ _ _ _ _ _ hp o E hgZero2 fb ty => ⟨⟨hp, o⟩, E, fun m R _ a k =>
    ⟨ty m R a k, fb m R a k, fun A _ I π x h => (hgZero2 m R a k A I π x h).1⟩⟩)))
namespace AutomorphyHypothesis
variable (W : AutomorphyHypothesis p H μ Λ) (o : a.withinBounds p H μ Λ)
include W
theorem fourPermutations (P : TorsionApproximation p A) : TaggedIndex H μ A := W.hRelation3 A _ P.2 (Ideal.mem_span_singleton_self _)
include o
theorem exists_unique_weight_triangular_pair {I : Ideal A} {π : A} (d : isChartPlace p I π) (x : R →+* A) {k : SquareMatrix n A} (k1_2 : isLatticeAutomorphism H Λ k)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ k i j) : ∃! s : (R →+* A) × SquareMatrix n A, AsympMonotone (Ideal.span {π}) x s.1 ∧
      IsPrimrecBoundedIndex H a I x s.1 s.2 ∧ isWeightTriangular H μ (k * s.2⁻¹) := by
  obtain ⟨ty, -, hgZero2⟩ := W.ch _ _ a o
  have := d.2.2.1
  have E := W.hRelation3 A I this d.2.2.2.1
  obtain ⟨Z, ⟨z, f⟩, -⟩ := E.exists_unique_exp_normal_form d.2.1 (IsAdicComplete.le_jacobson_bot I d.2.2.2.2.1) k1_2 h
  obtain ⟨x', ⟨m1, Y, t, y⟩, u⟩ := hgZero2 A I π x d Z z
  have e := E.exp_isLatticeAutomorphism (IsIrreducibleClosed.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)
  refine ⟨(x', Y), ⟨m1, t, ?_⟩, fun s ⟨hsFirst, t', y'⟩ => ?_⟩
  · have := isWeightTriangular_mul f (inv10 y (bounded_det2 (bounded_mul4 ((ty A I π x x' d m1).2 Y t).1 e)))
    rwa [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det2 e)] at this
  have b := ((ty A I π x _ d hsFirst).2 _ t').1
  have := isWeightTriangular_mul (inv10 y' (bounded_det2 (bounded_mul4 k1_2 (nonsing_inv b)))) f
  rw [Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ (bounded_det2 k1_2), nonsing_inv_nonsing_inv _ (bounded_det2 b)] at this
  obtain rfl := u _ ⟨hsFirst, _, t', this⟩
  exact Prod.ext rfl ((ty A I π x _ d hsFirst).1.unique t' t)
theorem move {φ : A →+* A} (P : TorsionApproximation p A) (L' : Lift p φ) (r : IsPthRootClosed p A) {x : R →+* A} {G₀ G k : SquareMatrix n A} (b : IsLiftCompatible p H a φ x G₀)
    (w : HasIndexFactorization p H μ Λ G) (k1_2 : isLatticeAutomorphism H Λ k) (c : Intertwining2 φ G₀ G k) : ∃! s : (R →+* A) × SquareMatrix n A, StructuralData p H μ Λ a φ G s.1 s.2 ∧
      ∃ Y, IsPrimrecBoundedIndex H a (Ideal.span {(p : A)}) x s.1 Y ∧ s.2 * Y = k := by
  obtain ⟨ty, fb, -⟩ := W.ch _ _ a o
  have d := posDef_succ_smul_sub_of_form_le W.hp.1 W.hp.2 P
  obtain ⟨⟨x', Y⟩, ⟨m1, t, y⟩, u⟩ := W.exists_unique_weight_triangular_pair o d x k1_2 fun i j h => reduce2 L' r (by
    obtain ⟨g, -, rfl⟩ := w
    obtain ⟨g₀, g1, rfl⟩ := ((fb A φ x P L').2 _ b).1
    have e : hCofWeight p H μ A * (g * k * g₀⁻¹) = k.map φ * hCofWeight p H μ A := by
      rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (bounded_det2 g1)]
    have e := congrFun₂ e i j
    have := abs_le.1 ((W.fourPermutations P).w i); have := abs_le.1 ((W.fourPermutations P).w j)
    obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
      ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
    rw [hCofWeight, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (k.map φ i j), pow_succ', mul_assoc] at e
    exact ⟨_, ((P.1.pow _).left e).symm⟩)
  have hyMem18 := ((ty A _ _ x _ d m1).2 _ t).1
  obtain ⟨G₁, hG1Mem, -⟩ := (fb A φ x' P L').1
  refine ⟨(x', k * Y⁻¹), ⟨⟨bounded_mul4 k1_2 (nonsing_inv hyMem18), y, G₁, hG1Mem, computable_nat_mul (commutesWithCalc_symm_inv (((fb A φ x P L').2 _ b).2.2 _ _ _ hG1Mem t) (bounded_det2 hyMem18)) c⟩, Y, t,
    nonsing_inv_mul_cancel_right _ _ (bounded_det2 hyMem18)⟩, ?_⟩
  rintro ⟨x₂, k₂⟩ ⟨f, Y₂, t₂, rfl⟩
  have e := mul_nonsing_inv_cancel_right Y₂ k₂ (bounded_det2 ((ty A _ _ x _ d t₂.1).2 _ t₂).1)
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (u (x₂, Y₂) ⟨t₂.1, t₂, e.symm ▸ f.2.1⟩)
  exact Prod.ext rfl e.symm
theorem existsUnique_lift_gradedFamily (hOrderAux : PowerSeriesLiftProperties) {m' : ℕ} {φ₀ : A →+* A} {φ : FormalCoordinateData m' A →+* FormalCoordinateData m' A} (w : isPowerSeriesFrobeniusLift p φ₀ φ) {G : SquareMatrix n (FormalCoordinateData m' A)} (wn : HasIndexFactorization p H μ Λ G)
    {x : R →+* A} {k : SquareMatrix n A} (f : StructuralData p H μ Λ a φ₀ (G.map constantCoeff) x k) : ∃! s : (R →+* FormalCoordinateData m' A) × SquareMatrix n (FormalCoordinateData m' A),
      StructuralData p H μ Λ a φ G s.1 s.2 ∧ constantCoeff.comp s.1 = x ∧ s.2.map constantCoeff = k := by
  obtain ⟨-, l', P, -, -, c1, c2, -⟩ := hOrderAux p m' A φ₀ W.hp.1 w.1 w.2.1
  obtain ⟨-, fb, -⟩ := W.ch _ _ a o
  obtain ⟨k1_2, hRingEq, G₁, b, c⟩ := gauge_data_map f C (RingHom.ext w.2.2.2)
  rw [Ideal.span_insert] at c2
  have j : augmentationIdeal m' A ≤ (augmentationIdeal m' A ^ 2).comap φ := Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact show φ (X i) ∈ _ from w.2.2.1 i ▸ Ideal.pow_le_pow_right W.hp.1.two_le (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) p))
  refine (existsUnique_congr fun s => and_congr_right' (and_congr ?_ ?_)).1 (existsUnique_structuralData_lift_of_isAdicComplete o fb (W.fourPermutations P) (augmentationIdeal m' A) c2 P
    (padicComplete_quotient_augIdeal_pow w.1) (l' φ w) (fun r => (Ideal.pow_right_mono j _).trans ((Ideal.le_comap_pow φ _).trans (Ideal.comap_mono (by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega))))) wn (z₀ := C.comp x) k1_2 hRingEq fun G₂ b' => ?_)
  · exact (forall_congr' fun f => (mem_augIdeal_iff_constantCoeff _).trans (by rw [map_sub, sub_eq_zero]; rfl)).trans RingHom.ext_iff.symm
  · exact (forall₂_congr fun i j => (mem_augIdeal_iff_constantCoeff _).trans (by rw [Matrix.sub_apply, map_sub, sub_eq_zero]; rfl)).trans Matrix.ext_iff
  · rw [(fb _ φ _ P (l' φ w)).1.unique b' b, ← c, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (· * _) (Matrix.ext fun i j => Ideal.Quotient.eq.2 (by rw [pow_one, mem_augIdeal_iff_constantCoeff]; simp))
end AutomorphyHypothesis

theorem frobenius_power_series_extension (ty : UniqueFrobeniusLift) (fb : factorization3) (hgZero2 : HasInvariantPlacementSize) (hOrderAux : PowerSeriesLiftProperties) : UniqueFrobeniusPowerSeriesExtension := both (extendedGroupLaw ty fb hgZero2) (weight_property_of_primes fun p _ _ _ _ _ _ hp _ _ W _ _ _ a o
    A _ m' φ₀ φ x₀ G₀ G k₀ w r b wn k1_2 c => by
  obtain ⟨s, ⟨f, t⟩, u⟩ := W.move o w.1 w.2.1 (fun a h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
    (IsReduced.eq_zero _ ⟨p, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩))) b (gateInput_map2 wn _) k1_2 c
  obtain ⟨z, ⟨f', e1, e2⟩, u'⟩ := W.existsUnique_lift_gradedFamily o hOrderAux w wn f
  refine ⟨z, ⟨f'.1, f'.2.1, f'.2.2, e1 ▸ e2 ▸ t⟩, fun y ⟨hyMem18, y2, hYThird, hYFinal⟩ => ?_⟩
  have := Prod.ext_iff.1 (u (_, _) ⟨gauge_data_map ⟨hyMem18, y2, hYThird⟩ constantCoeff (lift_comp_constantCoeff hOrderAux hp w).symm, hYFinal⟩)
  exact u' y ⟨⟨hyMem18, y2, hYThird⟩, this⟩)

end PureShimura2.LatticeModel.TriBits
