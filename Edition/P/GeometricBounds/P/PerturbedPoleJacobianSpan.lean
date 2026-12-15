/- Reading edition
Shows the partial derivatives of relations among perturbed pole functions generate the
unit ideal, by finding at each geometric point some perturbation whose derivative does not
vanish.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PerturbedPoleGenerators
import P.GeometricBounds.I.IntegralClosureDerivativeCriterion
import P.GeometricBounds.F.FormalSmoothnessOfFiltrationBaseChange

noncomputable section

open scoped LaurentSeries TensorProduct

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Expansion2.SmoothnessOfNormalFiltration.PerturbedPoleJacobianSpan
open Genus2 Genus2.LaurentFiltrations PerturbedPoleGenerators Genus2.LaurentFiltrations.Expansion2.IntegralClosureAndPointCriteria.FiltrationBaseChange

private theorem exists_scalar_extension_lift {R : Type} [CommRing R] {g : ℕ} {D : SaturatedFiltration R g} (hD : D.IsStandard) {L : Type}
    [Field L] (ψ : D.ring →+* L) :
    ∃ χ : (D.map (ψ.comp (algebraMap R D.ring))).ring →ₐ[L] L,
      ∀ x : D.ring, χ (filtrationRingMap D (ψ.comp (algebraMap R D.ring)) x) = ψ x := by
  set ρ : R →+* L := ψ.comp (algebraMap R D.ring) with hρ
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (D.map ρ).ring := ((algebraMap L (D.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (D.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : D.ring →ₐ[R] (D.map ρ).ring :=
    { filtrationRingMap D ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [algebraMap_eq_single_zero, BaseChange.map_single2, algebraMap_eq_single_zero] }
  let e₀ : L ⊗[R] D.ring →ₐ[L] (D.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let tensorBasis := Algebra.TensorProduct.basis L (nongapBasis hD)
  have hWitness : ∀ i, e₀ (tensorBasis i) = ⟨(D.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, nongap_basis_apply]
    rfl
  have hli : LinearIndependent L fun i => e₀ (tensorBasis i) := by
    have h := nongap_generators_independent (BaseChange.isStandard_map2 ρ hD)
    have heq : (fun i : {l : ℕ // l ∉ D.order_nonpos_and_gap_encard_eq} => e₀ (tensorBasis i)) = nongapGenerator (D.map ρ) :=
      funext fun i => by rw [hWitness]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (tensorBasis i)) ∘ₗ tensorBasis.repr.toLinearMap :=
      tensorBasis.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (tensorBasis i)) ∘ₗ tensorBasis.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (tensorBasis i)) from hli).comp
        tensorBasis.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (D.map ρ).ring ≤ e₀.range.map (D.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  let linearMap4 : D.ring →ₐ[R] L := { ψ with commutes' := fun _ => rfl }
  let μ : L ⊗[R] D.ring →ₐ[L] L := Algebra.TensorProduct.lift (Algebra.ofId L L) linearMap4 fun _ _ => Commute.all _ _
  refine ⟨μ.comp e.symm.toAlgHom, fun x => ?_⟩
  have hx : filtrationRingMap D ρ x = e (1 ⊗ₜ x) := by
    show filtrationRingMap D ρ x = e₀ (1 ⊗ₜ x)
    simp [e₀, φ]
  rw [AlgHom.comp_apply, hx]
  simp [μ, linearMap4]

private theorem map_aeval_eq_eval_map3 {R A L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing L]
    (ψ : A →+* L) (v : Fin 2 → A) (Q : MvPolynomial (Fin 2) R) :
    ψ (MvPolynomial.aeval v Q) = MvPolynomial.eval (ψ ∘ v) (MvPolynomial.map (ψ.comp (algebraMap R A)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem exists_map_aeval_pderiv_ne_zero (hC : CellDecomposition) {R : Type} [CommRing R] {g : ℕ} {D : SaturatedFiltration R g}
    (hD : D.IsStandard) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.DetectsGeometricGoodReduction fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd D t) (perturbedPoleEven D u) (F t u))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : D.ring →+* L) :
    ∃ t u, ψ (MvPolynomial.aeval ![(⟨perturbedPoleOdd D t, perturbedPoleOdd_mem_ring t⟩ : D.ring), ⟨perturbedPoleEven D u, perturbedPoleEven_mem_ring u⟩]
        (MvPolynomial.pderiv 1 (F t u))) ≠ 0 := by
  have hunit : ∀ k : ℕ, 0 < k → k ≤ (4 * g + 2) ^ 4 → IsUnit (k : R) := by
    intro k hk hkPos
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk hkPos
    have h : IsUnit ((small g : ℕ) : R) := hs
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hDegBound : 4 * g + 1 ≤ (4 * g + 2) ^ 4 := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hCastInj : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit ((ψ.comp (algebraMap R D.ring)) ((j - i : ℕ) : R)) :=
        (hunit (j - i) (by omega) (by omega)).map _
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hF' : ∀ t u, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd (D.map (ψ.comp (algebraMap R D.ring))) t)
      (perturbedPoleEven (D.map (ψ.comp (algebraMap R D.ring))) u)
      (MvPolynomial.map (ψ.comp (algebraMap R D.ring)) (F t u)) := fun t u => by
    rw [← map_perturbedPoleOdd, ← map_perturbedPoleEven]
    exact is_monic_pair_relation_map _ (hF t u)
  have hnorm : IsIntegrallyClosed (D.map (ψ.comp (algebraMap R D.ring))).ring :=
    (hdisc L (ψ.comp (algebraMap R D.ring))).1 ⟨(), by simp⟩
  rw [IntegralClosureDerivativeCriterion.isIntegrallyClosed_iff_pderiv_ne_zero hC.reduction_step4 hC.hModelInput5
    (BaseChange.isStandard_map2 _ hD) hg hCastInj hDegBound _ hF'] at hnorm
  obtain ⟨χ, hχ⟩ := exists_scalar_extension_lift hD ψ
  obtain ⟨t, u, htu⟩ := hnorm χ
  refine ⟨t, u, ?_⟩
  have hy : χ ⟨perturbedPoleOdd (D.map (ψ.comp (algebraMap R D.ring))) t, perturbedPoleOdd_mem_ring t⟩ = ψ ⟨perturbedPoleOdd D t, perturbedPoleOdd_mem_ring t⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (map_perturbedPoleOdd _ D t).symm
  have hz : χ ⟨perturbedPoleEven (D.map (ψ.comp (algebraMap R D.ring))) u, perturbedPoleEven_mem_ring u⟩ = ψ ⟨perturbedPoleEven D u, perturbedPoleEven_mem_ring u⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (map_perturbedPoleEven _ D u).symm
  rw [hy, hz, MvPolynomial.pderiv_map] at htu
  have hWitness : ![ψ ⟨perturbedPoleOdd D t, perturbedPoleOdd_mem_ring t⟩, ψ ⟨perturbedPoleEven D u, perturbedPoleEven_mem_ring u⟩] =
      ψ ∘ ![(⟨perturbedPoleOdd D t, perturbedPoleOdd_mem_ring t⟩ : D.ring), ⟨perturbedPoleEven D u, perturbedPoleEven_mem_ring u⟩] := by
    funext i
    fin_cases i <;> rfl
  rwa [hWitness, ← map_aeval_eq_eval_map3] at htu

theorem span_range_aeval_pderiv_eq_top (hC : CellDecomposition) {R : Type} [CommRing R] {g : ℕ} {D : SaturatedFiltration R g}
    (hD : D.IsStandard) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.DetectsGeometricGoodReduction fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, IsMonicPairRelation (4 * g + 1) (4 * g) (perturbedPoleOdd D t) (perturbedPoleEven D u) (F t u)) :
    Ideal.span (Set.range fun l : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) ×
        (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) =>
      MvPolynomial.aeval ![(⟨perturbedPoleOdd D l.1, perturbedPoleOdd_mem_ring l.1⟩ : D.ring), ⟨perturbedPoleEven D l.2, perturbedPoleEven_mem_ring l.2⟩]
        (MvPolynomial.pderiv 1 (F l.1 l.2))) = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (D.ring ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, u, htu⟩ := exists_map_aeval_pderiv_ne_zero hC hD hg hs hdisc F hF
    ((algebraMap (D.ring ⧸ m) (AlgebraicClosure (D.ring ⧸ m))).comp (Ideal.Quotient.mk m))
  apply htu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨(t, u), rfl⟩)),
    map_zero]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Expansion2.SmoothnessOfNormalFiltration.PerturbedPoleJacobianSpan
