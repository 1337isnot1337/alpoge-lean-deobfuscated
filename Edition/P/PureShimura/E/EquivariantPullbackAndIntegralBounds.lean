/- Reading edition
Proves pullback stability of holomorphicity and section bounds along equivariant maps,
derives uniform conjugate estimates for homogeneous polynomials, and produces bounded
multipliers from Galois-equivariant integral relations.
-/

import P.PureShimura.V.VanishingOrderAndIntegralDescent
import P.PureShimura.B.BoundedIntegralityClosureProperties
import P.PureShimura.B.BoundedIntegralityFromRootBounds
import P.PureShimura.A.AlgebraicDefiningIdealFacts
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Filter Topology
open MvPolynomial hiding funext
open W (IntegralBoundedRelation IsBoundedAlgebraic reindexRat)
open W.estimates6
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt.P (holomorphic_iff_chart continuousOn_of_holomorphic2 base_point_mem_domain)
open PureShimura2.LinearGroup.Ab (lam survives)
open Siegel2.F (AlgNumbers)

theorem holomorphic_comp_equivariant_map (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {D₀ D : Datum2} (c₀ : ThetaCoordinateChange D₀) (c : ThetaCoordinateChange D) {g : Matrix (Fin D.n) (Fin D₀.n) ℝ}
    (a : ∀ x, g * ad D₀.L ℝ x = ad D.L ℝ (g *ᵥ x) * g) (b : ∀ y ∈ D₀.X, g *ᵥ y ∈ D.X) {f : Vec2 D.n ℝ → ℂ} (h : D.IsHolomorphicAtIdentity f) :
    D₀.IsHolomorphicAtIdentity fun x => f (g *ᵥ x) := by
  have m := fun x (hx : x ∈ c₀.Ω) => b _ (c₀.bij.1 x hx).1
  refine (holomorphic_iff_chart c₀).2 ((((holomorphic_iff_chart c).1 h).comp (f := fun v => c.cd (g *ᵥ c₀.pt v)) (fun v h => ?_)
    fun v hWitness => (c.bij.2 _ (m v hWitness)).1).congr fun v hWitness => congrArg f (c.bij.2 _ (m v hWitness)).2.1.symm)
  obtain ⟨G, e, -⟩ := survives c hc ce (m v h)
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  have ga : g.map ofReal * D₀.complexAdjoint (c₀.pt v) = D.complexAdjoint (g *ᵥ c₀.pt v) * g.map ofReal := by
    rw [Datum2.complexAdjoint, Datum2.complexAdjoint, L.ad_complexify, L.ad_complexify]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofRealHom) (a _)).trans Matrix.map_mul)
  have gp : g.map ofReal * D₀.pm (c₀.pt v) = D.pm (g *ᵥ c₀.pt v) * g.map ofReal := by
    simp only [Datum2.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, ← Matrix.mul_assoc, ga]
    simp only [Matrix.mul_assoc, ga]
  have o := c₀.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c₀.hAnalytic2.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c₀.pt v) v ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (F.restrictScalars ℝ) _).comp
      (FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord hc ce base_point_mem_domain (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, hPreimageMem, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c₀.pt v)) v
    (c.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal *
    (D₀.pm (c₀.pt v) * c₀.B))).mulVecLin) d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c₀.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w) = g *ᵥ fderiv ℝ c₀.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w)
  rw [e2, hPreimageMem, show ∀ u, permutationTags (g *ᵥ u) = g.map ofReal *ᵥ permutationTags u from fun u => funext (RingHom.map_mulVec ofRealHom g u),
    mulVec_mulVec, ← gp, ← mulVec_mulVec, lam c₀ hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem section_bound_comp_mapsTo {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {B k a} {b : A → κ → ℂ} (h : IntegralBoundedRelation X B k a b) {g : A' → A}
    (m : ∀ y ∈ X', g y ∈ X) : IntegralBoundedRelation X' B k (fun y => a (g y)) fun y => b (g y) :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun y e => q.2.2.1 _ (m y e), q.2.2.2⟩
theorem mono37 {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : IntegralBoundedRelation X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : IntegralBoundedRelation X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩

theorem pull (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : FaithfulEmbeddingsFromColumns := by
  rintro D₀ D kappa κ _ _ θ z α w w' B ⟨hm, baseIndicator, hWidthBound, importedConstantZero, j, hj, hInvJNonneg, d⟩
  refine ⟨fun x hx η hEta n ⟨_, s, s0, h⟩ => ?_, fun k B' F hF hFSpec => ?_⟩
  · obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * j x) baseIndicator
    exact ⟨n, t, ne_zero_pow baseIndicator.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) (hInvJNonneg x hx))), fun i => isBoundedAlgebraic_root baseIndicator (by positivity) (by
      rw [mul_pow, e, mul_assoc]; exact isBoundedAlgebraic_mul_of_le (le_of_mem_set (d i) hx) h)⟩
  obtain ⟨c₀, -⟩ := height_bound_of_offdiag D₀
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have f : D₀.IsHolomorphicAtIdentity fun x => F (reindexRat α x) := holomorphic_comp_equivariant_map hc ce c₀ c (L.realMatrix_mul_ad_eq_ad_mul hm) hm.2 hF
  have d1 := (W.BoundedIntegralClosure.bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 baseIndicator (section_bound_comp_mapsTo (g := reindexRat α) hFSpec hm.2)).2.1
  have d2 := (W.BoundedIntegralClosure.bounded_integrality_closure _ _ κ _ _ 0 _ _ _ _ 0 baseIndicator d1).2.2.2.2 j
  refine ⟨_, (holomorphic_iff_chart c₀).2 ((((holomorphic_iff_chart c₀).1 hj).pow k).mul (((holomorphic_iff_chart c₀).1 f).pow w)),
    (W.BoundedIntegralClosure.bounded_integrality_closure _ _ _ _ _ B _ _ _ _ θ hWidthBound d2).1 d, fun x hx => ⟨fun e => eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (hInvJNonneg x hx))), fun m o => ?_⟩⟩
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 baseIndicator
  exact (vanishingOrder_mul4 (vanishing_order_comp_mulVec _ hm.2 o) (vanishingOrder_zero_of_continuousWithinAt (((continuousOn_of_holomorphic2 c₀ hj x hx).pow k).mul ((continuousOn_of_holomorphic2 c₀ f x hx).pow w)))).congr_left
    fun y => (mul_left_comm _ _ _).trans (congrArg _ (pow_succ' _ _).symm)

theorem exists_norm_eval_conj_le_pow {κ : Type} [Fintype κ] {q : MvPolynomial κ ℂ} {j : ℕ} (h : q.IsHomogeneous j) (z : q ∈ ZilberPinkHolds2 κ) :
    ∃ A : ℝ, ∀ (σ : ℂ ≃+* ℂ) x, ‖eval₂Hom σ.toRingHom x q‖ ≤ A * ‖x‖ ^ j := by
  choose A hA using fun μ => (((minpoly ℤ (q.coeff μ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨∑ μ ∈ q.support, A μ, fun σ x => ?_⟩
  rw [coe_eval₂Hom, eval₂_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun μ m => ?_
  have := hA μ ⟨σ (q.coeff μ), (minpoly.monic (coeff_isIntegral_of_mem z μ)).mem_rootSet.2 ((Polynomial.aeval_algHom_apply
    σ.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])), rfl⟩
  rw [norm_mul, norm_prod, h.degree_eq_sum_deg_support m, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul this (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)) (by positivity) ((norm_nonneg _).trans this)

open Z.A in
theorem bound_of_equivariant_integral : GaloisStableDenominatorBound := by
  rintro A κ _ Y k a b ⟨P, hP, ho, z⟩ st
  classical
  obtain ⟨B, s, hB⟩ := exists_subalgebra_specializations ((Finset.range P.natDegree).biUnion fun m => (P.coeff m).coeffs).finite_toSet
  obtain ⟨φ, -⟩ := hB 1 one_ne_zero
  choose! G hG using fun m (q : m ∈ Finset.range P.natDegree) => exists_map_eq_of_coeffs_subset B (a := P.coeff m) fun c e =>
    s (Finset.mem_biUnion.2 ⟨m, q, e⟩)
  have key : ∀ x ∈ Y, a x ^ P.natDegree + ∑ m ∈ Finset.range P.natDegree,
      aeval (b x) (map (φ : B →+* AlgNumbers) (G m)) * a x ^ m = 0 := fun x hx => by
    have := aeval_specialize_eq_zero_of_mem B φ (η := fun o : Option κ => o.elim (a x) (b x)) (G := X none ^ P.natDegree +
      ∑ m ∈ Finset.range P.natDegree, rename some (G m) * X none ^ m) (galois_invariant_mem_definingIdeal _ _ _ fun σ c => by
        obtain ⟨x', q, t, e1, e2⟩ := st σ c x hx
        have := (W.liftData7.hScale9 (RingHom.id ℂ) (fun n => (ho n).1) t _ _).trans (mul_eq_zero_of_right _ (z x' q))
        rw [← e2, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ_comm, hP.coeff_natDegree, map_one, one_mul] at this
        simp only [map_add, map_sum, map_mul, map_pow, map_X, eval_X, map_rename, eval_rename]
        exact (congrArg _ (Finset.sum_congr rfl fun m q => congrArg (· * _) (congrArg₂ (fun u p => eval u p) e1 (hG m q)))).trans
          this)
    simp only [map_add, map_sum, map_mul, map_pow, map_X, aeval_X, map_rename, aeval_rename] at this
    exact this
  have : Algebra.IsAlgebraic ℤ AlgNumbers := ⟨fun c => (isAlgebraic_algebraMap_iff (algebraMap AlgNumbers ℂ).injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isAlgebraic_coe c))⟩
  obtain ⟨N, hNNeZero, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := ℤ)
    ((Finset.range P.natDegree).biUnion fun m => (map (φ : B →+* AlgNumbers) (G m)).coeffs)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (mul_self_nonneg N)
  have hCastDEq : (d : ℂ) = N * N := by exact_mod_cast hd.symm
  have hq : ∀ m ∈ Finset.range P.natDegree, (C ((d : ℂ) ^ (P.natDegree - m)) * map (algebraMap AlgNumbers ℂ)
      (map (φ : B →+* AlgNumbers) (G m))).IsHomogeneous ((P.natDegree - m) * k) ∧ C ((d : ℂ) ^ (P.natDegree - m)) *
        map (algebraMap AlgNumbers ℂ) (map (φ : B →+* AlgNumbers) (G m)) ∈ ZilberPinkHolds2 κ := fun m q => ⟨((((hG m q ▸ (ho m).1 :
      (map (algebraMap B ℂ) (G m)).IsHomogeneous _).of_map Subtype.val_injective).map _).map _).C_mul _, parameter_bound_factorial_smul fun μ => by
    obtain ⟨i, e⟩ := Nat.exists_eq_add_one.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 q))
    rw [coeff_C_mul, coeff_map, e, pow_succ, mul_assoc]
    refine ((isIntegral_natCast d).pow i).mul ?_
    by_cases n : (map (φ : B →+* AlgNumbers) (G m)).coeff μ = 0
    · rw [n, map_zero, mul_zero]; exact isIntegral_zero
    · have := map_isIntegral_int (algebraMap AlgNumbers ℂ) (hN _ (Finset.mem_biUnion.2 ⟨m, q, coeff_mem_coeffs μ n⟩))
      rw [zsmul_eq_mul, map_mul, map_intCast] at this
      rw [hCastDEq, mul_assoc]
      exact (isIntegral_intCast N).mul this⟩
  choose! H hH using fun m q => exists_norm_eval_conj_le_pow (hq m q).1 (hq m q).2
  have c1 : 1 ≤ 1 + ∑ m ∈ Finset.range P.natDegree, |H m| := le_add_of_nonneg_right (by positivity)
  refine ⟨d, _, Int.natCast_pos.1 (hd ▸ mul_self_pos.2 hNNeZero), isDomain_of_prime_regular Y _ _ k _ _ b _ id _ (fun m => Finset.mem_range.1) hq
    (fun x hx => ?_) (zero_le_one.trans c1) (fun σ x m q => (hH m q σ x).trans ?_)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩
  · rw [← mul_zero ((d : ℂ) ^ P.natDegree), ← key x hx, mul_add, mul_pow, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun m q => ?_)
    rw [map_mul, eval_C, eval_map, ← aeval_def, id, mul_pow, mul_mul_mul_comm, ← pow_add,
      Nat.sub_add_cancel (Finset.mem_range.1 q).le]
  · rw [mul_pow, ← pow_mul, mul_comm k]
    exact mul_le_mul_of_nonneg_right ((((le_abs_self _).trans (Finset.single_le_sum (f := fun m => |H m|)
      (fun _ _ => abs_nonneg _) q)).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_self_pow₀ c1 (Nat.sub_pos_of_lt (Finset.mem_range.1 q)).ne')) (by positivity)

end PureShimura2.AlgebraicIdempotentExists.Q
