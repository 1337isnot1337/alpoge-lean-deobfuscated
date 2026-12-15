/- Reading edition
Combines coordinate descent, analytic and numerical hypotheses with the automorphic closed
set criterion to obtain period models over a simple algebraic extension.
-/

import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements
import P.PureShimura.F.FramedFormsAndHolomorphicFunctions
import P.SpecialPoints.A.AlgebraicPolynomialEquationDescent

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F
open PureShimura2 PureShimuraBounds2.termModel MvPolynomial Filter

theorem model_bound_of_growth_and_coordinates (lv : PureShimura2.F.CanonicalHeights2) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) : PeriodCoordinatesSatisfyDomain :=
  fun D M κ _ θ 𝒯 M0 _ b hBasis ζ al => by
  classical
  have le : D.level2 M ≤ D.level2 1 := fun _ u => HasLocalProductExpansion.mem_level_one_of_isAut lv (HasLocalProductExpansion.isAut_unipotent_real lv u)
  obtain ⟨d, d0, hFrameRelation, up, hDescent⟩ := HasLocalProductExpansion.termModel.hAuxHeight lv fr ho le
  obtain ⟨k, hKSpec, full⟩ := b.full
  obtain ⟨N, m, hEntrywise, mp⟩ := exists_homogeneous_monomial_multiples b.model
  obtain ⟨r, ⟨e⟩⟩ : ∃ r, Nonempty (Fin r ≃ (𝒯 × κ) × κ) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial κ ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have hMuHomog : ∀ s, (μ s).IsHomogeneous (N + 1) := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have hMuMem : ∀ K s, μ s ∈ Corresponds κ K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (X_mem_coeff_subring _)
  obtain ⟨g, hg⟩ : ∃ g : 𝒯 × κ → κ → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Vec2 D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have hHomogScale : ∀ y (t : ℂ) p {n} {P : MvPolynomial κ ℂ}, P.IsHomogeneous n →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ n * eval (θ y) P := fun y t p n P h => by
    rw [eval_rename, res, MixedShimura2.toFiltration_smul2 h]
  have hEvalBind : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (MixedShimura2.eval_bind _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (hEntrywise y u).imp fun p n =>
    (hHomogScale y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, IsForm2 D.L D.y₀ (D.level2 M) (k * (N + 1)) f ∧
      ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → f F = Θ y s / d F ^ (k * (N + 1)) := fun s => by
    have hFullSpec := (full (N + 1) (Θ · s)).2 ⟨μ s, hMuHomog s, fun y _ => hΘ y s⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact hDescent _ _ hFullSpec.1.1 hFullSpec.2 (HasLocalProductExpansion.termModel.cusp_of_orders_11223 lv ch nu M0 b (e s).1.1.2 (HasLocalProductExpansion.eval_poly_mem_holomorphic_growth b.holomorphic (Q * X (e s).2)).2 hFullSpec.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have hPowNeZero := fun y F h => pow_ne_zero (k * (N + 1)) (d0 y F h)
  have hThetaEq : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → (θ' · F) = (d F ^ (k * (N + 1)))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ cone2 D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (hPowNeZero y F h)), by rw [mul_smul, ← hThetaEq y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (hFrameRelation y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (hPowNeZero y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (hPowNeZero y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ cone2 D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  obtain ⟨𝒢, g1, g2⟩ := exists_finite_homogeneous_generators hBasis
  obtain ⟨ζ', hZetaSpec, z⟩ := exists_scalar_mul_integral_poly ((𝒢.finite_toSet.biUnion fun G _ => G.support.finite_toSet.image fun m => G.coeff m).insert ζ) (by
    rintro x (rfl | h)
    · exact al
    · obtain ⟨G, u, m, -, rfl⟩ := Set.mem_iUnion₂.1 h
      exact MixedShimura2.mem_algebraic_numbers_iff.1 ((g1 G u).2.1 m))
  have go : ∀ G ∈ 𝒢, G ∈ Corresponds κ (IntermediateField.adjoin ℚ {ζ'}) := fun G u => mem_coeff_subring_iff.2 fun m => by
    by_cases h : m ∈ G.support
    · exact z _ (.inr (Set.mem_biUnion u ⟨m, h, rfl⟩))
    · rw [notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨H1, s1, h1⟩ := frameEquations hZetaSpec (E := fun q : (𝒯 × κ) × (𝒢 ⊕ Fin r) => q.2.elim (fun G => rename (g q.1) G.1)
    fun s => X s * rename (g q.1) (m q.1) - rename (g q.1) (μ s)) (by
      rintro ⟨p, G | s⟩
      exacts [rename_mem _ (go _ G.2), sub_mem (mul_mem (X_mem_coeff_subring _) (rename_mem _ ((mp p).2.1 _))) (rename_mem _ (hMuMem _ s))])
  obtain ⟨H2, s2, h2⟩ := frameEquations hZetaSpec (E := fun p => rename (g p) (m p)) fun p => rename_mem _ ((mp p).2.1 _)
  obtain ⟨P0, p0, p1⟩ := exists_mvPolynomial_aeval_eq_zero hZetaSpec
  obtain ⟨R, ⟨r1, r2⟩, hIntPoly, hRGeSmallR, hRGeKN⟩ :=
    ((s1.and s2).and ((eventually_bounds_mvPolynomial P0).and ((eventually_ge_atTop r).and (eventually_ge_atTop (k * (N + 1)))))).exists
  refine ⟨R, r, N + 1, θ', ζ', z _ (.inl rfl), ⟨hRGeSmallR, ⟨_, mul_pos hKSpec N.succ_pos, hRGeKN, f1, fun j f hf x hx => ?_⟩, fun h => ?_,
    fun J a J' a' h => ?_, ⟨P0, p0, hIntPoly, p1⟩, Set.range H1, Set.range H2, ?_, Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩,
    fun K _ δ V => ⟨?_, ?_⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, hPSpec⟩ := (full (N * j + j) φ).1 ⟨(hOrderAux D _ le).1 ⟨_, a⟩, by
      rw [show k * (N * j + j) = k * (N + 1) * j by ring]; exact a.2.1⟩
    refine ⟨N * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [hThetaEq J F hF, map_pow, hHomogScale _ _ _ h, hHomogScale _ _ _ (mp p).1, ← hPSpec J hF.1, ← c J F hF, pow_mul (d F) (k * (N + 1)) j]
    have w := hPowNeZero J F hF
    generalize d F ^ (k * (N + 1)) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := hEntrywise J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [r1 i, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    refine ⟨Set.forall_mem_range.2 ?_, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
    rintro ⟨p, G | s⟩ <;> refine (h1 _ _).2 ?_
    · obtain ⟨⟨n, h⟩, -, v⟩ := g1 _ G.2
      exact (hHomogScale _ _ _ h).trans (mul_eq_zero_of_right _ (v y u))
    · show eval _ (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0
      rw [map_sub, map_mul, eval_X, hHomogScale _ _ _ (mp p).1, hHomogScale _ _ _ (hMuHomog s), ← hΘ, Pi.smul_apply, smul_eq_mul]
      ring
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h := fun q => (h1 q x).1 (h _ ⟨q, rfl⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, hImageSpec, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.1.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a => (eval_rename _ _ _).symm.trans (h (p, .inl ⟨G, a⟩)))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero (N + 1) hImageSpec) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h (p, .inr s)
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, MixedShimura2.toFiltration_smul2 (hMuHomog s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((joinedRays P _).2 fun n l => (hEvalBind J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ hMuHomog⟩,
        mem_coeff_subring_iff.1 (bind_mem_coeff_subring (homogeneous_component_mem_subring n (mem_coeff_subring_iff.2 (h P a).2)) (hMuMem K))⟩
    · exact (hEvalBind J _).trans ((joinedRays P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ N.succ_pos))),
        mem_coeff_subring_iff.1 (rename_mem _ (mem_coeff_subring_iff.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (hHomogScale _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := hEntrywise J u
      exact (mul_eq_zero.1 ((hHomogScale J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))
end PureShimuraBounds2.F
