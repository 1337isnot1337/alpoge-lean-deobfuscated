/- Reading edition
Obtains finite parameter sets for polynomial vanishing tests and combines theta norm
estimates with bounded congruence representatives to establish existence of setup data.
-/

import P.SpecialPoints.E.EventualGeometricChartBounds
import P.PureShimura.T.ThetaSizeBoundsOnSiegelSets
import P.PureShimura.L.LocalChartsAndFormSpaces
import P.PureShimura.P.ProductsOfThetaBases
import P.PureShimura.C.ComplexStructureProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup.EventualChartEstimates
open Matrix MvPolynomial PureShimura2 HeightSizeComparisons Filter
open EntrywiseAnalyticAt (blockMinGram)

section
variable {κ : Type} {r r' : ℕ}
theorem eventually_integer_poly_bound (P : MvPolynomial κ ℤ) : ∀ᶠ b : ℕ in atTop, SizeAtMost2 b P := by
  filter_upwards [eventually_ge_atTop P.totalDegree, (eventually_all_finset P.support).2 fun m _ => nz |P.coeff m|] with b l h
  refine ⟨l, fun m => by_cases (h m) fun k => ?_⟩
  rw [notMem_support_iff.1 k, abs_zero]
  exact b.cast_nonneg
theorem eventually_parameter_bound_of_coeffs {s : ℕ} {ζ : V s} {Q : MvPolynomial κ ℂ} (h : ∀ m ∈ Q.support, Q.coeff m ∈ Set.range ζ) : ∀ᶠ b in atTop, isDefinable ζ b Q := by
  obtain ⟨P, e⟩ : Q ∈ (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).range := by
    rw [Q.as_sum]
    refine sum_mem fun m k => ?_
    obtain ⟨i, e⟩ := h m k
    rw [monomial_eq, ← e, Finsupp.prod]
    exact mul_mem ((AlgHom.mem_range _).2 ⟨X (.inl i), aeval_X _ _⟩)
      (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ((AlgHom.mem_range _).2 ⟨X (Sum.inr j), aeval_X _ _⟩) _)
  exact (eventually_integer_poly_bound P).mono fun b u => ⟨P, u, e.symm⟩
theorem finite_parameters_for_polynomials {𝒬 : Set (MvPolynomial κ ℂ)} (f : 𝒬.Finite) : ∃ Z : Set ℂ, Z.Finite ∧
    ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, ∀ Q ∈ 𝒬, isDefinable ζ b Q :=
  ⟨⋃ Q ∈ 𝒬, (fun m => Q.coeff m) '' Q.support, f.biUnion fun Q _ => Q.support.finite_toSet.image _, fun _ _ h =>
    (eventually_all_finite f).2 fun _ k => eventually_parameter_bound_of_coeffs fun m u => h (Set.mem_biUnion k ⟨m, u, rfl⟩)⟩
def CutOutInWeight2 (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, (∀ x ∈ S, eval x Q = 0) → eval p' Q = 0) → (∀ i, p i ≠ 0 → p' i ≠ 0) → p' ∈ S
theorem finite_parameters_for_vanishing {S : Set (V r)} (h : CutOutInWeight2 S) : ∃ Z : Set ℂ, Z.Finite ∧ ∀ s (ζ : V s), Z ⊆ Set.range ζ → ∀ᶠ b in atTop, DeterminedByBoundedVanishing ζ b S := by
  obtain ⟨G, e⟩ := IsNoetherian.noetherian (⨅ x ∈ S, RingHom.ker (eval x) : Ideal (MvPolynomial (Fin r) ℂ))
  obtain ⟨Z, f, k⟩ := finite_parameters_for_polynomials (G.finite_toSet.union (Set.finite_range (X : Fin r → MvPolynomial (Fin r) ℂ)))
  have m : ∀ Q, Q ∈ Submodule.span (MvPolynomial (Fin r) ℂ) (G : Set (MvPolynomial (Fin r) ℂ)) ↔ ∀ x ∈ S, eval x Q = 0 := fun Q => by
    rw [e]
    simp only [Submodule.mem_iInf, RingHom.mem_ker]
  refine ⟨Z, f, fun s ζ u => (k s ζ u).mono fun b v p w p' q => h p w p' (fun Q z => ?_) fun i n z => n ?_⟩
  · exact (Submodule.span_le (p := RingHom.ker (eval p'))).2
      (fun g t => (q g (v g (.inl t))).1 ((m g).1 (Submodule.subset_span t) p w)) ((m Q).2 z)
  · simpa [z] using q _ (v _ (.inr ⟨i, rfl⟩))
theorem eval_smul_of_homogeneous9 [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  obtain ⟨ι, _, c, a, e⟩ := LinearGroup.ThetaProductConstruction.binaryEquiv h
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring
theorem eval_append_rename_natAdd (v : V r) (v' : V r') (Q : MvPolynomial (Fin r') ℂ) : eval (Fin.append v v') (rename (Fin.natAdd r) Q) = eval v' Q := by
  rw [eval_rename]
  exact congrArg (eval · Q) (funext (Fin.append_right v v'))
theorem cut2 {A : Type} {Y : Set A} {θ : A → V r} {θ' : A → V r'} {𝒯 blockFamily2} {k j : ℕ} (m : Siegel2.F.ImportedModel Y θ 𝒯) (m' : Siegel2.F.ImportedModel Y θ' blockFamily2)
    {P : Fin r → Fin r → MvPolynomial (Fin r') ℂ} (h : ∀ a c, (P a c).IsHomogeneous k)
    (h' : ∀ a c, ∀ y ∈ Y, θ y a ^ j * θ y c = eval (θ' y) (P a c)) : CutOutInWeight2 {p | ∃ u u', scaledThetaPairs Y θ θ' (u, u') ∧ p = Fin.append u u'} := by
  rintro _ ⟨u, u', ⟨y, hy, s, s', s0, hSecondScale, e⟩, rfl⟩ p' z n
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨v, v', rfl⟩ : ∃ v v', p' = Fin.append v v' := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  have hVNeZeroOfTheta : ∀ i, θ y i ≠ 0 → v i ≠ 0 := fun i h => by simpa using n (Fin.castAdd _ i) (by simpa [s0] using h)
  have hProd5 : ∀ i, θ' y i ≠ 0 → v' i ≠ 0 := fun i h => by simpa using n (Fin.natAdd _ i) (by simpa [hSecondScale] using h)
  have ev : ∀ x ∈ Y, ∀ (w : V r) (t : ℂ) a c, eval (Fin.append w (t • θ' x)) (rename (Fin.natAdd r) (P a c)) =
      t ^ k * (θ x a ^ j * θ x c) := fun x hx w t a c => by rw [eval_append_rename_natAdd, eval_smul_of_homogeneous9 (h a c), h' a c x hx]
  obtain ⟨y', hy', t, t0, rfl⟩ := m'.image v' (Function.ne_iff.2 ((Function.ne_iff.1 (m'.ne y hy)).imp hProd5))
    ((m'.ratIndicator y hy).imp fun T h => ⟨h.1, Finset.prod_ne_zero_iff.2 fun i k => hProd5 i (Finset.prod_ne_zero_iff.1 h.2 i k)⟩)
    fun l Q q w => (eval_append_rename_natAdd v _ _).symm.trans (z _ (by
      rintro _ ⟨_, _, ⟨x, hx, a, a', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [eval_append_rename_natAdd, eval_smul_of_homogeneous9 q, w x hx, mul_zero]))
  obtain ⟨a, ha : θ y' a ≠ 0⟩ := Function.ne_iff.1 (m.ne y' hy')
  have q : ∀ c, v c = v a / θ y' a * θ y' c := fun c => by
    have := z (X (Fin.castAdd r' c) * rename (Fin.natAdd r) (P a a) - X (Fin.castAdd r' a) * rename (Fin.natAdd r) (P a c)) (by
      rintro _ ⟨_, _, ⟨x, hx, b, b', -, -, e⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [map_sub, map_mul, eval_X, Fin.append_left, ev x hx, Pi.smul_apply, smul_eq_mul]
      ring)
    simp only [map_sub, map_mul, eval_X, Fin.append_left, ev y' hy'] at this
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k t0) (pow_ne_zero j ha)) (by linear_combination this)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (m.ne y hy)
  exact ⟨v, _, ⟨y', hy', v a / θ y' a, t, fun n0 => hVNeZeroOfTheta i hi ((q i).trans (by rw [n0, zero_mul])), t0, Prod.ext (funext q) rfl⟩, rfl⟩
end

theorem auxiliary_power_bounds {ε η B J g T φ E : ℝ} {k j : ℕ} (hJCastNonneg : 0 < j) (ε0 : 0 < ε) (hBaseCase7 : 0 < η) (hJ8 : 0 ≤ J) (hStepAux5 : 0 ≤ g) (h1 : ε * J ^ j ≤ φ)
    (h2 : φ ^ k ≤ B * T ^ j) (h3 : η ≤ g * J ^ 2) (hKPow : 1 ≤ E) (E2 : B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)) ≤ E) :
    1 ≤ E * (T ^ 2 * g ^ k) := by
  have n0 : 0 ≤ T ^ 2 * g ^ k := by positivity
  rcases le_total 1 (T ^ 2 * g ^ k) with l | l
  · exact one_le_mul_of_one_le_of_one_le hKPow l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E2 n0)
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc _ ≤ (ε ^ k) ^ 2 * (g * J ^ 2) ^ (k * j) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBaseCase7.le h3 _) (sq_nonneg _)
    _ = ((ε * J ^ j) ^ k) ^ 2 * g ^ (k * j) := by ring
    _ ≤ (B * T ^ j) ^ 2 * g ^ (k * j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      ((pow_le_pow_left₀ (by positivity) h1 k).trans h2) 2) (by positivity)
    _ = B ^ 2 * (T ^ 2 * g ^ k) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_of_le_one n0 l hJCastNonneg.ne') (sq_nonneg _)
variable {D : Datum2} {M k r : ℕ} {θ : Vec2 D.n ℝ → V r}
theorem homogeneousCoefficients_congr {a a' f} (h : D.IsAutomorphicForm M a f) (e : a = a') : D.IsAutomorphicForm M a' f := e ▸ h
theorem theta_coord_has_weight (w : HasLocalProductExpansion.LaurentPoly D M θ k) (i) : D.IsAutomorphicForm M k (θ · i) :=
  homogeneousCoefficients_congr ((w.2 1 _).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩) (mul_one k)
theorem eventually_bounded_coset_reps (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (M0 : 0 < M) : ∀ᶠ b in atTop, ∀ γ ∈ D.level2 3, ∃ t, CellAssignment b t ∧ t⁻¹ * γ ∈ D.level2 M := by
  have := ((finiteIndex D).1 M M0).2
  filter_upwards [eventually_all.2 fun q : D.level2 1 ⧸ (D.level2 M).subgroupOf (D.level2 1) => eventually_all.2 fun i => eventually_all.2 fun j =>
    (nz |q.out.1.1 i j|).and (nz |q.out.1⁻¹.1 i j|)] with b h γ m
  exact ⟨_, h _, Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq'
    (QuotientGroup.mk ⟨γ, ((finiteIndex D).1 3 three_pos).1 m⟩ : D.level2 1 ⧸ (D.level2 M).subgroupOf (D.level2 1))))⟩
variable (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (homogeneous4 : EntrywiseAnalyticAt.automorphicFormsClosure)
include cn homogeneous4
theorem eventually_norm_lower_bound (w : HasLocalProductExpansion.LaurentPoly D M θ k) (a : D.NilpotentConeData) (h : ∃ j f, 0 < j ∧ D.IsAutomorphicForm M j f ∧ EntrywiseAnalyticAt.ActiveKeysBounded a j f) :
    ∀ᶠ E : ℝ in atTop, ∀ y ∈ a.set, 1 ≤ E * (‖θ y‖ ^ 2 * blockMinGram D y ^ k) := by
  obtain ⟨j, f, hJCastNonneg, hFSpec, ε, ε0, lo⟩ := h
  obtain ⟨P, p, e⟩ := (w.2 j _).1 (homogeneousCoefficients_congr (EntrywiseAnalyticAt.Y.pow_homogeneousCoefficients homogeneous4 hFSpec k) (mul_comm j k))
  obtain ⟨B, -, hB⟩ := LinearGroup.ThetaProductConstruction.pow_bound_le_counting_bound p
  obtain ⟨R, hR⟩ := a.hCompact2.1.isBounded.exists_norm_le
  obtain ⟨η, hBaseCase7, -, hη⟩ := Z.Lower.exists_pos_lower_bound_on_ball cn D R
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B ^ 2 / ((ε ^ k) ^ 2 * η ^ (k * j)))] with E hKPow E2
  rintro y ⟨t, t0, x, hx, tr⟩
  have im : ∀ j, 0 ≤ (Complex.I * t j).im := fun j => by simpa using t0 j
  exact auxiliary_power_bounds hJCastNonneg ε0 hBaseCase7 (norm_nonneg _) (norm_nonneg _) (lo x hx _ y im tr) (((norm_pow _ _).symm.trans (congrArg _ (e y tr.1))).trans_le (hB _))
    ((hη x (a.hCompact2.2 hx) (hR x hx)).trans (EntrywiseAnalyticAt.Y.low L.domain_automorphism_properties3 a cn im (a.hCompact2.2 hx) tr)) hKPow E2
theorem exists_norm_lower_bound (bp : EntrywiseAnalyticAt.finiteCover) (gatherAt : PureShimura2.AdaptedPolynomialBasis) (w : HasLocalProductExpansion.LaurentPoly D 3 θ k) : ∃ E : ℝ, ∀ y ∈ D.X, 1 ≤ E * ‖θ y‖ := by
  obtain ⟨c, PP, c0, red⟩ := gatherAt D
  obtain ⟨_, _, g, -⟩ := (cn D).2.2.2.2
  choose 𝒞 fin cast_val_of_dvd lo using fun P => bp D 3 P c ⊤ D.y₀ three_pos c0 ⟨EntrywiseAnalyticAt.P.base_point_mem_domain, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
  obtain ⟨E, hKPow, hE⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_all_finset PP).2 fun P _ =>
    (eventually_all_finite (fin P)).2 fun a m => eventually_norm_lower_bound cn homogeneous4 w a (lo P a m).2.2)).exists
  refine ⟨E, fun y m => ?_⟩
  obtain ⟨γ, p, P, q, u⟩ := red y m
  obtain ⟨a, v, v'⟩ := cast_val_of_dvd P _ ⟨u.1, L.mem_realSpan_top⟩ u
  have e : ‖θ (act2 γ y)‖ ^ 2 * blockMinGram D (act2 γ y) ^ k = ‖θ y‖ ^ 2 * blockMinGram D y ^ k := by
    rw [show θ (act2 γ y) = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k • θ y from funext fun i => (theta_coord_has_weight w i).2 γ p y m, ← (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (Z.Lower.isAut_unipotent_real p) m).2.2,
      norm_smul, norm_pow]
    ring
  refine le_of_sq_le_sq ((one_pow 2).trans_le ((hE P q a v _ v').trans ?_)) (by positivity)
  rw [e, mul_pow]
  exact mul_le_mul (le_self_pow₀ hKPow two_ne_zero) (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1))
    (mul_nonneg (sq_nonneg _) (pow_nonneg (g y m).1.le k)) (sq_nonneg _)

theorem chart_estimates (bp : EntrywiseAnalyticAt.finiteCover) (gatherAt : PureShimura2.AdaptedPolynomialBasis) (wr : FunctionalTranscendence.BoundedWronskianPowerExpansion) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (zero_add_shift_eq_mixed_add_zero : H.growthProp) (ge : EventualDomainAndChartBounds) : ExistsThetaSetupData := fun D C M M0 d => by
  obtain ⟨K, g⟩ := ge D
  have hBaseThree := (C.base 3 three_pos dvd_rfl).1
  have bM := (C.base M M0 d).1
  have lv : D.level2 M ≤ D.level2 3 := Subgroup.closure_mono fun _ u => ⟨u.1, fun i l => (Int.natCast_dvd_natCast.2 d).trans (u.2 i l)⟩
  obtain ⟨k, w⟩ := hBaseThree.full
  obtain ⟨k', hKPrimePos, w'⟩ := bM.full
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hKPrimePos.ne'
  choose Q hq eq using fun J : Fin (K.N + 1) → Fin (C.r 3) => (w.2 (k * (K.N + 1) + 1) _).1 (homogeneousCoefficients_congr (EntrywiseAnalyticAt.Y.pow_homogeneousCoefficients homogeneous4
    (wr D K.toThetaCoordinateChange 3 k (fun i x => C.θ 3 x (J i)) fun i => theta_coord_has_weight w (J i)) k) (by ring))
  choose P hp hPSpec using fun a c => (w' k fun y => C.θ 3 y a ^ j * C.θ 3 y c).1 (homogeneousCoefficients_congr (M := M) (a := k * (j + 1)) (And.imp_right
    (fun h γ m => h γ (lv m))
      ((w.2 (j + 1) _).2 ⟨X a ^ j * X c, (isHomogeneous_X_pow a j).mul (isHomogeneous_X _ _), fun _ _ => by simp⟩)) (mul_comm _ _))
  obtain ⟨Z, f, z⟩ := finite_parameters_for_polynomials (Set.finite_range Q)
  obtain ⟨Z', f', z'⟩ := finite_parameters_for_vanishing (cut2 hBaseThree.model bM.model hp hPSpec)
  obtain ⟨s, ζ, -, e⟩ := (f.union f').fin_param
  obtain ⟨B, n, -, up⟩ := PureShimura2.Z.Lower.exists_poly_growth hBaseThree.holomorphic
  obtain ⟨E, lo⟩ := exists_norm_lower_bound cn homogeneous4 bp gatherAt w
  obtain ⟨c, hc⟩ := zero_add_shift_eq_mixed_add_zero D C
  refine ⟨K, s, ζ, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [g, eventually_ge_atTop M, eventually_ge_atTop (C.r 3), eventually_ge_atTop (C.r M), eventually_ge_atTop k,
    z s ζ (Set.subset_union_left.trans e.ge), z' s ζ (Set.subset_union_right.trans e.ge), ev (n := D.n) B n, ev (n := D.n) E 0, hProd5 c,
    eventually_bounded_coset_reps (D := D) finiteIndex M0] with b g l1 routing_lower_bound exists_singleton_norm_lower_bound locUnif z z' u1 hLeMul3 hLe30 co
  exact ⟨⟨g.1.scaleChain.1, g.1.scaleChain.2, ⟨M0, d, l1⟩, routing_lower_bound, exists_singleton_norm_lower_bound, g.2⟩, ⟨k, locUnif, w, 1, Q, by rw [norm_one, mul_one]; exact Nat.one_le_cast.2 (M0.trans_le l1),
    fun J => ⟨hq J, z _ ⟨J, rfl⟩, fun y m => (eq J y m).trans (one_mul _).symm⟩⟩, ⟨fun y m => ⟨(up y m).trans (u1 y), (lo y m).trans
      (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by rw [pow_zero, mul_one]) (hLeMul3 y)) (norm_nonneg _))⟩, fun y m Y hY h =>
        (hc y m Y hY h).imp fun γ v => ⟨v.1, v.2.trans (mul_le_mul_of_nonneg_right hLe30 (by positivity))⟩⟩, co, z'⟩

end PureShimuraBounds2.ThetaChartSetup.EventualChartEstimates
