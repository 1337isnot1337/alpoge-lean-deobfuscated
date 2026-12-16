/- Reading edition
Shows modular-type functions are closed under products and powers, homogeneous polynomials
transform predictably under field automorphisms, and combines these to prove Galois
conjugates of analytic curves stay in the special locus.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.PureShimura.T.TaylorSeriesUniquenessOfLifts
import P.PureShimura.P.ProjectorLiftDeterminantCocycle

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.M
open PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits PureShimura2.L Matrix Topology Filter MvPolynomial
open EntrywiseAnalyticAt.P (relMatrix)

variable {D : Datum2} {natSmulCancels : D.ThetaFamilyData} {s : TaggedSlotIndex} {M k κ : ℕ} {f f' : Vec2 D.n ℝ → ℂ} {w : ℂ → Vec2 D.n ℝ} {ε : ℝ}
theorem homogeneous_mul (a : D.IsAutomorphicForm M k f) (b : D.IsAutomorphicForm M κ f') : D.IsAutomorphicForm M (k + κ) fun x => f x * f' x :=
  ⟨(relMatrix D).mul_mem a.1 b.1, fun γ c y m => by simp only [a.2 γ c y m, b.2 γ c y m]; ring⟩
theorem homogeneous_pow3 (a : D.IsAutomorphicForm M k f) (n : ℕ) : D.IsAutomorphicForm M (k * n) fun x => f x ^ n :=
  ⟨(relMatrix D).pow_mem a.1 n, fun γ c y m => by simp only [a.2 γ c y m]; ring⟩
theorem theta_coord_homogeneous {ι : Type} {θ : Vec2 D.n ℝ → ι → ℂ} (w : HasLocalProductExpansion.LaurentPoly D M θ k) (i : ι) : D.IsAutomorphicForm M k fun y => θ y i :=
  mul_one k ▸ (w.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
theorem principalCongruence_antitone_dvd (h : k ∣ M) : D.level2 M ≤ D.level2 k :=
  Subgroup.closure_mono fun _ c => ⟨c.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (c.2 i j)⟩
theorem analyticOnNhd_eval_mulVec {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {U} (h : ∀ j, AnalyticOnNhd ℂ (F · j) U) (A : Matrix ι ι ℂ)
    (Q : MvPolynomial ι ℂ) : AnalyticOnNhd ℂ (fun z => eval (A *ᵥ F z) Q) U := by
  simpa only [aeval_eq_eval] using AnalyticOnNhd.aeval_mvPolynomial (f := fun z => A *ᵥ F z) (fun i =>
    Finset.analyticOnNhd_fun_sum (f := fun j z => A i j * F z j) Finset.univ fun j _ => analyticOnNhd_const.mul (h j)) Q
theorem eval_smul_map_homogeneous {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (σ : ℂ →+* ℂ) (c : ℂ) (z : ι → ℂ) :
    eval (c • fun i => σ (z i)) (map σ P) = c ^ k * σ (eval z P) := by
  rw [eval_map, eval₂_eq', eval_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← h.degree_eq_sum_deg_support m |>.symm, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
theorem analytic_comp_curve (b : ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z) (h : f ∈ D.polynomialGrowthFunctions) :
    AnalyticOnNhd ℂ (fun z => f (w z)) (Metric.ball 0 ε) := by
  obtain ⟨φ, d, e⟩ := h.1
  exact ((d.comp (fun z m => (b z m).2.differentiableAt.differentiableWithinAt) fun z m => ⟨_, (b z m).1, rfl⟩).congr
    fun z m => e _ (b z m).1).analyticOnNhd Metric.isOpen_ball
theorem curve_start_and_analytic (frameRigidity_of_inputs : FrameRigidityStatement) {E : Frame2 s D} {y Z} (h : productCoeff s E 0 y) (l : IsNilpotentFrameCurve s E Z w) : w 0 = y ∧ ∃ ε > 0,
    ∀ z ∈ Metric.ball (0 : ℂ) ε, w z ∈ D.X ∧ AnalyticAt ℂ (fun z => D.co D.y₀ (w z)) z :=
  ⟨(frameRigidity_of_inputs D s E y h).1 _ (zero_smul ℂ Z ▸ l.2.self_of_nhds :), Metric.eventually_nhds_iff_ball.1
    ((l.2.mono fun _ => And.left).and (((frameRigidity_of_inputs D s E y h).2.2.2.2 Z l.1).2 w l).1.eventually_analyticAt)⟩
theorem matchedBasic_map {m : ℕ} {R : Type} [CommRing R] {t : Fin m → R} {B} {ψ : R →+* PowerSeries ℂ} {Z} (h : MatchedBasic s t B ψ Z)
    (σ : ℂ →+* ℂ) : MatchedBasic s t B ((PowerSeries.map σ).comp ψ) (σ ∘ Z) := by
  obtain ⟨Y, y, a, e⟩ := h
  have d : ∀ F, PowerSeries.derivative (PowerSeries.map σ F) = PowerSeries.map σ (PowerSeries.derivative F) := fun F =>
    PowerSeries.ext fun n => by simp [PowerSeries.coeff_derivative]
  refine ⟨Y.map (PowerSeries.map σ), (congrArg σ.mapMatrix y).trans (map_one _), ?_, (Matrix.ext fun i j => d _).trans
    ((congrArg (PowerSeries.map σ).mapMatrix e).trans ((Matrix.map_mul (f := PowerSeries.map σ)).trans ?_))⟩
  · have := isWeightTriangular_map a (PowerSeries.map σ)
    rw [Matrix.map_mul, (weightData_map (s := s) PowerSeries.C).map_ex] at this
    simpa [Function.comp_def] using this
  · rw [← ad_map_ringHom]; congr 2; funext c
    simp only [Finset.sum_apply, Function.comp_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (d _).symm
theorem exists_root_of_pow_eq {ι : Type} {P : Polynomial (MvPolynomial ι ℂ)} {σ : ℂ →+* ℂ} {r r' : ι → EntrywiseAnalyticAt} {a a' : EntrywiseAnalyticAt}
    (e : ∀ j, T (r' j) = PowerSeries.map σ (T (r j))) (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun j => ev z (r j)) (ev z a) = 0)
    (h' : ∀ᶠ z in 𝓝 0, ∃ v c, (∀ j, ev z (r' j) = σ (v j)) ∧ ev z a' = σ c ∧ P.eval₂ (eval v) c = 0) (o : ev 0 a' = σ (ev 0 a))
    (n : P.derivative.eval₂ (eval fun j => ev 0 (r j)) (ev 0 a) ≠ 0) : PowerSeries.map σ (T a) = T a' := by
  have c : ∀ z, (ev z).comp (eval₂Hom degreeBlock r) = eval fun j => ev z (r j) := fun z => ringHom_ext (fun c => by simp; rfl) (by simp)
  have t : ∀ Q : Polynomial _, (Q.map (T.comp (eval₂Hom (degreeBlock.comp σ) r'))).eval (PowerSeries.map σ (T a)) =
      PowerSeries.map σ (T (Q.eval₂ (eval₂Hom degreeBlock r) a)) := fun Q => by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
    congr 1; exact ringHom_ext (by simp [taylorRingHom_const]) (by simp [e])
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (T.comp (eval₂Hom (degreeBlock.comp σ) r'))) ?_ ?_
    (fun u => (PowerSeries.isUnit_constantCoeff _ u).ne_zero ((map_sub _ _ _).trans (sub_eq_zero.2
      ((congrArg σ (taylor_constantCoeff a)).trans (o.symm.trans (taylor_constantCoeff a').symm))))) ?_
  · rw [t, (taylorRingHom_eq_iff (b := 0)).2 (h.mono fun z k => by rwa [Polynomial.hom_eval₂, c]), map_zero, map_zero]
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, (taylorRingHom_eq_iff (b := 0)).2 (h'.mono fun z ⟨v, c, k1_2, k2, k⟩ => ?_), map_zero]
    rw [Polynomial.hom_eval₂, k2, show (ev z).comp _ = σ.comp (eval v) from ringHom_ext (fun c => by simp; rfl) (by simp [k1_2]),
      ← Polynomial.hom_eval₂, k, map_zero, map_zero]
  · rw [Polynomial.derivative_map, t]
    refine PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit ((congrArg σ (taylor_constantCoeff _)).trans_ne ((map_ne_zero σ).2 ?_)))
    rwa [Polynomial.hom_eval₂, c]

theorem galois_conjugate_curve_stability (frameRigidity_of_inputs : FrameRigidityStatement) (exists_separating_form : ModularFunctionAlgebraicity) (hPrimeCase : CharacterizationStatement) (m0 : LinearGroup.FrobeniusNorm) : GaloisConjugateCurveStability := by
  intro D natSmulCancels s K N g x y E σ u M S Z w w' hw M0 hMDiv h hSize sz mk cl l l' hS
  obtain ⟨ψ, a1, a2, a3, t⟩ := analytic_curve_lift frameRigidity_of_inputs D natSmulCancels s K N g x y E _ w h l
  obtain ⟨ψ', hScaledN, hTagCap, hFirstCard, t'⟩ := analytic_curve_lift frameRigidity_of_inputs D natSmulCancels s K N g x y E _ w' h l'
  obtain rfl := series_lift_unique D natSmulCancels s K N g _ ψ' _ (fun r => (congrArg σ (a1 r)).trans ((hSize r).trans (hScaledN r).symm))
    (fun c => by simp [a2, hTagCap, hSize]) (matchedBasic_map a3 σ) hFirstCard
  obtain ⟨hEq, ε, e0, b⟩ := curve_start_and_analytic frameRigidity_of_inputs (product_coeff_of_chart h) l
  obtain ⟨hEqPrime, ε', hEpsPos, b'⟩ := curve_start_and_analytic frameRigidity_of_inputs (product_coeff_of_chart h) l'
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) e0
  have hZeroMem := Metric.mem_ball_self (x := (0 : ℂ)) hEpsPos
  have B := (natSmulCancels.base M M0 hMDiv).1
  obtain ⟨k, wt⟩ : ∃ k, HasLocalProductExpansion.LaurentPoly D 3 (natSmulCancels.θ 3) k := (natSmulCancels.base 3 three_pos dvd_rfl).1.full
  obtain ⟨_ | e, ⟨hK6, full⟩⟩ := B.full
  · exact absurd hK6 (lt_irrefl 0)
  have θ : D.IsAutomorphicForm M k fun x => natSmulCancels.θ 3 x g.i := ⟨(theta_coord_homogeneous wt _).1, fun γ c => (theta_coord_homogeneous wt _).2 γ (principalCongruence_antitone_dvd hMDiv c)⟩
  obtain ⟨A, -, li⟩ := natSmulCancels.lin M σ y y u M0 hMDiv mk
  have hRelSpec : ∀ x x', natSmulCancels.IsConjugateAtLevel σ u M x x' → x ∈ D.X ∧ (∃ c : ℂ, c ≠ 0 ∧ ∀ n, ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous n →
      eval (A *ᵥ natSmulCancels.θ M x') (map σ Q) = c ^ n * σ (eval (natSmulCancels.θ M x) Q)) ∧ (natSmulCancels.θ 3 x' g.i ≠ 0 → natSmulCancels.θ 3 x g.i ≠ 0) ∧
      ∀ j, Siegel2.F.embed2 (natSmulCancels.θ 3) g.i x' j = σ (Siegel2.F.embed2 (natSmulCancels.θ 3) g.i x j) := fun x x' ⟨v, m, c⟩ => by
    obtain ⟨q, -, d, n, e⟩ := (natSmulCancels.ex 3 σ three_pos dvd_rfl sz).2 x x' v m (natSmulCancels.wf _ _ _ _ m).2.2.1
    exact ⟨q, ((li x q).2 x' v m c).imp fun c ⟨k, k'⟩ => ⟨k, fun n Q o => by rw [k']; exact eval_smul_map_homogeneous o σ c _⟩, fun a z => a (by simp [e, z]),
      fun j => by simp [Siegel2.F.embed2, e, mul_div_mul_left _ _ n]⟩
  have hAnalytic := analyticOnNhd_eval_mulVec (F := fun z => natSmulCancels.θ M (w' z)) (fun j => analytic_comp_curve b' (B.holomorphic j)) A
  obtain ⟨u', -, mk', iff⟩ := (m0 D (LinearGroup.correspondenceOfDatum natSmulCancels) σ y y u mk).1
  choose! β hβ using fun x' m => (((natSmulCancels.lin M _ _ _ _ M0 hMDiv mk').choose_spec.2 x' m).1).imp fun x k =>
    ((iff M M0 x x').2 k : natSmulCancels.IsConjugateAtLevel σ u M x x')
  have n := (chart_theta_nonzero_coords h).1
  have v : ∀ᶠ z in 𝓝 0, w z ∈ D.X ∧ natSmulCancels.θ 3 (w z) g.i ≠ 0 := (l.2.mono fun _ => And.left).and
    ((analytic_comp_curve b θ.1 0 z0).continuousAt.eventually_ne (hEq ▸ n :))
  have v' : ∀ᶠ z in 𝓝 0, natSmulCancels.IsConjugateAtLevel σ u M (β (w' z)) (w' z) ∧ natSmulCancels.θ 3 (β (w' z)) g.i ≠ 0 := (l'.2.and
    ((analytic_comp_curve b' θ.1 0 hZeroMem).continuousAt.eventually_ne (hEqPrime ▸ n :))).mono fun z k => ⟨hβ _ k.1.1, (hRelSpec _ _ (hβ _ k.1.1)).2.2.1 k.2⟩
  have hRelZero : natSmulCancels.IsConjugateAtLevel σ u M y (w' 0) := ⟨u, hEqPrime.symm ▸ mk, fun i j => by simp⟩
  obtain ⟨T', t1, rfl⟩ := (hPrimeCase D M _ _ _ M0 hMDiv B S).2 cl
  refine mem_of_superset (Metric.ball_mem_nhds 0 hEpsPos) fun z m => ⟨_, ⟨(hRelSpec _ _ (hβ _ (b' z m).1)).1, fun f o => ?_⟩, hβ _ (b' z m).1⟩
  obtain ⟨j, P, p, -, rfl⟩ := t1 o
  obtain ⟨n', G, g1, g2⟩ := exists_separating_form D natSmulCancels k M ((e + 1) * j) _ g.i hw wt M0 hMDiv
    (mul_comm k _ ▸ homogeneous_pow3 ((full j _).2 ⟨P, p, fun _ _ => rfl⟩) k) y (product_coeff_of_chart h).1 n
  generalize (e + 1) * j + n' = m' at g2
  have hHomog : ∀ G, D.IsAutomorphicForm M (k * m') G → ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (k * m') ∧ ∀ y ∈ D.X,
      G y * natSmulCancels.θ 3 y g.i ^ (m' * e) = eval (natSmulCancels.θ M y) Q := fun G a => (full _ _).1 (by
    convert homogeneous_mul a (homogeneous_pow3 θ (m' * e)) using 1; ring)
  obtain ⟨Q₀, hQZeroDeg, hQZeroSpec⟩ := hHomog _ (homogeneous_pow3 θ m')
  have key : ∀ i, ∃ a a' : EntrywiseAnalyticAt, (∀ z, ev z a = G i (w z) / natSmulCancels.θ 3 (w z) g.i ^ m') ∧
      (∀ᶠ z in 𝓝 0, ev z a' = σ (G i (β (w' z)) / natSmulCancels.θ 3 (β (w' z)) g.i ^ m')) ∧ PowerSeries.map σ (T a) = T a' := fun i => by
    obtain ⟨Q, hQDeg, hQSpec⟩ := hHomog _ (g2 i).1
    obtain ⟨R, r1, r2⟩ := (g2 i).2
    have val : ∀ x x', natSmulCancels.IsConjugateAtLevel σ u M x x' → natSmulCancels.θ 3 x g.i ≠ 0 → eval (A *ᵥ natSmulCancels.θ M x') (map σ Q₀) ≠ 0 ∧
        eval (A *ᵥ natSmulCancels.θ M x') (map σ Q) / eval (A *ᵥ natSmulCancels.θ M x') (map σ Q₀) = σ (G i x / natSmulCancels.θ 3 x g.i ^ m') := fun x x' a n => by
      obtain ⟨q, ⟨c, c0, d⟩, -⟩ := hRelSpec x x' a
      rw [d _ _ hQZeroDeg, d _ _ hQDeg, ← hQZeroSpec x q, ← hQSpec x q, mul_div_mul_left _ _ (pow_ne_zero _ c0), ← map_div₀,
        mul_div_mul_right _ _ (pow_ne_zero _ n)]
      exact ⟨by simp [c0, n], rfl⟩
    have ha := (analytic_comp_curve b (g2 i).1.1 0 z0).fun_div ((analytic_comp_curve b θ.1 0 z0).fun_pow m') (pow_ne_zero _ (hEq ▸ n :))
    have ha' := (hAnalytic (MvPolynomial.map (σ : ℂ →+* ℂ) Q) 0 hZeroMem).fun_div
      (hAnalytic (MvPolynomial.map (σ : ℂ →+* ℂ) Q₀) 0 hZeroMem) (val _ _ hRelZero n).1
    refine ⟨⟨_, ha⟩, ⟨_, ha'⟩, fun _ => rfl, ?_, exists_root_of_pow_eq (P := R) (r := fun j => ⟨_, (t j).1⟩) (r' := fun j => ⟨_, (t' j).1⟩)
      (fun j => (taylor_of_isTaylorSeries (t' j)).trans (congrArg (PowerSeries.map (σ : ℂ →+* ℂ)) (taylor_of_isTaylorSeries (t j)).symm)) ?_ ?_ ?_ ?_⟩
    exacts [v'.mono fun z k => (val _ _ k.1 k.2).2, v.mono fun z k => r1 _ k.1 k.2, v'.mono fun z k =>
      ⟨_, _, (hRelSpec _ _ k.1).2.2.2, (val _ _ k.1 k.2).2, r1 _ (hRelSpec _ _ k.1).1 k.2⟩, by subst hEq; exact (val _ _ hRelZero n).2, by subst hEq; exact r2]
  choose a a' k1_2 k2 hLower8 using key
  have := taylorRingHom_eq_iff.1 ((hLower8 true).symm.trans ((congrArg _ (taylorRingHom_eq_iff.2 (hS.mono fun z c => by
    rw [k1_2, k1_2, sub_eq_zero.1 ((g1 _ c.1).symm.trans (by rw [c.2 _ o, zero_pow wt.1.ne', zero_mul]))]))).trans (hLower8 false)))
  obtain ⟨c, c0, d⟩ := (hRelSpec _ _ (hβ _ (b' z m).1)).2.1
  refine (map_eq_zero σ).1 ((mul_eq_zero.1 ((d _ _ p).symm.trans
    ((hAnalytic (MvPolynomial.map (σ : ℂ →+* ℂ) P)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hZeroMem ?_ m))).resolve_left (pow_ne_zero _ c0))
  filter_upwards [this, k2 true, k2 false, v'] with z e1 e2 e3 ⟨hNeZero49, hPowNe9⟩
  obtain ⟨q, ⟨c, -, d⟩, -⟩ := hRelSpec _ _ hNeZero49
  rw [e2, e3, σ.injective.eq_iff, div_left_inj' (pow_ne_zero _ hPowNe9), ← sub_eq_zero, ← g1 _ q] at e1
  rw [d _ _ p, pow_eq_zero_iff wt.1.ne' |>.1 ((mul_eq_zero.1 e1).resolve_right (pow_ne_zero _ hPowNe9)), map_zero, mul_zero]; rfl

end PureShimura2.TangentSymplecticCorrespondence.M
