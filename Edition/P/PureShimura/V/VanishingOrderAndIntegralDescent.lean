/- Reading edition
Develops vanishing-order calculus under products and linear pullbacks, derives
polynomial-growth membership from domination bounds, and establishes finiteness and
integral descent for automorphic sections.
-/

import P.PureShimura.N.NonarchimedeanLiouvilleBounds
import P.PureShimura.C.ChartVanishingOrderAndWronskian
import P.PureShimura.T.ThetaSizeBoundsOnSiegelSets
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open Transfer4 (IsAdaptedPoint)
open W (IntegralBoundedRelation Le)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (certificateBoxes domainActionMatrix ProjectiveThetaImageInvariance)
open PureShimura2.EntrywiseAnalyticAt.P (relMatrix arithmeticAction_mul_apply arithmeticAction_one_apply arithmeticAction_mem_of_terms finite_coord_valuations_below_one action_mul6 holomorphic_iff_chart continuousOn_of_holomorphic2 matrixPointMap_mem_polyGrowth)
open Z.Lower (isAut_unipotent_real exists_poly_growth modular_transform)
open heightSubmodule.P (automorphic_of_tuple_coord)
variable {D : Datum2} {f g : Vec2 D.n ℝ → ℂ} {x : Vec2 D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem vanishingOrder_mul4 (a : IsAdaptedPoint D f x m) (b : IsAdaptedPoint D g x m') : IsAdaptedPoint D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem vanishingOrder_zero_of_continuousWithinAt (a : ContinuousWithinAt f D.X x) : IsAdaptedPoint D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem vanishingOrder_prod3 (t : Finset ι) {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i ∈ t, IsAdaptedPoint D (F i) x m) :
    IsAdaptedPoint D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem vanishingOrder_pow2 (a : IsAdaptedPoint D f x m) (r : ℕ) : IsAdaptedPoint D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem vanishingOrder_prod_of_mem (t : Finset ι) {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : IsAdaptedPoint D (F i) x m) : IsAdaptedPoint D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (vanishingOrder_mul4 a (vanishingOrder_prod3 (t.erase i) fun j e => vanishingOrder_zero_of_continuousWithinAt (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem vanishing_order_comp_mulVec {D₀ : Datum2} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : Vec2 D₀.n ℝ}
    (a : IsAdaptedPoint D f (A *ᵥ x) m) : IsAdaptedPoint D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem isHolomorphic_of_mul_eq (c : ThetaCoordinateChange D) {a b : ι → Vec2 D.n ℝ → ℂ} (ha : ∀ i, D.IsHolomorphicAtIdentity (a i)) (hb : ∀ i, D.IsHolomorphicAtIdentity (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.IsHolomorphicAtIdentity f := (holomorphic_iff_chart c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((holomorphic_iff_chart c).1 (ha i) v h).mul (((holomorphic_iff_chart c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((holomorphic_iff_chart c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem polynomial_growth_of_bound (t : ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions) (h : D.IsHolomorphicAtIdentity f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.polynomialGrowthFunctions := by
  obtain ⟨A, e, -, b⟩ := exists_poly_growth t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem exists_fourth_root_of_vanishing (overflow_le_bucket_capacity : F.SpecialLieStructure) (t : ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.polynomialGrowthFunctions, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (relMatrix D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (heightSubmodule.P.eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem integral_homogeneous_descent_of_fin (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (overflow_le_bucket_capacity : F.SpecialLieStructure) : integralHomogeneousDescent := by
  intro D κ _ θ N k w n B ψ t h r hrZeroCond
  classical
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have m := fun i => polynomial_growth_of_bound (fun i => (t i).1) (h i).1 fun _ => le_of_mem_set (h i).2
  have ms := fun γ (q : γ ∈ D.level2 N) i => ((haStep D).2.2 γ (k * w) _ (isAut_unipotent_real q)).1 (m i)
  have e0 : ∀ γ ∈ D.level2 N, ∀ x ∈ D.X, (D.idx5 (domainActionMatrix D γ) x ^ k)⁻¹ • θ (act2 γ x) = θ x ∧
      ∀ i, (D.idx5 (domainActionMatrix D γ) x ^ k)⁻¹ ^ w * ψ i (act2 γ x) = certificateBoxes D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [modular_transform t q hx, inv_smul_smul₀ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real q) hx).1)],
      fun i => by rw [certificateBoxes, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : IntGL D.n → Fin n → D.X → ℂ := fun γ i x => certificateBoxes D γ (k * w) (ψ i) x
  have fin : (F '' D.level2 N).Finite := by
    choose P p1 p2 hStep16 _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => exists_fourth_root_of_vanishing overflow_le_bucket_capacity (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.liftData7.hScale9 (RingHom.id ℂ) (fun n => (p2 i n).1) (D.idx5 (domainActionMatrix D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (hStep16 i _ (arithmeticAction_mem_of_terms (isAut_unipotent_real q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.level2 N, ∀ i, ∀ x ∈ D.X, certificateBoxes D γ (k * w) (ψ i) (act2 δ x) =
      D.idx5 (domainActionMatrix D δ) x ^ (k * w) * certificateBoxes D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [certificateBoxes, certificateBoxes, arithmeticAction_mul_apply, action_mul6, (finite_coord_valuations_below_one cn (isAut_unipotent_real q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.level2 N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, arithmeticAction_mem_of_terms (isAut_unipotent_real q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.level2 N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have hInvolution : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.level2 N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, certificateBoxes D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => vanishingOrder_pow2 (vanishingOrder_prod3 _ fun φ a => ?_) r⟩⟩
  · exact EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn ((relMatrix D).pow_mem ((relMatrix D).prod_mem fun φ a => (relMatrix D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => hInvolution φ a δ q)
      (fun φ a => by simpa only [inv_inv] using hInvolution φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := heightLe_pow (heightLe_prod fin.toFinset fun φ a => heightLe_prod Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (heightLe_scale (le_of_mem_set (h i).2 (arithmeticAction_mem_of_terms (isAut_unipotent_real (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact vanishingOrder_prod_of_mem _ (fun i _ => continuousOn_of_holomorphic2 c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((vanishingOrder_mul4 (vanishing_order_comp_mulVec _
      (fun y => arithmeticAction_mem_of_terms (isAut_unipotent_real (g1 φ a))) o) (vanishingOrder_zero_of_continuousWithinAt (((continuousOn_of_holomorphic2 c (matrixPointMap_mem_polyGrowth cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem jet_block_map_eq_top (C : D.ThetaFamilyData) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.GaloisCompatibleData σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.IsConjugateAtLevel σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem right_base_of_compatible_forms {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [LinearGroup.FunctionalRelations.ringEquiv_eval, ← Z.logT.isHomogeneous_eval_smul (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem continuous_automorphy_det (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) : ConjugateModularFormTransfer := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨r, hrZeroCond, full⟩ := (C.base N p d).1.full
  have hBaseThree := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, hrZeroCond, fun σ y y' u κ B f hF2 mk coordForm le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have hDefinable : ∀ i, D.IsAutomorphicForm N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.logT.homogeneous_pow3 ⟨hBaseThree.holomorphic i, fun γ g => (automorphic_of_tuple_coord wt i).2 γ (LinearGroup.roundedWeight_le_scaled d g)⟩ _
  have T : ∀ f, D.IsAutomorphicForm N (k * (r * κ)) f → ∃ f', D.IsAutomorphicForm N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := right_base_of_compatible_forms A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, hFSpec⟩ := T f coordForm
  choose G hG hGEq using fun i => T _ (hDefinable i)
  have key : ∀ x x', C.IsConjugateAtLevel σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl hF2).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (hBaseThree.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (hGEq i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [hGEq i x hx x' t e', hFSpec x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using jet_block_map_eq_top C p d mk
  choose! s s0 s1 s2 mulVec_eq_zero_of_det_ne_zero hBudget6 using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨polynomial_growth_of_bound hBaseThree.holomorphic (isHolomorphic_of_mul_eq c (fun i => (Z.logT.homogeneous_mul hF (hDefinable i)).1.1)
    (fun i => (hG i).1.1) s2 hBudget6) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (heightLe_scale (le_map_equiv (le _ (mulVec_eq_zero_of_det_ne_zero x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := hBudget6 _ (arithmeticAction_mem_of_terms (isAut_unipotent_real g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (act2 γ x) i ^ (r * κ) = _ from (hDefinable i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← hBudget6 x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (finite_coord_valuations_below_one cn (isAut_unipotent_real g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, hKey⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((hBudget6 x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (hKey i).symm)⟩

end PureShimura2.AlgebraicIdempotentExists.Q
