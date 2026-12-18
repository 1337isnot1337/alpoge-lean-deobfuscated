/- Reading edition
Develops entrywise analyticity for matrix-valued maps, computes derivatives of normalized
inverses and determinants, and gives explicit derivative formulas for the fiber matrix map
along chart vector fields.
-/

import P.PureShimura.J.JetCorrespondenceGroupoid
import P.Siegel.A.AnalyticMatrixCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.MatrixAnalyticDerivatives
open Matrix Complex Filter Topology ChartVectorFieldCalculus
open Siegel2.AnalyticUniformization (matrixAnalyticOn hNoPrimeFactor place_extension matrix_inv_det_deriv_holds)
open PureShimura2.N.ComplexStructureProjections (HasPolynomialCoordinates vector_mem_analyticAt_iff)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain)
section
variable {E l m n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype m] {s : Set E} {F : E → Matrix m n ℂ} {q v : E}

omit [Fintype m] in
theorem matrixAnalyticOn_const (A : Matrix m n ℂ) : matrixAnalyticOn ℂ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem instLinearApproach2 (A : Matrix l m ℂ) (h : matrixAnalyticOn ℂ F s) :
    matrixAnalyticOn ℂ (fun x => A * F x) s ∧ ∀ x ∈ s, ∀ v, hNoPrimeFactor ℂ (fun y => A * F y) x v = A * hNoPrimeFactor ℂ F x v :=
  ((place_extension ℂ E s).1 l m n _ F (matrixAnalyticOn_const A) h).imp_right fun k x hx v => by
    rw [k x hx, show hNoPrimeFactor ℂ (fun _ : E => A) x v = 0 from Matrix.ext fun i j => by simp [hNoPrimeFactor], Matrix.zero_mul, zero_add]
theorem normalized_inverse_derivative [Fintype n] [DecidableEq n] (A : Matrix n m ℂ) (G : Matrix m m ℂ) (h : matrixAnalyticOn ℂ F {q}) (u : (A * G * F q).det ≠ 0) :
    matrixAnalyticOn ℂ (fun p => G * F p * (A * G * F p)⁻¹) {q} ∧ ∀ v (X Y : Matrix m m ℂ) (W : Matrix n n ℂ), G * X = Y * G →
      hNoPrimeFactor ℂ F q v = X * F q - F q * W →
      ∀ Z : Matrix m n ℂ, Z = G * F q * (A * G * F q)⁻¹ → hNoPrimeFactor ℂ (fun p => G * F p * (A * G * F p)⁻¹) q v = Y * Z - Z * (A * (Y * Z)) ∧
        fderiv ℂ (fun p => (A * G * F p).det) q v = (A * G * F q).det * ((A * (Y * Z)).trace - W.trace) := by
  obtain ⟨a1, a2⟩ := instLinearApproach2 G h
  obtain ⟨hProductProperty, hProductAux⟩ := instLinearApproach2 (A * G) h
  obtain ⟨c1, c2⟩ := (place_extension ℂ E {q}).1 _ _ _ _ _ a1 (((place_extension ℂ E {q}).2.2 n _ hProductProperty).2.2 fun x hx => hx ▸ u)
  refine ⟨c1, fun v X Y W e d Z z => ?_⟩
  obtain ⟨d1, d2⟩ := matrix_inv_det_deriv_holds ℂ E n _ q v hProductProperty u
  have e1 : G * hNoPrimeFactor ℂ F q v = Y * (G * F q) - G * F q * W := by
    rw [d, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
  have e2 : (A * G * F q)⁻¹ * (A * G * hNoPrimeFactor ℂ F q v) = (A * G * F q)⁻¹ * (A * (Y * (G * F q))) - W := by
    rw [Matrix.mul_assoc A G (hNoPrimeFactor _ _ _ _), e1, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc A _ W, ← Matrix.mul_assoc A G,
      nonsing_inv_mul_cancel_left _ _ u.isUnit]
  rw [c2 q rfl, d1, d2, a2 q rfl, hProductAux q rfl, e1, e2, trace_sub, trace_mul_comm, z]
  generalize (A * G * F q)⁻¹ = R
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc, and_true]
  abel
end
section
variable {E l m n : Type} [Fintype m] {S : Subring ((E → ℂ) × (E → ℂ))}
def relMatrix (S : Subring ((E → ℂ) × (E → ℂ))) (F F' : E → Matrix l n ℂ) : Prop := ∀ i j, ((F · i j), (F' · i j)) ∈ S
theorem relMatrix.mul {F F' : E → Matrix l m ℂ} {G G' : E → Matrix m n ℂ} (h : relMatrix S F F') (k : relMatrix S G G') :
    relMatrix S (fun q => F q * G q) fun q => F' q * G' q := fun i j => by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => mul_mem (h i l) (k l j) using 1
  ext q <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]
theorem relMatrix.translateWitt {F F' : E → Matrix m m ℂ} (h : relMatrix S F F') : (fun q => (F q).trace, fun q => (F' q).trace) ∈ S := by
  convert S.sum_mem fun l (_ : l ∈ Finset.univ) => h l l using 1
  ext q <;> simp [trace, Prod.fst_sum, Prod.snd_sum]
end
variable {D : Datum2} (K : LocalAlgebraicChart D) (idealUnit : N.domainAutomorphismProperties)

theorem fiber_matrixAnalyticOn (s : Set (ℂ × (Fin K.N → ℂ))) : matrixAnalyticOn ℂ K.parameterFiber s := ((place_extension ℂ _ s).1 _ _ _ _ _ (fun i j _ _ =>
  HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends K.B.mulVecLin _).comp analyticAt_snd)) i j) (matrixAnalyticOn_const _)).1
include idealUnit
theorem fiber_derivative_formula (p q : ℂ × (Fin K.N → ℂ)) : hNoPrimeFactor ℂ K.parameterFiber p q = D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) * K.B.map star := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.ad_bracket_eq_commutator, ad_mulVec_eq_zero_of_fixed2 (proj_basepoint_B_mulVec K _) (proj_basepoint_B_mulVec K _), L.ad_zero]
  have t := degree_blockSum_ge c (empty2 idealUnit (proj_basepoint_B_mulVec K _)) (by rw [← L.ad_add, ← mulVec_add, empty2 idealUnit (proj_basepoint_B_mulVec K _)])
    (by rw [← L.ad_sub, ← mulVec_sub, empty2 idealUnit (proj_basepoint_B_mulVec K _)])
  have e : ∀ s : ℂ, D.e2 (K.B *ᵥ (p.2 + s • q.2)) = D.e2 (K.B *ᵥ p.2) + s • (D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) +
      s • ((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2)) := fun s => by
    simp only [Datum2.e2, mulVec_add, mulVec_smul, L.ad_add, L.ad_smul, sq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, c, mul_assoc, t]
    module
  generalize D.e2 (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) = M at e ⊢
  generalize (2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2 = M' at e
  ext i a
  refine (N.ComplexStructureProjections.coordinateTransformDerivatives (c := K.parameterFiber p i a) (ψ := fun s => (M * K.B.map star) i a + s * (M' * K.B.map star) i a)
    (fiber_matrixAnalyticOn K {p} i a p rfl).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [LocalAlgebraicChart.parameterFiber, Prod.snd_add, Prod.smul_snd, e, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul]
  rfl
theorem fiber_derivative_along_field (x : ℂ × Vec2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : hNoPrimeFactor ℂ K.parameterFiber p (K.V x p) =
    ad D.L ℂ x.2 * K.parameterFiber p - K.parameterFiber p * (K.A.map star * (ad D.L ℂ x.2 * K.parameterFiber p)) ∧
    (K.V x p).1 = p.1 * (x.1 - (K.A.map star * (ad D.L ℂ x.2 * K.parameterFiber p)).trace) := by
  obtain ⟨p1, p2⟩ := base_matrix_eq_and_mul_eq_one K
  have i := mul_eq_one_comm.1 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.e2_neg_mul_self D.mem (N.ComplexStructureProjections.mulVec_eq_neg_I_of_minusProj_fixed (N.ComplexStructureProjections.ResidueVector base_point_mem_domain) (proj_basepoint_B_mulVec K p.2)))
  rw [fiber_derivative_formula K idealUnit, V_apply, B_unitA_eq_proj]
  have g := ((idealUnit D).1 _ (empty2 idealUnit (proj_basepoint_B_mulVec K p.2))).2 (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)
  rw [mulVec_mulVec, i, one_mulVec] at g
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2 = b at g ⊢
  have m : D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ b = D.pm D.y₀ *ᵥ b := by rw [← B_unitA_eq_proj K b, proj_basepoint_B_mulVec]
  have k := proj_ad_proj_of_kernel base_point_mem_domain (Z := b - D.pm D.y₀ *ᵥ b) (by rw [mulVec_sub, m, sub_self])
  have pb : D.bracket2 D.y₀ * K.B.map star = K.B.map star := by rw [p1, Matrix.mul_assoc, p2, Matrix.mul_one]
  have ae : K.A.map star * D.e2 (K.B *ᵥ p.2) = K.A.map star := by
    have : K.A.map star * D.bracket2 D.y₀ = K.A.map star := by rw [p1, ← Matrix.mul_assoc, p2, Matrix.one_mul]
    rw [← this, Matrix.mul_assoc, EntrywiseAnalyticAt.P.hDistLe6 base_point_mem_domain (proj_basepoint_B_mulVec K _)]
  replace k := congrArg (· * K.B.map star) k
  simp only [Matrix.mul_assoc, pb] at k
  rw [← Matrix.mul_assoc, L.ad_sub, mul_sub, proj_mul_ad_eq_zero m, sub_zero, Matrix.sub_mul, p1] at k
  simp only [Matrix.mul_assoc] at k
  rw [LocalAlgebraicChart.parameterFiber, ← Matrix.mul_assoc (ad D.L ℂ x.2), ← g, Matrix.mul_assoc _ (ad D.L ℂ b), ← Matrix.mul_assoc (K.A.map star), ae,
    Matrix.mul_assoc _ (K.B.map star), k, ← Matrix.mul_sub, sub_sub_cancel, Matrix.mul_assoc]
  refine ⟨rfl, congrArg (fun t => p.1 * (x.1 - t)) ?_⟩
  change (D.bracket2 D.y₀ * ad D.L ℂ b).trace = _
  rw [p1, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

omit K in
theorem parameterFiber (ch : N.BoundedFrobeniusPrime) : factorization3 := by
  intro D K c n
  have u := c.ok.2.2.1.1
  have hParameterFiberEq : ∀ y ∈ D.X, ∀ s, K.parameterFiber (s, K.cd y) = EntrywiseAnalyticAt.P.E D y * K.B.map star := fun y hy s =>
    congrArg (D.e2 · * K.B.map star) (K.bij.2 y hy).2.2
  obtain ⟨Λ, l1, hMappedFiberEq⟩ : ∃ Λ : Matrix (Fin K.N) (Fin K.N) ℂ, K.lam c = c.s * det Λ ∧ (K.parameterFiber (1, K.cd c.y)).map c.σ = c.h⁻¹ * K.parameterFiber (c.s, K.cd c.y') * Λ :=
    ⟨_, rfl, by rw [hParameterFiberEq _ c.ok.1, hParameterFiberEq _ c.ok.2.1, Matrix.mul_assoc c.h⁻¹, ← scaled_matrix_map_factorization K c idealUnit ch, nonsing_inv_mul_cancel_left _ _ u]⟩
  have hNMulLambdaEqOne : n (c.s, K.cd c.y') * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc c.h⁻¹, ← hMappedFiberEq, ← map_mul5, hParameterFiberEq _ c.ok.1, (ChartVectorFieldCalculus.parameterFiber K idealUnit ch c.ok.1).2.2, map_one_ringEquiv]
  have hDetNMulDetLambdaEqOne : (n (c.s, K.cd c.y')).det * Λ.det = 1 := by rw [← det_mul, hNMulLambdaEqOne, det_one]
  have n0 := left_ne_zero_of_mul_eq_one hDetNMulDetLambdaEqOne
  have hDetAnalytic : ∀ q, AnalyticAt ℂ (fun p => (n p).det) q := fun q =>
    ((place_extension ℂ _ {q}).2.2 _ _ (instLinearApproach2 _ (fiber_matrixAnalyticOn K _)).1).1 q rfl
  have R := fun q => normalized_inverse_derivative ((K.A.map star).map c.σ) c.h⁻¹ (fiber_matrixAnalyticOn K {q})
  have g : ∀ x, c.h⁻¹ * ad D.L ℂ (c.τ x).2 = (ad D.L ℂ x.2).map c.σ * c.h⁻¹ := fun x => by
    have := c.ok.2.2.1.2 (c.σ ∘ x.2)
    rw [← mul_nonsing_inv_cancel_right _ (ad D.L ℂ (c.τ x).2) u, HasBoundedDuplicationModel.τ, ← this, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    exact congrArg (· * _) (ad_map_ringHom (c.σ : ℂ →+* ℂ) x.2)
  have ev := (hDetAnalytic _).continuousAt.eventually_ne n0
  obtain ⟨T, hT⟩ : ∃ T : Set ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ P : _ → Prop, (∀ a ∈ T, P a) ↔
      (∀ a, P (fun _ => a, fun _ => c.σ a)) ∧ (∀ i a, P ((K.parameterFiber · i a), fun p => (c.h⁻¹ * K.parameterFiber p * (n p)⁻¹) i a)) ∧
        P (Prod.fst, fun p => p.1 / ((n p).det * K.lam c)) :=
    ⟨{b | (∃ a, _ = b) ∨ (∃ i a, _ = b) ∨ _ = b}, fun P => ⟨fun h => ⟨fun a => h _ (.inl ⟨a, rfl⟩),
      fun i a => h _ (.inr (.inl ⟨i, a, rfl⟩)), h _ (.inr (.inr rfl))⟩, fun h b m =>
        m.elim (fun ⟨a, e⟩ => e ▸ h.1 a) fun m => m.elim (fun ⟨i, a, e⟩ => e ▸ h.2.1 i a) fun e => e ▸ h.2.2⟩⟩
  obtain ⟨t1, t2, hClosureAux⟩ := (hT (· ∈ Subring.closure T)).1 fun _ h => Subring.subset_closure h
  have m1 := fun x : Vec2 D.n ℂ => relMatrix.mul (F := fun _ => ad D.L ℂ x) (F' := fun _ => (ad D.L ℂ x).map c.σ) (fun i j => t1 _) t2
  have hMapStarMul := fun x => relMatrix.mul (F := fun _ => K.A.map star) (F' := fun _ => (K.A.map star).map c.σ) (fun i j => t1 _) (m1 x)
  refine ⟨n0, ((hT fun a => K.G c a.1 a.2).1 ((JetCorrespondenceAlgebra.jet_correspondence_ring_laws _ _ K.V (vectorField_analyticAt K) _ _ _ _).2.2.2.1 T ((hT _).2 ⟨fun a =>
    ⟨analyticAt_const, analyticAt_const, rfl, fun x => ⟨0, zero_mem _, .of_eq (JetCorrespondenceAlgebra.derivAlong_const a), .of_eq (JetCorrespondenceAlgebra.derivAlong_const _)⟩⟩,
    fun i a => ⟨fiber_matrixAnalyticOn K {_} i a _ rfl, (R _ n0).1 i a _ rfl, ?_, fun x => ⟨_, sub_mem (m1 x.2 i a) (relMatrix.mul t2 (hMapStarMul x.2) i a),
      .of_forall fun q => congrFun₂ (fiber_derivative_along_field K idealUnit x q).1 i a, ev.mono fun q h =>
        congrFun₂ ((R q h).2 _ _ _ _ (g x) (fiber_derivative_along_field K idealUnit _ q).1 _ rfl).1 i a⟩⟩,
    analyticAt_fst, analyticAt_fst.div ((hDetAnalytic _).mul analyticAt_const) ?_, ?_, fun x => ⟨_, mul_mem hClosureAux (sub_mem (t1 x.1) (hMapStarMul x.2).translateWitt),
      .of_forall fun q => (DFunLike.congr_fun fderiv_fst (K.V x q)).trans (fiber_derivative_along_field K idealUnit x q).2, ev.mono fun q h => ?_⟩⟩))).2⟩
  · exact (congrFun₂ hMappedFiberEq i a).trans (by rw [← inv_eq_right_inv hNMulLambdaEqOne])
  · exact l1 ▸ mul_ne_zero n0 (mul_ne_zero c.ok.2.2.2.1 (right_ne_zero_of_mul_eq_one hDetNMulDetLambdaEqOne))
  · change c.σ 1 = c.s / _
    rw [l1, mul_left_comm, hDetNMulDetLambdaEqOne, mul_one, div_self c.ok.2.2.2.1, map_one]
  have := fderiv_div_pow (k := 1) ((K.lam c)⁻¹ • ContinuousLinearMap.fst ℂ ℂ _).differentiableAt (hDetAnalytic q).differentiableAt h (K.V (c.τ x) q)
  rw [ContinuousLinearMap.fderiv, ((R q h).2 _ _ _ _ (g x) (fiber_derivative_along_field K idealUnit _ q).1 _ rfl).2, mul_div_cancel_left₀ _ h] at this
  refine ((congrArg (fderiv ℂ · q _) (funext fun p => show p.1 / (_ * _) = _ * p.1 / _ ^ 1 by ring)).trans this).trans ?_
  change (_ * (K.V (c.τ x) q).1 - _ * (_ * q.1)) / _ = q.1 / ((n q).det * K.lam c) * ((c.τ x).1 - trace ((K.A.map star).map c.σ *
    ((ad D.L ℂ x.2).map c.σ * (c.h⁻¹ * K.parameterFiber q * ((K.A.map star).map c.σ * c.h⁻¹ * K.parameterFiber q)⁻¹))))
  rw [(fiber_derivative_along_field K idealUnit _ q).2]
  push_cast
  ring

end PureShimura2.scaleFactor5.MatrixAnalyticDerivatives
