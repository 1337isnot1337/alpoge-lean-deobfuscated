/- Reading edition
Computes the complex derivative of polynomial evaluation through partial derivatives and
proves the Euler identity on the zero set of a homogeneous polynomial. Also shows
analyticity of analytic polynomial families and builds linear coordinate splittings.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel.modelExists2
open Filter Topology Set MvPolynomial SmoothHypersurfaces2 Module
open scoped ComplexOrder

variable {N k n d : ℕ}

theorem differentiableAt_eval_and_fderiv (P : ComplexPolynomial N) (z : E N) : DifferentiableAt ℂ (fun z : E N => eval z P) z ∧
    ∀ w, fderiv ℂ (fun z : E N => eval z P) z w = ∑ i, eval z (pderiv i P) * w i := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact ⟨hp.1.add hq.1, fun w => by rw [fderiv_fun_add hp.1 hq.1, add_apply, hp.2, hq.2]⟩
  | mul_X p i hp =>
    have h := hp.1.hasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℂ) i z)
    simp only [map_mul, eval_X]
    refine ⟨h.differentiableAt, fun w => (DFunLike.congr_fun h.fderiv w).trans ?_⟩
    simp [hp.2, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (eval z)]

theorem hAnalytic2 {U : Set (E k)} (o : IsOpen U) {f : E k → ComplexPolynomial N} (h : IsHolomorphicFamily U f) (hd : ∀ y ∈ U, (f y).IsHomogeneous d)
    (q : E N × E k) (m : q.2 ∈ U) : AnalyticAt ℂ (fun q : E N × E k => eval q.1 (f q.2)) q := by
  refine AnalyticAt.congr (f := fun q : E N × E k => ∑ α ∈ degreeMonomials N d, (f q.2).coeff α * ∏ i, q.1 i ^ α i)
    (Finset.analyticAt_fun_sum _ fun α _ => ((h α _ m).comp analyticAt_snd).mul (Finset.analyticAt_fun_prod _ fun i _ =>
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp analyticAt_fst).pow _)) ?_
  filter_upwards [(continuous_snd.tendsto q).eventually (o.mem_nhds m)] with r a
  rw [eval_eq']
  refine (Finset.sum_subset (fun α b => ?_) fun α _ b => by rw [notMem_support_iff.1 b, zero_mul]).symm
  have : (Finsupp.weight fun _ => 1) α = d := hd _ a (mem_support_iff.1 b)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem euler_sum_eq_zero_of_eval_eq_zero {P : ComplexPolynomial N} (h : P.IsHomogeneous d) {z : E N} (z0 : eval z P = 0) : ∑ i, eval z (pderiv i P) * z i = 0 := by
  have := congrArg (eval z) h.sum_X_mul_pderiv
  simpa [z0, mul_comm] using this

noncomputable def gramCLM (l : E N) : E N →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  ⟨⟨pairing2 l, fun _ _ => dotProduct_add _ _ _⟩, fun a w => dotProduct_smul a (star l) w⟩

theorem gram_self_ne_zero2 {x : E N} (h : x ≠ 0) : pairing2 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)

theorem exists_splitting_equiv {c : ℕ} (hc : c + (n + 1) = N) (M : Matrix (Fin c) (Fin N) ℂ) (κ : Fin c → Fin N) (h : (M.submatrix id κ).det ≠ 0)
    {x : E N} (x0 : x ≠ 0) (hx : M.mulVec x = 0) : ∃ (l : E N) (L : E N →L[ℂ] E n) (T : E N ≃L[ℂ] E c × ℂ × E n),
      pairing2 l x = 1 ∧ ∀ w, T w = (M.mulVec w, pairing2 l w, L w) := by
  obtain ⟨l, hl⟩ : ∃ l, pairing2 l x = 1 := ⟨star (pairing2 x x)⁻¹ • x, by
    rw [pairing2, star_smul, star_star, smul_dotProduct]
    exact inv_mul_cancel₀ (gram_self_ne_zero2 x0)⟩
  let A : E N →ₗ[ℂ] E c × ℂ := M.mulVecLin.prod (gramCLM l).toLinearMap
  have hRangeTop : LinearMap.range A = ⊤ := LinearMap.range_eq_top.2 fun ⟨b, a⟩ => by
    obtain ⟨v, hMulV⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit) b
    have e : M.mulVec (∑ j, v j • Pi.single (κ j) 1) = b := by
      rw [← hMulV, Matrix.mulVec_sum]
      ext i
      simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Finset.sum_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨∑ j, v j • Pi.single (κ j) 1 + (a - pairing2 l (∑ j, v j • Pi.single (κ j) 1)) • x, ?_⟩
    rw [map_add, map_smul]
    change (M.mulVec _, pairing2 l _) + _ • (M.mulVec x, pairing2 l x) = _
    rw [e, hx, hl]
    simp
  have hKerDim : finrank ℂ (LinearMap.ker A) = finrank ℂ (E n) := by
    have := A.finrank_range_add_finrank_ker
    rw [hRangeTop] at this
    simp at this ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hKerDim
  obtain ⟨L, hL⟩ := LinearMap.exists_extend e.toLinearMap
  let T : E N →ₗ[ℂ] E c × ℂ × E n := M.mulVecLin.prod ((gramCLM l).toLinearMap.prod L)
  have hTInj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun w z => by
    have m : w ∈ LinearMap.ker A := Prod.ext (congrArg (·.1) z) (congrArg (·.2.1) z)
    exact congrArg Subtype.val (e.map_eq_zero_iff.1 ((DFunLike.congr_fun hL ⟨w, m⟩).symm.trans (congrArg (·.2.2) z)))
  exact ⟨l, LinearMap.toContinuousLinearMap L, (T.linearEquivOfInjective hTInj (by simp; omega)).toContinuousLinearEquiv, hl,
    fun _ => rfl⟩

end ProjectiveVarieties2.OperatorModel.modelExists2
