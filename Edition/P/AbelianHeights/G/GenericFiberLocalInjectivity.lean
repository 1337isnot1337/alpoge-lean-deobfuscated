/- Reading edition
Proves that for almost every complex coefficient matrix, the linear projection restricted
to a presented prime zero locus is locally injective at fiber points, via
implicit-function sections and a null-set argument.
-/

module
public import P.AbelianHeights.G.GenericLinearProjectionCriteria
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

private theorem eval_linearForm [Fintype ι] (a : Fin d → ι → ℂ) (x : ι → ℂ) (j : Fin d) :
    eval x (linearProjectionCoordinates a j) = ∑ i, a j i * x i := by
  simp [linearProjectionCoordinates]

private theorem continuous_eval_mvPolynomial {σ : Type} (Q : MvPolynomial σ ℂ) :
    Continuous (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

private theorem contDiff_eval_mvPolynomial3 {σ : Type} [Fintype σ] {n : WithTop ℕ∞} (Q : MvPolynomial σ ℂ) :
    ContDiff ℂ n (fun s : σ → ℂ => eval s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private theorem contDiff_chartPairEval {n : WithTop ℕ∞} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ContDiff ℂ n (fun w : (Fin d → ℂ) × ℂ => nestedEval F w.1 w.2) := by
  have : (fun w : (Fin d → ℂ) × ℂ => nestedEval F w.1 w.2) = fun w =>
      ∑ k ∈ Finset.range (F.natDegree + 1), eval w.1 (F.coeff k) * w.2 ^ k := by
    funext w
    simp [nestedEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [this]
  exact ContDiff.sum fun k _ => ((contDiff_eval_mvPolynomial3 _).comp contDiff_fst).mul (contDiff_snd.pow k)

private theorem exists_graph_fderiv_equiv_of_deriv_ne_zero (φ : (Fin d → ℂ) × ℂ → ℂ) (z : (Fin d → ℂ) × ℂ)
    (hφ : DifferentiableAt ℂ φ z) {c : ℂ} (hc : HasDerivAt (fun y => φ (z.1, y)) c z.2)
    (hc0 : c ≠ 0) :
    ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) z := by
  set L : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin d → ℂ) ℂ).prod (fderiv ℂ φ z)
  have hPairDeriv : HasFDerivAt (fun w : (Fin d → ℂ) × ℂ => (w.1, φ w)) L z :=
    hasFDerivAt_fst.prodMk hφ.hasFDerivAt
  have hVerticalDeriv : fderiv ℂ φ z (0, 1) = c := by
    have h1 : HasDerivAt (fun y : ℂ => ((z.1, y) : (Fin d → ℂ) × ℂ)) ((0 : Fin d → ℂ), (1 : ℂ))
        z.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := hφ.hasFDerivAt.comp_hasDerivAt z.2 h1
    exact h2.unique hc
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have hw1 : w.1 = 0 := congrArg Prod.fst hw
    have hDerivVanishes : fderiv ℂ φ z w = 0 := congrArg Prod.snd hw
    have hw' : w = w.2 • ((0 : Fin d → ℂ), (1 : ℂ)) := by
      ext <;> simp [hw1]
    rw [hw', map_smul, hVerticalDeriv, smul_eq_mul] at hDerivVanishes
    have : w.2 = 0 := by
      rcases mul_eq_zero.1 hDerivVanishes with h | h
      · exact h
      · exact absurd h hc0
    rw [hw', this, zero_smul]
  refine ⟨(LinearEquiv.ofInjectiveEndo (L : ((Fin d → ℂ) × ℂ) →ₗ[ℂ] ((Fin d → ℂ) × ℂ))
    hinj).toContinuousLinearEquiv, ?_⟩
  convert hPairDeriv using 1
  exact ContinuousLinearMap.ext fun w => rfl

private theorem continuous_restrictCoordinates (𝒢 : PrimitiveElementPresentation ι d) : Continuous 𝒢.coordProjection2 :=
  continuous_pi fun j => continuous_eval_mvPolynomial (𝒢.coord j)

private theorem exists_local_section_of_discriminant_ne_zero [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {𝒢 : PrimitiveElementPresentation ι d} (h𝒢 : 𝒢.IsGenericProjection P h) {q : ι → ℂ}
    (hq : q ∈ zeroLocus ℂ P) (hD : eval (𝒢.coordProjection2 q) 𝒢.additional_joint_input_proof ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ), IsOpen U ∧ 𝒢.coordProjection2 q ∈ U ∧
      (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧ (∀ s ∈ U, ψ s ∈ zeroLocus ℂ P ∧ 𝒢.coordProjection2 (ψ s) = s) ∧
      ∃ O : Set (ι → ℂ), IsOpen O ∧ q ∈ O ∧
        ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coordProjection2 x ∈ U ∧ ψ (𝒢.coordProjection2 x) = x := by
  obtain ⟨-, -, -, -, -, hF, hG, hEqn, hsep⟩ := h𝒢
  let φ : (Fin d → ℂ) × ℂ → ℂ := fun w => nestedEval 𝒢.eqn w.1 w.2
  let derivEval : (Fin d → ℂ) × ℂ → ℂ := fun w => nestedEval (Polynomial.derivative 𝒢.eqn) w.1 w.2
  have hPhiContDiff : ContDiff ℂ 1 φ := contDiff_chartPairEval 𝒢.eqn
  have hContinuous5 : Continuous derivEval := (contDiff_chartPairEval (n := 0) _).continuous
  have hderiv : ∀ w : (Fin d → ℂ) × ℂ, HasDerivAt (fun y => φ (w.1, y)) (derivEval w) w.2 := by
    intro w
    have := (𝒢.eqn.map (MvPolynomial.eval w.1)).hasDerivAt w.2
    simpa [φ, derivEval, nestedEval, Polynomial.derivative_map] using this
  have hequiv : ∀ w, derivEval w ≠ 0 → ∃ e : ((Fin d → ℂ) × ℂ) ≃L[ℂ] ((Fin d → ℂ) × ℂ),
      HasFDerivAt (fun w => (w.1, φ w)) (e : ((Fin d → ℂ) × ℂ) →L[ℂ] ((Fin d → ℂ) × ℂ)) w :=
    fun w hw => exists_graph_fderiv_equiv_of_deriv_ne_zero φ w
      ((hPhiContDiff.differentiable one_ne_zero) w) (hderiv w) hw
  let Φ : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ := fun w => (w.1, φ w)
  have hΦ : ContDiff ℂ 1 Φ := contDiff_fst.prodMk hPhiContDiff
  set z₀ : (Fin d → ℂ) × ℂ := (𝒢.coordProjection2 q, eval q 𝒢.sep)
  have hValueNeZero3 : derivEval z₀ ≠ 0 := by
    have hs := hsep _ hD
    have h0 : Polynomial.aeval (eval q 𝒢.sep) (𝒢.eqn.map (MvPolynomial.eval (𝒢.coordProjection2 q))) = 0 := by
      rw [Polynomial.coe_aeval_eq_eval]
      exact hF q hq
    have := hs.aeval_derivative_ne_zero h0
    rw [Polynomial.coe_aeval_eq_eval] at this
    simpa [derivEval, nestedEval, z₀, Polynomial.derivative_map] using this
  obtain ⟨e₀, he₀⟩ := hequiv z₀ hValueNeZero3
  set R := (hΦ.contDiffAt (x := z₀)).toOpenPartialHomeomorph Φ he₀ one_ne_zero
  have hREqPhi : (R : (Fin d → ℂ) × ℂ → (Fin d → ℂ) × ℂ) = Φ := rfl
  have hV : IsOpen (R.target ∩ R.symm ⁻¹' {w | derivEval w ≠ 0}) :=
    R.continuousOn_symm.isOpen_inter_preimage R.open_target (isOpen_ne_fun hContinuous5 continuous_const)
  let U : Set (Fin d → ℂ) := ((fun s => ((s, 0) : (Fin d → ℂ) × ℂ)) ⁻¹'
    (R.target ∩ R.symm ⁻¹' {w | derivEval w ≠ 0})) ∩ {s | eval s 𝒢.additional_joint_input_proof ≠ 0}
  have hUo : IsOpen U := (hV.preimage (continuous_id.prodMk continuous_const)).inter
    (isOpen_ne_fun (continuous_eval_mvPolynomial _) continuous_const)
  let y : (Fin d → ℂ) → ℂ := fun s => (R.symm (s, 0)).2
  let ψ : (Fin d → ℂ) → ι → ℂ := fun s i => nestedEval (𝒢.polys i) s (y s) / eval s 𝒢.additional_joint_input_proof
  have hRs : ∀ s ∈ U, R.symm (s, 0) = (s, y s) ∧ φ (s, y s) = 0 := by
    intro s hs
    have h1 := R.right_inv hs.1.1
    rw [hREqPhi] at h1
    have ha : (R.symm (s, 0)).1 = s := congrArg Prod.fst h1
    have hb : φ (R.symm (s, 0)) = 0 := congrArg Prod.snd h1
    have he : R.symm (s, 0) = (s, y s) := Prod.ext ha rfl
    exact ⟨he, he ▸ hb⟩
  have hSeparatorFiber : ∀ x ∈ zeroLocus ℂ P, ∀ s, 𝒢.coordProjection2 x = s → eval x 𝒢.sep = y s →
      eval s 𝒢.additional_joint_input_proof ≠ 0 → ψ s = x := by
    intro x hx s hxs hxl hDs
    have hx' := (hG x hx (by rw [hxs]; exact hDs)).2
    funext i
    have hi := hx' i
    rw [hxs, hxl] at hi
    change nestedEval (𝒢.polys i) s (y s) / eval s 𝒢.additional_joint_input_proof = x i
    rw [div_eq_iff hDs, mul_comm]
    exact hi.symm
  let O : Set (ι → ℂ) := (fun x => (𝒢.coordProjection2 x, eval x 𝒢.sep)) ⁻¹'
      (R.source ∩ ({w | derivEval w ≠ 0} ∩ {w | eval w.1 𝒢.additional_joint_input_proof ≠ 0}))
  have hOo : IsOpen O :=
    (R.open_source.inter ((isOpen_ne_fun hContinuous5 continuous_const).inter
      (isOpen_ne_fun ((continuous_eval_mvPolynomial _).comp continuous_fst) continuous_const))).preimage
      ((continuous_restrictCoordinates 𝒢).prodMk (continuous_eval_mvPolynomial _))
  have hqMemO : q ∈ O :=
    ⟨(hΦ.contDiffAt (x := z₀)).mem_toOpenPartialHomeomorph_source he₀ one_ne_zero, hValueNeZero3, hD⟩
  have hLocalSection : ∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coordProjection2 x ∈ U ∧ ψ (𝒢.coordProjection2 x) = x := by
    rintro x ⟨hxMemP, hxMemW, hxd, hxD⟩
    have hRAtSep : R (𝒢.coordProjection2 x, eval x 𝒢.sep) = (𝒢.coordProjection2 x, 0) := by
      rw [hREqPhi]
      exact Prod.ext rfl (hF x hxMemP)
    have hPairMemTarget : ((𝒢.coordProjection2 x, 0) : (Fin d → ℂ) × ℂ) ∈ R.target := hRAtSep ▸ R.map_source hxMemW
    have hinv : R.symm (𝒢.coordProjection2 x, 0) = (𝒢.coordProjection2 x, eval x 𝒢.sep) := by
      rw [← hRAtSep]; exact R.left_inv hxMemW
    have hmem : 𝒢.coordProjection2 x ∈ U := ⟨⟨hPairMemTarget, by
      change derivEval (R.symm (𝒢.coordProjection2 x, 0)) ≠ 0
      rw [hinv]; exact hxd⟩, hxD⟩
    refine ⟨hmem, hSeparatorFiber x hxMemP _ rfl ?_ hxD⟩
    change eval x 𝒢.sep = (R.symm (𝒢.coordProjection2 x, 0)).2
    rw [hinv]
  refine ⟨U, ψ, hUo, (hLocalSection q ⟨hq, hqMemO⟩).1, ?_, ?_, O, hOo, hqMemO, hLocalSection⟩
  · intro s hs
    have hy : ContDiffAt ℂ 1 y s := by
      obtain ⟨e, he⟩ := hequiv (R.symm (s, 0)) hs.1.2
      have hsymm : ContDiffAt ℂ 1 R.symm (s, 0) :=
        R.contDiffAt_symm hs.1.1 he hΦ.contDiffAt
      exact contDiffAt_snd.comp s (hsymm.comp s (contDiffAt_id.prodMk contDiffAt_const))
    have hGraphContDiffAt : ContDiffAt ℂ 1 (fun s => (s, y s)) s := contDiffAt_id.prodMk hy
    refine contDiffAt_pi.2 fun i => ?_
    exact (((contDiff_chartPairEval (𝒢.polys i)).contDiffAt).comp s hGraphContDiffAt).div
      (contDiff_eval_mvPolynomial3 _).contDiffAt hs.2
  · intro s hs
    obtain ⟨-, hYSatisfiesEqn⟩ := hRs s hs
    obtain ⟨x, hxMemP, hxc, hxl⟩ := hEqn s (y s) hs.2 hYSatisfiesEqn
    have := hSeparatorFiber x hxMemP s hxc hxl hs.2
    rw [this]
    exact ⟨hxMemP, hxc⟩


private theorem locally_injective_projection_of_local_section [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (a : Fin d → ι → ℂ) (t : (ι → ℂ) → Fin d → ℂ) (ψ : (Fin d → ℂ) → ι → ℂ) {q : ι → ℂ}
    {O : Set (ι → ℂ)} (ht : ContinuousAt t q) (hO : O ∈ nhds q)
    (hIsBigO : ∀ x ∈ zeroLocus ℂ P ∩ O, ψ (t x) = x) (hψ : ContDiffAt ℂ 1 ψ (t q))
    (hinj : Function.Injective
      (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ (t q) u i)) :
    IsLocallyInjectiveProjection P (linearProjectionCoordinates a) q := by
  let L : (ι → ℂ) →L[ℂ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun j => ∑ i, a j i • ContinuousLinearMap.proj i
  have hL : ∀ v j, L v j = ∑ i, a j i * v i := by
    intro v j
    simp [L, smul_eq_mul]
  set f' : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := L.comp (fderiv ℂ ψ (t q))
  have hInjectivePrime : Function.Injective f' := by
    intro u v huv
    apply hinj
    funext j
    have := congrFun huv j
    simpa [f', hL] using this
  let e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (LinearEquiv.ofInjectiveEndo (f' : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
      hInjectivePrime).toContinuousLinearEquiv
  have he : (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = f' := by
    ext u : 1
    rfl
  have hstrict :
      HasStrictFDerivAt (fun s => L (ψ s)) (e : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (t q) := by
    rw [he]
    exact L.hasStrictFDerivAt.comp (t q) (hψ.hasStrictFDerivAt one_ne_zero)
  set W := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).source with hW
  have hWNhds : W ∈ nhds (t q) :=
    (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
      hstrict.mem_toOpenPartialHomeomorph_source
  have hCompInjOn : Set.InjOn (fun s => L (ψ s)) W := by
    have := (hstrict.toOpenPartialHomeomorph (fun s => L (ψ s))).injOn
    simpa [hstrict.toOpenPartialHomeomorph_coe] using this
  refine ⟨O ∩ t ⁻¹' W, Filter.inter_mem hO (ht.preimage_mem_nhds hWNhds), ?_⟩
  rintro x ⟨hxP, hxMemW, hxW⟩ y ⟨hyP, hyIntegral, hyW⟩ hxy
  have hx : ψ (t x) = x := hIsBigO x ⟨hxP, hxMemW⟩
  have hy : ψ (t y) = y := hIsBigO y ⟨hyP, hyIntegral⟩
  have hImageValuesEq : L (ψ (t x)) = L (ψ (t y)) := by
    rw [hx, hy]
    funext j
    have := congrFun hxy j
    simp only [eval_linearForm] at this
    simpa [hL] using this
  have hParamsEq : t x = t y := hCompInjOn hxW hyW hImageValuesEq
  rw [← hx, ← hy, hParamsEq]


private def pivotCorrectedCoeffs [Fintype ι] [DecidableEq ι] (ψ : (Fin d → ℂ) → ι → ℂ) (p : ι → ℂ)
    (i₀ : ι) (c : Fin d → ι → ℂ) : Fin d → ι → ℂ :=
  fun j i => if i = i₀ then
    -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (fun k => c k i₀) i' - p i')) /
      (ψ (fun k => c k i₀) i₀ - p i₀)
  else c j i

private theorem differentiableAt_pivotCorrectedCoeffs [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (hNonzero : ψ (fun k => c k i₀) i₀ ≠ p i₀) :
    DifferentiableAt ℂ (pivotCorrectedCoeffs ψ p i₀) c := by
  have hcol : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => fun k => c k i₀) c := by fun_prop
  have hPsiColumnDiff : DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀)) c :=
    hψ.comp c hcol
  have hcomp : ∀ i', DifferentiableAt ℂ (fun c : Fin d → ι → ℂ => ψ (fun k => c k i₀) i') c :=
    fun i' => differentiableAt_pi.1 hPsiColumnDiff i'
  rw [differentiableAt_pi]
  intro j
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = i₀
  · subst hi
    simp only [pivotCorrectedCoeffs, ↓reduceIte, div_eq_mul_inv]
    have hden : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => ψ (fun k => x k i) i - p i) c :=
      (hcomp i).sub_const _
    have hinv : DifferentiableAt ℂ
        (fun x : Fin d → ι → ℂ => (ψ (fun k => x k i) i - p i)⁻¹) c :=
      (hasDerivAt_inv (sub_ne_zero.2 hNonzero)).differentiableAt.comp c hden
    refine DifferentiableAt.mul ?_ hinv
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum fun i' _ => ?_
    exact (by fun_prop : DifferentiableAt ℂ (fun x : Fin d → ι → ℂ => x j i') c).mul
      ((hcomp i').sub_const _)
  · simp only [pivotCorrectedCoeffs, hi, ↓reduceIte]
    fun_prop

private theorem fderiv_pivotCorrectedCoeffs_pivot_eq_zero [Fintype ι] [DecidableEq ι]
    {ψ : (Fin d → ℂ) → ι → ℂ} {p : ι → ℂ} {i₀ : ι} {c : Fin d → ι → ℂ} {u : Fin d → ℂ}
    (hψ : DifferentiableAt ℂ ψ (fun k => c k i₀)) (hNonzero : ψ (fun k => c k i₀) i₀ ≠ p i₀)
    (hRowDerivZero : ∀ j, ∑ i, pivotCorrectedCoeffs ψ p i₀ c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0) :
    fderiv ℂ (pivotCorrectedCoeffs ψ p i₀) c (fun j i => if i = i₀ then u j else 0) = 0 := by
  set s : Fin d → ℂ := fun k => c k i₀ with hs
  set e : Fin d → ι → ℂ := fun j i => if i = i₀ then u j else 0 with he
  set v := fderiv ℂ ψ s u with hWitness
  have hMatrixLineDeriv : HasDerivAt (fun ε : ℂ => c + ε • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add c
  have h1 : HasDerivAt (fun ε : ℂ => pivotCorrectedCoeffs ψ p i₀ (c + ε • e))
      (fderiv ℂ (pivotCorrectedCoeffs ψ p i₀) c e) 0 :=
    (differentiableAt_pivotCorrectedCoeffs hψ hNonzero).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hMatrixLineDeriv
      (by simp)
  have hLineDeriv : HasDerivAt (fun ε : ℂ => s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add s
  have hγ : HasDerivAt (fun ε : ℂ => ψ (s + ε • u)) v 0 :=
    hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hLineDeriv (by simp)
  have hPsiCoordDeriv : ∀ i', HasDerivAt (fun ε : ℂ => ψ (s + ε • u) i') (v i') 0 :=
    fun i' => hasDerivAt_pi.1 hγ i'
  have hColumnLine : ∀ ε : ℂ, (fun k => (c + ε • e) k i₀) = s + ε • u := by
    intro ε; funext k; simp [he, hs]
  have hMapLineEq : (fun ε : ℂ => pivotCorrectedCoeffs ψ p i₀ (c + ε • e)) = fun ε j i =>
      if i = i₀ then -(∑ i' ∈ Finset.univ.erase i₀, c j i' * (ψ (s + ε • u) i' - p i')) /
        (ψ (s + ε • u) i₀ - p i₀) else c j i := by
    funext ε j i
    simp only [pivotCorrectedCoeffs, hColumnLine]
    split_ifs with hi
    · congr 2
      refine Finset.sum_congr rfl fun i' hi' => ?_
      have : i' ≠ i₀ := Finset.ne_of_mem_erase hi'
      simp [he, this]
    · simp [he, hi]
  have h2 : HasDerivAt (fun ε : ℂ => pivotCorrectedCoeffs ψ p i₀ (c + ε • e)) 0 0 := by
    rw [hMapLineEq, hasDerivAt_pi]
    intro j
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, Pi.zero_apply]
      have hM : ψ (s + (0 : ℂ) • u) i - p i ≠ 0 := by simpa using sub_ne_zero.2 hNonzero
      have hN := HasDerivAt.fun_sum (u := Finset.univ.erase i) fun i' _ =>
        ((hPsiCoordDeriv i').sub_const (p i')).const_mul (c j i')
      have hD := (hN.neg.div ((hPsiCoordDeriv i).sub_const (p i)) hM)
      convert hD using 1
      simp only [Pi.neg_apply, zero_smul, add_zero]
      have hk := hRowDerivZero j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hk
      have hSumEraseEq : ∑ x ∈ Finset.univ.erase i, pivotCorrectedCoeffs ψ p i c j x * v x =
          ∑ x ∈ Finset.univ.erase i, c j x * v x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [pivotCorrectedCoeffs, Finset.ne_of_mem_erase hx]
      rw [hSumEraseEq] at hk
      simp only [pivotCorrectedCoeffs, ↓reduceIte] at hk
      simp only [← hs] at hk
      have hM' : ψ s i - p i ≠ 0 := sub_ne_zero.2 hNonzero
      have hErasedSumIdentity : (∑ x ∈ Finset.univ.erase i, c j x * v x) * (ψ s i - p i) -
          (∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x)) * v i = 0 := by
        field_simp at hk
        linear_combination hk
      rw [eq_comm, div_eq_zero_iff]
      left
      linear_combination -hErasedSumIdentity
    · simp only [hi, ↓reduceIte]
      exact hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

private theorem volume_noninjective_coefficients_eq_zero [Fintype ι] (U : Set (Fin d → ℂ))
    (ψ : (Fin d → ℂ) → ι → ℂ) (hψ : ∀ s ∈ U, DifferentiableAt ℂ ψ s) (p : ι → ℂ) (i₀ : ι) :
    volume {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} = 0 := by
  classical
  set chartMap := pivotCorrectedCoeffs ψ p i₀ with hSolution
  let S : Set (Fin d → ι → ℂ) := {c | (fun k => c k i₀) ∈ U ∧ ψ (fun k => c k i₀) i₀ ≠ p i₀ ∧
    ∃ u : Fin d → ℂ, u ≠ 0 ∧
      ∀ j, ∑ i, chartMap c j i * fderiv ℂ ψ (fun k => c k i₀) u i = 0}
  have hsub : {a : Fin d → ι → ℂ | ∃ s ∈ U, ψ s i₀ ≠ p i₀ ∧
      (∀ j, ∑ i, a j i * ψ s i = ∑ i, a j i * p i) ∧
      ¬ Function.Injective
        (fun u : Fin d → ℂ => fun j => ∑ i, a j i * fderiv ℂ ψ s u i)} ⊆ chartMap '' S := by
    rintro a ⟨s, hsU, hNonzero, hMatrixCond, hinj⟩
    set c : Fin d → ι → ℂ := fun j i => if i = i₀ then s j else a j i with hc
    have hcol : (fun k => c k i₀) = s := by funext k; simp [hc]
    have hca : chartMap c = a := by
      funext j i
      by_cases hi : i = i₀
      · subst hi
        simp only [hSolution, pivotCorrectedCoeffs, ↓reduceIte, hcol]
        have hSumEraseEq : ∑ x ∈ Finset.univ.erase i, c j x * (ψ s x - p x) =
            ∑ x ∈ Finset.univ.erase i, a j x * (ψ s x - p x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [hc, Finset.ne_of_mem_erase hx]
        rw [hSumEraseEq]
        have h0 : ∑ x, a j x * (ψ s x - p x) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, hMatrixCond j, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
        have hM : ψ s i - p i ≠ 0 := sub_ne_zero.2 hNonzero
        rw [neg_div, neg_eq_iff_eq_neg, div_eq_iff hM]
        linear_combination h0
      · simp [hSolution, pivotCorrectedCoeffs, hi, hc]
    refine ⟨c, ⟨by rw [hcol]; exact hsU, by rw [hcol]; exact hNonzero, ?_⟩, hca⟩
    rw [hcol, hca]
    obtain ⟨u₁, uTwo, h12, hSecondDirection⟩ : ∃ u₁ uTwo : Fin d → ℂ, (fun j => ∑ i, a j i *
        fderiv ℂ ψ s u₁ i) = (fun j => ∑ i, a j i * fderiv ℂ ψ s uTwo i) ∧ u₁ ≠ uTwo := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u₁, uTwo, h, hNonzero⟩ := hinj
      exact ⟨u₁, uTwo, h, hNonzero⟩
    refine ⟨u₁ - uTwo, sub_ne_zero.2 hSecondDirection, fun j => ?_⟩
    have := congrFun h12 j
    simp only [map_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 this
  refine measure_mono_null hsub ?_
  have : (volume : Measure (Fin d → ι → ℂ)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure (ι → ℂ)))
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun c => (fderiv ℂ chartMap c).restrictScalars ℝ) (fun c hc => ?_) (fun c hc => ?_)
  · exact ((differentiableAt_pivotCorrectedCoeffs (hψ _ hc.1) hc.2.1).hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  · obtain ⟨hcU, hNonzero, u, hu, hRowDerivZero⟩ := hc
    have hChartDeriv := fderiv_pivotCorrectedCoeffs_pivot_eq_zero (hψ _ hcU) hNonzero hRowDerivZero
    by_contra hDetOne5
    have hunit : IsUnit ((fderiv ℂ chartMap c).restrictScalars ℝ : (Fin d → ι → ℂ) →ₗ[ℝ]
        (Fin d → ι → ℂ)) := by
      rw [LinearMap.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.2 hDetOne5
    have hinj := (Module.End.isUnit_iff _).1 hunit |>.1
    have he : (fun j i => if i = i₀ then u j else 0 : Fin d → ι → ℂ) ≠ 0 := by
      intro h0
      apply hu
      funext k
      simpa using congrFun (congrFun h0 k) i₀
    apply he
    apply hinj
    simpa using hChartDeriv


theorem generic_fiber_local_injectivity_away : GenericFiberLocalInjectivityAway := by
  intro ι _ P h d 𝒢 _ h𝒢 p
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Filter.Eventually.of_forall fun a q _ hqp => absurd (Subsingleton.elim q p) hqp
  set G : Set (ι → ℂ) := {q | q ∈ zeroLocus ℂ P ∧ q ≠ p ∧ eval (𝒢.coordProjection2 q) 𝒢.additional_joint_input_proof ≠ 0}
    with hG
  have hLocalCharts : ∀ q₀ ∈ G, ∃ (U : Set (Fin d → ℂ)) (ψ : (Fin d → ℂ) → ι → ℂ)
      (O : Set (ι → ℂ)) (i₀ : ι), IsOpen O ∧ q₀ ∈ O ∧ (∀ s ∈ U, ContDiffAt ℂ 1 ψ s) ∧
        (∀ x ∈ zeroLocus ℂ P ∩ O, 𝒢.coordProjection2 x ∈ U ∧ ψ (𝒢.coordProjection2 x) = x) ∧
        ∀ x ∈ O, x i₀ ≠ p i₀ := by
    rintro q₀ ⟨hqX, hqp, hqMemD⟩
    obtain ⟨U, ψ, -, -, hψ, -, O, hO, hqMemO, hChartOnO⟩ := exists_local_section_of_discriminant_ne_zero h𝒢 hqX hqMemD
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, q₀ i₀ ≠ p i₀ := by
      by_contra hc
      push Not at hc
      exact hqp (funext hc)
    refine ⟨U, ψ, O ∩ {x | x i₀ ≠ p i₀}, i₀,
      hO.inter (isOpen_ne_fun (continuous_apply i₀) continuous_const), ⟨hqMemO, hi₀⟩, hψ,
      fun x hx => hChartOnO x ⟨hx.1, hx.2.1⟩, fun x hx => hx.2⟩
  choose! U ψ O i₀ hO hqMemO hψ hChartOnO hi₀ using hLocalCharts
  obtain ⟨T, hTSubset, hTCountable, hGCover⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := G) (f := O)
    fun q hq => mem_nhdsWithin_of_mem_nhds ((hO q hq).mem_nhds (hqMemO q hq))
  rw [ae_iff]
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hTCountable).2 fun q₀ hq₀ =>
    volume_noninjective_coefficients_eq_zero (U q₀) (ψ q₀)
      (fun s hs => (hψ q₀ (hTSubset hq₀) s hs).differentiableAt one_ne_zero) p (i₀ q₀))
  intro a ha
  simp only [Set.mem_ofPred_eq, not_forall] at ha
  obtain ⟨q, hqX2, hqp, hqMemD, hni⟩ := ha
  have hqG : q ∈ G := ⟨hqX2.1, hqp, hqMemD⟩
  obtain ⟨q₀, hqMemT, hMemCover⟩ := Set.mem_iUnion₂.1 (hGCover hqG)
  have hCenterBound := hTSubset hqMemT
  obtain ⟨htU, hChartAtQ⟩ := hChartOnO q₀ hCenterBound q ⟨hqX2.1, hMemCover⟩
  refine Set.mem_iUnion₂.2 ⟨q₀, hqMemT, 𝒢.coordProjection2 q, htU, ?_, ?_, ?_⟩
  · rw [hChartAtQ]
    exact hi₀ q₀ hCenterBound q hMemCover
  · intro j
    rw [hChartAtQ]
    have := hqX2.2 j
    simp only [eval_linearForm] at this
    exact this
  · intro hinj
    exact hni (locally_injective_projection_of_local_section a 𝒢.coordProjection2 (ψ q₀) (continuous_restrictCoordinates 𝒢).continuousAt
      ((hO q₀ hCenterBound).mem_nhds hMemCover) (fun x hx => (hChartOnO q₀ hCenterBound x hx).2) (hψ q₀ hCenterBound _ htU) hinj)

end ArithmeticCore.AbelianHeights2
