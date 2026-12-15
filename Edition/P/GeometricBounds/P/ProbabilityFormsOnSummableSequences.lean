/- Reading edition
Uses continuous linear and bilinear maps on ℓ¹ to derive smoothness, norm bounds,
transformation laws, and curl estimates for differential forms associated with probability
weights.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology Complex

namespace ArithmeticCore.MilnorWood2.Order

variable {ι : Type}

private lemma lp_one_norm_eq_tsum_abs (x : lp (fun _ : ι => ℝ) 1) : ‖x‖ = ∑' i, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) x]
  simp [Real.norm_eq_abs]

private lemma summable_abs_lp_one (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => |x i| := by
  have := (memℓp_gen_iff (by norm_num : 0 < (1 : ENNReal).toReal)).1 (lp.memℓp x)
  simpa [Real.norm_eq_abs] using this

private lemma summable_bounded_mul_lp_one {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M)
    (x : lp (fun _ : ι => ℝ) 1) : Summable fun i => κ i * x i := by
  refine Summable.of_norm_bounded ((summable_abs_lp_one x).mul_left M) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private lemma abs_tsum_bounded_mul_le {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    |∑' i, κ i * x i| ≤ M * ‖x‖ := by
  have hs := summable_bounded_mul_lp_one hκ x
  rw [lp_one_norm_eq_tsum_abs, ← tsum_mul_left]
  calc |∑' i, κ i * x i| ≤ ∑' i, |κ i * x i| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i, M * |x i| := by
        refine Summable.tsum_le_tsum (fun i => ?_) hs.abs ((summable_abs_lp_one x).mul_left M)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hκ i) (abs_nonneg _)

private def boundedLpOneFunctional (κ : ι → ℝ) (M : ℝ) (hκ : ∀ i, |κ i| ≤ M) : lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑' i, κ i * x i
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_bounded_mul_lp_one hκ x).tsum_add (summable_bounded_mul_lp_one hκ y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
          tsum_mul_left] }
    M fun x => by simpa [Real.norm_eq_abs] using abs_tsum_bounded_mul_le hκ x

private lemma weighted_functional_apply {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) (x : lp (fun _ : ι => ℝ) 1) :
    boundedLpOneFunctional κ M hκ x = ∑' i, κ i * x i :=
  rfl

private lemma summable_bounded_row_mul_lp_one {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (a : ℝ)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : Summable fun j => o i j * a * y j :=
  summable_bounded_mul_lp_one (M := K * |a|) (fun j => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y

private lemma summable_kernel_row_sums {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : Summable fun i => ∑' j, o i j * x i * y j := by
  refine Summable.of_norm_bounded ((summable_abs_lp_one x).mul_left (K * ‖y‖)) fun i => ?_
  rw [Real.norm_eq_abs]
  calc |∑' j, o i j * x i * y j| ≤ K * |x i| * ‖y‖ := abs_tsum_bounded_mul_le (κ := fun j => o i j * x i)
        (fun j => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ho i j) (abs_nonneg _)) y
    _ = K * ‖y‖ * |x i| := by ring

private lemma abs_kernel_row_sum_le {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (y : lp (fun _ : ι => ℝ) 1) (i : ι) : |∑' j, o i j * y j| ≤ K * ‖y‖ :=
  abs_tsum_bounded_mul_le (ho i) y

private def kernelBilinear (o : ι → ι → ℝ) (K : ℝ) (ho : ∀ i j, |o i j| ≤ K) :
    lp (fun _ : ι => ℝ) 1 →L[ℝ] lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y => ∑' i, (∑' j, o i j * y j) * x i)
      (fun x x' y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_bounded_mul_lp_one (abs_kernel_row_sum_le ho y) x).tsum_add
          (summable_bounded_mul_lp_one (abs_kernel_row_sum_le ho y) x'))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left])
      (fun x y y' => by
        have hr : ∀ i, ∑' j, o i j * (y + y') j = ∑' j, o i j * y j + ∑' j, o i j * y' j := fun i => by
          simp only [lp.coeFn_add, Pi.add_apply, mul_add]
          exact (summable_bounded_mul_lp_one (ho i) y).tsum_add (summable_bounded_mul_lp_one (ho i) y')
        simp only [hr, add_mul]
        exact (summable_bounded_mul_lp_one (abs_kernel_row_sum_le ho y) x).tsum_add
          (summable_bounded_mul_lp_one (abs_kernel_row_sum_le ho y') x))
      (fun c x y => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, tsum_mul_left,
          mul_assoc]))
    K fun x y => by
      simp only [LinearMap.mk₂_apply, Real.norm_eq_abs]
      calc |∑' i, (∑' j, o i j * y j) * x i| ≤ K * ‖y‖ * ‖x‖ :=
            abs_tsum_bounded_mul_le (abs_kernel_row_sum_le ho y) x
        _ = K * ‖x‖ * ‖y‖ := by ring

private lemma kernel_bilinear_apply {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (x y : lp (fun _ : ι => ℝ) 1) : kernelBilinear o K ho x y = ∑' i, ∑' j, o i j * x i * y j := by
  change ∑' i, (∑' j, o i j * y j) * x i = _
  refine tsum_congr fun i => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun j => by ring

private lemma norm_kernel_bilinear_le {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) (hK : 0 ≤ K) :
    ‖kernelBilinear o K ho‖ ≤ K :=
  LinearMap.mkContinuous₂_norm_le _ hK _

private lemma kernel_bilinear_antisymm {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) (x y : lp (fun _ : ι => ℝ) 1) :
    kernelBilinear o K ho y x = -kernelBilinear o K ho x y := by
  have hProductSummable : Summable fun q : ι × ι => o q.1 q.2 * x q.1 * y q.2 := by
    have h := summable_mul_of_summable_norm (f := fun i => |x i|) (g := fun j => |y j|)
      (by simpa using summable_abs_lp_one x) (by simpa using summable_abs_lp_one y)
    refine Summable.of_norm_bounded (h.mul_left K) fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (ho q.1 q.2) (by positivity)
  rw [kernel_bilinear_apply, kernel_bilinear_apply, ← Summable.tsum_comm (f := fun b c => o b c * x b * y c) hProductSummable,
    ← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [← tsum_neg]
  exact tsum_congr fun j => by rw [hanti]; ring

private lemma kernel_bilinear_add_coboundary {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) (ho' : ∀ i j, |o i j + κ j - κ i| ≤ K + 2 * M)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) (x y : lp (fun _ : ι => ℝ) 1) :
    kernelBilinear (fun i j => o i j + κ j - κ i) (K + 2 * M) ho' x y =
      kernelBilinear o K ho x y + boundedLpOneFunctional 1 1 h1 x * boundedLpOneFunctional κ M hκ y - boundedLpOneFunctional κ M hκ x * boundedLpOneFunctional 1 1 h1 y := by
  have hx : Summable fun i => x i := (summable_abs_lp_one x).of_abs
  have hy : Summable fun j => y j := (summable_abs_lp_one y).of_abs
  simp only [kernel_bilinear_apply, weighted_functional_apply, Pi.one_apply, one_mul]
  have hRowTsumEq : ∀ i, ∑' j, (o i j + κ j - κ i) * x i * y j =
      ∑' j, o i j * x i * y j + x i * ∑' j, κ j * y j - κ i * x i * ∑' j, y j := fun i => by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (summable_bounded_row_mul_lp_one ho (x i) y i).tsum_add ((summable_bounded_mul_lp_one hκ y).mul_left (x i)),
      ← ((summable_bounded_row_mul_lp_one ho (x i) y i).add ((summable_bounded_mul_lp_one hκ y).mul_left (x i))).tsum_sub
        (hy.mul_left (κ i * x i))]
    exact tsum_congr fun j => by ring
  rw [tsum_congr hRowTsumEq,
    ((summable_kernel_row_sums ho x y).add (hx.mul_right _)).tsum_sub
      ((summable_bounded_mul_lp_one hκ x).mul_right _),
    (summable_kernel_row_sums ho x y).tsum_add (hx.mul_right _), tsum_mul_right, tsum_mul_right]

section Map

variable {O : Set ℂ} {P : ℂ → lp (fun _ : ι => ℝ) 1} {p : ℂ → ι → ℝ}

private lemma first_moment_eq_functional (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ}
    (hκ : ∀ i, |κ i| ≤ M) {s : ℂ} (hs : s ∈ O) : mean2 κ p s = boundedLpOneFunctional κ M hκ (P s) := by
  simp only [mean2, weighted_functional_apply, hPp s hs]

private lemma probability_form_eq_bilinear_comp (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O) (hPp : ∀ s ∈ O, ∀ i, P s i = p s i)
    {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) {t : ℂ} (ht : t ∈ O) :
    probabilityPairingDifferential o p t = (kernelBilinear o K ho (P t)).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hEventuallyEq18 : (fun w => ∑' i, ∑' j, o i j * p t i * p w j) =ᶠ[𝓝 t]
      fun w => kernelBilinear o K ho (P t) (P w) := by
    filter_upwards [hO.mem_nhds ht] with w hw
    simp only [kernel_bilinear_apply, hPp t ht, hPp w hw]
  unfold probabilityPairingDifferential
  rw [hEventuallyEq18.fderiv_eq]
  exact ((kernelBilinear o K ho (P t)).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma fderiv_first_moment_eq_comp (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {κ : ι → ℝ} {M : ℝ} (hκ : ∀ i, |κ i| ≤ M) {t : ℂ}
    (ht : t ∈ O) : fderiv ℝ (mean2 κ p) t = (boundedLpOneFunctional κ M hκ).comp (fderiv ℝ P t) := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hEventuallyEq18 : mean2 κ p =ᶠ[𝓝 t] fun s => boundedLpOneFunctional κ M hκ (P s) := by
    filter_upwards [hO.mem_nhds ht] with s hs using first_moment_eq_functional hPp hκ hs
  rw [hEventuallyEq18.fderiv_eq]
  exact ((boundedLpOneFunctional κ M hκ).hasFDerivAt.comp t hd.hasFDerivAt).fderiv

private lemma total_mass_fderiv_eq_zero (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1) {t : ℂ} (ht : t ∈ O) (u : ℂ) :
    boundedLpOneFunctional 1 1 h1 (fderiv ℝ P t u) = 0 := by
  have hd : DifferentiableAt ℝ P t := (hP.contDiffAt (hO.mem_nhds ht)).differentiableAt (by norm_num)
  have hEventuallyEq18 : (fun s => boundedLpOneFunctional 1 1 h1 (P s)) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [hO.mem_nhds ht] with s hs
    rw [weighted_functional_apply]
    simpa [hPp s hs] using (hsum s hs).tsum_eq
  have h : fderiv ℝ (fun s => boundedLpOneFunctional 1 1 h1 (P s)) t = (boundedLpOneFunctional 1 1 h1).comp (fderiv ℝ P t) :=
    ((boundedLpOneFunctional 1 1 h1).hasFDerivAt.comp t hd.hasFDerivAt).fderiv
  rw [hEventuallyEq18.fderiv_eq, fderiv_const_apply] at h
  simpa using (congrArg (fun L : ℂ →L[ℝ] ℝ => L u) h).symm

private lemma contDiffOn_probability_form (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K) :
    ContDiffOn ℝ 1 (probabilityPairingDifferential o p) O := by
  exact (ContDiffOn.clm_comp ((kernelBilinear o K ho).contDiff.comp_contDiffOn (hP.of_le (by norm_num)))
    (hP.fderiv_of_isOpen hO (by norm_num))).congr fun s hs => probability_form_eq_bilinear_comp hO hP hPp ho hs

private lemma curl_probability_form_eq (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) {o : ι → ι → ℝ} {K : ℝ} (ho : ∀ i j, |o i j| ≤ K)
    (hanti : ∀ i j, o i j = -o j i) {t : ℂ} (ht : t ∈ O) :
    curl (probabilityPairingDifferential o p) t = 2 * kernelBilinear o K ho (fderiv ℝ P t 1) (fderiv ℝ P t I) := by
  have hContDiff6 : ContDiffAt ℝ 2 P t := hP.contDiffAt (hO.mem_nhds ht)
  have hD : HasFDerivAt P (fderiv ℝ P t) t := (hContDiff6.differentiableAt (by norm_num)).hasFDerivAt
  have hSecondDeriv : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) t) t :=
    ((hContDiff6.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hB : HasFDerivAt (fun s => kernelBilinear o K ho (P s)) ((kernelBilinear o K ho).comp (fderiv ℝ P t)) t :=
    (kernelBilinear o K ho).hasFDerivAt.comp t hD
  have heq : probabilityPairingDifferential o p =ᶠ[𝓝 t] fun s => (kernelBilinear o K ho (P s)).comp (fderiv ℝ P s) :=
    Filter.eventually_of_mem (hO.mem_nhds ht) fun s hs => probability_form_eq_bilinear_comp hO hP hPp ho hs
  have hsymm : fderiv ℝ (fderiv ℝ P) t 1 I = fderiv ℝ (fderiv ℝ P) t I 1 :=
    hContDiff6.isSymmSndFDerivAt (by simp) 1 I
  unfold curl
  rw [heq.fderiv_eq, (hB.clm_comp hSecondDeriv).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [hsymm, kernel_bilinear_antisymm ho hanti (fderiv ℝ P t 1) (fderiv ℝ P t I)]
  ring

private lemma abs_real_dot_le_norm_mul (v : ℂ) (x y : ℝ) :
    |v.re * x + v.im * y| ≤ ‖(⟨x, y⟩ : ℂ)‖ * ‖v‖ := by
  have h : v.re * x + v.im * y = (starRingEnd ℂ v * ⟨x, y⟩).re := by simp [Complex.mul_re]
  rw [h]
  calc _ ≤ ‖starRingEnd ℂ v * ⟨x, y⟩‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [norm_mul, Complex.norm_conj, mul_comm]

private lemma norm_probability_form_le (hO : IsOpen O) (hP : ContDiffOn ℝ 2 P O)
    (hPp : ∀ s ∈ O, ∀ i, P s i = p s i) (hsum : ∀ s ∈ O, HasSum (p s) 1)
    (hnn : ∀ s ∈ O, ∀ i, 0 ≤ p s i) {o : ι → ι → ℝ} (ho : ∀ i j, |o i j| ≤ 1) {t : ℂ} (ht : t ∈ O)
    {c : ℝ} (hc : ∀ A : Finset ι, ∑ i ∈ A, ‖(⟨fderiv ℝ P t 1 i, fderiv ℝ P t I i⟩ : ℂ)‖ ≤ c) :
    ‖probabilityPairingDifferential o p t‖ ≤ c := by
  rw [probability_form_eq_bilinear_comp hO hP hPp ho ht]
  have hc0 : 0 ≤ c := by simpa using hc ∅
  have hXs : Summable fun j => ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ :=
    summable_of_sum_le (fun j => norm_nonneg _) hc
  have hDerivNormSumLe : ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ ≤ c := hXs.tsum_le_of_sum_le hc
  have hNormPEqOne : ‖P t‖ = 1 := by
    rw [lp_one_norm_eq_tsum_abs]
    simp_rw [hPp t ht, abs_of_nonneg (hnn t ht _)]
    exact (hsum t ht).tsum_eq
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  have hWitness : fderiv ℝ P t v = v.re • fderiv ℝ P t 1 + v.im • fderiv ℝ P t I := by
    conv_lhs => rw [← Complex.re_add_im v]
    rw [show (v.re : ℂ) + v.im * I = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul],
      map_add, map_smul, map_smul]
  have hDerivNormLe : ‖fderiv ℝ P t v‖ ≤ c * ‖v‖ := by
    rw [lp_one_norm_eq_tsum_abs]
    calc ∑' j, |fderiv ℝ P t v j|
        ≤ ∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖ * ‖v‖ := by
          refine (summable_abs_lp_one _).tsum_le_tsum (fun j => ?_) (hXs.mul_right _)
          rw [hWitness]
          simpa only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            abs_real_dot_le_norm_mul v (fderiv ℝ P t 1 j) (fderiv ℝ P t I j)
      _ = (∑' j, ‖(⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)‖) * ‖v‖ := tsum_mul_right
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hDerivNormSumLe (norm_nonneg _)
  calc ‖kernelBilinear o 1 ho (P t) (fderiv ℝ P t v)‖ ≤ ‖kernelBilinear o 1 ho (P t)‖ * ‖fderiv ℝ P t v‖ :=
        (kernelBilinear o 1 ho (P t)).le_opNorm _
    _ ≤ (‖kernelBilinear o 1 ho‖ * ‖P t‖) * ‖fderiv ℝ P t v‖ :=
        mul_le_mul_of_nonneg_right ((kernelBilinear o 1 ho).le_opNorm _) (norm_nonneg _)
    _ ≤ (1 * 1) * (c * ‖v‖) := by
        gcongr
        · exact norm_kernel_bilinear_le ho zero_le_one
        · exact hNormPEqOne.le
    _ = c * ‖v‖ := by ring

end Map

theorem probability_form_estimates_of_bounds : ProbabilityFormsFromAreaBound := by
  intro hF hIP ι O f hf hz
  obtain ⟨bound, P, hP, hContDiff6⟩ := hF ι O f hf hz
  have hO : IsOpen O := hf.1
  have hPp : ∀ s ∈ O, ∀ i, P s i = normalizedNormSq f s i := fun s hs => (hContDiff6 s hs).1
  have hsum : ∀ s ∈ O, HasSum (normalizedNormSq f s) 1 := fun s hs => (hContDiff6 s hs).2.1
  have hnn : ∀ s ∈ O, ∀ i, 0 ≤ normalizedNormSq f s i := fun s _ i =>
    div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)
  have h1 : ∀ i : ι, |(1 : ι → ℝ) i| ≤ 1 := fun i => by simp
  refine ⟨bound, hsum, fun κ M hκ => ?_, fun o ho =>
    ⟨contDiffOn_probability_form hO hP hPp ho, fun t ht => ⟨?_, fun κ M hκ => ?_, fun hanti hiso => ?_⟩⟩⟩
  · exact ((boundedLpOneFunctional κ M hκ).contDiff.comp_contDiffOn hP).congr fun s hs => first_moment_eq_functional hPp hκ hs
  · have hFinsetBound := (hContDiff6 t ht).2.2
    have hl : 0 ≤ laplacian (fun t => Real.log (sumNormSq f t)) t := by simpa using hFinsetBound ∅
    have hc := norm_probability_form_le hO hP hPp hsum hnn ho ht fun A => Real.le_sqrt_of_sq_le (hFinsetBound A)
    calc ‖probabilityPairingDifferential o (normalizedNormSq f) t‖ ^ 2 ≤ √(laplacian (fun t => Real.log (sumNormSq f t)) t) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ = _ := Real.sq_sqrt hl
  · have ho' : ∀ i j, |o i j + κ j - κ i| ≤ 1 + 2 * M := fun i j => by
      have := abs_sub (o i j + κ j) (κ i)
      have := abs_add_le (o i j) (κ j)
      linarith [ho i j, hκ i, hκ j]
    rw [probability_form_eq_bilinear_comp hO hP hPp ho' ht, probability_form_eq_bilinear_comp hO hP hPp ho ht, fderiv_first_moment_eq_comp hO hP hPp hκ ht]
    ext u
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply]
    have hP1 : boundedLpOneFunctional 1 1 h1 (P t) = 1 := by
      rw [weighted_functional_apply]
      simpa [hPp t ht] using (hsum t ht).tsum_eq
    rw [kernel_bilinear_add_coboundary ho hκ ho' h1, total_mass_fderiv_eq_zero hO hP hPp hsum h1 ht u, hP1]
    ring
  · rw [curl_probability_form_eq hO hP hPp ho hanti ht, kernel_bilinear_apply]
    have hDerivHasSumZero : ∀ u : ℂ, HasSum (fun j => fderiv ℝ P t u j) 0 := fun u => by
      have h := total_mass_fderiv_eq_zero hO hP hPp hsum h1 ht u
      rw [weighted_functional_apply] at h
      simp only [Pi.one_apply, one_mul] at h
      simpa [h] using (summable_abs_lp_one (fderiv ℝ P t u)).of_abs.hasSum
    have hWitness : HasSum (fun j => (⟨fderiv ℝ P t 1 j, fderiv ℝ P t I j⟩ : ℂ)) 0 :=
      (Complex.hasSum_iff _ _).2 ⟨hDerivHasSumZero 1, hDerivHasSumZero I⟩
    have key := hIP ι o _ 1 _ ho hiso (hContDiff6 t ht).2.2 hWitness
    rw [abs_mul, abs_two]
    linarith

end ArithmeticCore.MilnorWood2.Order
