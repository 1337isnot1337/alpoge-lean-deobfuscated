import Mathlib

open Metric Set Filter Topology
open scoped ContDiff

namespace ViscosityBarrier

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Laplacian, written as in the source: the sum of the pure second derivatives. -/
noncomputable def lap (f : Space d → ℝ) (y : Space d) : ℝ :=
  ∑ j, fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)

/-- `Δw ≥ -M` in the viscosity sense on the open ball. Only smooth functions
touching `w` from above are tested. -/
def LapGE (M : ℝ) (w : Space d → ℝ) (r : ℝ) : Prop :=
  ∀ y ∈ ball (0 : Space d) r, ∀ ψ : Space d → ℝ, ContDiff ℝ ∞ ψ →
    IsLocalMax (w - ψ) y → -M ≤ lap ψ y

-- Project 01 · P.M20048 · lines 10–36 · adapted
theorem secondDiff {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)

theorem lap_sub {f g : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : Space d) :
    lap (f - g) y = lap f y - lap g y := by
  have first : fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g :=
    funext fun x => fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  simp only [lap, first, fderiv_sub (secondDiff hf y) (secondDiff hg y), ← Finset.sum_sub_distrib]
  rfl

theorem smooth_bowl (ε : ℝ) : ContDiff ℝ ∞ fun x : Space d => ε * ‖x‖ ^ 2 :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

/-- Each of the `d` coordinate directions contributes `2ε`. -/
theorem lap_bowl (ε : ℝ) (y : Space d) : lap (fun x : Space d => ε * ‖x‖ ^ 2) y = 2 * d * ε := by
  have first : fderiv ℝ (fun x : Space d => ε * ‖x‖ ^ 2) = ⇑(ε • (2 • innerSL ℝ (E := Space d))) := by
    funext x
    rw [fderiv_const_mul ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x), fderiv_norm_sq]
    rfl
  have each (j : Fin d) : (ε • (2 • innerSL ℝ (E := Space d))) (EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) = 2 * ε := by
    simp [innerSL_apply_apply, mul_comm]
  rw [lap, first, ContinuousLinearMap.fderiv, Finset.sum_congr rfl fun j _ => each j]
  simp
  ring

-- Project 01 · P.M20048 · lines 84–135 · adapted
-- Any bowl with 2dε > M pushes the maximum of w - h + ε‖x‖² to the sphere.
theorem max_on_sphere {M r ε : ℝ} {w h : Space d → ℝ} (steep : M < 2 * d * ε)
    (sub : LapGE M w r) (hh : ContDiff ℝ ∞ h) (super : ∀ y ∈ ball (0 : Space d) r, lap h y ≤ 0)
    {z : Space d} (hz : z ∈ closedBall 0 r)
    (top : IsMaxOn (fun x => w x - h x + ε * ‖x‖ ^ 2) (closedBall 0 r) z) : ‖z‖ = r := by
  by_contra off
  have inside : z ∈ ball (0 : Space d) r :=
    mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) off)
  have touch : IsLocalMax (w - (h - fun x => ε * ‖x‖ ^ 2)) z := by
    filter_upwards [isOpen_ball.mem_nhds inside] with x hx
    have : w x - h x + ε * ‖x‖ ^ 2 ≤ w z - h z + ε * ‖z‖ ^ 2 := top (ball_subset_closedBall hx)
    simp only [Pi.sub_apply]
    linarith
  have tested := sub z inside (h - fun x => ε * ‖x‖ ^ 2) (hh.sub (smooth_bowl ε)) touch
  rw [lap_sub hh (smooth_bowl ε), lap_bowl] at tested
  linarith [super z inside]

theorem comparison (hd : 0 < d) {M r : ℝ} {w h : Space d → ℝ}
    (usc : UpperSemicontinuousOn w (closedBall 0 r)) (sub : LapGE M w r)
    (hh : ContDiff ℝ ∞ h) (super : ∀ y ∈ ball (0 : Space d) r, lap h y ≤ 0)
    (edge : ∀ y ∈ sphere (0 : Space d) r, w y ≤ h y) :
    ∀ y ∈ closedBall (0 : Space d) r, w y ≤ h y + M / (2 * d) * (r ^ 2 - ‖y‖ ^ 2) := by
  intro y hy
  have pos : (0 : ℝ) < 2 * d := by positivity
  have bound : ∀ ε > M / (2 * d), w y ≤ h y + ε * (r ^ 2 - ‖y‖ ^ 2) := by
    intro ε big
    have cont : Continuous fun x : Space d => -h x + ε * ‖x‖ ^ 2 :=
      hh.continuous.neg.add (smooth_bowl ε).continuous
    have usc' : UpperSemicontinuousOn (fun x => w x - h x + ε * ‖x‖ ^ 2) (closedBall 0 r) := by
      simpa only [sub_eq_add_neg, add_assoc] using
        usc.add (cont.upperSemicontinuous.upperSemicontinuousOn _)
    obtain ⟨z, hz, top⟩ := usc'.exists_isMaxOn ⟨y, hy⟩ (isCompact_closedBall 0 r)
    have onSphere := max_on_sphere ((div_lt_iff₀' pos).1 big) sub hh super hz top
    have compare : w y - h y + ε * ‖y‖ ^ 2 ≤ w z - h z + ε * ‖z‖ ^ 2 := top hy
    rw [onSphere] at compare
    linarith [edge z (mem_sphere_zero_iff_norm.2 onSphere)]
  -- Let ε decrease to M / (2d).
  have lim : Tendsto (fun ε => h y + ε * (r ^ 2 - ‖y‖ ^ 2)) (𝓝[>] (M / (2 * d)))
      (𝓝 (h y + M / (2 * d) * (r ^ 2 - ‖y‖ ^ 2))) :=
    (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono bound)

-- Project 01 · P.M20048 · lines 38–82 · adapted
-- If g'' were positive at a local maximum, the point would also be a local minimum.
-- Then g would be locally constant and g'' would be zero.
theorem second_deriv_nonpos {g : ℝ → ℝ} {t : ℝ} (top : IsLocalMax g t) (cont : ContinuousAt g t) :
    deriv (deriv g) t ≤ 0 := by
  by_contra! pos
  have bottom := isLocalMin_of_deriv_deriv_pos pos top.deriv_eq_zero cont
  have const : g =ᶠ[𝓝 t] fun _ => g t := by
    filter_upwards [top, bottom] with s le ge using le_antisymm le ge
  have : deriv (deriv g) t = 0 := by
    rw [const.deriv.deriv_eq]
    simp
  exact pos.ne' this

theorem hessian_nonpos {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) {y : Space d}
    (top : IsLocalMax f y) (v : Space d) : fderiv ℝ (fderiv ℝ f) y v v ≤ 0 := by
  have line (t : ℝ) : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have first : deriv (fun t : ℝ => f (y + t • v)) = fun t => fderiv ℝ f (y + t • v) v :=
    funext fun t => ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (line t)).deriv
  have second : deriv (fun t : ℝ => fderiv ℝ f (y + t • v) v) 0 = fderiv ℝ (fderiv ℝ f) y v v := by
    have slope : HasFDerivAt (fun x => fderiv ℝ f x v) ((fderiv ℝ (fderiv ℝ f) y).flip v)
        (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((secondDiff hf y).hasFDerivAt.clm_apply (hasFDerivAt_const v y)).congr_fderiv
        (by ext u; simp)
    exact (slope.comp_hasDerivAt (0 : ℝ) (line 0)).deriv
  have back : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
    simpa using (line 0).continuousAt.tendsto
  have along : IsLocalMax (fun t : ℝ => f (y + t • v)) 0 := by
    simpa [IsLocalMax, IsMaxFilter] using back.eventually top
  rw [← second, ← first]
  exact second_deriv_nonpos along
    ((hf.continuous.continuousAt).comp (line 0).continuousAt)

/-- For a smooth function the test is equivalent to the pointwise inequality. -/
theorem smooth_iff {G : Space d → ℝ} (hG : ContDiff ℝ ∞ G) {M r : ℝ} :
    LapGE M G r ↔ ∀ y ∈ ball (0 : Space d) r, -M ≤ lap G y := by
  constructor
  · intro h y hy
    exact h y hy G hG (by rw [sub_self]; exact isLocalMax_const)
  · intro h y hy ψ hψ top
    have nonpos : lap (G - ψ) y ≤ 0 :=
      Finset.sum_nonpos fun j _ => hessian_nonpos (hG.sub hψ) top _
    rw [lap_sub hG hψ] at nonpos
    linarith [h y hy]

-- Project 01 · P.M20048 · lines 138–173 · adapted
-- Compare in both directions. Harmonicity is needed only inside the ball.
theorem unique_solution (hd : 0 < d) {F H : Space d → ℝ} {r : ℝ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H)
    (same : ∀ y ∈ ball (0 : Space d) r, lap F y = lap H y)
    (edge : ∀ y ∈ sphere (0 : Space d) r, F y = H y) :
    ∀ y ∈ closedBall (0 : Space d) r, F y = H y := by
  have zero (y : Space d) : lap (fun _ => (0 : ℝ)) y = 0 := by simpa using lap_bowl 0 y
  have oneSide {A B : Space d → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
      (eq : ∀ y ∈ ball (0 : Space d) r, lap A y = lap B y)
      (bd : ∀ y ∈ sphere (0 : Space d) r, A y = B y) :
      ∀ y ∈ closedBall (0 : Space d) r, A y ≤ B y := by
    intro y hy
    have smooth : ContDiff ℝ ∞ (A - B) := hA.sub hB
    have h := comparison (M := 0) hd (smooth.continuous.upperSemicontinuous.upperSemicontinuousOn _)
      ((smooth_iff smooth).2 fun z hz => by rw [lap_sub hA hB, eq z hz]; simp)
      (h := fun _ => 0) contDiff_const (fun z _ => (zero z).le)
      (fun z hz => by simp [bd z hz]) y hy
    simp only [Pi.sub_apply, zero_div, zero_mul, add_zero] at h
    linarith
  intro y hy
  exact le_antisymm (oneSide hF hH same edge y hy)
    (oneSide hH hF (fun z hz => (same z hz).symm) (fun z hz => (edge z hz).symm) y hy)

end ViscosityBarrier
