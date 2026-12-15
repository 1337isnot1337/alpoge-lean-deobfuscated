import Notes.ViscosityBarrier.Proof
import P.Hyperbolicity.V.ViscosityMaximumPrinciple
import Lean

open Metric Set Filter Topology ViscosityBarrier
open scoped ContDiff
open ArithmeticCore.Hyperbolic2.viscosityMeanValueInequality.ViscosityMaximumPrinciple

-- M = 0 and a harmonic h recover the source statement.
theorem sourceComparison : type_of% @viscosity_subharmonic_le_harmonic := by
  intro d hd w h r _ usc sub hh harmonic edge y hy
  have := comparison (M := 0) hd usc (fun y hy ψ hψ top => by simpa [lap] using sub y hy ψ hψ top)
    hh (fun y _ => (harmonic y).le) edge y hy
  simpa using this

theorem sourceUnique : type_of% @harmonic_eq_zero_of_boundary_zero := by
  intro d hd F r _ hF harmonic edge y hy
  exact unique_solution hd hF (H := fun _ => 0) contDiff_const
    (fun z _ => (harmonic z).trans (by simpa using (lap_bowl 0 z).symm)) edge y hy

-- |x| on (-1, 1) passes the test although it has a corner at zero.
theorem corner : LapGE 0 (fun x : Space 1 => |x 0|) 1 := by
  intro y _ ψ hψ top
  have linear (c : ℝ) : ContDiff ℝ ∞ fun x : Space 1 => c * x 0 := by fun_prop
  have first (c : ℝ) : fderiv ℝ (fun x : Space 1 => c * x 0) = fun _ => c • EuclideanSpace.proj 0 :=
    funext fun x => (c • EuclideanSpace.proj 0 : Space 1 →L[ℝ] ℝ).fderiv
  have flat (c : ℝ) (z : Space 1) : lap (fun x : Space 1 => c * x 0) z = 0 := by simp [lap, first]
  have side (c : ℝ) (near : (fun x : Space 1 => |x 0|) =ᶠ[𝓝 y] fun x => c * x 0) : -0 ≤ lap ψ y := by
    exact (smooth_iff (r := ‖y‖ + 1) (linear c)).2 (fun z _ => by rw [flat]; simp) y (by simp) ψ hψ
      (top.congr (near.sub (EventuallyEq.refl _ ψ)))
  have coord : ContinuousAt (fun x : Space 1 => x 0) y := by fun_prop
  rcases lt_trichotomy (y 0) 0 with neg | zero | pos
  · exact side (-1) ((coord.eventually_lt_const neg).mono fun x hx => by simp [abs_of_neg hx])
  · -- At the corner a touching ψ has a local minimum.
    have bottom : IsLocalMax (-ψ) y := by
      filter_upwards [top] with x hx
      simp only [Pi.sub_apply, zero, abs_zero, Pi.neg_apply] at hx ⊢
      linarith [abs_nonneg (x 0)]
    have zeroSmooth : ContDiff ℝ ∞ (0 : Space 1 → ℝ) := contDiff_const
    have nonpos : lap (0 - ψ) y ≤ 0 := Finset.sum_nonpos fun j _ =>
      hessian_nonpos (f := 0 - ψ) (zeroSmooth.sub hψ) (by rwa [zero_sub]) _
    have : lap (0 : Space 1 → ℝ) y = 0 := by
      have := flat 0 y
      simp only [zero_mul] at this
      exact this
    rw [lap_sub zeroSmooth hψ, this] at nonpos
    linarith
  · exact side 1 ((coord.eventually_const_lt pos).mono fun x hx => by simp [abs_of_pos hx])

-- The correction M/(2d) (r² - ‖x‖²) is attained, so its constant is best possible.
theorem sharp {d : ℕ} (hd : 0 < d) (M r : ℝ) :
    let w : Space d → ℝ := fun x => M / (2 * d) * (r ^ 2 - ‖x‖ ^ 2)
    ContDiff ℝ ∞ w ∧ LapGE M w r ∧ ∀ y ∈ sphere (0 : Space d) r, w y = 0 := by
  intro w
  have smooth : ContDiff ℝ ∞ w := contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  refine ⟨smooth, (smooth_iff smooth).2 fun y _ => ?_, fun y hy => ?_⟩
  · have eq : w = (fun _ => M / (2 * d) * r ^ 2) - fun x => M / (2 * d) * ‖x‖ ^ 2 := by
      funext x; simp only [w, Pi.sub_apply]; ring
    have const : lap (fun _ : Space d => M / (2 * d) * r ^ 2) y = 0 := by simp [lap]
    rw [eq, lap_sub contDiff_const (smooth_bowl _), const, lap_bowl]
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
    simp
  · simp [w, mem_sphere_zero_iff_norm.1 hy]

-- Without upper semicontinuity the maximum can escape: ‖x‖² inside, zero on the sphere.
theorem needsUsc : ∃ w : Space 1 → ℝ, LapGE 0 w 1 ∧ (∀ y ∈ sphere (0 : Space 1) 1, w y ≤ 0) ∧
    ∃ y ∈ closedBall (0 : Space 1) 1, 0 < w y := by
  classical
  refine ⟨fun x => if ‖x‖ < 1 then ‖x‖ ^ 2 else 0, fun y hy ψ hψ top => ?_, fun y hy => ?_,
    EuclideanSpace.single 0 (1 / 2), ?_, ?_⟩
  · have near : (fun x : Space 1 => if ‖x‖ < 1 then ‖x‖ ^ 2 else 0) =ᶠ[𝓝 y] fun x => 1 * ‖x‖ ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with x hx
      simp [mem_ball_zero_iff.1 hx]
    exact (smooth_iff (smooth_bowl 1)).2 (fun z _ => by rw [lap_bowl]; norm_num) y hy ψ hψ
      (top.congr (near.sub (EventuallyEq.refl _ ψ)))
  · simp [mem_sphere_zero_iff_norm.1 hy]
  · norm_num [mem_closedBall_zero_iff]
  · norm_num

-- In dimension zero the sphere is empty and the constants 1 and 0 violate the conclusion.
example : LapGE 0 (fun _ : Space 0 => 1) 1 ∧ (∀ y ∈ sphere (0 : Space 0) 1, (1 : ℝ) ≤ 0) := by
  refine ⟨fun y _ ψ _ _ => by simp [lap], fun y hy => ?_⟩
  have : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  simp [Subsingleton.elim y 0] at this

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``max_on_sphere, ``comparison, ``hessian_nonpos, ``smooth_iff, ``unique_solution,
      ``sourceComparison, ``sourceUnique, ``corner, ``sharp, ``needsUsc,
      ``viscosity_subharmonic_le_harmonic, ``harmonic_eq_zero_of_boundary_zero] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``max_on_sphere, [``lap_sub, ``lap_bowl]), (``comparison, [``max_on_sphere]),
      (``hessian_nonpos, [``second_deriv_nonpos]), (``smooth_iff, [``hessian_nonpos]),
      (``unique_solution, [``comparison, ``smooth_iff]),
      (``sourceComparison, [``comparison]), (``sourceUnique, [``unique_solution])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    for source in [``viscosity_subharmonic_le_harmonic, ``harmonic_eq_zero_of_boundary_zero] do
      if deps.contains source then throwError "{name} uses the original conclusion"
