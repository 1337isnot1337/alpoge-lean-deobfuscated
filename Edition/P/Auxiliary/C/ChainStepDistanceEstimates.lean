/- Reading edition
Combines congruence, chain and independence hypotheses to bound distances between rescaled
points of integer processes by explicit square-root error terms in n and r. These error
terms are shown to tend to zero as r grows.
-/

module

public import P.Auxiliary.C.ChainMoveDistanceBounds
import P.Auxiliary.A.AuxiliarySummandShearComparison

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open GrowthScale Density2

private theorem single_error_nonneg (n r : ℕ) : 0 ≤ firstErrorBound n r := by
  unfold firstErrorBound
  exact Real.sqrt_nonneg _

private theorem single_error_mul_sq (n : ℕ) {r : ℕ} (hr : 0 < r) : (firstErrorBound n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, firstErrorBound, Real.sq_sqrt (by positivity)]
  field_simp

private theorem single_error_le_family_error (n r : ℕ) : firstErrorBound n r ≤ secondErrorBound n r := by
  unfold secondErrorBound
  have he := single_error_nonneg n r
  have h2 : 2 * firstErrorBound n r ≤ √(8 * firstErrorBound n r + 4 * firstErrorBound n r ^ 2) := by
    calc 2 * firstErrorBound n r = √((2 * firstErrorBound n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * firstErrorBound n r + 4 * firstErrorBound n r ^ 2)]

private theorem le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem eventually_one_le_scale2 (R : GrowthScale) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.hIndexJ.eventually_ge_atTop 1)

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)

private theorem dimension_mul_kappa_nonneg : 0 ≤ W.topGram :=
  mul_nonneg (Nat.cast_nonneg _) W.growth.le

theorem dist_sq_le_of_linear_relation {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hl : W.ForwardChain 𝔭 𝔖 r
    z) {X L Y V : IntegerProcess}
    {hXAux levelProfile} (hX : R.BoxLaw X hXAux) (hL : R.BoxLaw L levelProfile) (hX' : hXAux ∈ 𝔖) (hL' : levelProfile ∈ 𝔖) (hY : ∀ i,
             Loc (Y i))
    {β : IntegerSequence} (hβ : R.ExpBounded β) (hEventuallyNeZero2 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hApproxEq2 : R.ApproxEqualProcesses L (β • X + (𝔭.convolveMatrix ^ r) • Y)) (hb : R.ImportedBelow Y fun i => Real.exp (z r i) / R.J i)
    (hEventually17 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (hXAux i) ≤ Real.exp (z 0 i))
    (hV : R.BoxLaw V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) pairConsistencyIndicator) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.topGram + 8 * r * W.lexKey 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β := ⟨hX, hL, hY, hβ, hEventuallyNeZero2, hApproxEq2, hb, hEventually17⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.ApproxIndependent V ![X, L, Y] := by
    refine approx_indep_of_indepFun (hV.1 ()) hd.compare_of_coordinate_dependence fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.box_and_indep_add_smul hV hiV).1
  have hJointBox : R.JointBoxLaw ![V, X] ![z 0, hXAux] := box_pair_of_indep_family hV hd.compare_of_coordinate_dependence hiV 0 hX
  have key := fun V' (h1 : R.BoxLaw V' (z 0)) (h2 : R.ApproxIndependent V' ![X, L, Y]) => by
    have hst := hd.exists_power_series_correction W hWithinBounds3 hc hl h1 h2
    rwa [lex_key_independent_of_auxiliary W hWithinBounds3 hJointBox (box_pair_of_indep_family h1 hd.compare_of_coordinate_dependence h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := dist_le_of_auxiliary_sum_bound W hWithinBounds3 hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def TowerConstants2 (R : GrowthScale) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstants2.mem4 {𝔖} {z : ℕ → ℝ} (h : TowerConstants2 R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem eventually_exp_chain_step_succ (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * chainIndex R i) =
      Real.exp (z i + (k : ℝ) * chainIndex R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [eventually_one_le_scale2 R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, exp_scale_shift hi]

private theorem tower_of_log_shift_closure {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg
    : W.Good 𝔖 P)
    {z} (hz : TowerConstants2 R 𝔖 z) (hs : R.AdmissibleLogWidth z) (r : ℕ) :
    W.ForwardChain (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * chainIndex R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), scale_add_nat_mul_shift hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [eventually_exp_chain_step_succ z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [eventually_exp_chain_step_succ z (r + 1 - (α + 1)), eventually_one_le_scale2 R, hP] with i hi hIndexJ hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have hPIcc := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 hPIcc.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have hPLe : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hPLe (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right hIndexJ h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * chainIndex R i)
    simp only [Place2.convolveMatrix, Int.cast_natCast]
    nlinarith

private theorem eventually_exp_le_exp_shift (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * chainIndex R i) := by
  filter_upwards [eventually_one_le_scale2 R] with i hi
  have h1 := one_le_scale_shift_factor hi
  have hP : (1 : ℝ) ≤ R.P₀ i := one_le_initial_power hi
  have hk' : Real.exp (chainIndex R i) ≤ Real.exp (k * chainIndex R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [exp_scale_shift hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem dist_le_of_approx_congruence {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg :
    W.Good 𝔖 P) {z}
    (hz : TowerConstants2 R 𝔖 z) {X X₂ : IntegerProcess} (h : R.BoxLaw X z) (h₂ : R.BoxLaw X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.CompatibleOrder (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ firstErrorBound R.n r * r * √W.topGram := by
  have hPoly8 := withinBounds_fin_of_eventually hP
  have hs : R.AdmissibleLogWidth z := h.2.1 ()
  have hLocX : ∀ i, Loc (X i) := h.1 ()
  have hLocXTwo : ∀ i, Loc (X₂ i) := h₂.1 ()
  have hOneProp : R.ExpBounded (1 : IntegerSequence) := ⟨0, .of_forall fun i => by simp⟩
  have hOneNeZero : ∀ᶠ i in (R.U : Filter ℕ), (1 : IntegerSequence) i ≠ 0 := .of_forall fun i => one_ne_zero
  have hApproxEq2 : R.ApproxEqualProcesses X₂ ((1 : IntegerSequence) • X + ((Place2.fin P).convolveMatrix ^ r) • differenceQuotient (fun i => P i ^ r) X X₂) := by
    convert approx_eq_add_mul_quotient hc using 2 <;> funext i ω <;> simp [Place2.convolveMatrix]
  have hb : R.ImportedBelow (differenceQuotient (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * chainIndex R i) / R.J i := by
    refine difference_quotient_imported_below _ h h₂ ?_
    filter_upwards [eventually_exp_le_exp_shift (R := R) z (k := r + 1 - r) (by omega), eventually_one_le_scale2 R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hEventually17 : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : IntegerSequence) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * chainIndex R i)
          := by
    filter_upwards [eventually_exp_le_exp_shift (R := R) z (k := r + 1 - 0) (by omega), eventually_one_le_scale2 R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : LinearComparisonData R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * chainIndex R i) X X₂
      (differenceQuotient (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, loc_difference_quotient _ hLocX hLocXTwo, hOneProp, hOneNeZero, hApproxEq2, hb, hEventually17⟩
  have hpos : 0 ≤ firstErrorBound R.n r * r * √W.topGram :=
    mul_nonneg (mul_nonneg (single_error_nonneg _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine dist_le_of_auxiliary_sum_bound W hPoly8 hg.1 h h₂ hz.mem4 hz.mem4 (loc_difference_quotient (fun i => P i ^ r) hLocX hLocXTwo)
    (scale_add_nat_mul_shift hs _) (hz (r + 1 - 0)) _ fun V hV hiV => le_of_sq_le_sq_of_nonneg hpos ?_
  have hJointBox : R.JointBoxLaw ![V, X] ![_, z] := box_pair_of_indep_family hV hd.compare_of_coordinate_dependence hiV 0 h
  have hF := graded_pair_add_smul (StructuralData.of_joint_box_law (box_family_pair_swap hJointBox)) hOneProp hOneNeZero (hd.box_and_indep_add_smul hV hiV).1
  have e1 : V + (1 : IntegerSequence) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have hClosed4 := hg.2.1 ![V, X] _ hJointBox (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.mem4]) (by
    filter_upwards [hEventually17] with i hi
    simpa using hi)
  have hst := hd.exists_power_series_correction W hPoly8 hg.1 (W.tower_of_log_shift_closure hP hg hz hs r) hV hiV
  have hcd : W.lexKey (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := hClosed4 _ (zeta_mem_range_K W hF (r : ℝ≥0) 0) _ (zeta_mem_range_K
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, single_error_mul_sq R.n hr, Real.sq_sqrt W.dimension_mul_kappa_nonneg]
  exact hst

private theorem box_dist_le_of_left_congruence {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit
    i) (hg : W.Good 𝔖 P) {x y}
    (hx : TowerConstants2 R 𝔖 x) (hy : TowerConstants2 R 𝔖 y) {X X' Y : IntegerProcess} (h : R.JointBoxLaw ![X, Y] ![x, y])
    (h' : R.JointBoxLaw ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.CompatibleOrder (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * firstErrorBound R.n r + 4 * firstErrorBound R.n r ^ 2) * r * √W.topGram := by
  have hPoly8 := withinBounds_fin_of_eventually hP
  have hF : StructuralData R ![X, Y] := StructuralData.of_joint_box_law h
  have hF' : StructuralData R ![X', Y] := StructuralData.of_joint_box_law h'
  have hδ := W.dist_le_of_approx_congruence hP hg hx (X := X) (X₂ := X') (h.coordinate2 0) (h'.coordinate2 0) hr hc
  have hip : pairing2 (W.ζ r X) (W.ζ r Y) ≤ pairing2 (W.ζ r X') (W.ζ r Y) :=
    ((gram_zeta_eq_zero_of_ne W hF (α := 0) (γ := 1) (by decide) _ _).trans (gram_zeta_eq_zero_of_ne W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := dist_sq_add_common_le W hPoly8 hip hδ
  have hClosed4 := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.mem4, hy.mem4])
  have hcd : W.lexKey (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := hClosed4 _ (zeta_mem_range_K W hF (r : ℝ≥0) 0) _ (zeta_mem_range_K W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.norm_zeta (X := Y) (z := y) (h.coordinate2 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := single_error_nonneg R.n r
  have hPolyNonneg : 0 ≤ 8 * firstErrorBound R.n r + 4 * firstErrorBound R.n r ^ 2 := by nlinarith
  refine le_of_sq_le_sq_of_nonneg (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.topGram ^ 2)) * Real.sq_sqrt hPolyNonneg

private theorem box_dist_le_of_two_congruences {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit
    i) (hg : W.Good 𝔖 P) {x y}
    (hx : TowerConstants2 R 𝔖 x) (hy : TowerConstants2 R 𝔖 y) {X Y X₂ Y₂ : IntegerProcess} (h : R.JointBoxLaw ![X, Y] ![x, y])
    (h₂ : R.JointBoxLaw ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.CompatibleOrder (fun i => P i ^ r) X X₂)
    (hY : R.CompatibleOrder (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ secondErrorBound R.n r * r *
        √W.topGram := by
  obtain ⟨X₃, h13, h23, hX3Prop, hCommonSpec⟩ :=
    exists_common_congruent_coordinate h h₂ (fun i => P i ^ r) (eventually_prime_pow_exp_bounds hP (h.2.1 0) r) hX
  have s1 := W.box_dist_le_of_left_congruence hP hg hx hy h h13 hr hX3Prop
  have s2 := W.box_dist_le_of_left_congruence hP hg hy hx (box_family_pair_swap h13) (box_family_pair_swap h23) hr hY
  rw [GramCone.box_comm (W.ζ r Y), GramCone.box_comm (W.ζ r Y₂)] at s2
  have hDistBound := W.box_dist_le_of_left_congruence hP hg hx hy h23 h₂ hr hCommonSpec
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) hDistBound).trans (le_of_eq ?_))
  unfold secondErrorBound
  ring

theorem scaled_K_dist_le_of_card_le_two {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg :
    W.Good 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstants2 R 𝔖 (z α) ∧ 0 < R.budget (z
        α))
    {Z Z₂ : σ → IntegerProcess} (h : R.JointBoxLaw Z z) (h₂ : R.JointBoxLaw Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.CompatibleOrder (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ secondErrorBound R.n r * r * √W.topGram := by
  have hpos : 0 ≤ secondErrorBound R.n r * r * √W.topGram := by
    unfold secondErrorBound
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → IntegerProcess, R.JointBoxLaw Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.combination_reindex_equiv (StructuralData.of_joint_box_law hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.zeta_eq_smul_one (h.coordinate2 α), ← W.zeta_eq_smul_one (h₂.coordinate2 α)]
    refine (W.dist_le_of_approx_congruence hP hg (hz α).1 (h.coordinate2 α) (h₂.coordinate2 α) hr (hc α)).trans ?_
    gcongr
    exact single_error_le_family_error _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have hRestrict : ∀ Z' : σ → IntegerProcess, R.JointBoxLaw Z' z → R.JointBoxLaw ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → IntegerProcess, R.JointBoxLaw Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.combination_reindex_equiv (StructuralData.of_joint_box_law hZ') e, ← K_pair_top_eq_zeta_sum W (StructuralData.of_joint_box_law (hRestrict Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, GramCone.smul_box, GramCone.smul_box, ← W.zeta_eq_smul_one (h.coordinate2 (e 0)),
      ← W.zeta_eq_smul_one (h.coordinate2 (e 1)), ← W.zeta_eq_smul_one (h₂.coordinate2 (e 0)), ← W.zeta_eq_smul_one (h₂.coordinate2 (e 1))]
    exact W.box_dist_le_of_two_congruences hP hg (hz (e 0)).1 (hz (e 1)).1 (hRestrict Z h) (hRestrict Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end HeightModel

theorem tendsto_family_error_zero (n : ℕ) : Tendsto (secondErrorBound n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => firstErrorBound n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold firstErrorBound
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * firstErrorBound n r + 4 * firstErrorBound n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
