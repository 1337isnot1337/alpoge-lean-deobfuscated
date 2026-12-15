import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Shifted box estimate

Reading edition of MIT Project 11, `P.M17545`, lines 10–226.

The finite cone sum uses the order of `Finset.toList`. No associativity
assumption on the box operation is necessary.

The uniformity, independence, renaming, lift and shifted-box interfaces are
stated explicitly below so the distance estimate stands independently of
the ambient probability model.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts

namespace ShiftedBoxEstimate

open MetricCone

section ConeSums

variable {X σ : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X]

/-- Sum a finite family using the doubled geodesic midpoint. -/
def coneSum (s : Finset σ) (x : σ → X) : X :=
  (s.toList.map x).foldr (fun a b => a ⊞₂ b) 0

-- Project 11 · P.M17545 · lines 13–20
/-- The distance between two finite cone sums is bounded by the sum
of the coordinate distances. -/
theorem dist_coneSum_le
    (hbox : ∀ a b c d : X,
      dist (a ⊞₂ b) (c ⊞₂ d) ≤ dist a c + dist b d)
    (s : Finset σ) (x y : σ → X) :
    dist (coneSum s x) (coneSum s y) ≤
      ∑ a ∈ s, dist (x a) (y a) := by
  rw [coneSum, coneSum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (hbox _ _ _ _).trans (add_le_add le_rfl ih)

-- Project 11 · P.M17545 · lines 75–80
/-- A map preserving the vertex and the box operation commutes with
finite cone sums. -/
theorem map_coneSum (T : X → X) (hzero : T 0 = 0)
    (hbox : ∀ x y : X, T (x ⊞₂ y) = T x ⊞₂ T y)
    (s : Finset σ) (x : σ → X) :
    T (coneSum s x) = coneSum s (fun a => T (x a)) := by
  unfold coneSum
  induction s.toList with
  | nil => simpa using hzero
  | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, hbox, ih]

end ConeSums

section Coordinates

variable {Ω : Type} {n k N : ℕ}

/-- Uniformity and independence relative to a fixed collection of
coordinates. The closure properties record the probabilistic inputs
used in the shifted-box argument. -/
structure CoordinateLaw (Ω : Type) where
  uniform : {A : Type} → (Ω → A) → Prop
  independent : {A : Type} → (Ω → A) → Prop
  mass : (Ω → Prop) → ℝ
  uniform_comp :
    ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B]
      [Fintype A] [Fintype B] {E : Ω → A},
      uniform E → ∀ φ : A →+ B, Function.Surjective φ →
        uniform (fun ω => φ (E ω))
  independent_comp :
    ∀ {A B : Type} {E : Ω → A}, independent E →
      ∀ f : A → B, independent (fun ω => f (E ω))
  mass_mono :
    ∀ {A B : Ω → Prop}, (∀ ω, A ω → B ω) → mass A ≤ mass B

-- Project 11 · P.M17545 · lines 22–25
/-- Evaluation at one coordinate preserves uniformity. -/
theorem uniform_coordinate [NeZero N] (μ : CoordinateLaw Ω)
    {E : Ω → Fin k → ZMod N} (hE : μ.uniform E) (a : Fin k) :
    μ.uniform (fun ω => E ω a) := by
  classical
  exact μ.uniform_comp hE
    (Pi.evalAddMonoidHom (fun _ : Fin k => ZMod N) a)
    (fun y => ⟨Pi.single a y, by simp⟩)

/-- Retain the first `n` coordinates and add an integer multiple of
coordinate `i.succ` to coordinate `i.castSucc`. -/
def shiftedProjection (E : Ω → Fin (n + 1) → ZMod N)
    (i : Fin n) (v : ℤ) : Ω → Fin n → ZMod N :=
  fun ω a =>
    if a = i then E ω a.castSucc + v * E ω i.succ
    else E ω a.castSucc

-- Project 11 · P.M17545 · lines 29–35
/-- The shifted coordinate projection is an additive homomorphism. -/
def shiftedProjectionHom (N : ℕ) (i : Fin n) (v : ℤ) :
    (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
  AddMonoidHom.mk'
    (fun e a =>
      if a = i then e a.castSucc + v * e i.succ
      else e a.castSucc)
    (fun e e' => by
      funext a
      by_cases ha : a = i
      · simp only [Pi.add_apply, ite_eq_left ha, mul_add]
        exact add_add_add_comm _ _ _ _
      · simp [ha])

-- Project 11 · P.M17545 · lines 36–43
/-- Subtracting the shear from the extended input gives a preimage. -/
theorem shiftedProjectionHom_surjective (N : ℕ) (i : Fin n) (v : ℤ) :
    Function.Surjective (shiftedProjectionHom N i v) := by
  have hne : i.succ ≠ i.castSucc :=
    (Fin.castSucc_lt_succ (i := i)).ne'
  intro y
  let y' : Fin (n + 1) → ZMod N :=
    Fin.snoc (α := fun _ => ZMod N) y 0
  refine ⟨fun b =>
    y' b - if b = i.castSucc then v * y' i.succ else 0, ?_⟩
  funext a
  by_cases ha : a = i
  · subst a
    simp [shiftedProjectionHom, y', hne, Fin.snoc_castSucc]
  · simp [shiftedProjectionHom, y', ha, Fin.snoc_castSucc]

-- Project 11 · P.M17545 · lines 27–44
/-- The shifted coordinate projection preserves uniformity. -/
theorem uniform_shiftedProjection [NeZero N] (μ : CoordinateLaw Ω)
    {E : Ω → Fin (n + 1) → ZMod N} (hE : μ.uniform E)
    (i : Fin n) (v : ℤ) :
    μ.uniform (shiftedProjection E i v) := by
  classical
  exact μ.uniform_comp hE (shiftedProjectionHom N i v)
    (shiftedProjectionHom_surjective N i v)

-- Project 11 · P.M17545 · lines 156–158
/-- The shifted coordinate projection preserves independence. -/
theorem independent_shiftedProjection (μ : CoordinateLaw Ω)
    {E : Ω → Fin (n + 1) → ZMod N} (hE : μ.independent E)
    (i : Fin n) (v : ℤ) :
    μ.independent (shiftedProjection E i v) := by
  exact μ.independent_comp hE (shiftedProjectionHom N i v)

end Coordinates

section ScaleDecay

-- Project 11 · P.M17545 · lines 46–58
/-- The scale condition forces strict decrease through index `n`. -/
theorem scale_strictAnti {n : ℕ} {q : ℕ → ℕ} {J : ℝ}
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
      have step : q (b + 1) < q b := by
        have hscale := hq b (by omega)
        have hpow : (1 : ℝ) < J ^ 45 :=
          one_lt_pow₀ hJ (by norm_num)
        have hpositive : (2 : ℝ) ≤ q (b + 1) := by
          exact_mod_cast hmin (b + 1)
        have hstrict : (q (b + 1) : ℝ) < q b := by
          nlinarith [hscale, hpow, hpositive]
        exact_mod_cast hstrict
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | rfl
      · exact step.trans (ih h (by omega))
      · exact step

-- Project 11 · P.M17545 · lines 60–71
/-- Distinct indices have distinct names when the first component of
each name is the corresponding scale minus two. -/
theorem scale_name_ne {α : Type*} {n : ℕ} {q : ℕ → ℕ}
    (name : ℕ → ℕ × α)
    (hname : ∀ a, (name a).1 = q a - 2)
    {J : ℝ} (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i)
    {a b : ℕ} (hab : a ≠ b) (ha : a ≤ n) (hb : b ≤ n) :
    name a ≠ name b := by
  intro heq
  have e : q a - 2 = q b - 2 := by
    rw [← hname a, ← hname b, heq]
  have hqa := hmin a
  have hqb := hmin b
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have hlt := scale_strictAnti hJ hq hmin h hb
    omega
  · have hlt := scale_strictAnti hJ hq hmin h ha
    omega

-- Project 11 · P.M17545 · lines 200–220
/-- A shift of size at most `J ^ 40` has relative size bounded by
twice the inverse cube of `J`. -/
theorem shift_ratio_le {n : ℕ} {q : ℕ → ℕ} {J : ℝ}
    (hJ : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (hmin : ∀ i, 2 ≤ q i) (i : Fin n)
    {v : ℕ} (hv : (v : ℝ) ≤ J ^ 40) :
    (v : ℝ) * q (i.val + 1) / q i.val ≤ 2 * J⁻¹ ^ 3 := by
  have hqi : (0 : ℝ) < q i.val := by
    have h := hmin i.val
    exact_mod_cast (by omega : 0 < q i.val)
  have hscale := hq i.val i.isLt
  have hpos : 0 < J := by linarith
  have hinv : 0 ≤ J⁻¹ := inv_nonneg.mpr hpos.le
  have hinv_one : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ.le
  have hfive : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
    have hpow := pow_le_pow_of_le_one hinv hinv_one
      (by norm_num : 3 ≤ 5)
    have hcube := pow_nonneg hinv 3
    nlinarith
  have hcancel :
      J⁻¹ ^ 5 * ((q (i.val + 1) : ℝ) * J ^ 45) =
        (q (i.val + 1) : ℝ) * J ^ 40 := by
    rw [mul_left_comm, inv_pow, show 45 = 5 + 40 by rfl, pow_add,
      ← mul_assoc (J ^ 5)⁻¹, inv_mul_cancel₀ (pow_ne_zero 5 hpos.ne'),
      one_mul]
  rw [div_le_iff₀ hqi]
  calc
    (v : ℝ) * q (i.val + 1)
        ≤ (q (i.val + 1) : ℝ) * J ^ 40 := by
          have hnonneg : (0 : ℝ) ≤ q (i.val + 1) := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hv hnonneg]
    _ = J⁻¹ ^ 5 * ((q (i.val + 1) : ℝ) * J ^ 45) :=
      hcancel.symm
    _ ≤ J⁻¹ ^ 5 * q i.val := by
      exact mul_le_mul_of_nonneg_left hscale (pow_nonneg hinv 5)
    _ ≤ 2 * J⁻¹ ^ 3 * q i.val := by
      exact mul_le_mul_of_nonneg_right hfive hqi.le

-- Project 11 · P.M17545 · lines 87–96
/-- The inverse-cube error lies in the half interval. -/
theorem inverse_cube_error_le_half {J : ℝ} (hJ : 16 ≤ J) :
    2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hJ
  have hnonneg : 0 ≤ J⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hpow := pow_le_pow_left₀ hnonneg hi 3
  norm_num at hpow ⊢
  nlinarith

end ScaleDecay

section CoordinateEstimate

variable {Ω X : Type} [MetricSpace X]

-- Project 11 · P.M17545 · lines 82–114
/-- Transfer the coordinate continuity estimate to the prescribed
error budget. The function `entropy` represents the entropy term in
the input continuity estimate. -/
theorem coordinate_dist_le_half
    {N : ℕ} [NeZero N] (μ : CoordinateLaw Ω)
    (lift : (Ω → ZMod N) → X)
    (entropy : ℝ → ℝ)
    {J factor budget : ℝ}
    (hJ : 16 ≤ J)
    (hfactor : 0 ≤ factor)
    (hfactor_budget : factor ≤ budget)
    (hcard : Real.log (Fintype.card (ZMod N)) ≤ J)
    (hbudget :
      budget * Real.sqrt
        (entropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) ≤ 1 / 2)
    (hcontinuity :
      ∀ (A C : Ω → ZMod N) (r : ℝ),
        μ.uniform A → μ.uniform C →
        μ.mass (fun ω => A ω ≠ C ω) ≤ r →
        0 ≤ r → r ≤ 1 / 2 →
        dist (lift A) (lift C) ≤
          factor * Real.sqrt
            (entropy r + r * Real.log (Fintype.card (ZMod N))))
    {A C : Ω → ZMod N}
    (hA : μ.uniform A) (hC : μ.uniform C)
    (herror : μ.mass (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (lift A) (lift C) ≤ 1 / 2 := by
  have hpos : 0 < J := by linarith
  have hr : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hrhalf := inverse_cube_error_le_half hJ
  have hdist := hcontinuity A C _ hA hC herror hr hrhalf
  have hsqrt :
      Real.sqrt
          (entropy (2 * J⁻¹ ^ 3) +
            2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod N))) ≤
        Real.sqrt (entropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
    apply Real.sqrt_le_sqrt
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard hr)
  have hsqrt_nonneg := Real.sqrt_nonneg
    (entropy (2 * J⁻¹ ^ 3) +
      2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod N)))
  have hbudget_nonneg : 0 ≤ budget := hfactor.trans hfactor_budget
  have hproduct :=
    mul_le_mul hfactor_budget hsqrt hsqrt_nonneg hbudget_nonneg
  nlinarith [hdist, hproduct, hbudget]

end CoordinateEstimate

section Residues

variable {Ω : Type} {n N : ℕ} {q : ℕ → ℕ}

/-- Reduce the canonical natural representative modulo the target
modulus. -/
def residue (N : ℕ) {k : ℕ} (x : ZMod k) : ZMod N :=
  (x.val : ZMod N)

/-- Add the residue of each sample to the corresponding coordinate. -/
def addResidues (q : ℕ → ℕ) (samples : ∀ a, Ω → ZMod (q a))
    {k : ℕ} (E : Ω → Fin k → ZMod N) :
    Ω → Fin k → ZMod N :=
  fun ω a => E ω a + residue N (samples a.val ω)

-- Project 11 · P.M17545 · lines 176–179
/-- Away from the distinguished coordinate, projection commutes with
adding residues when the renaming fixes the sample. -/
theorem shiftedProjection_addResidues_of_ne
    (samples : ∀ a, Ω → ZMod (q a))
    (E : Ω → Fin (n + 1) → ZMod N)
    (i a : Fin n) (v : ℕ) (ha : a ≠ i)
    (e : Ω ≃ Ω)
    (hfix : ∀ ω, samples a.val (e ω) = samples a.val ω) :
    (fun ω =>
      shiftedProjection (addResidues q samples E) i (v : ℤ) ω a) =
    (fun ω =>
      shiftedProjection E i (v : ℤ) ω a +
        residue N (samples a.val (e ω))) := by
  funext ω
  simp [shiftedProjection, addResidues, ha, hfix]

-- Project 11 · P.M17545 · lines 189–199
/-- A discrepancy at the distinguished coordinate requires a failure
of addition on canonical representatives. -/
theorem shiftedProjection_ne_implies_wrap
    (samples : ∀ a, Ω → ZMod (q a))
    (E : Ω → Fin (n + 1) → ZMod N)
    (i : Fin n) (v : ℕ) (e : Ω ≃ Ω) (ω : Ω)
    (hne :
      shiftedProjection (addResidues q samples E) i (v : ℤ) ω i ≠
        shiftedProjection E i (v : ℤ) ω i +
          residue N (samples i.val (e ω))) :
    (samples i.val (e ω)).val ≠
      (samples i.val ω).val +
        v * (samples (i.val + 1) ω).val := by
  intro heq
  apply hne
  have e₁ :
      (samples i.castSucc.val ω).val = (samples i.val ω).val := rfl
  have e₂ :
      (samples i.succ.val ω).val =
        (samples (i.val + 1) ω).val := rfl
  simp only [shiftedProjection, addResidues, residue, ite_true, heq]
  push_cast
  rw [e₁, e₂]
  ring

-- Project 11 · P.M17545 · lines 180–188
/-- Bound the size of the integer shift using the canonical residue
representative. -/
theorem sample_shift_le [∀ a, NeZero (q a)]
    (samples : ∀ a, Ω → ZMod (q a))
    (i : Fin n) (v : ℕ) (ω : Ω) :
    |(v : ℤ) * ((samples (i.val + 1) ω).val : ℤ)| ≤
      ((v * q (i.val + 1) : ℕ) : ℤ) := by
  have hlt := ZMod.val_lt (samples (i.val + 1) ω)
  have hle :=
    Nat.mul_le_mul_left v (Nat.le_of_lt hlt)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hle

end Residues

section LiftedSums

variable {Ω X : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
variable {n N : ℕ}

/-- Sum the lifted coordinate functions. The coordinate lift includes
its prescribed radial scaling. -/
def liftedSum (lift : Fin n → (Ω → ZMod N) → X)
    (E : Ω → Fin n → ZMod N) : X :=
  coneSum Finset.univ (fun a => lift a (fun ω => E ω a))

-- Project 11 · P.M17545 · lines 75–80
/-- Coordinate equivariance gives equivariance of the lifted sum. -/
theorem liftedSum_equivariant [NeZero N]
    (μ : CoordinateLaw Ω)
    (lift : Fin n → (Ω → ZMod N) → X)
    (e : Ω ≃ Ω) (T : X → X)
    (hzero : T 0 = 0)
    (hbox : ∀ x y : X, T (x ⊞₂ y) = T x ⊞₂ T y)
    (hequiv :
      ∀ (a : Fin n) (A : Ω → ZMod N), μ.uniform A →
        T (lift a A) = lift a (fun ω => A (e ω)))
    {F : Ω → Fin n → ZMod N} (hF : μ.uniform F) :
    T (liftedSum lift F) = liftedSum lift (fun ω => F (e ω)) := by
  unfold liftedSum
  rw [map_coneSum T hzero hbox]
  refine congrArg (coneSum Finset.univ) ?_
  funext a
  exact hequiv a _ (uniform_coordinate μ hF a)

-- Project 11 · P.M17545 · lines 222–227
/-- If two lifted families differ in only one coordinate, the
coordinate distance controls the distance between their box sums. -/
theorem dist_liftedSum_box_le
    (hbox : ∀ a b c d : X,
      dist (a ⊞₂ b) (c ⊞₂ d) ≤ dist a c + dist b d)
    (lift : Fin n → (Ω → ZMod N) → X)
    (A C : Ω → Fin n → ZMod N)
    (i : Fin n) (u : X)
    (hagree :
      ∀ a, a ≠ i → (fun ω => A ω a) = (fun ω => C ω a))
    {r : ℝ}
    (hi :
      dist (lift i (fun ω => A ω i)) (lift i (fun ω => C ω i)) ≤ r) :
    dist (liftedSum lift A ⊞₂ u) (liftedSum lift C ⊞₂ u) ≤ r := by
  have hright :
      dist (liftedSum lift A ⊞₂ u) (liftedSum lift C ⊞₂ u) ≤
        dist (liftedSum lift A) (liftedSum lift C) := by
    simpa using hbox (liftedSum lift A) u (liftedSum lift C) u
  refine hright.trans ?_
  unfold liftedSum
  refine (dist_coneSum_le hbox Finset.univ _ _).trans ?_
  rw [Finset.sum_eq_single i]
  · exact hi
  · intro a _ ha
    rw [hagree a ha, dist_self]
  · simp

end LiftedSums

end ShiftedBoxEstimate

open MetricCone ShiftedBoxEstimate

-- Project 11 · P.M17545 · lines 118–227
/-- The shifted box has distance at most `δ + 1 / 2` from the
transported comparison point.

The hypotheses expose the renaming, independence, uniformity,
coordinate continuity, and wrap probability estimates used by the
source proof. The comparison map permits transport of the original
box estimate through the given isometry. -/
theorem shifted_box_estimate
    {Ω X α : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X]
    {n N : ℕ} [NeZero N]
    {q : ℕ → ℕ} [∀ a, NeZero (q a)]
    (μ : CoordinateLaw Ω)
    (samples : ∀ a, Ω → ZMod (q a))
    (name : ℕ → ℕ × α)
    (hname : ∀ a, (name a).1 = q a - 2)
    (lift : Fin n → (Ω → ZMod N) → X)
    (i : Fin n) (v : ℕ)
    (E : Ω → Fin (n + 1) → ZMod N)
    (e : Ω ≃ Ω) (T : X → X)
    (u : X) (target : X → X)
    {J δ : ℝ}
    (hJ : 16 ≤ J)
    (hq : ∀ a < n, (q (a + 1) : ℝ) * J ^ 45 ≤ q a)
    (hmin : ∀ a, 2 ≤ q a)
    (hv : (v : ℝ) ≤ J ^ 40)
    (hE : μ.uniform E)
    (hEI : μ.independent E)
    (hbox : ∀ a b c d : X,
      dist (a ⊞₂ b) (c ⊞₂ d) ≤ dist a c + dist b d)
    (hT : Isometry T)
    (hzero : T 0 = 0)
    (hTbox : ∀ x y : X, T (x ⊞₂ y) = T x ⊞₂ T y)
    (htarget : ∀ x, T (target x) = target (T x))
    (hequiv :
      ∀ (a : Fin n) (A : Ω → ZMod N), μ.uniform A →
        T (lift a A) = lift a (fun ω => A (e ω)))
    (hnext :
      ∀ ω, samples (i.val + 1) (e ω) = samples (i.val + 1) ω)
    (hother :
      ∀ a : Fin n,
        name a.val ≠ name i.val →
        name a.val ≠ name (i.val + 1) →
        ∀ ω, samples a.val (e ω) = samples a.val ω)
    (hmove :
      ∀ ω, samples i.val (e ω) =
        samples i.val ω +
          ((v * (samples (i.val + 1) ω).val : ℕ) :
            ZMod (q i.val)))
    (huniform_inverse :
      ∀ F : Ω → Fin n → ZMod N, μ.uniform F →
        μ.uniform (fun ω => F (e.symm ω)))
    (hindependent_inverse :
      ∀ F : Ω → Fin n → ZMod N, μ.independent F →
        μ.independent (fun ω => F (e.symm ω)))
    (huniform_forward :
      ∀ F : Ω → Fin n → ZMod N, μ.uniform F →
        μ.uniform (fun ω => F (e ω)))
    (hshift :
      ∀ {k : ℕ}, k ≤ n + 1 →
        ∀ F : Ω → Fin k → ZMod N,
          μ.uniform F → μ.independent F →
          μ.uniform (addResidues q samples F))
    (hwrap :
      name i.val ≠ name (i.val + 1) →
      ∀ m : ℕ,
        (∀ ω,
          |(v : ℤ) * ((samples (i.val + 1) ω).val : ℤ)| ≤
            (m : ℤ)) →
        μ.mass (fun ω =>
          (samples i.val ω +
            ((v * (samples (i.val + 1) ω).val : ℕ) :
              ZMod (q i.val))).val ≠
            (samples i.val ω).val +
              v * (samples (i.val + 1) ω).val) ≤
          (m : ℝ) / q i.val)
    (hcoordinate :
      ∀ (a : Fin n) (A C : Ω → ZMod N),
        μ.uniform A → μ.uniform C →
        μ.mass (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3 →
        dist (lift a A) (lift a C) ≤ 1 / 2)
    (hA :
      ∀ F : Ω → Fin n → ZMod N,
        μ.uniform F → μ.independent F →
        dist (liftedSum lift (addResidues q samples F) ⊞₂ u)
          (target (liftedSum lift F)) ≤ δ) :
    dist
      (liftedSum lift
        (shiftedProjection (addResidues q samples E) i (v : ℤ)) ⊞₂ T u)
      (target (liftedSum lift (shiftedProjection E i (v : ℤ)))) ≤
        δ + 1 / 2 := by
  have hJone : (1 : ℝ) < J := by linarith
  have hi : i.val + 1 ≤ n := i.isLt

  -- Project 11 · P.M17545 · lines 130–143
  have hfix :
      ∀ a : Fin n, a ≠ i →
        ∀ ω, samples a.val (e ω) = samples a.val ω := by
    intro a ha
    by_cases ha' : a.val = i.val + 1
    · intro ω
      rw [ha']
      exact hnext ω
    · exact hother a
        (scale_name_ne name hname hJone hq hmin
          (fun heq => ha (Fin.ext heq)) a.isLt.le i.isLt.le)
        (scale_name_ne name hname hJone hq hmin
          ha' a.isLt.le hi)

  -- Project 11 · P.M17545 · lines 156–167
  let B : Ω → Fin n → ZMod N :=
    shiftedProjection E i (v : ℤ)
  have hB : μ.uniform B :=
    uniform_shiftedProjection μ hE i (v : ℤ)
  have hBI : μ.independent B :=
    independent_shiftedProjection μ hEI i (v : ℤ)

  let F : Ω → Fin n → ZMod N := fun ω => B (e.symm ω)
  have hF : μ.uniform F := huniform_inverse B hB
  have hFI : μ.independent F := hindependent_inverse B hBI

  let F' : Ω → Fin n → ZMod N := addResidues q samples F
  have hF' : μ.uniform F' :=
    hshift (Nat.le_succ n) F hF hFI

  let C : Ω → Fin n → ZMod N := fun ω => F' (e ω)
  have hC : μ.uniform C := huniform_forward F' hF'

  -- Project 11 · P.M17545 · lines 168–173
  have hcancel : (fun ω => F (e ω)) = B := by
    funext ω
    simp [F]
  have htransport :
      T (liftedSum lift F) = liftedSum lift B := by
    rw [liftedSum_equivariant μ lift e T hzero hTbox hequiv hF,
      hcancel]
  have htransport' :
      T (liftedSum lift F') = liftedSum lift C :=
    liftedSum_equivariant μ lift e T hzero hTbox hequiv hF'
  have key :
      dist (liftedSum lift C ⊞₂ T u)
        (target (liftedSum lift B)) ≤ δ := by
    have hbase :
        dist (liftedSum lift F' ⊞₂ u)
          (target (liftedSum lift F)) ≤ δ :=
      hA F hF hFI
    rw [← hT.dist_eq, hTbox, htarget, htransport', htransport] at hbase
    exact hbase
  have hCcoord :
      ∀ ω a, C ω a =
        shiftedProjection E i (v : ℤ) ω a +
          residue N (samples a.val (e ω)) := by
    intro ω a
    change F (e ω) a + residue N (samples a.val (e ω)) = _
    exact congrArg (fun z : ZMod N => z + residue N (samples a.val (e ω)))
      (congrFun (congrFun hcancel ω) a)

  -- Project 11 · P.M17545 · lines 174–179
  let A : Ω → Fin n → ZMod N :=
    shiftedProjection (addResidues q samples E) i (v : ℤ)
  have hAU : μ.uniform A :=
    uniform_shiftedProjection μ
      (hshift le_rfl E hE hEI) i (v : ℤ)
  have hagree :
      ∀ a : Fin n, a ≠ i →
        (fun ω => A ω a) = (fun ω => C ω a) := by
    intro a ha
    have h :=
      shiftedProjection_addResidues_of_ne samples E i a v ha e
        (hfix a ha)
    funext ω
    rw [hCcoord]
    exact congrFun h ω

  -- Project 11 · P.M17545 · lines 180–188
  have hdistinct : name i.val ≠ name (i.val + 1) :=
    scale_name_ne name hname hJone hq hmin
      (by omega) i.isLt.le hi
  have hwrap_bound :=
    hwrap hdistinct (v * q (i.val + 1))
      (sample_shift_le samples i v)

  -- Project 11 · P.M17545 · lines 189–199
  have hbad :
      ∀ ω, A ω i ≠ C ω i →
        (samples i.val ω +
          ((v * (samples (i.val + 1) ω).val : ℕ) :
            ZMod (q i.val))).val ≠
          (samples i.val ω).val +
            v * (samples (i.val + 1) ω).val := by
    intro ω hne
    rw [← hmove ω]
    apply shiftedProjection_ne_implies_wrap samples E i v e ω
    rw [← hCcoord ω i]
    exact hne

  -- Project 11 · P.M17545 · lines 200–221
  have hratio :
      ((v * q (i.val + 1) : ℕ) : ℝ) / q i.val ≤
        2 * J⁻¹ ^ 3 := by
    rw [Nat.cast_mul]
    exact shift_ratio_le hJone hq hmin i hv
  have herror :
      μ.mass (fun ω => A ω i ≠ C ω i) ≤ 2 * J⁻¹ ^ 3 :=
    (μ.mass_mono hbad).trans (hwrap_bound.trans hratio)

  -- Project 11 · P.M17545 · lines 222–227
  have hsingle :
      dist (lift i (fun ω => A ω i))
        (lift i (fun ω => C ω i)) ≤ 1 / 2 :=
    hcoordinate i _ _
      (uniform_coordinate μ hAU i)
      (uniform_coordinate μ hC i) herror
  have hclose :
      dist (liftedSum lift A ⊞₂ T u)
        (liftedSum lift C ⊞₂ T u) ≤ 1 / 2 :=
    dist_liftedSum_box_le hbox lift A C i (T u) hagree hsingle
  change dist (liftedSum lift A ⊞₂ T u)
    (target (liftedSum lift B)) ≤ δ + 1 / 2
  refine (dist_triangle _ (liftedSum lift C ⊞₂ T u) _).trans ?_
  rw [add_comm δ]
  exact add_le_add hclose key

end RationalAbcReading.Lifts

end
