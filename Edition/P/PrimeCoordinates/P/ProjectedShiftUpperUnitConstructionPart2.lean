/- Reading edition
Defines an upper unit built from a shifted generator plus a partition element, and its
projection onto residues. It proves equivariance, fixedness, and approximation bounds for
linear combinations of residues and for carry shifts.
-/

module

public import P.PrimeCoordinates.S.ScaleParameterSetConstraintsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

section Defs
variable {K : Type} [Field K] {W : EquivariantModel K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (SampleDomain → ZMod q) → W.M.F)

def upperUnit (X : SampleDomain → ZMod q) (E : SampleDomain → ZMod P) : W.M.F := ρ • yo (shift2 X fun ω => -lift2 E ω) ⊞₂ l • partitionValue W X
open Classical in
def projectedShift (E : SampleDomain → ZMod P) : W.M.F :=
  if h : ∃ X : SampleDomain → ZMod q, Uniform2 (pair2 X E) then stabilizerProj E (upperUnit l ρ yo h.choose E) else 0

private theorem shift_nondegenerate_indep2 {Δ : Type} {X : SampleDomain → ZMod q} {A : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X A)
    (f : Δ → ℤ) : Uniform2 (shift2 X fun ω => f (A ω)) ∧ Indep (shift2 X fun ω => f (A ω)) A :=
  hi.shearMatrix hX fun c => Equiv.addRight (f c : ZMod q)

private theorem neg_integerLift_determinedBy {m : ℕ} (E : SampleDomain → ZMod m) : determinedBy (fun ω => -lift2 E ω) E :=
  fun ω ω' e => by simp only [lift2]; rw [e]

omit [NeZero q] in
private theorem determined_by_shift_pair {Δ : Type} {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} {V : SampleDomain → ℤ} (hV : determinedBy V Z) :
    determinedBy (shift2 X V) (pair2 X Z) := fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [shift2, h₁, hV ω ω' h₂]

private theorem pair_shift_determinedBy_iff {Δ Θ : Type} [AddCommGroup Θ] (Z : SampleDomain → Δ) (G : SampleDomain → Θ) (c : Δ → Θ) :
    determinedBy (pair2 Z fun ω => G ω + c (Z ω)) (pair2 Z G) ∧
      determinedBy (pair2 Z G) (pair2 Z fun ω => G ω + c (Z ω)) := by
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => ?_⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  · simp only [pair2, h₁, h₂]
  · simp only [h₁, add_left_inj] at h₂
    simp only [pair2, h₁, h₂]

private theorem nondegenerate_pair_and_indep_of_determined {X : SampleDomain → ZMod q} {E E' S : SampleDomain → ZMod P} (hX : Uniform2 X)
    (hi : Indep X (pair2 E E'))
    (hS : Uniform2 S ∧ Indep S E') (hf : determinedBy S (pair2 E E')) : Uniform2 (pair2 X S) ∧ Indep E' (pair2 X S) :=
  ⟨nondegenerate_pair_iff.2 ⟨hX, hS.1, hi.mono (factors_through_self X) hf⟩,
    (Indep.box_assoc2 (hi.mono (factors_through_self X) (pair_determinedBy_restrict_union (snd_factors_through_pair E E') hf)) hS.2.symm).2⟩

variable {yo} (hy : Eqv yo) {X : SampleDomain → ZMod q} {E : SampleDomain → ZMod P}
theorem nondegenerate_neg_lift_shift (hu : Uniform2 (pair2 X E)) : Uniform2 (shift2 X fun ω => -lift2 E ω) :=
  (shift_nondegenerate_indep2 (Locality.nondegenerate_fst_of_pair hu) (nondegenerate_pair_iff.1 hu).2.2 fun c => -(c.val : ℤ)).1

include hy
private theorem fixed_by_stabilizer_shift_and_partition (hu : Uniform2 (pair2 X E)) :
    Invariant2 (pair2 X E) (ρ • yo (shift2 X fun ω => -lift2 E ω)) ∧ Invariant2 (pair2 X E) (l • partitionValue W X) :=
  ⟨fixed_smul_of_determined_by hy (nondegenerate_neg_lift_shift hu) (determined_by_shift_pair (neg_integerLift_determinedBy E)) ρ,
    fixed_smul ((partitionElement_fixedByStabilizer (Locality.nondegenerate_fst_of_pair hu).1).mono (fst_factors_through_pair X E)) l⟩

theorem smul_shift_sum_eq_rename (hu : Uniform2 (pair2 X E)) (g : RenamingGroup) :
    g • upperUnit l ρ yo X E = upperUnit l ρ yo (rename2 g X) (rename2 g E) := by
  rw [upperUnit, upperUnit, smul_box2, smul_comm g ρ, hy g _ (nondegenerate_neg_lift_shift hu), smul_comm g l,
    smul_partitionElement g (Locality.nondegenerate_fst_of_pair hu).1]
  rfl

theorem shift_sum_fixed_by_pair (hu : Uniform2 (pair2 X E)) : Invariant2 (pair2 X E) (upperUnit l ρ yo X E) :=
  fixed_box (fixed_by_stabilizer_shift_and_partition l ρ hy hu).1 (fixed_by_stabilizer_shift_and_partition l ρ hy hu).2

theorem projected_shift_eq_of_nondegenerate (hu : Uniform2 (pair2 X E)) : projectedShift l ρ yo E = stabilizerProj E (upperUnit l ρ yo X E) := by
  have ex : ∃ X' : SampleDomain → ZMod q, Uniform2 (pair2 X' E) := ⟨X, hu⟩
  rw [projectedShift, dite_eq_left ex]
  obtain ⟨g, hg⟩ := conj' hu.1 ex.choose_spec.1 fun c => (hu.2 c).trans (ex.choose_spec.2 c).symm
  have hE : rename2 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  calc stabilizerProj E (upperUnit l ρ yo ex.choose E) = stabilizerProj E (g • upperUnit l ρ yo X E) := by
        rw [smul_shift_sum_eq_rename l ρ hy hu g, hE,
          show rename2 g X = ex.choose from funext fun ω => congrArg Prod.fst (congrFun hg ω)]
    _ = g • stabilizerProj E (upperUnit l ρ yo X E) := by rw [smul_stabilizer_proj, hE]
    _ = stabilizerProj E (upperUnit l ρ yo X E) := fixed_proj E _ g hE

theorem projected_shift_equivariant2 : Eqv (projectedShift l ρ yo : (SampleDomain → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_nondegenerate_indep (ZMod q) hE.1
  have hu : Uniform2 (pair2 X E) := nondegenerate_pair_iff.2 ⟨hX, hE, hi⟩
  rw [projected_shift_eq_of_nondegenerate l ρ hy hu, smul_stabilizer_proj, smul_shift_sum_eq_rename l ρ hy hu g]
  exact (projected_shift_eq_of_nondegenerate l ρ hy (X := rename2 g X) (E := rename2 g E) (hu.rename2 g)).symm

theorem box_projected_shift_eq_pair_proj [W.IsDense] {Γ : Type} {Z : SampleDomain → Γ} (hu : Uniform2 (pair2 X E))
    (hi : Indep Z (pair2 X E)) {a : W.M.F}
    (hN : InFixedPolar a) (ha : Invariant2 Z a) : a ⊞₂ projectedShift l ρ yo E = stabilizerProj (pair2 Z E) (a ⊞₂ upperUnit l ρ yo X E) := by
  rw [projected_shift_eq_of_nondegenerate l ρ hy hu, pair_proj_box_of_indep hi (snd_factors_through_pair X E) hN ha (shift_sum_fixed_by_pair l ρ hy hu)]

end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstants2 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : TowerShiftBounds T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)

omit [Fact p.Prime] in
private theorem integerLift_bounds (E : SampleDomain → ZMod (p ^ n)) (ω : SampleDomain) :
    (0 : ℝ) ≤ lift2 E ω ∧ (lift2 E ω : ℝ) < (p : ℝ) ^ n := by
  have := ZMod.val_lt (E ω)
  simp only [lift2, Int.cast_natCast]
  exact ⟨by positivity, by exact_mod_cast this⟩

omit [NeZero p] in
private theorem prime_pow_le_pow_succ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by omega)

omit [Fact p.Prime] [NeZero p] in
private theorem linearCombo_determinedBy_pair (E E' : SampleDomain → ZMod (p ^ n)) (s : ℤ) : determinedBy (linearCombo E E' s) (pair2 E E') :=
    fun ω ω' e => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  simp only [linearCombo, h₁, h₂]

omit [Fact p.Prime] in
private theorem linearCombo_pair_nondegenerate (s : ℤ) {E E' : SampleDomain → ZMod (p ^ n)} (hu : Uniform2 (pair2 E E')) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) (hi : Indep X (pair2 E E')) :
    Uniform2 (pair2 X (linearCombo E E' s)) ∧ Indep E' (pair2 X (linearCombo E E' s)) :=
  nondegenerate_pair_and_indep_of_determined (S := linearCombo E E' s) hX hi ((nondegenerate_pair_iff.1 hu).2.2.shearMatrix (Locality.nondegenerate_fst_of_pair hu)
    fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c)) (linearCombo_determinedBy_pair E E' s)

include hy in
private theorem projectedShift_dist_le_upperUnit (s : ℤ) {E E' : SampleDomain → ZMod (p ^ n)} {X X' : SampleDomain → ZMod q}
    (h₁ : Uniform2 (pair2 X (linearCombo E E' s)) ∧ Indep E' (pair2 X (linearCombo E E' s)))
    (h₂ : Uniform2 (pair2 X' E) ∧ Indep E' (pair2 X' E)) {a : W.M.F} (hN : InFixedPolar a) (ha : Invariant2 E' a) :
    dist (a ⊞₂ projectedShift l ρ yo (linearCombo E E' s)) (a ⊞₂ projectedShift l ρ yo E) ≤
      dist (a ⊞₂ upperUnit l ρ yo X (linearCombo E E' s)) (a ⊞₂ upperUnit l ρ yo X' E) := by
  have h := pair_shift_determinedBy_iff E' E fun e => (s : ZMod (p ^ n)) * e
  rw [box_projected_shift_eq_pair_proj l ρ hy h₁.1 h₁.2 hN ha, box_projected_shift_eq_pair_proj l ρ hy h₂.1 h₂.2 hN ha,
    stabilizer_proj_eq_of_mutual_dep (Z := pair2 E' (linearCombo E E' s)) h.1 h.2]
  exact dist_proj_le2 _ _ _

include hj hP hm

omit [W.IsDense] in
theorem dist_shift_lift_difference_le {Δ : Type} {X : SampleDomain → ZMod q} {A : SampleDomain → Δ} {V : SampleDomain → ℤ} {E : SampleDomain → ZMod (p ^ n)}
    (hX : Uniform2 X) (hi : Indep X A) (hV : determinedBy V A) (hE : determinedBy E A)
    (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (shift2 X fun ω => V ω - lift2 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (hi.mono (factors_through_self X) fun ω ω' e => ?_) fun ω => ⟨?_, ?_⟩
  · show V ω - lift2 E ω = V ω' - lift2 E ω'
    rw [hV ω ω' e, lift2, lift2, hE ω ω' e]
  · have h : ((p ^ n : ℕ) : ℤ) ∣ V ω - lift2 E ω := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res ω, lift2, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    exact (pow_dvd_pow (p : ℤ) hj).trans (by exact_mod_cast h)
  · have := integerLift_bounds E ω
    have := size ω
    have := prime_pow_le_pow_succ (p := p) (n := n)
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith

omit [W.IsDense] in
private theorem carry_shift_dist_le {s : ℕ} (hs : s ≤ p) {E E' : SampleDomain → ZMod (p ^ n)} {Y : SampleDomain → ZMod q}
    (hY : Uniform2 Y) (hi : Indep Y (pair2 E E')) :
    dist (yo (shift2 Y fun ω => (lift2 E ω + s * lift2 E' ω) - lift2 (linearCombo E E' s) ω)) (yo Y) ≤ δ := by
  refine dist_shift_lift_difference_le hj hP hm hY hi (fun ω ω' e => ?_) (linearCombo_determinedBy_pair E E' s) (fun ω => by simp [lift2, linearCombo])
    fun ω => ?_
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    simp only [lift2, h₁, h₂]
  · have := integerLift_bounds E ω
    have h' := integerLift_bounds E' ω
    have : (s : ℝ) * lift2 E' ω ≤ (p : ℝ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast hs) h'.2.le h'.1 (Nat.cast_nonneg p)
    have := prime_pow_le_pow_succ (p := p) (n := n)
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    constructor <;> nlinarith

include hy
theorem projected_shift_approx_le_partition : ApproxLe (ρ * δ) (projectedShift l ρ yo : (SampleDomain → ZMod (p ^ n)) → W.M.F) fun E => l • partitionValue W E := by
  intro E E' hu
  obtain ⟨X, hX, hIndep56⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  obtain ⟨-, hRenamed, hIndep39⟩ := nondegenerate_pair_iff.1 hu
  have h₂ : Uniform2 (shift2 X fun ω => -lift2 E' ω) ∧ Indep (shift2 X fun ω => -lift2 E' ω) (pair2 E E') :=
    shift_nondegenerate_indep2 hX hIndep56 fun c => -(c.2.val : ℤ)
  have hY : Uniform2 (shift2 (shift2 X fun ω => -lift2 E' ω) fun ω => -lift2 E ω) ∧
      Indep (shift2 (shift2 X fun ω => -lift2 E' ω) fun ω => -lift2 E ω) (pair2 E E') :=
    shift_nondegenerate_indep2 h₂.1 h₂.2 fun c => -(c.1.val : ℤ)
  have p₁ := linearCombo_pair_nondegenerate 1 hu hX hIndep56
  have p₂ := nondegenerate_pair_and_indep_of_determined h₂.1 h₂.2 ⟨Locality.nondegenerate_fst_of_pair hu, hIndep39⟩ (fst_factors_through_pair E E')
  have hInPolar : InFixedPolar (l • partitionValue W E') := (polar_partitionElement hRenamed.1).smul l
  have fa : Invariant2 E' (l • partitionValue W E') := fixed_smul (partitionElement_fixedByStabilizer hRenamed.1) l
  have h := pair_shift_determinedBy_iff E' X fun e : ZMod (p ^ n) => ((-(e.val : ℤ) : ℤ) : ZMod q)
  rw [show (fun ω => E ω + E' ω) = linearCombo E E' 1 from funext fun ω => by simp [linearCombo],
    box_comm _ (l • partitionValue W E'), box_comm _ (l • partitionValue W E')]
  refine (projectedShift_dist_le_upperUnit hy l ρ 1 p₁ p₂ hInPolar fa).trans ?_
  have f₁ := fixed_by_stabilizer_shift_and_partition l ρ hy p₁.1
  have f₂ := fixed_by_stabilizer_shift_and_partition l ρ hy p₂.1
  rw [upperUnit, upperUnit, box_interchange_of_indep p₁.2 hInPolar fa f₁.1 f₁.2, box_interchange_of_indep p₂.2 hInPolar fa f₂.1 f₂.2, ← smul_box, ← smul_box,
    ← (partitionElement_pair_of_indep (p₁.2.mono (factors_through_self E') (fst_factors_through_pair _ _))).1,
    ← (partitionElement_pair_of_indep (p₂.2.mono (factors_through_self E') (fst_factors_through_pair _ _))).1, partitionElement_eq_of_refines h.2 h.1]
  refine (dist_box_le_right _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.2
  convert carry_shift_dist_le hj hP hm (Fact.out : p.Prime).one_lt.le hY.1 hY.2 using 3
  funext ω
  simp only [shift2]
  push_cast
  ring

theorem projected_shift_line_dist_le {E E' : SampleDomain → ZMod (p ^ n)} (hu : Uniform2 (pair2 E E')) :
    dist (ρ • upperScaleNN η lam • T.G j E' ⊞₂ projectedShift l ρ yo (linearCombo E E' p))
      (ρ • upperScaleNN η lam • T.G j E' ⊞₂ projectedShift l ρ yo E) ≤ 2 * (ρ * δ) := by
  obtain ⟨X, hX, hIndep56⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  obtain ⟨-, hRenamed, hIndep39⟩ := nondegenerate_pair_iff.1 hu
  have h₁ := shift_nondegenerate_indep2 hX hIndep56 fun c => -(c.1.val : ℤ)
  have hY : Uniform2 (shift2 (shift2 X fun ω => -lift2 E ω) fun ω => -(p * lift2 E' ω)) ∧
      Indep (shift2 (shift2 X fun ω => -lift2 E ω) fun ω => -(p * lift2 E' ω)) (pair2 E E') :=
    shift_nondegenerate_indep2 h₁.1 h₁.2 fun c => -(p * (c.2.val : ℤ))
  have p₁ := linearCombo_pair_nondegenerate p hu hX hIndep56
  have p₂ := nondegenerate_pair_and_indep_of_determined hX hIndep56 ⟨Locality.nondegenerate_fst_of_pair hu, hIndep39⟩ (fst_factors_through_pair E E')
  have hGSpec := T.up_symmetric j hj.le
  have hInPolar : InFixedPolar (ρ • upperScaleNN η lam • T.G j E') := ((hGSpec.outputNode E' hRenamed).smul _).smul ρ
  have fa : Invariant2 E' (ρ • upperScaleNN η lam • T.G j E') := fixed_smul (fixed_smul (hGSpec.eqv.perm_apply_eq_of_fixes_torsion hRenamed) _) ρ
  refine (projectedShift_dist_le_upperUnit hy l ρ p p₁ p₂ hInPolar fa).trans ?_
  have f₁ := fixed_by_stabilizer_shift_and_partition l ρ hy p₁.1
  have f₂ := fixed_by_stabilizer_shift_and_partition l ρ hy p₂.1
  rw [upperUnit, upperUnit, (dist_box_and_assoc_of_indep p₁.2 hInPolar fa f₁.1 f₁.2).2, (dist_box_and_assoc_of_indep p₂.2 hInPolar fa f₂.1 f₂.2).2,
    ← smul_box, ← smul_box,
    box_comm (upperScaleNN η lam • T.G j E'), box_comm (upperScaleNN η lam • T.G j E')]
  refine (dist_box_le_right _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul, show 2 * ((ρ : ℝ) * δ) = ρ * (δ + δ) by ring]
  refine mul_le_mul_of_nonneg_left ((dist_triangle _ (yo (shift2 (shift2 X fun ω => -lift2 E ω)
    fun ω => -(p * lift2 E' ω)) ⊞₂ upperScaleNN η lam • T.G j E') _).trans
    (add_le_add ((dist_box_le_right _ _ _).trans ?_)
      (hP.two _ E' (nondegenerate_pair_iff.2 ⟨h₁.1, hRenamed, h₁.2.mono (factors_through_self _) (snd_factors_through_pair E E')⟩)))) ρ.2
  convert carry_shift_dist_le hj hP hm le_rfl hY.1 hY.2 using 3
  funext ω
  simp only [shift2]
  push_cast
  ring

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
