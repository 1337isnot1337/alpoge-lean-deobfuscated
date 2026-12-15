/- Reading edition
Defines an equivariant stabilizer projection using an auxiliary nondegenerate pair, proves
independence of the auxiliary choice, and bounds its partition and line shift errors.
-/

module

public import P.PrimeCoordinates.T.TowerScaleAndBudgetBounds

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

variable {yo} (hy : Eqv yo) {X : SampleDomain → ZMod q} {E : SampleDomain → ZMod P}
theorem nondegenerate_neg_lift_shift (hu : Uniform2 (pair2 X E)) : Uniform2 (shift2 X fun ω => -lift2 E ω) :=
  let ⟨hX, _, hi⟩ := nondegenerate_pair_iff.1 hu
  (nondegenerate_indep_integer_shift hX hi (by prove_determined_by)).1
include hy
theorem smul_shift_sum_eq_rename (hu : Uniform2 (pair2 X E)) (g : RenamingGroup) : g • upperUnit l ρ yo X E = upperUnit l ρ yo (rename2 g X) (rename2 g E) := by
  rw [upperUnit, smul_box2, smul_comm, hy g _ (nondegenerate_neg_lift_shift hu), smul_comm, smul_partitionElement g (nondegenerate_pair_iff.1 hu).1.1]
  rfl
theorem shift_sum_fixed_by_pair (hu : Uniform2 (pair2 X E)) : Invariant2 (pair2 X E) (upperUnit l ρ yo X E) :=
  fixed_box (fixed_smul_of_determined_by hy (nondegenerate_neg_lift_shift hu) (by prove_determined_by) ρ) (fixed_smul_of_determined_by partitionElement_equivariant (nondegenerate_pair_iff.1 hu).1 (fst_factors_through_pair _ _) l)
theorem projected_shift_eq_of_nondegenerate (hu : Uniform2 (pair2 X E)) : projectedShift l ρ yo E = stabilizerProj E (upperUnit l ρ yo X E) := by
  have ex : ∃ X : SampleDomain → ZMod q, Uniform2 (pair2 X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (same_law_of_nondegenerate ex.choose_spec hu)
  have hRenameChooseEqX : rename2 g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hRenameEFixed : rename2 g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [projectedShift, dite_eq_left ex, ← fixed_proj E _ g hRenameEFixed, smul_stabilizer_proj, smul_shift_sum_eq_rename l ρ hy ex.choose_spec, hRenameChooseEqX, hRenameEFixed]
theorem projected_shift_equivariant2 : Eqv (projectedShift l ρ yo : (SampleDomain → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := exists_nondegenerate_indep (ZMod q) hE.1
  have hu := nondegenerate_pair_linear_forms hX hE hi
  rw [projected_shift_eq_of_nondegenerate l ρ hy hu, smul_stabilizer_proj, smul_shift_sum_eq_rename l ρ hy hu, projected_shift_eq_of_nondegenerate l ρ hy (X := rename2 g X) (E := rename2 g E) (hu.rename2 g)]
theorem box_projected_shift_eq_pair_proj [W.IsDense] {Γ : Type} {Z : SampleDomain → Γ} (hu : Uniform2 (pair2 X E)) (hi : Indep Z (pair2 X E)) {a : W.M.F}
    (hN : InFixedPolar a) (ha : Invariant2 Z a) : a ⊞₂ projectedShift l ρ yo E = stabilizerProj (pair2 Z E) (a ⊞₂ upperUnit l ρ yo X E) := by
  rw [pair_proj_box_of_indep hi (snd_factors_through_pair _ _) hN ha (shift_sum_fixed_by_pair l ρ hy hu), projected_shift_eq_of_nondegenerate l ρ hy hu]
end Defs

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstants2 W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : TowerShiftBounds T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm

omit [W.IsDense] in
theorem dist_shift_lift_difference_le {Δ : Type} {X : SampleDomain → ZMod q} {A : SampleDomain → Δ} {V : SampleDomain → ℤ} {E : SampleDomain → ZMod (p ^ n)} (hX : Uniform2 X)
    (hi : Indep X A) (hV : determinedBy V A) (hE : determinedBy E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (shift2 X fun ω => V ω - lift2 E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep_of_determined_right hi fun ω ω' e => by simp only [lift2, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, integer_lift_cast_eq, sub_self]
  · have h₁ := integer_lift_nonneg E ω
    have h₂ : (lift2 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast integer_lift_le_modulus E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]

include hy
theorem projected_shift_approx_le_partition : ApproxLe (ρ * δ) (projectedShift l ρ yo : (SampleDomain → ZMod (p ^ n)) → W.M.F) fun E => l • partitionValue W E := fun E E₀ hu => by
  obtain ⟨hRep11, hNondegEZero, hRep12⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨X, hNondegX, iX⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  obtain ⟨hNondegShift, hIndepShift⟩ := nondegenerate_indep_integer_shift (V := lift2 E₀) hNondegX iX (by prove_determined_by)
  obtain ⟨hEPrimeNondegenerate, hIndepEPrime⟩ := shift hRep11 hRep12 (factors_through_self E₀)
  obtain ⟨hValAux, hIndep12⟩ := nondegenerate_indep_integer_shift (V := fun ω => -lift2 E ω) hNondegX iX (by prove_determined_by)
  set E' := fun ω => E ω + E₀ ω with hRenamed
  have i₀ : Indep E₀ (pair2 X E) := indep_pair_rotate iX hRep12
  have hIndepPair5 : Indep (shift2 X (lift2 E₀)) (pair2 E' E₀) := indep_of_determined_right hIndepShift (by rw [hRenamed]; prove_determined_by)
  have i₁ : Indep E₀ (pair2 (shift2 X (lift2 E₀)) E') := indep_pair_rotate hIndepPair5 hIndepEPrime
  have p₀ := nondegenerate_pair_linear_forms hNondegX hRep11 (indep_of_determined_right iX (fst_factors_through_pair _ _))
  have p₁ := nondegenerate_pair_linear_forms hNondegShift hEPrimeNondegenerate (indep_of_determined_right hIndepPair5 (fst_factors_through_pair _ _))
  have hSmulPartition := (polar_partitionElement (W := W) hNondegEZero.1).smul l
  have hFixedSmul : Invariant2 E₀ (l • partitionValue W E₀) := fixed_smul (partitionElement_fixedByStabilizer hNondegEZero.1) l
  have part : determinedBy (pair2 E₀ E') (pair2 E₀ E) ∧ determinedBy (pair2 E₀ E) (pair2 E₀ E') := by
    refine ⟨by rw [hRenamed]; prove_determined_by, fun ω ω' e => ?_⟩
    simp only [pair2, Prod.mk.injEq, hRenamed] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [box_comm _ (l • partitionValue W E₀), box_comm _ (l • partitionValue W E₀), box_projected_shift_eq_pair_proj l ρ hy p₁ i₁ hSmulPartition hFixedSmul, box_projected_shift_eq_pair_proj l ρ hy p₀ i₀ hSmulPartition hFixedSmul,
    stabilizer_proj_eq_of_mutual_dep part.1 part.2]
  refine (dist_proj_le2 _ _ _).trans ?_
  have merge : ∀ {Y : SampleDomain → ZMod q} {L : SampleDomain → ZMod (p ^ n)}, Uniform2 (pair2 Y L) → Indep E₀ (pair2 Y L) →
      l • partitionValue W E₀ ⊞₂ upperUnit l ρ yo Y L = ρ • yo (shift2 Y fun ω => -lift2 L ω) ⊞₂ l • partitionValue W (pair2 E₀ Y) := fun {Y L} hY hi => by
    rw [upperUnit, box_interchange_of_indep hi hSmulPartition hFixedSmul (fixed_smul_of_determined_by hy (nondegenerate_neg_lift_shift hY) (by prove_determined_by) ρ)
      (fixed_smul_of_determined_by partitionElement_equivariant (nondegenerate_pair_iff.1 hY).1 (fst_factors_through_pair _ _) l), (partitionElement_pair_of_indep (indep_of_determined_right hi (fst_factors_through_pair _ _))).1,
      smul_box]
  have hPartitionPairShift : partitionValue W (pair2 E₀ (shift2 X (lift2 E₀))) = partitionValue W (pair2 E₀ X) := by
    refine partitionElement_eq_of_refines (by prove_determined_by) fun ω ω' e => ?_
    simp only [pair2, Prod.mk.injEq, shift2, lift2] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, hPartitionPairShift]
  refine (dist_box_le_right _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := dist_shift_lift_difference_le hj hP hm (V := fun ω => lift2 E ω + lift2 E₀ ω) (E := E') hValAux hIndep12 (by prove_determined_by) (by rw [hRenamed]; prove_determined_by)
    (fun ω => by simp [integer_lift_cast_eq, hRenamed]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (lift2 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast integer_lift_le_modulus E ω
      have h₂ : (lift2 E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast integer_lift_le_modulus E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [integer_lift_nonneg E ω, integer_lift_nonneg E₀ ω]
  convert carry using 3
  funext ω
  simp only [shift2]
  push_cast
  ring

theorem projected_shift_line_dist_le {E E' : SampleDomain → ZMod (p ^ n)} (hu : Uniform2 (pair2 E E')) :
    dist (ρ • upperScaleNN η lam • T.G j E' ⊞₂ projectedShift l ρ yo (linearCombo E E' p)) (ρ • upperScaleNN η lam • T.G j E' ⊞₂ projectedShift l ρ yo E) ≤
      2 * (ρ * δ) := by
  obtain ⟨hRep11, hEPrimeNondegenerate, hRep12⟩ := nondegenerate_pair_iff.1 hu
  obtain ⟨X, hNondegX, iX⟩ := exists_nondegenerate_indep (ZMod q) hu.1
  have fL : determinedBy (linearCombo E E' p) (pair2 E E') := by unfold linearCombo; prove_determined_by
  obtain ⟨hNondegCombo, iL⟩ : Uniform2 (linearCombo E E' p) ∧ Indep (linearCombo E E' p) E' := shift hRep11 hRep12 (by prove_determined_by)
  have i₀ : Indep E' (pair2 X E) := indep_pair_rotate iX hRep12
  have i₁ : Indep E' (pair2 X (linearCombo E E' p)) := indep_pair_rotate (indep_of_determined_right iX (pair_determinedBy_restrict_union fL (snd_factors_through_pair _ _))) iL
  have p₀ := nondegenerate_pair_linear_forms hNondegX hRep11 (indep_of_determined_right iX (fst_factors_through_pair _ _))
  have p₁ := nondegenerate_pair_linear_forms hNondegX hNondegCombo (indep_of_determined_right iX fL)
  have hSymmetric := T.up_symmetric j hj.le
  have hScaledOutputNode := ((hSymmetric.outputNode _ hEPrimeNondegenerate).smul (upperScaleNN η lam)).smul ρ
  have hFixedScaledOutput : Invariant2 E' (ρ • upperScaleNN η lam • T.G j E') := fixed_smul (fixed_smul_of_determined_by hSymmetric.eqv hEPrimeNondegenerate (factors_through_self _) _) ρ
  have part : determinedBy (pair2 E' E) (pair2 E' (linearCombo E E' p)) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, linearCombo] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [box_projected_shift_eq_pair_proj l ρ hy p₁ i₁ hScaledOutputNode hFixedScaledOutput, box_projected_shift_eq_pair_proj l ρ hy p₀ i₀ hScaledOutputNode hFixedScaledOutput,
    stabilizer_proj_eq_of_mutual_dep (Z := pair2 E' (linearCombo E E' p)) (Z' := pair2 E' E) (by unfold linearCombo; prove_determined_by) part]
  refine (dist_proj_le2 _ _ _).trans ?_
  have merge : ∀ {L : SampleDomain → ZMod (p ^ n)}, Uniform2 (pair2 X L) → Indep E' (pair2 X L) →
      ρ • upperScaleNN η lam • T.G j E' ⊞₂ upperUnit l ρ yo X L =
        ρ • (yo (shift2 X fun ω => -lift2 L ω) ⊞₂ upperScaleNN η lam • T.G j E') ⊞₂ l • partitionValue W X := fun {L} hL hi => by
    rw [upperUnit, (dist_box_and_assoc_of_indep hi hScaledOutputNode hFixedScaledOutput (fixed_smul_of_determined_by hy (nondegenerate_neg_lift_shift hL) (by prove_determined_by) ρ)
      (fixed_smul_of_determined_by partitionElement_equivariant hNondegX (fst_factors_through_pair _ _) l)).2, smul_box, box_comm (ρ • upperScaleNN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (dist_box_le_right _ _ _).trans ?_
  rw [MetricCone.dist_smul_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨hValAux, hIndep12⟩ := nondegenerate_indep_integer_shift (V := fun ω => -lift2 E ω) hNondegX iX (by prove_determined_by)
  obtain ⟨hNondegNegShift, i₂⟩ := nondegenerate_indep_integer_shift (V := fun ω => -(p * lift2 E' ω)) hValAux hIndep12 (by prove_determined_by)
  have two := hP.two _ E' (nondegenerate_pair_linear_forms hValAux hEPrimeNondegenerate (indep_of_determined_right hIndep12 (snd_factors_through_pair _ _)))
  have carry := dist_shift_lift_difference_le hj hP hm (V := fun ω => lift2 E ω + p * lift2 E' ω) (E := linearCombo E E' p) hNondegNegShift i₂ (by prove_determined_by) fL
    (fun ω => by simp [integer_lift_cast_eq, linearCombo]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (lift2 E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast integer_lift_le_modulus E ω
      have h₂ : (p : ℝ) * (lift2 E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast integer_lift_le_modulus E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (lift2 E' ω : ℝ) := mul_nonneg (by positivity) (integer_lift_nonneg E' ω)
      push_cast
      constructor <;> linarith [integer_lift_nonneg E ω]
  rw [show (shift2 (shift2 (shift2 X fun ω => -lift2 E ω) fun ω => -(p * lift2 E' ω)) fun ω => lift2 E ω + p * lift2 E' ω - lift2 (linearCombo E E' p) ω) =
    shift2 X fun ω => -lift2 (linearCombo E E' p) ω from funext fun ω => by simp only [shift2]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((dist_box_le_right _ _ _).trans carry) two).trans_eq (two_mul δ).symm)

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
