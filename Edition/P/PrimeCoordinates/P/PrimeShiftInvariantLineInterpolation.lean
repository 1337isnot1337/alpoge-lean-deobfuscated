/- Reading edition
Defines invariance under shifts by p times a second variable and uses it to identify
integer line evaluations with interpolation at prime field nodes.
-/

module

public import P.PrimeCoordinates.T.TowerInterpolationConstants
public import P.PrimeCoordinates.I.IntervalDimensionRowInterpolation
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.SharedIntervalData
open MetricCone EquivariantIndependence
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

def PrimeShiftInvariant (x y : LevelFunction W n) : Prop :=
  ∀ L L', Uniform2 (pair2 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem nondegenerate_line_point_pair {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (s : ℤ) : Uniform2 (pair2 (linearCombo E₁ E₂ s) E₂) := by
  obtain ⟨u₁, secondVolume, ind⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨v, hIndep13⟩ := shift u₁ ind fun c => (s : ZMod (p ^ n)) * c
  exact nondegenerate_pair_iff.2 ⟨v, secondVolume, hIndep13⟩

variable {x y z : LevelFunction W n}
theorem PrimeShiftInvariant.smul (h : PrimeShiftInvariant x y) (c : ℝ≥0) : PrimeShiftInvariant (LevelFunction.mul c x) (LevelFunction.mul c y) := fun L L' hL => by
  rw [← smul_box, ← smul_box, h L L' hL]

theorem PrimeShiftInvariant.box_line_eq_of_sub_dvd_by_prime (h : PrimeShiftInvariant x y) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) {s s' : ℤ}
    (hs : (p : ℤ) ∣ s - s') : x (linearCombo E₁ E₂ s) ⊞₂ y E₂ = x (linearCombo E₁ E₂ s') ⊞₂ y E₂ := by
  have step : ∀ t : ℤ, x (linearCombo E₁ E₂ (t + p)) ⊞₂ y E₂ = x (linearCombo E₁ E₂ t) ⊞₂ y E₂ := fun t => by
    rw [← h _ _ (nondegenerate_line_point_pair hE t)]
    refine congrArg (x · ⊞₂ y E₂) (funext fun ω => ?_)
    simp only [linearCombo]
    push_cast
    ring
  obtain ⟨m, hm⟩ := hs
  obtain rfl : s = s' + p * m := by rw [← hm]; ring
  clear hm
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
  | pred m ih => rw [← ih, ← step, mul_sub, mul_one, ← add_sub_assoc, sub_add_cancel]

abbrev branchSpace (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem PrimeShiftInvariant.shiftedStep_at_integer_node (h : PrimeShiftInvariant x y) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (s : ℤ) :
    component2 x y E₁ E₂ (branchSpace p s) = x (linearCombo E₁ E₂ s) ⊞₂ y E₂ := by
  have line : projectiveForm E₁ E₂ (branchSpace p s) = linearCombo E₁ E₂ ((s : ZMod p).val : ℤ) := funext fun ω => by
    simp only [linearCombo, projectiveForm, Int.cast_natCast]
  refine (congrArg (x · ⊞₂ y E₂) line).trans (h.box_line_eq_of_sub_dvd_by_prime hE ?_)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp

theorem PrimeShiftInvariant.trans [W.IsDense] (h : PrimeShiftInvariant x y) (hx : Eqv x) (hy : EquivariantPolarFamily y) (hz : Eqv z) (h' : Le y z) :
    PrimeShiftInvariant x z := by
  intro L L' hL
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 hL
  have hFixedPair := fun A : SampleDomain → ZMod (p ^ n) => (hz.perm_apply_eq_of_fixes_torsion u').mono (snd_factors_through_pair A L')
  have hShiftEq : ∀ {A D}, GridBoundary A D L' →
      y D ⊞₂ (x (fun ω => A ω + p * D ω) ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.left fun c => p * c.1
    have n := hy.outputNode D t.nondegD
    have hFixE := hy.eqv.perm_apply_eq_of_fixes_torsion t.nondegD
    rw [(dist_box_and_assoc_of_indep t.indep_right_pair n hFixE ((hx.perm_apply_eq_of_fixes_torsion t.nondegA).mono (fst_factors_through_pair A L')) (hFixedPair A)).2,
      (dist_box_and_assoc_of_indep t'.indep_right_pair n hFixE ((hx.perm_apply_eq_of_fixes_torsion t'.nondegA).mono (fst_factors_through_pair _ L')) (hFixedPair _)).2, box_comm (y D),
      box_comm (y D), h A D t.exists_uniform_multiplier_of_lifts]
  have move₂ : ∀ {A D}, GridBoundary A D L' →
      y (fun ω => D ω + L' ω) ⊞₂ (x A ⊞₂ z L') = y D ⊞₂ (x A ⊞₂ z L') := fun {A D} t => by
    have t' := t.right fun c => c
    have fx := (hx.perm_apply_eq_of_fixes_torsion t.nondegA).mono (fst_factors_through_pair A L')
    rw [box_comm (x A), (dist_box_and_assoc_of_indep t.indep_right_pair (hy.outputNode D t.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion t.nondegD) (hFixedPair A) fx).2,
      (dist_box_and_assoc_of_indep t'.indep_right_pair (hy.outputNode _ t'.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion t'.nondegD) (hFixedPair A) fx).2,
      h' D L' (nondegenerate_pair_iff.2 ⟨t.nondegD, u', t.indZ⟩)]
  obtain ⟨D, t⟩ := exists_gridBoundary u ind
  have t₁ := t.left fun c => p * c.2
  have sum : (fun ω => L ω + p * L' ω + p * D ω) = fun ω => L ω + p * (D ω + L' ω) := funext fun _ => by ring
  have comm : y D ⊞₂ (x (fun ω => L ω + p * L' ω) ⊞₂ z L') = y D ⊞₂ (x L ⊞₂ z L') := by
    rw [← hShiftEq t₁, ← move₂ (t₁.left fun c => p * c.1), sum, hShiftEq (t.right fun c => c), move₂ t]
  have f₁ : Invariant2 (pair2 L L') (x fun ω => L ω + p * L' ω) :=
    (hx.perm_apply_eq_of_fixes_torsion t₁.nondegA).mono (determined_comp (fun c : ZMod (p ^ n) × ZMod (p ^ n) => c.1 + p * c.2) (pair2 L L'))
  rw [← dist_eq_zero, ← (dist_box_and_assoc_of_indep t.indep_right_pair (hy.outputNode D t.nondegD) (hy.eqv.perm_apply_eq_of_fixes_torsion t.nondegD)
    ((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ (hFixedPair L)) ((stabilizer_fixed_closed_subcone _).1.box _ ((hx.perm_apply_eq_of_fixes_torsion u).mono (fst_factors_through_pair L L')) _ (hFixedPair L))).1,
    comm, dist_self]

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def threeBranchMatrices (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) := Finset.univ.image fun i => branchSpace p (c i)

theorem nodeIndex_cast_injective (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => branchSpace p (c i) := fun _ _ e => hc (OnePoint.coe_injective e)

theorem card_prime_projective_line (hc : Function.Injective fun i => (c i : ZMod p)) : (threeBranchMatrices p c).card = k := by
  classical
  rw [threeBranchMatrices, Finset.card_image_of_injective _ (nodeIndex_cast_injective hc), Finset.card_univ, Fintype.card_fin]

theorem prime_embedding_integer_node (s : ℤ) : embed2 (K := PrimeFieldClosure p) p (branchSpace p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  congrArg OnePoint.some (map_intCast (algebraMap (ZMod p) (PrimeFieldClosure p)) s)

theorem integer_interp_eq_fibre_interp {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (branchSpace p (c i)) = z i) (s : ℤ) : hDataZ p c z s = fibreInterp p (threeBranchMatrices p c) w (branchSpace p s) := by
  classical
  have image : (threeBranchMatrices p c).map (embed2 (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun i => ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    ext v
    simp [threeBranchMatrices, prime_embedding_integer_node]
  rw [hDataZ, fibreInterp, prime_embedding_integer_node]
  refine (supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_).trans (congrArg (supportFiberLimit p · _ _) (by convert image.symm))
  have ex : ∃ i, ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = v := by simpa using hWitness
  rw [dite_eq_left ex, ← h]
  conv_rhs => rw [← ex.choose_spec, ← prime_embedding_integer_node, Function.leftInverse_invFun (embed2 p).injective]

theorem sample_degrees_injective_mod_prime (hp : 7 ≤ p) : Function.Injective fun v => (((sampleDegrees v : ℕ) : ℤ) : ZMod p) := fun v v' e => by
  have lt : ∀ v, sampleDegrees v < p := fun v => by fin_cases v <;> simp [sampleDegrees] <;> omega
  have val := congrArg ZMod.val e
  simp only [Int.cast_natCast, ZMod.val_cast_of_lt (lt _)] at val
  revert val
  fin_cases v <;> fin_cases v' <;> simp [sampleDegrees]

theorem sample_nodes_eq_zero_two_three : threeBranchMatrices p (fun v => (sampleDegrees v : ℤ)) = zeroTwoThreePoints p := by
  ext v
  simp [threeBranchMatrices, zeroTwoThreePoints, sampleDegrees, Fin.exists_fin_succ, branchSpace]

end AuxiliaryTheory.PrimeCoordinates.SharedIntervalData
