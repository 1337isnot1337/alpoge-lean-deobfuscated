/- Reading edition
Defines invariance of level functions under prime-multiple shifts of a nondegenerate pair
and shows that such shifts depend only on residues mod p. It also counts distinct branch
points on the projective line over ZMod p.
-/

module

public import P.PrimeCoordinates.S.SteppedTowerConstantsAndGeodesicMixingPart2
public import P.PrimeCoordinates.M.MixedLevelFunctionInterpolationPart2
import P.PrimeCoordinates.I.IndependenceAndDeterminacy

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility
open MetricCone EquivariantIndependence
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

def PrimeShiftInvariant (x y : LevelFunction W n) : Prop :=
  ∀ L L', Uniform2 (pair2 L L') → x (fun ω => L ω + p * L' ω) ⊞₂ y L' = x L ⊞₂ y L'

theorem nondegenerate_line_point_pair {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (s : ℤ) :
    Uniform2 (pair2 (linearCombo E₁ E₂ s) E₂) :=
  hE.pair_add_function_of_snd fun e => (s : ZMod (p ^ n)) * e

variable {x y z : LevelFunction W n}
theorem PrimeShiftInvariant.smul (h : PrimeShiftInvariant x y) (c : ℝ≥0) : PrimeShiftInvariant (LevelFunction.mul c x) (LevelFunction.mul c y) :=
  fun L L' hL => by simp only [LevelFunction.mul]; rw [← smul_box, h L L' hL, smul_box]

theorem PrimeShiftInvariant.box_line_eq_of_sub_dvd_by_prime (h : PrimeShiftInvariant x y) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    {s s' : ℤ} (hs : (p : ℤ) ∣ s - s') : x (linearCombo E₁ E₂ s) ⊞₂ y E₂ = x (linearCombo E₁ E₂ s') ⊞₂ y E₂ := by
  obtain ⟨t, ht⟩ := hs
  obtain rfl : s' = s - p * t := by linarith
  have step : ∀ u : ℤ, x (linearCombo E₁ E₂ (u + p)) ⊞₂ y E₂ = x (linearCombo E₁ E₂ u) ⊞₂ y E₂ := fun u => by
    have e : linearCombo E₁ E₂ (u + p) = fun ω => linearCombo E₁ E₂ u ω + p * E₂ ω := by
      funext ω; simp only [linearCombo]; push_cast; ring
    rw [e]; exact h _ _ (nondegenerate_line_point_pair hE u)
  have key (t : ℤ) : x (linearCombo E₁ E₂ (s - p * t)) ⊞₂ y E₂ = x (linearCombo E₁ E₂ s) ⊞₂ y E₂ := by
    induction t using Int.induction_on with
    | zero => simp
    | succ k ih => rw [← ih]; convert (step (s - p * (k + 1))).symm using 4; ring
    | pred k ih => rw [← ih]; convert step (s - p * -k) using 4; ring
  exact (key t).symm

abbrev branchSpace (p : ℕ) (s : ℤ) : OnePoint (ZMod p) := ((s : ZMod p) : OnePoint (ZMod p))

theorem PrimeShiftInvariant.shiftedStep_at_integer_node (h : PrimeShiftInvariant x y) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (s : ℤ) : component2 x y E₁ E₂ (branchSpace p s) = x (linearCombo E₁ E₂ s) ⊞₂ y E₂ := by
  have e : projectiveForm (p := p) E₁ E₂ (branchSpace p s) = linearCombo E₁ E₂ ((s : ZMod p).val : ℤ) := by
    funext ω; simp [projectiveForm, linearCombo]
  simp only [component2, e, projectiveCompanion, branchSpace]
  exact h.box_line_eq_of_sub_dvd_by_prime hE (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp)

theorem PrimeShiftInvariant.trans [W.IsDense] (h : PrimeShiftInvariant x y) (hx : Eqv x) (hy : EquivariantPolarFamily y) (hz : Eqv z)
    (h' : Le y z) : PrimeShiftInvariant x z := by
  intro L L' hL
  obtain ⟨D, uD, hDCompat⟩ := exists_nondegenerate_indep (ZMod (p ^ n)) hL.1
  have U : Uniform2 (pair2 D (pair2 L L')) := nondegenerate_pair_iff.2 ⟨uD, hL, hDCompat⟩
  let shiftD (b : ZMod (p ^ n)) : SampleDomain → ZMod (p ^ n) := fun ω => D ω + b * L' ω
  let shearL (a c : ZMod (p ^ n)) : SampleDomain → ZMod (p ^ n) := fun ω => L ω + a * D ω + c * L' ω
  have hNondegShear (a b c) : Uniform2 (pair2 (shiftD b) (pair2 (shearL a c) L')) :=
    U.comp (uniform_fibers_equiv
      { toFun := fun q => (q.1 + b * q.2.2, q.2.1 + a * q.1 + c * q.2.2, q.2.2)
        invFun := fun q => (q.1 - b * q.2.2, q.2.1 - a * (q.1 - b * q.2.2) - c * q.2.2, q.2.2)
        left_inv := fun q => by ext <;> simp <;> ring
        right_inv := fun q => by ext <;> simp <;> ring })
  let T (a b c) := y (shiftD b) ⊞₂ (x (shearL a c) ⊞₂ z L')
  have grp (a b c) : T a b c = (y (shiftD b) ⊞₂ x (shearL a c)) ⊞₂ z L' ∧
      y (shiftD b) ⊞₂ (z L' ⊞₂ x (shearL a c)) = (y (shiftD b) ⊞₂ z L') ⊞₂ x (shearL a c) := by
    obtain ⟨u, v, i⟩ := nondegenerate_pair_iff.1 (hNondegShear a b c)
    have fx := (hx.perm_apply_eq_of_fixes_torsion v.toPaired).mono (Z' := pair2 (shearL a c) L') fun _ _ e => congrArg Prod.fst e
    have hFixedPair := (hz.perm_apply_eq_of_fixes_torsion v.snd).mono (Z' := pair2 (shearL a c) L') fun _ _ e => congrArg Prod.snd e
    exact ⟨(dist_box_and_assoc_of_indep i (hy.outputNode _ u) (hy.eqv.perm_apply_eq_of_fixes_torsion u) fx hFixedPair).2,
      (dist_box_and_assoc_of_indep i (hy.outputNode _ u) (hy.eqv.perm_apply_eq_of_fixes_torsion u) hFixedPair fx).2⟩
  have hShiftInv (a b c) : T (a + p) b (c + p * b) = T a b c := by
    obtain ⟨u, v, i⟩ := nondegenerate_pair_iff.1 (hNondegShear a b c)
    have e : shearL (a + p) (c + p * b) = fun ω => shearL a c ω + p * shiftD b ω := by
      funext ω; simp only [shearL, shiftD]; ring
    have i' := (i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.fst e).symm
    rw [(grp _ b _).1, (grp a b c).1, box_comm (y _), box_comm (y _), e,
      h (shearL a c) (shiftD b) (nondegenerate_pair_iff.2 ⟨v.toPaired, u, i'⟩)]
  have hShiftB (a b c) : T a (b + 1) c = T a b c := by
    obtain ⟨u, -, i⟩ := nondegenerate_pair_iff.1 (hNondegShear a b c)
    have e : shiftD (b + 1) = fun ω => shiftD b ω + L' ω := by funext ω; simp only [shiftD]; ring
    have i' := i.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e
    simp only [T]
    rw [box_comm (x _), (grp a (b + 1) c).2, (grp a b c).2, e,
      h' (shiftD b) L' (nondegenerate_pair_iff.2 ⟨u, hL.snd, i'⟩)]
  have m1 := hShiftInv 0 0 p
  have hShiftP := hShiftB p 0 p
  have hStepOne := hShiftInv 0 1 0
  have hShiftZero := hShiftB 0 0 0
  simp only [zero_add, mul_zero, add_zero, mul_one] at m1 hShiftP hStepOne hShiftZero
  obtain ⟨u, v, i⟩ := nondegenerate_pair_iff.1 (hNondegShear 0 0 p)
  have hAeEq := (hx.perm_apply_eq_of_fixes_torsion (hNondegShear 0 0 0).snd.toPaired).mono
      fun ω ω' (e : pair2 (shearL 0 p) L' ω = pair2 (shearL 0 p) L' ω') => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    simp only [shearL] at e1 ⊢
    linear_combination e1 - (p : ZMod (p ^ n)) * e2
  have hAeFst := (hx.perm_apply_eq_of_fixes_torsion v.toPaired).mono (Z' := pair2 (shearL 0 p) L') fun _ _ e => congrArg Prod.fst e
  have hFixedPair := (hz.perm_apply_eq_of_fixes_torsion v.snd).mono (Z' := pair2 (shearL 0 p) L') fun _ _ e => congrArg Prod.snd e
  have d := (dist_box_and_assoc_of_indep i (hy.outputNode _ u) (hy.eqv.perm_apply_eq_of_fixes_torsion u) ((stabilizer_fixed_closed_subcone _).1.box _ hAeFst _ hFixedPair)
    ((stabilizer_fixed_closed_subcone _).1.box _ hAeEq _ hFixedPair)).1
  simp only [T] at m1 hShiftP hStepOne hShiftZero
  rw [← m1, ← hShiftP, hStepOne, hShiftZero, dist_self] at d
  have e1 : shearL 0 p = fun ω => L ω + p * L' ω := by funext ω; simp [shearL]
  have e0 : shearL 0 0 = L := by funext ω; simp [shearL]
  rw [← e1, ← e0]; exact dist_eq_zero.1 d.symm

variable {k : ℕ} {c : Fin k → ℤ}
open Classical in
def threeBranchMatrices (p : ℕ) (c : Fin k → ℤ) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image fun i => branchSpace p (c i)

theorem nodeIndex_cast_injective (hc : Function.Injective fun i => (c i : ZMod p)) :
    Function.Injective fun i => branchSpace p (c i) :=
  OnePoint.coe_injective.comp hc

theorem card_prime_projective_line (hc : Function.Injective fun i => (c i : ZMod p)) : (threeBranchMatrices p c).card = k := by
  classical
  rw [threeBranchMatrices, Finset.card_image_of_injective _ (nodeIndex_cast_injective hc), Finset.card_univ,
    Fintype.card_fin]

theorem prime_embedding_integer_node (s : ℤ) : embed2 (K := PrimeFieldClosure p) p (branchSpace p s) = ((s : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  change (OnePoint.map (algebraMap (ZMod p) (PrimeFieldClosure p)) ((s : ZMod p) : OnePoint (ZMod p))) = _
  exact congrArg OnePoint.some (map_intCast _ s)

theorem integer_interp_eq_fibre_interp {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {z : Fin k → M.F} {w : OnePoint (ZMod p) → M.F}
    (h : ∀ i, w (branchSpace p (c i)) = z i) (s : ℤ) : hDataZ p c z s = fibreInterp p (threeBranchMatrices p c) w (branchSpace p s) := by
  classical
  have hN : (threeBranchMatrices p c).map (embed2 p) =
      Finset.univ.image fun i => ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [threeBranchMatrices, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun i _ => prime_embedding_integer_node (c i)
  rw [hDataZ, fibreInterp, hN, prime_embedding_integer_node]
  refine supportFiberLimit_congr p _ _ _ _ fun v hvMem => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvMem
  have ex : ∃ j, ((c j : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  have hRepEq : branchSpace p (c ex.choose) = branchSpace p (c i) :=
    (embed2 p).injective (by rw [prime_embedding_integer_node, prime_embedding_integer_node, ex.choose_spec])
  have back : Function.invFun (embed2 p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = branchSpace p (c i) := by
    rw [← prime_embedding_integer_node]; exact Function.leftInverse_invFun (embed2 p).injective _
  rw [dif_pos ex, back, h]
  exact (h _).symm.trans ((congrArg w hRepEq).trans (h i))

theorem sample_degrees_injective_mod_prime (hp : 7 ≤ p) : Function.Injective fun v => (((sampleDegrees v : ℕ) : ℤ) : ZMod p) := by
  have small : ∀ v, sampleDegrees v < p := fun v => by fin_cases v <;> simp [sampleDegrees] <;> omega
  have inj : Function.Injective sampleDegrees := by decide
  intro i j hij
  simp only [Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hij
  rw [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at hij
  exact inj hij

theorem sample_nodes_eq_zero_two_three : threeBranchMatrices p (fun v => (sampleDegrees v : ℤ)) = zeroTwoThreePoints p := by
  ext v; simp [threeBranchMatrices, zeroTwoThreePoints, branchSpace, sampleDegrees, Fin.exists_fin_succ, eq_comm]

end AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility
